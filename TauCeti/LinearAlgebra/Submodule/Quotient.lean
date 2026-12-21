/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.RingTheory.Finiteness.Defs
public import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.Data.Set.Finite.Lemmas

/-!
# Quotients of submodules

If `F` is the sum of disjoint submodules `p` and `p'`, then the quotient of `F` by `p'`
is linearly equivalent to `p`. The equivalence `Submodule.quotientEquivOfEqSup` specializes
Mathlib's second isomorphism theorem `LinearMap.quotientInfEquivSupQuotient`, allowing the
ambient submodule `F` to be identified by an equality. This applies, for example, when a
successive filtration step splits into the preceding step and a homogeneous component.

A linear map `φ : P → M` induces an isomorphism from the quotient of `P` by the preimage of a
submodule `F` onto the subquotient `(F ⊔ range φ) ⧸ F`;
`Submodule.quotientComapEquivSupQuotient` generalizes the second isomorphism theorem, which is
the case `φ = p.subtype`. For arbitrary submodules `p` and `q`, the subquotient
`q ⧸ p.comap q.subtype` is linearly equivalent to `q.map p.mkQ`
(`Submodule.quotientComapSubtypeEquivMapMkQ`).

Two surjective linear maps with the same kernel identify their codomains, over any semiring
(`LinearMap.equivOfSurjectiveOfKerEq`). Descending a linear map along a surjection preserves
its range (`LinearMap.range_liftOfSurjective`) and therefore surjectivity
(`LinearMap.liftOfSurjective_surjective_iff`).

For linear maps `f : M₁ → M₂` and `g : M₂ → M₃` with `g ∘ f = 0`, the homology of
`M₁ → M₂ → M₃` can be described either as `ker g` modulo the image of `f`, or as the image of
`ker g` in the cokernel of `f`; `LinearMap.mapMkQKerEquiv` identifies the two as a
specialization of `Submodule.quotientComapSubtypeEquivMapMkQ`.

If every `R`-linear map `M →ₗ[R] S` vanishes on `p`, precomposition with `p.mkQ` identifies
`M ⧸ p →ₗ[R] S` with `M →ₗ[R] S` as `T`-modules for any scalar ring `T` acting on `S` compatibly
with `R` (`Submodule.linearMapQuotientEquiv`). In particular, if an ideal `I` annihilates `S`,
every linear map `M → S` kills `I • M`, giving `TauCeti.linearMapQuotientSMulTopEquiv`. For
`I = Ring.jacobson R` it applies to every semisimple `S`, by
`IsSemisimpleModule.jacobson_le_annihilator`.

The images of a set `S` span `M ⧸ p` exactly when `p ⊔ span S = ⊤`
(`Submodule.span_image_mkQ_eq_top_iff`). When the quotient is finitely generated, finitely many
vectors of `S` already suffice (`Submodule.exists_finset_subset_sup_span_eq_top`, or
`Submodule.exists_fin_sup_span_range_eq_top` for vectors indexed by `Fin n`). For the range
of a linear map `f`, this says that finitely many vectors `vᵢ` of `S` make
`(x, c) ↦ f x + ∑ cᵢ vᵢ` onto (`LinearMap.exists_surjective_coprod_fintypeLinearCombination`),
the form in which transversality arguments enlarge an operator with finite cokernel by finitely
many parameter directions.

If an `R`-submodule `P` of an `S`-module `M` equals the scalar restriction `Q.restrictScalars R`
of an `S`-submodule `Q`, composing `Submodule.quotEquivOfEq` with
`Submodule.Quotient.restrictScalarsEquiv` gives a canonical `R`-linear equivalence
`Submodule.quotEquivOfEqRestrictScalars : (M ⧸ P) ≃ₗ[R] M ⧸ Q`.

For a two-sided ideal `J` of a ring `R`, the image in `M ⧸ J • M` of the `R`-span of a set is
the `R ⧸ J`-span of its classes, viewed as an `R`-submodule
(`Submodule.map_mkQ_span_eq_restrictScalars_span`).

`LinearMap.ker_mkQ_comp_eq_ker_mkQ_comp_rangeRestrict` compares the kernels of
`f` modulo `f(P)` and `g` modulo `g(ker f)` when `P ≤ ker g ≤ ker f ⊔ P`.
-/

public section

namespace Submodule

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]

/-- If `F = p ⊔ p'` and `p` and `p'` are disjoint, the quotient of `F` by `p'` is `p`. -/
noncomputable def quotientEquivOfEqSup (F p p' : Submodule R M) (hF : F = p ⊔ p')
    (h : Disjoint p p') : (F ⧸ p'.comap F.subtype) ≃ₗ[R] p := by
  subst F
  have hp : p.comap p.subtype ⊓ p'.comap p.subtype = ⊥ := by
    simpa only [comap_subtype_self, top_inf_eq] using disjoint_iff_comap_eq_bot.mp h
  exact (LinearMap.quotientInfEquivSupQuotient p p').symm.trans (quotEquivOfEqBot _ hp)

/-- The inverse equivalence sends an element of `p` to its quotient class in `F`. -/
@[simp]
theorem quotientEquivOfEqSup_symm_apply (F p p' : Submodule R M) (hF : F = p ⊔ p')
    (h : Disjoint p p') (x : p) :
    (quotientEquivOfEqSup F p p' hF h).symm x =
      Quotient.mk ⟨x, by rw [hF]; exact mem_sup_left x.property⟩ := by
  subst F
  rw [quotientEquivOfEqSup, LinearEquiv.trans_symm]
  simp only [LinearEquiv.trans_apply, quotEquivOfEqBot_symm_apply]
  exact LinearMap.quotientInfEquivSupQuotient_apply_mk p p' x

/-- The equivalence sends the class of any representative lying in `p` to that representative. -/
@[simp]
theorem quotientEquivOfEqSup_apply_mk (F p p' : Submodule R M) (hF : F = p ⊔ p')
    (h : Disjoint p p') (y : F) (hy : (y : M) ∈ p) :
    quotientEquivOfEqSup F p p' hF h (Quotient.mk y) = ⟨y, hy⟩ := by
  apply (quotientEquivOfEqSup F p p' hF h).symm.injective
  rw [LinearEquiv.symm_apply_apply, quotientEquivOfEqSup_symm_apply]

/-- The map `φ` induces a linear isomorphism from the quotient of `P` by the preimage of `F`
under `φ` onto the subquotient `(F ⊔ range φ) ⧸ F`. For `φ = p.subtype` this is the second
isomorphism theorem `LinearMap.quotientInfEquivSupQuotient`. -/
noncomputable def quotientComapEquivSupQuotient {P : Type*} [AddCommGroup P] [Module R P]
    (F : Submodule R M) (φ : P →ₗ[R] M) :
    (P ⧸ F.comap φ) ≃ₗ[R]
      (F ⊔ LinearMap.range φ : Submodule R M) ⧸
        F.submoduleOf (F ⊔ LinearMap.range φ : Submodule R M) :=
  let ψ : P →ₗ[R] (F ⊔ LinearMap.range φ : Submodule R M) ⧸
      F.submoduleOf (F ⊔ LinearMap.range φ : Submodule R M) :=
    (F.submoduleOf (F ⊔ LinearMap.range φ : Submodule R M)).mkQ ∘ₗ
      φ.codRestrict _ fun c ↦ Submodule.mem_sup_right ⟨c, rfl⟩
  Submodule.quotEquivOfEq _ _ (by
    rw [LinearMap.ker_comp, ker_mkQ, submoduleOf, LinearMap.comap_codRestrict,
      map_comap_subtype, inf_eq_right.mpr le_sup_left]) ≪≫ₗ
  ψ.quotKerEquivOfSurjective (by
    apply LinearMap.range_eq_top.mp
    simp only [ψ, LinearMap.range_comp, Submodule.map_mkQ_eq_top, LinearMap.range_codRestrict]
    exact (Submodule.submoduleOf_sup_of_le le_sup_left le_sup_right).symm.trans
      (Submodule.submoduleOf_eq_top.mpr le_rfl))

/-- `Submodule.quotientComapEquivSupQuotient` sends the class of `c` to the class of `φ c`. -/
@[simp]
theorem quotientComapEquivSupQuotient_apply_mk {P : Type*} [AddCommGroup P] [Module R P]
    (F : Submodule R M) (φ : P →ₗ[R] M) (c : P) :
    quotientComapEquivSupQuotient F φ (Submodule.Quotient.mk c) =
      Submodule.Quotient.mk (p := F.submoduleOf (F ⊔ LinearMap.range φ : Submodule R M))
        ⟨φ c, Submodule.mem_sup_right ⟨c, rfl⟩⟩ := by
  simp only [quotientComapEquivSupQuotient, LinearEquiv.trans_apply, quotEquivOfEq_mk,
    LinearMap.quotKerEquivOfSurjective_apply_mk, LinearMap.comp_apply, mkQ_apply]
  exact congrArg Quotient.mk (Subtype.ext (LinearMap.codRestrict_apply _ _ _))

/-- The inverse of `Submodule.quotientComapEquivSupQuotient` sends the class of `φ c` back to the
class of `c`. -/
@[simp]
theorem quotientComapEquivSupQuotient_symm_apply_mk {P : Type*} [AddCommGroup P] [Module R P]
    (F : Submodule R M) (φ : P →ₗ[R] M) (c : P) :
    (quotientComapEquivSupQuotient F φ).symm
        (Submodule.Quotient.mk (p := F.submoduleOf (F ⊔ LinearMap.range φ : Submodule R M))
          ⟨φ c, Submodule.mem_sup_right ⟨c, rfl⟩⟩) =
      Submodule.Quotient.mk c :=
  (LinearEquiv.symm_apply_eq _).mpr (quotientComapEquivSupQuotient_apply_mk F φ c).symm

/-- The image of a submodule `q` in the quotient `M ⧸ p` is linearly equivalent to the subquotient
`q ⧸ p.comap q.subtype`. -/
noncomputable def quotientComapSubtypeEquivMapMkQ (q p : Submodule R M) :
    (q ⧸ p.comap q.subtype) ≃ₗ[R] q.map p.mkQ :=
  quotEquivOfEq _ _ (by rw [LinearMap.ker_comp, ker_mkQ]) ≪≫ₗ
    (p.mkQ ∘ₗ q.subtype).quotKerEquivRange ≪≫ₗ
    LinearEquiv.ofEq _ _ (by rw [LinearMap.range_comp, range_subtype])

/-- `Submodule.quotientComapSubtypeEquivMapMkQ` sends the class of `x ∈ q` to the class of `x` in
`M ⧸ p`. -/
@[simp]
theorem coe_quotientComapSubtypeEquivMapMkQ_mk (q p : Submodule R M) (x : q) :
    (q.quotientComapSubtypeEquivMapMkQ p (Quotient.mk x) : M ⧸ p) = Quotient.mk (x : M) := by
  simp [quotientComapSubtypeEquivMapMkQ]

/-- The inverse of `Submodule.quotientComapSubtypeEquivMapMkQ` sends the image of `x ∈ q` in
`M ⧸ p` back to the class of `x` in `q ⧸ p.comap q.subtype`. -/
@[simp]
theorem quotientComapSubtypeEquivMapMkQ_symm_apply (q p : Submodule R M) (x : q) :
    (q.quotientComapSubtypeEquivMapMkQ p).symm ⟨Quotient.mk (x : M), mem_map_of_mem x.property⟩ =
      Quotient.mk x :=
  (LinearEquiv.symm_apply_eq _).mpr <|
    Subtype.ext (coe_quotientComapSubtypeEquivMapMkQ_mk q p x).symm

/-- The images of a set `S` span the quotient `M ⧸ p` exactly when `p` and the span of `S`
together span `M`. -/
theorem span_image_mkQ_eq_top_iff {p : Submodule R M} {S : Set M} :
    span R (p.mkQ '' S) = ⊤ ↔ p ⊔ span R S = ⊤ := by
  rw [← map_span, map_mkQ_eq_top]

/-- **Finitely many vectors complete a submodule with finitely generated quotient.** If `M ⧸ p`
is finitely generated and `p ⊔ span R S = ⊤`, then some finite subset `t ⊆ S` already gives
`p ⊔ span R t = ⊤`. -/
theorem exists_finset_subset_sup_span_eq_top {p : Submodule R M} [Module.Finite R (M ⧸ p)]
    {S : Set M} (h : p ⊔ span R S = ⊤) : ∃ t : Finset M, ↑t ⊆ S ∧ p ⊔ span R t = ⊤ := by
  classical
  rw [← span_image_mkQ_eq_top_iff] at h
  obtain ⟨b, hbS, hbspan⟩ := (fg_span_iff_fg_span_finset_subset _).1 (h ▸ Module.Finite.fg_top)
  obtain ⟨t, htS, rfl⟩ := Finset.subset_set_image_iff.1 hbS
  refine ⟨t, htS, ?_⟩
  rw [← span_image_mkQ_eq_top_iff, ← Finset.coe_image, ← hbspan, h]

/-- **Finitely many indexed vectors complete a submodule with finitely generated quotient.** If
`M ⧸ p` is finitely generated and `p ⊔ span R S = ⊤`, then some vectors `v₁, …, vₙ` of `S` already
give `p ⊔ span R (range v) = ⊤`. This is `Submodule.exists_finset_subset_sup_span_eq_top` with the
finite subset indexed by `Fin n`. -/
theorem exists_fin_sup_span_range_eq_top {p : Submodule R M} [Module.Finite R (M ⧸ p)]
    {S : Set M} (h : p ⊔ span R S = ⊤) :
    ∃ (n : ℕ) (v : Fin n → M), (∀ i, v i ∈ S) ∧ p ⊔ span R (Set.range v) = ⊤ := by
  obtain ⟨t, htS, ht⟩ := exists_finset_subset_sup_span_eq_top h
  obtain ⟨n, v, -, hv⟩ := t.finite_toSet.fin_param
  exact ⟨n, v, fun i ↦ htS (hv ▸ Set.mem_range_self i), hv ▸ ht⟩

section RestrictScalars

variable {S : Type*} [Ring S] [SMul R S] [Module S M] [IsScalarTower R S M]

/-- If an `R`-submodule `P` equals the scalar restriction of an `S`-submodule `Q`, the quotients
`M ⧸ P` and `M ⧸ Q` are canonically `R`-linearly equivalent. -/
def quotEquivOfEqRestrictScalars (P : Submodule R M) (Q : Submodule S M)
    (h : P = Q.restrictScalars R) : (M ⧸ P) ≃ₗ[R] M ⧸ Q :=
  (quotEquivOfEq P (Q.restrictScalars R) h).trans (Quotient.restrictScalarsEquiv R Q)

/-- `Submodule.quotEquivOfEqRestrictScalars` sends a quotient class to the class of the same
representative. -/
@[simp]
theorem quotEquivOfEqRestrictScalars_mk (P : Submodule R M) (Q : Submodule S M)
    (h : P = Q.restrictScalars R) (x : M) :
    P.quotEquivOfEqRestrictScalars Q h (Quotient.mk x) = Quotient.mk x := by
  simp [quotEquivOfEqRestrictScalars]

/-- The inverse of `Submodule.quotEquivOfEqRestrictScalars` sends a quotient class to the class of
the same representative. -/
@[simp]
theorem quotEquivOfEqRestrictScalars_symm_mk (P : Submodule R M) (Q : Submodule S M)
    (h : P = Q.restrictScalars R) (x : M) :
    (P.quotEquivOfEqRestrictScalars Q h).symm (Quotient.mk x) = Quotient.mk x := by
  rw [LinearEquiv.symm_apply_eq, quotEquivOfEqRestrictScalars_mk]

end RestrictScalars

/-- For a two-sided ideal `J` of a ring `R` and a set `s` in `M`, the image in `M ⧸ J • M` of
the `R`-span of `s` is the `R ⧸ J`-span of its classes, viewed as an `R`-submodule. -/
theorem map_mkQ_span_eq_restrictScalars_span {J : Ideal R} [J.IsTwoSided] {s : Set M} :
    (span R s).map (J • (⊤ : Submodule R M)).mkQ =
      (span (R ⧸ J) ((J • (⊤ : Submodule R M)).mkQ '' s)).restrictScalars R := by
  rw [map_span]
  refine le_antisymm (span_le_restrictScalars R (R ⧸ J) _) fun x hx ↦ ?_
  refine span_induction subset_span (zero_mem _) (fun _ _ _ _ ↦ add_mem) (fun c y _ hy ↦ ?_) hx
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective c
  obtain ⟨m, rfl⟩ := Quotient.mk_surjective _ y
  rw [Module.Quotient.mk_smul_mk, Quotient.mk_smul]
  exact smul_mem _ r hy

/-- If every `R`-linear map `M →ₗ[R] S` vanishes on `p`, then precomposition with `p.mkQ`
identifies `M ⧸ p →ₗ[R] S` with `M →ₗ[R] S` as `T`-modules, for any scalar ring `T` acting on
`S` compatibly with `R`. -/
def linearMapQuotientEquiv (p : Submodule R M) (T : Type*) [Semiring T]
    {S : Type*} [AddCommMonoid S] [Module R S] [Module T S] [SMulCommClass R T S]
    (hp : ∀ f : M →ₗ[R] S, p ≤ LinearMap.ker f) :
    (M ⧸ p →ₗ[R] S) ≃ₗ[T] (M →ₗ[R] S) where
  toFun g := g ∘ₗ p.mkQ
  invFun f :=
    { toFun := fun q ↦ _root_.Quotient.liftOn q f fun x y hxy ↦ by
        have hsub : f (y - x) = 0 := by
          have hmem : y - x ∈ p := by
            rw [← neg_mem_iff, neg_sub]
            exact p.quotientRel_def.mp hxy
          exact LinearMap.mem_ker.mp (hp f hmem)
        calc
          f x = f (y - x) + f x := by rw [hsub, zero_add]
          _ = f (y - x + x) := (map_add f _ _).symm
          _ = f y := by rw [sub_add_cancel]
      map_add' := fun x y ↦ _root_.Quotient.inductionOn₂ x y fun a b ↦ map_add f a b
      map_smul' := fun r x ↦ _root_.Quotient.inductionOn x fun a ↦ map_smul f r a }
  left_inv g := LinearMap.ext fun q ↦ _root_.Quotient.inductionOn q fun _ ↦ rfl
  right_inv f := LinearMap.ext fun _ ↦ rfl
  map_add' g h := LinearMap.add_comp _ h g
  map_smul' c g := by ext x; simp

/-- `Submodule.linearMapQuotientEquiv` evaluates `g` on the quotient class of `x`. -/
@[simp]
theorem linearMapQuotientEquiv_apply (p : Submodule R M) (T : Type*) [Semiring T]
    {S : Type*} [AddCommMonoid S] [Module R S] [Module T S] [SMulCommClass R T S]
    (hp : ∀ f : M →ₗ[R] S, p ≤ LinearMap.ker f) (g : M ⧸ p →ₗ[R] S) (x : M) :
    p.linearMapQuotientEquiv T hp g x = g (Quotient.mk x) :=
  (rfl)

/-- The inverse of `Submodule.linearMapQuotientEquiv` evaluates `f` on a representative. -/
@[simp]
theorem linearMapQuotientEquiv_symm_apply_mk (p : Submodule R M) (T : Type*) [Semiring T]
    {S : Type*} [AddCommMonoid S] [Module R S] [Module T S] [SMulCommClass R T S]
    (hp : ∀ f : M →ₗ[R] S, p ≤ LinearMap.ker f) (f : M →ₗ[R] S) (x : M) :
    (p.linearMapQuotientEquiv T hp).symm f (Quotient.mk x) = f x :=
  (rfl)

end Submodule

namespace LinearMap

section LiftOfSurjective

variable {R M N N' : Type*} [Ring R] [AddCommGroup M] [AddCommGroup N] [AddCommGroup N']
  [Module R M] [Module R N] [Module R N']

/-- The range of a linear map descended along a surjection equals the range of the original map. -/
@[simp]
theorem range_liftOfSurjective (f : M →ₗ[R] N) (hf : Function.Surjective f)
    (g : M →ₗ[R] N') (hfg : ker f ≤ ker g) :
    range (f.liftOfSurjective hf ⟨g, hfg⟩) = range g := by
  ext y
  constructor
  · rintro ⟨z, rfl⟩
    obtain ⟨x, rfl⟩ := hf z
    exact ⟨x, (equivOfSurjective_apply hf hfg).symm⟩
  · rintro ⟨x, rfl⟩
    exact ⟨f x, equivOfSurjective_apply hf hfg⟩

/-- Descending a linear map along a surjection preserves surjectivity, and conversely. -/
@[simp]
theorem liftOfSurjective_surjective_iff (f : M →ₗ[R] N) (hf : Function.Surjective f)
    (g : M →ₗ[R] N') (hfg : ker f ≤ ker g) :
    Function.Surjective (f.liftOfSurjective hf ⟨g, hfg⟩) ↔ Function.Surjective g := by
  rw [← range_eq_top, range_liftOfSurjective, range_eq_top]

end LiftOfSurjective

section EquivOfSurjectiveOfKerEq

variable {R M N N' : Type*} [Semiring R] [AddCommMonoid M] [AddCommGroup N] [AddCommMonoid N']
  [Module R M] [Module R N] [Module R N']

private theorem apply_eq_iff_of_ker_eq {g : M →ₗ[R] N} {h : M →ₗ[R] N'}
    (hg : Function.Surjective g) (hk : ker g = ker h) (x y : M) : g x = g y ↔ h x = h y := by
  obtain ⟨z, hz⟩ := hg (-g y)
  have hyz_g : g (y + z) = 0 := by rw [map_add, hz, add_neg_cancel]
  have hyz_h : h y + h z = 0 := by
    rw [← map_add]
    exact mem_ker.mp (hk ▸ mem_ker.mpr hyz_g)
  constructor
  · intro hxy
    have hxz_h : h x + h z = 0 := by
      rw [← map_add]
      exact mem_ker.mp (hk ▸ mem_ker.mpr (by rw [map_add, hxy, hz, add_neg_cancel]))
    calc
      h x = h x + 0 := (add_zero _).symm
      _ = h x + (h z + h y) := by rw [add_comm (h z), hyz_h]
      _ = (h x + h z) + h y := (add_assoc _ _ _).symm
      _ = h y := by rw [hxz_h, zero_add]
  · intro hxy
    have hxz_g : g x + g z = 0 := by
      rw [← map_add]
      exact mem_ker.mp (hk.symm ▸ mem_ker.mpr (by rw [map_add, hxy, hyz_h]))
    calc
      g x = g x + 0 := (add_zero _).symm
      _ = g x + (g z + g y) := by rw [hz, neg_add_cancel]
      _ = (g x + g z) + g y := (add_assoc _ _ _).symm
      _ = g y := by rw [hxz_g, zero_add]

private theorem apply_choose_eq {g : M →ₗ[R] N} {h : M →ₗ[R] N'}
    (hg : Function.Surjective g) (hk : ker g = ker h) (x : M) :
    h (hg (g x)).choose = h x :=
  (apply_eq_iff_of_ker_eq hg hk _ _).mp (hg (g x)).choose_spec

/-- Two surjective linear maps with the same kernel identify their codomains. -/
noncomputable def equivOfSurjectiveOfKerEq (g : M →ₗ[R] N) (h : M →ₗ[R] N')
    (hg : Function.Surjective g) (hh : Function.Surjective h) (hk : ker g = ker h) :
    N ≃ₗ[R] N' where
  toFun y := h (hg y).choose
  invFun y' := g (hh y').choose
  left_inv y := by
    obtain ⟨x, rfl⟩ := hg y
    exact (apply_eq_iff_of_ker_eq hg hk _ _).mpr
      ((hh _).choose_spec.trans (apply_choose_eq hg hk x))
  right_inv y' := by
    obtain ⟨x, rfl⟩ := hh y'
    have h1 : g (hh (h x)).choose = g x :=
      (apply_eq_iff_of_ker_eq hg hk _ _).mpr (hh (h x)).choose_spec
    exact (apply_eq_iff_of_ker_eq hg hk _ _).mp ((hg _).choose_spec.trans h1)
  map_add' y₁ y₂ := by
    obtain ⟨x₁, rfl⟩ := hg y₁
    obtain ⟨x₂, rfl⟩ := hg y₂
    rw [← map_add, apply_choose_eq hg hk, map_add, apply_choose_eq hg hk, apply_choose_eq hg hk]
  map_smul' r y := by
    obtain ⟨x, rfl⟩ := hg y
    rw [RingHom.id_apply, ← map_smul, apply_choose_eq hg hk, map_smul, apply_choose_eq hg hk]

/-- The equivalence sends the image of an element under the first map to its image under
the second map. -/
@[simp]
theorem equivOfSurjectiveOfKerEq_apply (g : M →ₗ[R] N) (h : M →ₗ[R] N')
    (hg : Function.Surjective g) (hh : Function.Surjective h) (hk : ker g = ker h) (x : M) :
    g.equivOfSurjectiveOfKerEq h hg hh hk (g x) = h x :=
  apply_choose_eq hg hk x

/-- The inverse equivalence sends the image of an element under the second map to its image
under the first map. -/
@[simp]
theorem equivOfSurjectiveOfKerEq_symm_apply (g : M →ₗ[R] N) (h : M →ₗ[R] N')
    (hg : Function.Surjective g) (hh : Function.Surjective h) (hk : ker g = ker h) (x : M) :
    (g.equivOfSurjectiveOfKerEq h hg hh hk).symm (h x) = g x :=
  (LinearEquiv.symm_apply_eq _).mpr (equivOfSurjectiveOfKerEq_apply g h hg hh hk x).symm

end EquivOfSurjectiveOfKerEq

section MapMkQKer

variable {R M₁ M₂ M₃ : Type*} [Ring R] [AddCommMonoid M₁] [Module R M₁]
  [AddCommGroup M₂] [Module R M₂] [AddCommMonoid M₃] [Module R M₃]

/-- For linear maps `f : M₁ → M₂` and `g : M₂ → M₃` with `g ∘ f = 0`, the image of `ker g` in the
cokernel of `f` is the quotient of `ker g` by the image of `f`, that is by the range of the
corestriction of `f` to `ker g`. Both describe the homology of `M₁ → M₂ → M₃`. -/
noncomputable def mapMkQKerEquiv (f : M₁ →ₗ[R] M₂) (g : M₂ →ₗ[R] M₃)
    (hfg : ∀ x, f x ∈ ker g) :
    (ker g ⧸ range (f.codRestrict (ker g) hfg)) ≃ₗ[R] (ker g).map (range f).mkQ :=
  Submodule.quotEquivOfEq _ _ (range_codRestrict _ _ _) ≪≫ₗ
    (ker g).quotientComapSubtypeEquivMapMkQ (range f)

/-- `mapMkQKerEquiv` sends the class of `x ∈ ker g` to the class of `x` modulo the image of `f`. -/
@[simp]
theorem coe_mapMkQKerEquiv_mk (f : M₁ →ₗ[R] M₂) (g : M₂ →ₗ[R] M₃) (hfg : ∀ x, f x ∈ ker g)
    (x : ker g) :
    (f.mapMkQKerEquiv g hfg (Submodule.Quotient.mk x) : M₂ ⧸ range f) =
      Submodule.Quotient.mk (x : M₂) := by
  simp [mapMkQKerEquiv]

/-- The inverse of `mapMkQKerEquiv` sends the class of `x ∈ ker g` modulo the image of `f` back
to its class in `ker g ⧸ range (f.codRestrict (ker g) hfg)`. -/
@[simp]
theorem mapMkQKerEquiv_symm_apply (f : M₁ →ₗ[R] M₂) (g : M₂ →ₗ[R] M₃) (hfg : ∀ x, f x ∈ ker g)
    (x : ker g) :
    (f.mapMkQKerEquiv g hfg).symm
        ⟨Submodule.Quotient.mk (x : M₂), Submodule.mem_map_of_mem x.property⟩ =
      Submodule.Quotient.mk x :=
  (LinearEquiv.symm_apply_eq _).mpr <| Subtype.ext (coe_mapMkQKerEquiv_mk f g hfg x).symm

end MapMkQKer

/-- **Finitely many vectors make a map with finitely generated cokernel onto.** If the cokernel
`N ⧸ range f` of `f : P → N` is finitely generated and `range f` and the span of `S` together
span `N`, then finitely many vectors `v₁, …, vₙ` of `S` make `(x, c) ↦ f x + ∑ cᵢ vᵢ` onto. -/
theorem exists_surjective_coprod_fintypeLinearCombination {R P N : Type*} [Ring R]
    [AddCommMonoid P] [Module R P] [AddCommGroup N] [Module R N] {f : P →ₗ[R] N}
    [Module.Finite R (N ⧸ range f)] {S : Set N} (hS : range f ⊔ Submodule.span R S = ⊤) :
    ∃ (n : ℕ) (v : Fin n → N), (∀ i, v i ∈ S) ∧
      Function.Surjective (f.coprod (Fintype.linearCombination R v)) := by
  obtain ⟨n, v, hvS, htop⟩ := Submodule.exists_fin_sup_span_range_eq_top hS
  refine ⟨n, v, hvS, ?_⟩
  rw [← range_eq_top, range_coprod, Fintype.range_linearCombination, htop]

/-- If `ker f = Q` and `P ≤ ker g ≤ Q ⊔ P`, then the kernel of `f` modulo `f(P)`
equals the kernel of the range restriction of `g` modulo `g(Q)`. -/
theorem ker_mkQ_comp_eq_ker_mkQ_comp_rangeRestrict
    (f : M →ₗ[R] N) (P Q : Submodule R M) (g : M →ₗ[R] N')
    (hf : ker f = Q) (hP : P ≤ ker g) (hg : ker g ≤ Q ⊔ P) :
    ker ((range (f.comp P.subtype)).mkQ.comp f) =
      ker (((Q.map g).submoduleOf (range g)).mkQ.comp g.rangeRestrict) := by
  rw [ker_comp, ker_comp, Submodule.ker_mkQ, Submodule.ker_mkQ,
    range_comp, Submodule.range_subtype, Submodule.submoduleOf,
    ← Submodule.comap_comp, subtype_comp_rangeRestrict, Submodule.comap_map_eq,
    Submodule.comap_map_eq, hf, sup_comm P Q]
  exact le_antisymm (sup_le le_sup_left (hP.trans le_sup_right)) (sup_le le_sup_left hg)

end LinearMap

namespace TauCeti

variable {R : Type*} [Ring R]

/-- **Maps into a module annihilated by `I` factor through `M ⧸ I • M`.** If the ideal `I`
annihilates `S`, then composition with `M → M ⧸ I • M` identifies maps out of `M ⧸ I • M` with maps
out of `M`, as a `T`-linear equivalence for any scalar ring `T` acting on `S` compatibly with `R`.
For `I = Ring.jacobson R` this applies to every semisimple `S` by
`IsSemisimpleModule.jacobson_le_annihilator`. -/
def linearMapQuotientSMulTopEquiv (T : Type*) [Semiring T] {I : Ideal R}
    (M : Type*) [AddCommGroup M] [Module R M]
    {S : Type*} [AddCommMonoid S] [Module R S] [Module T S] [SMulCommClass R T S]
    (hI : I ≤ Module.annihilator R S) :
    (M ⧸ I • (⊤ : Submodule R M) →ₗ[R] S) ≃ₗ[T] (M →ₗ[R] S) :=
  (I • (⊤ : Submodule R M)).linearMapQuotientEquiv T fun f ↦
    Submodule.smul_le.mpr fun r hr x _ ↦ by
      rw [LinearMap.mem_ker, map_smul]
      exact Module.mem_annihilator.mp (hI hr) _

/-- `TauCeti.linearMapQuotientSMulTopEquiv` evaluates `g` on the quotient class of `x`. -/
@[simp]
theorem linearMapQuotientSMulTopEquiv_apply (T : Type*) [Semiring T] {I : Ideal R}
    (M : Type*) [AddCommGroup M] [Module R M]
    {S : Type*} [AddCommMonoid S] [Module R S] [Module T S] [SMulCommClass R T S]
    (hI : I ≤ Module.annihilator R S)
    (g : M ⧸ I • (⊤ : Submodule R M) →ₗ[R] S) (x : M) :
    linearMapQuotientSMulTopEquiv T M hI g x = g (Submodule.Quotient.mk x) :=
  Submodule.linearMapQuotientEquiv_apply _ _ _ g x

/-- The inverse of `TauCeti.linearMapQuotientSMulTopEquiv` evaluates `f` on a representative. -/
@[simp]
theorem linearMapQuotientSMulTopEquiv_symm_apply_mk (T : Type*) [Semiring T] {I : Ideal R}
    (M : Type*) [AddCommGroup M] [Module R M]
    {S : Type*} [AddCommMonoid S] [Module R S] [Module T S] [SMulCommClass R T S]
    (hI : I ≤ Module.annihilator R S)
    (f : M →ₗ[R] S) (x : M) :
    (linearMapQuotientSMulTopEquiv T M hI).symm f (Submodule.Quotient.mk x) = f x :=
  Submodule.linearMapQuotientEquiv_symm_apply_mk _ _ _ f x

end TauCeti
