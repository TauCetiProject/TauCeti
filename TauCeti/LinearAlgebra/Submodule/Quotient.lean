/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.RingTheory.Finiteness.Defs
public import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Data.Set.Finite.Lemmas

/-!
# Quotients of submodules

If `F` is the sum of disjoint submodules `p` and `p'`, then the quotient of `F` by `p'`
is linearly equivalent to `p`. The equivalence `Submodule.quotientEquivOfEqSup` specializes
Mathlib's second isomorphism theorem `LinearMap.quotientInfEquivSupQuotient`, allowing the
ambient submodule `F` to be identified by an equality. This applies, for example, when a
successive filtration step splits into the preceding step and a homogeneous component.

Pulling back the span of a quotient class and then mapping it along a linear map gives the
image of the quotient kernel plus the span of the image of a representative. This identifies
the underlying submodule when lifting a cyclic submodule of a subquotient, for example an
eigenline, into the ambient module.

A linear map `φ : P → M` induces an isomorphism from the quotient of `P` by the preimage of a
submodule `F` onto the subquotient `(F ⊔ range φ) ⧸ F`;
`Submodule.quotientComapEquivSupQuotient` generalizes the second isomorphism theorem, which is
the case `φ = p.subtype`.

Two surjective linear maps with the same kernel identify their codomains, by the first
isomorphism theorem; `LinearMap.equivOfSurjectiveOfKerEq` packages this equivalence.
Descending a surjective linear map along another surjection preserves surjectivity
(`LinearMap.liftOfSurjective_surjective`).

For linear maps `f : M₁ → M₂` and `g : M₂ → M₃` with `g ∘ f = 0`, the homology of
`M₁ → M₂ → M₃` can be described either as `ker g` modulo the image of `f`, or as the image of
`ker g` in the cokernel of `f`; `LinearMap.mapMkQKerEquiv` identifies the two.

If an ideal `I` annihilates `S`, every linear map `M → S` kills `I • M`, so maps out of
`M ⧸ I • M` into `S` are the same as maps out of `M`; `TauCeti.linearMapQuotientSMulTopEquiv`
packages this as an additive equivalence. For `I = Ring.jacobson R` it applies to every semisimple
`S`, by `IsSemisimpleModule.jacobson_le_annihilator`.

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

For an ideal `J` of a commutative ring `R`, the image in `M ⧸ J M` of the `R`-span of a family is
the `R ⧸ J`-span of its classes, viewed as an `R`-submodule
(`Submodule.map_mkQ_span_eq_restrictScalars_span`).

`LinearMap.ker_mkQ_comp_eq_ker_mkQ_comp_rangeRestrict` compares the kernels of
`b` modulo `b(R)` and `c` modulo `c(ker b)` when `R ≤ ker c ≤ ker b ⊔ R`.
-/

public section

namespace Submodule

variable {R M N : Type*} [Ring R] [AddCommGroup M] [Module R M]
  [AddCommMonoid N] [Module R N]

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

/-- A quotient representative has zero image exactly when it lies in the right summand. -/
theorem quotientEquivOfEqSup_apply_mk_eq_zero_iff (F p p' : Submodule R M)
    (hF : F = p ⊔ p') (h : Disjoint p p') (y : F) :
    quotientEquivOfEqSup F p p' hF h (Quotient.mk y) = 0 ↔ (y : M) ∈ p' := by
  simp

/-- The equivalence sends the class of any representative in the right summand to zero. -/
theorem quotientEquivOfEqSup_apply_mk_of_mem_right (F p p' : Submodule R M)
    (hF : F = p ⊔ p') (h : Disjoint p p') (y : F) (hy : (y : M) ∈ p') :
    quotientEquivOfEqSup F p p' hF h (Quotient.mk y) = 0 := by
  simp [hy]

/-- Mapping the inverse image of the span of a quotient class gives the image of the
quotient kernel plus the span of the image of a representative. -/
theorem map_comap_mkQ_span_singleton (S : Submodule R M) (f : M →ₗ[R] N) (v : M) :
    ((R ∙ S.mkQ v).comap S.mkQ).map f = S.map f ⊔ R ∙ f v := by
  have hspan : (R ∙ v).map S.mkQ = R ∙ S.mkQ v := by
    simp [Submodule.map_span]
  rw [← hspan, Submodule.comap_map_mkQ, Submodule.map_sup]
  simp [Submodule.map_span]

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
    ext c
    simp only [LinearMap.mem_ker, ψ, LinearMap.comp_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero]
    simp only [Submodule.submoduleOf, Submodule.mem_comap, LinearMap.codRestrict_apply,
      Submodule.coe_subtype]) ≪≫ₗ
  ψ.quotKerEquivOfSurjective (by
    apply LinearMap.range_eq_top.mp
    simp only [ψ, LinearMap.range_comp, Submodule.map_mkQ_eq_top, LinearMap.range_codRestrict]
    exact (Submodule.submoduleOf_sup_of_le le_sup_left le_sup_right).symm.trans
      (Submodule.submoduleOf_eq_top.mpr le_rfl))

@[simp]
theorem quotientComapEquivSupQuotient_apply_mk {P : Type*} [AddCommGroup P] [Module R P]
    (F : Submodule R M) (φ : P →ₗ[R] M) (c : P) :
    quotientComapEquivSupQuotient F φ (Submodule.Quotient.mk c) =
      Submodule.Quotient.mk (p := F.submoduleOf (F ⊔ LinearMap.range φ : Submodule R M))
        ⟨φ c, Submodule.mem_sup_right ⟨c, rfl⟩⟩ := by
  simp [quotientComapEquivSupQuotient]
  rfl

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

end Submodule

namespace Submodule

variable {R M ι : Type*} [CommRing R] [AddCommGroup M] [Module R M] {J : Ideal R}

/-- If the classes of a family `v` in `M` are the family `w` in `M ⧸ J M`, then the image in
`M ⧸ J M` of the `R`-span of `v` is the `R ⧸ J`-span of `w`. -/
theorem map_mkQ_span_eq_restrictScalars_span {v : ι → M} {w : ι → M ⧸ J • (⊤ : Submodule R M)}
    (h : ∀ i, Quotient.mk (v i) = w i) :
    (span R (Set.range v)).map (J • (⊤ : Submodule R M)).mkQ =
      (span (R ⧸ J) (Set.range w)).restrictScalars R := by
  rw [map_span, ← Set.range_comp, show (J • ⊤ : Submodule R M).mkQ ∘ v = w from funext h,
    restrictScalars_span R (R ⧸ J) Ideal.Quotient.mk_surjective]

end Submodule

namespace LinearMap

variable {R M N N' : Type*} [Ring R] [AddCommGroup M] [AddCommGroup N] [AddCommGroup N']
  [Module R M] [Module R N] [Module R N'] (g : M →ₗ[R] N) (h : M →ₗ[R] N')
  (hg : Function.Surjective g) (hh : Function.Surjective h) (hk : ker g = ker h)

/-- Descending a surjective linear map along a surjection preserves surjectivity. -/
theorem liftOfSurjective_surjective (f : M →ₗ[R] N) (hf : Function.Surjective f)
    (g : M →ₗ[R] N') (hfg : ker f ≤ ker g) (hg : Function.Surjective g) :
    Function.Surjective (f.liftOfSurjective hf ⟨g, hfg⟩) := by
  intro y
  obtain ⟨x, rfl⟩ := hg y
  exact ⟨f x, equivOfSurjective_apply hf hfg⟩

/-- Two surjective linear maps with the same kernel identify their codomains, by the first
isomorphism theorem. -/
noncomputable def equivOfSurjectiveOfKerEq : N ≃ₗ[R] N' :=
  (g.quotKerEquivOfSurjective hg).symm.trans
    ((Submodule.quotEquivOfEq _ _ hk).trans (h.quotKerEquivOfSurjective hh))

/-- The equivalence sends the image of an element under the first map to its image under
the second map. -/
@[simp]
theorem equivOfSurjectiveOfKerEq_apply (x : M) :
    g.equivOfSurjectiveOfKerEq h hg hh hk (g x) = h x := by
  simp [equivOfSurjectiveOfKerEq]

/-- The inverse equivalence sends the image of an element under the second map to its image
under the first map. -/
@[simp]
theorem equivOfSurjectiveOfKerEq_symm_apply (x : M) :
    (g.equivOfSurjectiveOfKerEq h hg hh hk).symm (h x) = g x :=
  (LinearEquiv.symm_apply_eq _).mpr (equivOfSurjectiveOfKerEq_apply g h hg hh hk x).symm

section MapMkQKer

variable {M₁ M₂ M₃ : Type*} [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]
  [AddCommGroup M₃] [Module R M₃]

/-- For linear maps `f : M₁ → M₂` and `g : M₂ → M₃` with `g ∘ f = 0`, the image of `ker g` in the
cokernel of `f` is the quotient of `ker g` by the image of `f`, that is by the range of the
corestriction of `f` to `ker g`. Both describe the homology of `M₁ → M₂ → M₃`. -/
noncomputable def mapMkQKerEquiv (f : M₁ →ₗ[R] M₂) (g : M₂ →ₗ[R] M₃)
    (hfg : ∀ x, f x ∈ ker g) :
    (ker g ⧸ range (f.codRestrict (ker g) hfg)) ≃ₗ[R] (ker g).map (range f).mkQ :=
  Submodule.quotEquivOfEq _ _ (by
      rw [range_codRestrict, ker_comp, Submodule.ker_mkQ]) ≪≫ₗ
    ((range f).mkQ ∘ₗ (ker g).subtype).quotKerEquivRange ≪≫ₗ
      LinearEquiv.ofEq _ _ (by rw [range_comp, Submodule.range_subtype])

/-- `mapMkQKerEquiv` sends the class of `x ∈ ker g` to the class of `x` modulo the image of `f`. -/
@[simp]
theorem coe_mapMkQKerEquiv_mk (f : M₁ →ₗ[R] M₂) (g : M₂ →ₗ[R] M₃) (hfg : ∀ x, f x ∈ ker g)
    (x : ker g) :
    (f.mapMkQKerEquiv g hfg (Submodule.Quotient.mk x) : M₂ ⧸ range f) =
      Submodule.Quotient.mk (x : M₂) := by
  simp [mapMkQKerEquiv]

end MapMkQKer

/-- **Finitely many vectors make a map with finitely generated cokernel onto.** If the cokernel
`N ⧸ range f` of `f : P → N` is finitely generated and `range f` and the span of `S` together
span `N`, then finitely many vectors `v₁, …, vₙ` of `S` make `(x, c) ↦ f x + ∑ cᵢ vᵢ` onto. -/
theorem exists_surjective_coprod_fintypeLinearCombination {P : Type*} [AddCommMonoid P]
    [Module R P] {f : P →ₗ[R] N}
    [Module.Finite R (N ⧸ range f)] {S : Set N} (hS : range f ⊔ Submodule.span R S = ⊤) :
    ∃ (n : ℕ) (v : Fin n → N), (∀ i, v i ∈ S) ∧
      Function.Surjective (f.coprod (Fintype.linearCombination R v)) := by
  obtain ⟨n, v, hvS, htop⟩ := Submodule.exists_fin_sup_span_range_eq_top hS
  refine ⟨n, v, hvS, ?_⟩
  rw [← range_eq_top, range_coprod, Fintype.range_linearCombination, htop]

/-- If `ker b = Msat`, `c` kills `R` and `ker c ≤ Msat ⊔ R`, then the kernel of
`b` modulo `b(R)` equals the kernel of the range restriction of `c` modulo `c(Msat)`. -/
theorem ker_mkQ_comp_eq_ker_mkQ_comp_rangeRestrict
    {K : Type*} [Ring K] {E' G H : Type*} [AddCommGroup E'] [AddCommGroup G]
    [AddCommGroup H]
    [Module K E'] [Module K G] [Module K H] (b : E' →ₗ[K] H)
    (R Msat : Submodule K E') (c : E' →ₗ[K] G)
    (hker_b : LinearMap.ker b = Msat)
    (hR_le : R ≤ LinearMap.ker c)
    (hdecomp : LinearMap.ker c ≤ Msat ⊔ R) :
    LinearMap.ker ((LinearMap.range (b.comp R.subtype)).mkQ.comp b) =
      LinearMap.ker (((Msat.map c).submoduleOf (LinearMap.range c)).mkQ.comp c.rangeRestrict) := by
  ext w
  simp only [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
    Submodule.Quotient.mk_eq_zero, Submodule.mem_submoduleOf]
  constructor
  · rintro ⟨η, hη⟩
    rw [LinearMap.comp_apply, Submodule.coe_subtype] at hη
    refine ⟨w - η.val, ?_, by rw [map_sub, hR_le η.property, sub_zero,
      LinearMap.rangeRestrict, LinearMap.codRestrict_apply]⟩
    rw [← hker_b, SetLike.mem_coe, LinearMap.mem_ker, map_sub,
      hη, sub_self]
  · rintro ⟨s, hs, hsw⟩
    -- The range restriction has the same value after coercion to G.
    rw [LinearMap.rangeRestrict, LinearMap.codRestrict_apply] at hsw
    obtain ⟨u, hu, r, hr, he⟩ := Submodule.mem_sup.mp
      (hdecomp (show w - s ∈ LinearMap.ker c by rw [LinearMap.mem_ker, map_sub, hsw, sub_self]))
    refine ⟨⟨r, hr⟩, ?_⟩
    have hsu : s + u ∈ LinearMap.ker b := hker_b ▸ Msat.add_mem hs hu
    have hw : w = s + u + r := by rw [add_assoc, he]; abel
    rw [LinearMap.comp_apply, Submodule.coe_subtype, hw, map_add, LinearMap.mem_ker.mp hsu,
      zero_add]

end LinearMap

namespace TauCeti

variable {R : Type*} [Ring R]

/-- **Maps into a module annihilated by `I` factor through `M ⧸ I • M`.** If the ideal `I`
annihilates `S`, then composition with `M → M ⧸ I • M` identifies maps out of `M ⧸ I • M` with maps
out of `M`; the identification is additive. For `I = Ring.jacobson R` this applies to every
semisimple `S` by `IsSemisimpleModule.jacobson_le_annihilator`. -/
def linearMapQuotientSMulTopEquiv {I : Ideal R} (M : Type*) [AddCommGroup M] [Module R M]
    {S : Type*} [AddCommGroup S] [Module R S] (hI : I ≤ Module.annihilator R S) :
    (M ⧸ I • (⊤ : Submodule R M) →ₗ[R] S) ≃+ (M →ₗ[R] S) where
  toFun g := g ∘ₗ (I • (⊤ : Submodule R M)).mkQ
  invFun f := (I • (⊤ : Submodule R M)).liftQ f <|
    Submodule.smul_le.mpr fun r hr x _ ↦ by
      rw [LinearMap.mem_ker, map_smul]
      exact Module.mem_annihilator.mp (hI hr) _
  left_inv g := Submodule.linearMap_qext _ (Submodule.liftQ_mkQ _ _ _)
  right_inv f := Submodule.liftQ_mkQ _ _ _
  map_add' g h := LinearMap.add_comp _ h g

@[simp]
theorem linearMapQuotientSMulTopEquiv_apply {I : Ideal R} (M : Type*) [AddCommGroup M]
    [Module R M] {S : Type*} [AddCommGroup S] [Module R S] (hI : I ≤ Module.annihilator R S)
    (g : M ⧸ I • (⊤ : Submodule R M) →ₗ[R] S) (x : M) :
    linearMapQuotientSMulTopEquiv M hI g x = g (Submodule.Quotient.mk x) :=
  (rfl)

@[simp]
theorem linearMapQuotientSMulTopEquiv_symm_apply_mk {I : Ideal R} (M : Type*) [AddCommGroup M]
    [Module R M] {S : Type*} [AddCommGroup S] [Module R S] (hI : I ≤ Module.annihilator R S)
    (f : M →ₗ[R] S) (x : M) :
    (linearMapQuotientSMulTopEquiv M hI).symm f (Submodule.Quotient.mk x) = f x :=
  (rfl)

end TauCeti
