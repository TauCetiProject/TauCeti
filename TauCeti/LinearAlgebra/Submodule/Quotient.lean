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
public import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.Data.Set.Finite.Lemmas
import TauCeti.LinearAlgebra.Quotient.Basic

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

Descending a linear map along a surjection preserves its range (`LinearMap.range_liftOfSurjective`)
and therefore surjectivity (`LinearMap.liftOfSurjective_surjective_iff`).

For linear maps `f : M₁ → M₂` and `g : M₂ → M₃` with `g ∘ f = 0`, the homology of
`M₁ → M₂ → M₃` can be described either as `ker g` modulo the image of `f`, or as the image of
`ker g` in the cokernel of `f`; `LinearMap.mapMkQKerEquiv` identifies the two as a
specialization of `Submodule.quotientComapSubtypeEquivMapMkQ`.

If every `R`-linear map `M →ₗ[R] S` vanishes on `p`, precomposition with `p.mkQ` identifies
`M ⧸ p →ₗ[R] S` with `M →ₗ[R] S` as `T`-modules for any semiring `T` acting on `S` compatibly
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
many parameter directions. If the vectors of `S` are values of a linear map `g`, then
`p ⊔ span S = ⊤` gives `p ⊔ range g = ⊤` (`Submodule.sup_range_eq_top_of_sup_span_eq_top`); no
finiteness is needed.

If an `R`-submodule `P` of an `S`-module `M` equals the scalar restriction `Q.restrictScalars R`
of an `S`-submodule `Q`, composing `Submodule.quotEquivOfEq` with
`Submodule.Quotient.restrictScalarsEquiv` gives a canonical `R`-linear equivalence
`Submodule.quotEquivOfEqRestrictScalars : (M ⧸ P) ≃ₗ[R] M ⧸ Q`.

For a two-sided ideal `J` of a ring `R`, the image in `M ⧸ J • M` of the `R`-span of a set is
the `R ⧸ J`-span of its classes, viewed as an `R`-submodule
(`Submodule.map_mkQ_span_eq_restrictScalars_span`); in particular, the reduction modulo `J • M`
of `Finsupp.linearCombination R v` is surjective if and only if the reduced family spans
`M ⧸ J • M` over `R ⧸ J` (`Submodule.surjective_mkQ_comp_linearCombination_iff`).

For `G ≤ F`, the submodule `G.submoduleOf F` of `F` determines `G`: the map `G ↦ G.submoduleOf F` is
onto (`Submodule.exists_submoduleOf_eq`) and reflects the order
(`Submodule.submoduleOf_le_submoduleOf_iff`, `Submodule.submoduleOf_lt_submoduleOf_iff`). So a
statement about all submodules of `F` is one about the submodules `G ≤ F`
(`Submodule.forall_submoduleOf_iff`). In the same way, a statement about all submodules of `M ⧸ p`
is one about the submodules of `M` that contain `p` (`Submodule.forall_map_mkQ_iff`).

The map of quotients that a linear map induces commutes with base change
(`Submodule.baseChange_mapQ_baseChange_mkQ`).

`LinearMap.ker_mkQ_comp_eq_ker_mkQ_comp_rangeRestrict` compares the kernels of
`f` modulo `f(P)` and `g` modulo `g(ker f)` when `P ≤ ker g ≤ ker f ⊔ P`.
-/

public section

namespace Submodule

section SubmoduleOf

variable {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M] {A B F : Submodule R M}

/-- Every submodule of `F` is the intersection with `F` of a submodule `A ≤ F`. -/
theorem exists_submoduleOf_eq (N : Submodule R F) : ∃ A ≤ F, A.submoduleOf F = N :=
  ⟨N.map F.subtype, map_subtype_le _ _, by
    rw [submoduleOf, comap_map_eq_of_injective F.injective_subtype]⟩

/-- A property holds for all submodules of `F` if and only if it holds for `A.submoduleOf F` for all
submodules `A ≤ F`. -/
theorem forall_submoduleOf_iff {P : Submodule R F → Prop} :
    (∀ N, P N) ↔ ∀ A ≤ F, P (A.submoduleOf F) := by
  refine ⟨fun h A _ ↦ h _, fun h N ↦ ?_⟩
  obtain ⟨A, hA, rfl⟩ := exists_submoduleOf_eq N
  exact h A hA

/-- For a submodule `A` of `F`, inclusion in `B` is the same in `F` and in the whole module. -/
theorem submoduleOf_le_submoduleOf_iff (hA : A ≤ F) :
    A.submoduleOf F ≤ B.submoduleOf F ↔ A ≤ B := by
  rw [submoduleOf, submoduleOf, comap_subtype_le_iff, inf_eq_right.2 hA, le_inf_iff,
    and_iff_right hA]

/-- For submodules `A` and `B` of `F`, strict inclusion is the same in `F` and in the whole
module. -/
theorem submoduleOf_lt_submoduleOf_iff (hA : A ≤ F) (hB : B ≤ F) :
    A.submoduleOf F < B.submoduleOf F ↔ A < B := by
  rw [lt_iff_le_not_ge, lt_iff_le_not_ge, submoduleOf_le_submoduleOf_iff hA,
    submoduleOf_le_submoduleOf_iff hB]

/-- If `p` and the span of `S` together span `M`, and every vector of `S` is a value of the linear
map `f`, then `p` and the range of `f` together span `M`. -/
theorem sup_range_eq_top_of_sup_span_eq_top {N : Type*} [AddCommMonoid N] [Module R N]
    {p : Submodule R M} {S : Set M} {f : N →ₗ[R] M} (hS : S ⊆ Set.range f)
    (h : p ⊔ span R S = ⊤) : p ⊔ LinearMap.range f = ⊤ :=
  top_le_iff.1 <| h.ge.trans <|
    sup_le_sup_left (span_le.2 fun _ hx ↦ LinearMap.mem_range.2 (hS hx)) _

end SubmoduleOf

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
  let ψ : P →ₗ[R] (F ⊔ LinearMap.range φ : Submodule R M) :=
    φ.codRestrict _ fun c ↦ Submodule.mem_sup_right ⟨c, rfl⟩
  quotEquivOfEq _ _ (by
    rw [submoduleOf, LinearMap.comap_codRestrict, map_comap_subtype,
      inf_eq_right.mpr le_sup_left]) ≪≫ₗ
  ψ.quotientComapEquivOfSupEqTop (F.submoduleOf (F ⊔ LinearMap.range φ : Submodule R M)) (by
    rw [LinearMap.range_codRestrict]
    exact (sup_comm _ _).trans <|
      (submoduleOf_sup_of_le le_sup_left le_sup_right).symm.trans (submoduleOf_eq_top.mpr le_rfl))

/-- `Submodule.quotientComapEquivSupQuotient` sends the class of `c` to the class of `φ c`. -/
@[simp]
theorem quotientComapEquivSupQuotient_apply_mk {P : Type*} [AddCommGroup P] [Module R P]
    (F : Submodule R M) (φ : P →ₗ[R] M) (c : P) :
    quotientComapEquivSupQuotient F φ (Submodule.Quotient.mk c) =
      Submodule.Quotient.mk (p := F.submoduleOf (F ⊔ LinearMap.range φ : Submodule R M))
        ⟨φ c, Submodule.mem_sup_right ⟨c, rfl⟩⟩ := by
  simp only [quotientComapEquivSupQuotient, LinearEquiv.trans_apply, quotEquivOfEq_mk,
    LinearMap.quotientComapEquivOfSupEqTop_mk]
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

/-- The image of `q` in the quotient by `p` is zero if and only if `q ≤ p`. -/
theorem map_mkQ_eq_bot_iff {p q : Submodule R M} : q.map p.mkQ = ⊥ ↔ q ≤ p := by
  rw [← LinearMap.le_ker_iff_map, ker_mkQ]

/-- A property holds for all submodules of `M ⧸ p` if and only if it holds for the images of all
submodules of `M` that contain `p`. -/
theorem forall_map_mkQ_iff {p : Submodule R M} {P : Submodule R (M ⧸ p) → Prop} :
    (∀ N, P N) ↔ ∀ A, p ≤ A → P (A.map p.mkQ) := by
  refine ⟨fun h A _ ↦ h _, fun h N ↦ ?_⟩
  rw [← map_comap_eq_of_surjective p.mkQ_surjective N]
  exact h _ (p.le_comap_mkQ N)

section BaseChange

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  (A : Type*) [Semiring A] [Algebra R A]

open scoped TensorProduct

/-- After base change to `A`, the map `M ⧸ p → N ⧸ q` that `f` induces sends the class of `x` to the
class of the image of `x` under the base change of `f`. -/
theorem baseChange_mapQ_baseChange_mkQ {p : Submodule R M} {q : Submodule R N} (f : M →ₗ[R] N)
    (hf : p ≤ q.comap f) (x : A ⊗[R] M) :
    (p.mapQ q f hf).baseChange A (p.mkQ.baseChange A x) =
      q.mkQ.baseChange A (f.baseChange A x) := by
  rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp, mapQ_mkQ, LinearMap.baseChange_comp,
    LinearMap.comp_apply]

end BaseChange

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
the `R`-span of `s` is the `R ⧸ J`-span of its classes, viewed as an `R`-submodule.

This is the analogue of Mathlib's `Submodule.restrictScalars_span` for the surjection
`R → R ⧸ J` with `R` possibly noncommutative. The Mathlib result assumes a commutative base
semiring and an `Algebra` instance. -/
theorem map_mkQ_span_eq_restrictScalars_span {J : Ideal R} [J.IsTwoSided] {s : Set M} :
    (span R s).map (J • (⊤ : Submodule R M)).mkQ =
      (span (R ⧸ J) ((J • (⊤ : Submodule R M)).mkQ '' s)).restrictScalars R := by
  -- View `mkQ` as a semilinear map over the quotient homomorphism to apply `map_span`.
  -- The underlying function is unchanged since `semilinearMap` acts as the identity.
  let φ : M →ₛₗ[Ideal.Quotient.mk J] M ⧸ J • (⊤ : Submodule R M) :=
    (Module.isTorsionBySet_quotient_ideal_smul M J).semilinearMap.comp
      (J • (⊤ : Submodule R M)).mkQ
  exact congrArg (restrictScalars R) (map_span φ s)

/-- For a two-sided ideal `J` of a ring `R`, the reduction modulo `J • M` of
`Finsupp.linearCombination R v` is surjective if and only if the reduced family spans `M ⧸ J • M`
over `R ⧸ J`. -/
theorem surjective_mkQ_comp_linearCombination_iff {ι : Type*} {J : Ideal R} [J.IsTwoSided]
    {v : ι → M} :
    Function.Surjective
        ((J • (⊤ : Submodule R M)).mkQ ∘ₗ Finsupp.linearCombination R v) ↔
      span (R ⧸ J) (Set.range fun i ↦ (Quotient.mk (v i) : M ⧸ J • (⊤ : Submodule R M))) = ⊤ := by
  rw [← LinearMap.range_eq_top, LinearMap.range_comp, Finsupp.range_linearCombination,
    map_mkQ_span_eq_restrictScalars_span, restrictScalars_eq_top_iff, ← Set.range_comp]
  simp_rw [Function.comp_def, mkQ_apply]

/-- If every `R`-linear map `M →ₗ[R] S` vanishes on `p`, then precomposition with `p.mkQ`
identifies `M ⧸ p →ₗ[R] S` with `M →ₗ[R] S` as `T`-modules, for any semiring `T` acting on
`S` compatibly with `R`. -/
def linearMapQuotientEquiv (p : Submodule R M) (T : Type*) [Semiring T]
    {S : Type*} [AddCommMonoid S] [Module R S] [Module T S] [SMulCommClass R T S]
    (hp : ∀ f : M →ₗ[R] S, p ≤ LinearMap.ker f) :
    (M ⧸ p →ₗ[R] S) ≃ₗ[T] (M →ₗ[R] S) :=
  -- `Module R S` over a ring `R` supplies an `AddCommGroup S` instance definitionally agreeing
  -- with the given `AddCommMonoid S`, allowing reuse of `Submodule.liftQ` and `linearMap_qext`.
  letI : AddCommGroup S := Module.addCommMonoidToAddCommGroup R
  { toLinearMap := p.mkQ.lcomp T S
    invFun := fun f ↦ p.liftQ f (hp f)
    left_inv := fun _ ↦ linearMap_qext _ (p.liftQ_mkQ _ _)
    right_inv := fun f ↦ p.liftQ_mkQ f (hp f) }

/-- `Submodule.linearMapQuotientEquiv` evaluates `g` on the quotient class of `x`. -/
@[simp]
theorem linearMapQuotientEquiv_apply (p : Submodule R M) (T : Type*) [Semiring T]
    {S : Type*} [AddCommMonoid S] [Module R S] [Module T S] [SMulCommClass R T S]
    (hp : ∀ f : M →ₗ[R] S, p ≤ LinearMap.ker f) (g : M ⧸ p →ₗ[R] S) (x : M) :
    p.linearMapQuotientEquiv T hp g x = g (Quotient.mk x) :=
  p.mkQ.lcomp_apply (S := T) g x

/-- The inverse of `Submodule.linearMapQuotientEquiv` evaluates `f` on a representative. -/
@[simp]
theorem linearMapQuotientEquiv_symm_apply_mk (p : Submodule R M) (T : Type*) [Semiring T]
    {S : Type*} [AddCommMonoid S] [Module R S] [Module T S] [SMulCommClass R T S]
    (hp : ∀ f : M →ₗ[R] S, p ≤ LinearMap.ker f) (f : M →ₗ[R] S) (x : M) :
    (p.linearMapQuotientEquiv T hp).symm f (Quotient.mk x) = f x := by
  let _ : AddCommGroup S := Module.addCommMonoidToAddCommGroup R
  exact p.liftQ_apply f x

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
  rw [← range_comp_of_range_eq_top _ (range_eq_top.mpr hf)]
  exact congrArg range (LinearMap.ext fun _ ↦ equivOfSurjective_apply hf hfg)

/-- Descending a linear map along a surjection preserves surjectivity, and conversely. -/
@[simp]
theorem liftOfSurjective_surjective_iff (f : M →ₗ[R] N) (hf : Function.Surjective f)
    (g : M →ₗ[R] N') (hfg : ker f ≤ ker g) :
    Function.Surjective (f.liftOfSurjective hf ⟨g, hfg⟩) ↔ Function.Surjective g := by
  rw [← range_eq_top, range_liftOfSurjective, range_eq_top]

end LiftOfSurjective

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
theorem ker_mkQ_comp_eq_ker_mkQ_comp_rangeRestrict {R M N N' : Type*} [Ring R]
    [AddCommGroup M] [AddCommGroup N] [AddCommGroup N'] [Module R M] [Module R N] [Module R N']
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
out of `M`, as a `T`-linear equivalence for any semiring `T` acting on `S` compatibly with `R`.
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
