/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.Cohomology.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.Cointegral
public import TauCeti.Algebra.Homology.Homotopy
public import TauCeti.Algebra.HopfAlgebra.Integral.Sweedler

/-!
# Algebraic averaging on Hochschild cochains

Let `I : H →ₗ[R] R` be a left invariant integral on a bialgebra. Integrating out the last
variable of an `(n + 1)`-cochain, with sign `(-1)^(n + 1)`, gives a homotopy for multiplication
by `I 1` in positive degrees. When `I 1 = 1`, this gives a primitive for every positive-degree
cocycle. In degree zero the same identity involves averaging the coaction on the coefficients.
A normalized integral gives a homotopy equivalence between the Hochschild cochain complex and
the fixed submodule concentrated in degree zero.

Over a field, a linearly reductive bialgebra has Sweedler's normalized invariant integral.
Its Hochschild cohomology therefore vanishes in positive degrees for arbitrary comodules.
In degrees one and two the primitive solves the coboundary equations for conjugating sections
and splitting extensions by vector groups.

## References

* J. C. Jantzen, *Representations of Algebraic Groups*, Part I, §§4.7, 4.14–4.16.
* M. Sweedler, *Hopf Algebras*, Chapter XIV, for the invariant integral.
-/

public noncomputable section

open CategoryTheory
open scoped TensorProduct

namespace TauCeti.Comodule.Cohomology

universe u v

variable {R : Type u} [CommRing R] {H : Type v} [Ring H] [Bialgebra R H]
variable (M : Type v) [AddCommGroup M] [Module R M]

/-- Integration in the last variable of a Hochschild cochain, with the sign for a
degree-lowering homotopy. -/
def signedContractLast (I : H →ₗ[R] R) (n : ℕ) :
    hochschildCochains R H M (n + 1) →ₗ[R] hochschildCochains R H M n :=
  (-1 : R) ^ (n + 1) • LinearMap.tensorComponent I

/-- The contraction is the last tensor component scaled by the cochain sign. -/
theorem signedContractLast_def (I : H →ₗ[R] R) (n : ℕ) :
    signedContractLast M I n = (-1 : R) ^ (n + 1) • LinearMap.tensorComponent I := by
  unfold signedContractLast
  rfl

/-- The signed integral sends `x ⊗ a` to the scalar multiple `(-1)^(n + 1) I(a) x`. -/
@[simp]
theorem signedContractLast_tmul (I : H →ₗ[R] R) (n : ℕ) (x : hochschildCochains R H M n) (a : H) :
    signedContractLast M I n (x ⊗ₜ[R] a) = (-1 : R) ^ (n + 1) • (I a • x) := by
  simp [signedContractLast]

variable [Comodule R H M]

/-- Integrating the last variable commutes with a morphism on the coefficient factor. -/
-- Index this rule independently of the dependent cochain types in the coercions.
@[simp]
theorem signedContractLast_cochainsMap {N : Type v} [AddCommGroup N] [Module R N]
    [Comodule R H N] (f : Hom R H M N) (I : H →ₗ[R] R) (n : ℕ)
    (z : hochschildCochains R H M (n + 1)) :
    DFunLike.coe (F := no_index _) (α := no_index _) (signedContractLast N I n)
        (DFunLike.coe (F := no_index _) (α := no_index _) (cochainsMap f (n + 1)) z) =
      cochainsMap f n (signedContractLast M I n z) := by
  rw [cochainsMap_succ]
  simp [signedContractLast]

/-- In degree zero, the homotopy measures the difference between scalar multiplication by
`I 1` and the integral applied to the coaction. -/
-- Apply this rule before `hochschildDifferential_zero_apply` and index it independently of the
-- degree-zero cochain types in the coercions.
@[simp↓]
theorem signedContractLast_hochschildDifferential_zero (I : H →ₗ[R] R) (m : M) :
    DFunLike.coe (F := no_index _) (α := no_index _) (signedContractLast M I 0)
        (DFunLike.coe (F := no_index _) (α := no_index _) (hochschildDifferential R H M 0) m) =
      I 1 • m - coactComponent (M := M) I m := by
  rw [hochschildDifferential_zero_apply R H M m]
  simp [signedContractLast, coactComponent_apply]

/-- In positive degrees, integrating a coboundary and differentiating the integral sum to
multiplication by the mass of the integral. The normalization `I 1 = 1` gives a contraction. -/
theorem signedContractLast_hochschildDifferential_add_hochschildDifferential_signedContractLast
    {I : H →ₗ[R] R} (hI : I.IsLeftInvariantIntegral) (n : ℕ)
    (z : hochschildCochains R H M (n + 1)) :
    signedContractLast M I (n + 1) (hochschildDifferential R H M (n + 1) z) +
      hochschildDifferential R H M n (signedContractLast M I n z) = I 1 • z := by
  have hcointegral := LinearMap.isLeftInvariantIntegral_iff_isLeftCointegral.mp hI
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => simpa only [map_add, smul_add, add_add_add_comm] using congrArg₂ (· + ·) hx hy
  | tmul x a =>
    rw [hochschildDifferential_succ_tmul]
    simp only [signedContractLast, LinearMap.smul_apply, map_add, map_smul, map_sub,
      LinearMap.tensorComponent_tmul, LinearMap.tensorComponent_assoc_symm,
      LinearMap.lTensor_tmul, hcointegral.tensorComponent_comul, TensorProduct.tmul_smul]
    rw [sub_self, zero_sub]
    rcases neg_one_pow_eq_or R n with h | h <;> simp [pow_succ, h]

/-- Integrating a cocycle gives a primitive of its multiple by `I 1`. For a normalized
integral this is a primitive of the original cocycle. -/
theorem hochschildDifferential_signedContractLast_of_cocycle {I : H →ₗ[R] R}
    (hI : I.IsLeftInvariantIntegral) (n : ℕ) {z : hochschildCochains R H M (n + 1)}
    (hz : hochschildDifferential R H M (n + 1) z = 0) :
    hochschildDifferential R H M n (signedContractLast M I n z) = I 1 • z := by
  simpa [hz] using
    signedContractLast_hochschildDifferential_add_hochschildDifferential_signedContractLast
      M hI n z

/-- A left invariant integral of invertible mass makes the Hochschild complex of every comodule
exact in all positive degrees. -/
theorem exactAt_succ_of_isLeftInvariantIntegral_of_isUnit {I : H →ₗ[R] R}
    (hI : I.IsLeftInvariantIntegral) (h1 : IsUnit (I 1)) (n : ℕ) :
    (hochschildComplex R H M).ExactAt (n + 1) := by
  refine (exactAt_hochschildComplex_succ_iff R H M n).mpr fun z hz ↦ ?_
  obtain ⟨a, ha⟩ := h1
  refine ⟨(↑a⁻¹ : R) • signedContractLast M I n z, ?_⟩
  exact (map_smul (hochschildDifferential R H M n) _ _).trans (by
    rw [hochschildDifferential_signedContractLast_of_cocycle M hI n hz, ← ha, smul_smul,
      a.inv_mul, one_smul])

private def fixedProjection {I : H →ₗ[R] R} (hI : IsLeftCointegral I) (h1 : I 1 = 1) :
    hochschildComplex R H M ⟶
      (CochainComplex.single₀ (ModuleCat R)).obj (ModuleCat.of R (fixedSubcomodule R H M)) :=
  (CochainComplex.toSingle₀Equiv _ _).symm
    (ConcreteCategory.ofHom (C := ModuleCat R) (X := (hochschildComplex R H M).X 0)
      (Y := ModuleCat.of R (fixedSubcomodule R H M)) (hI.isProj_coactComponent h1 M).codRestrict)

private def fixedInclusion :
    (CochainComplex.single₀ (ModuleCat R)).obj (ModuleCat.of R (fixedSubcomodule R H M)) ⟶
      hochschildComplex R H M :=
  (CochainComplex.fromSingle₀Equiv _ _).symm
    ⟨ConcreteCategory.ofHom (C := ModuleCat R) (X := ModuleCat.of R (fixedSubcomodule R H M))
      (Y := (hochschildComplex R H M).X 0) (fixedSubcomodule R H M).toSubmodule.subtype, by
      rw [hochschildComplex_d]
      exact ModuleCat.hom_ext (LinearMap.ext fun m ↦
        hochschildDifferential_zero_eq_zero_of_mem_fixedSubcomodule m.property)⟩

private theorem fixedInclusion_comp_fixedProjection {I : H →ₗ[R] R} (hI : IsLeftCointegral I)
    (h1 : I 1 = 1) : fixedInclusion M ≫ fixedProjection M hI h1 = 𝟙 _ := by
  apply HomologicalComplex.from_single_hom_ext
  simp only [HomologicalComplex.comp_f, HomologicalComplex.id_f, fixedInclusion, fixedProjection,
    CochainComplex.fromSingle₀Equiv_symm_apply_f_zero,
    CochainComplex.toSingle₀Equiv_symm_apply_f_zero]
  exact ModuleCat.hom_ext (LinearMap.ext (hI.isProj_coactComponent h1 M).codRestrict_apply_cod)

-- The degree-zero maps are assembled as in `Comodule.hochschildComplexCofreeHomotopyEquiv`.
/-- A normalized left invariant integral retracts the Hochschild complex onto the fixed
submodule placed in degree zero. The projection in degree zero is the Reynolds operator. -/
def homotopyEquivFixed {I : H →ₗ[R] R} (hI : I.IsLeftInvariantIntegral) (h1 : I 1 = 1) :
    HomotopyEquiv (hochschildComplex R H M)
      ((CochainComplex.single₀ (ModuleCat R)).obj (ModuleCat.of R (fixedSubcomodule R H M))) := by
  let hI' := LinearMap.isLeftInvariantIntegral_iff_isLeftCointegral.mp hI
  let hP := hI'.isProj_coactComponent h1 M
  refine ⟨fixedProjection M hI' h1, fixedInclusion M, Homotopy.symm (Homotopy.equivSubZero.symm ?_),
    Homotopy.ofEq (fixedInclusion_comp_fixedProjection M hI' h1)⟩
  · refine Homotopy.mkCochainComplex _ (fun n ↦ ConcreteCategory.ofHom (C := ModuleCat R)
      (X := (hochschildComplex R H M).X (n + 1)) (Y := (hochschildComplex R H M).X n)
      (signedContractLast M I n)) ?_ ?_
    -- State the local equalities on explicit module objects: `simp` cannot match the
    -- application lemmas through the dependent types involving `(hochschildComplex R H M).X`.
    · simp only [HomologicalComplex.sub_f_apply, HomologicalComplex.id_f, HomologicalComplex.comp_f,
        fixedProjection, fixedInclusion, CochainComplex.toSingle₀Equiv_symm_apply_f_zero,
        CochainComplex.fromSingle₀Equiv_symm_apply_f_zero, hochschildComplex_d]
      suffices hzero : 𝟙 (ModuleCat.of R M) -
          (ModuleCat.ofHom hP.codRestrict ≫
            ModuleCat.ofHom (fixedSubcomodule R H M).toSubmodule.subtype) =
          ModuleCat.ofHom (hochschildDifferential R H M 0) ≫
            ModuleCat.ofHom (signedContractLast M I 0) from hzero
      refine ModuleCat.hom_ext (LinearMap.ext fun m ↦ ?_)
      simpa only [ModuleCat.hom_sub, ModuleCat.hom_id, ModuleCat.hom_comp, ModuleCat.hom_ofHom,
        LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply, Submodule.subtype_apply,
        LinearMap.IsProj.codRestrict_apply, h1, one_smul] using
        (signedContractLast_hochschildDifferential_zero M I m).symm
    · intro n
      simp only [HomologicalComplex.sub_f_apply, HomologicalComplex.id_f, HomologicalComplex.comp_f,
        fixedProjection, CochainComplex.toSingle₀Equiv_symm_apply_f_succ, Limits.zero_comp,
        sub_zero, hochschildComplex_d]
      suffices hsucc : 𝟙 (ModuleCat.of R (hochschildCochains R H M (n + 1))) =
          ModuleCat.ofHom (hochschildDifferential R H M (n + 1)) ≫
              ModuleCat.ofHom (signedContractLast M I (n + 1)) +
            ModuleCat.ofHom (signedContractLast M I n) ≫
              ModuleCat.ofHom (hochschildDifferential R H M n) from hsucc
      refine ModuleCat.hom_ext (LinearMap.ext fun z ↦ ?_)
      simpa only [ModuleCat.hom_id, ModuleCat.hom_add, ModuleCat.hom_comp, ModuleCat.hom_ofHom,
        LinearMap.id_apply, LinearMap.add_apply, LinearMap.comp_apply, h1, one_smul] using
        (signedContractLast_hochschildDifferential_add_hochschildDifferential_signedContractLast
          M hI n z).symm

/-- In degree zero the retraction is the Reynolds projection with codomain the invariants. -/
@[simp]
theorem homotopyEquivFixed_hom_f_zero {I : H →ₗ[R] R} (hI : I.IsLeftInvariantIntegral)
    (h1 : I 1 = 1) :
    (homotopyEquivFixed M hI h1).hom.f 0 =
      ConcreteCategory.ofHom (C := ModuleCat R) (X := (hochschildComplex R H M).X 0)
        (Y := ModuleCat.of R (fixedSubcomodule R H M))
        (((LinearMap.isLeftInvariantIntegral_iff_isLeftCointegral.mp hI).isProj_coactComponent
          h1 M).codRestrict) := by
  unfold homotopyEquivFixed
  exact CochainComplex.toSingle₀Equiv_symm_apply_f_zero _

/-- The retraction to the fixed submodule vanishes in positive degrees. Not `@[simp]`:
`HomologicalComplex.Hom.to_single_f_eq_zero` already proves it. -/
theorem homotopyEquivFixed_hom_f_succ {I : H →ₗ[R] R} (hI : I.IsLeftInvariantIntegral)
    (h1 : I 1 = 1) (n : ℕ) : (homotopyEquivFixed M hI h1).hom.f (n + 1) = 0 := by
  unfold homotopyEquivFixed
  exact CochainComplex.toSingle₀Equiv_symm_apply_f_succ _ n

/-- In degree zero the inverse is the inclusion of the fixed vectors. -/
@[simp]
theorem homotopyEquivFixed_inv_f_zero {I : H →ₗ[R] R} (hI : I.IsLeftInvariantIntegral)
    (h1 : I 1 = 1) :
    (homotopyEquivFixed M hI h1).inv.f 0 =
      ConcreteCategory.ofHom (C := ModuleCat R) (X := ModuleCat.of R (fixedSubcomodule R H M))
        (Y := (hochschildComplex R H M).X 0) (fixedSubcomodule R H M).toSubmodule.subtype := by
  unfold homotopyEquivFixed
  exact CochainComplex.fromSingle₀Equiv_symm_apply_f_zero _ _

/-- The inclusion from the fixed submodule complex vanishes in positive degrees. -/
@[simp]
theorem homotopyEquivFixed_inv_f_succ {I : H →ₗ[R] R} (hI : I.IsLeftInvariantIntegral)
    (h1 : I 1 = 1) (n : ℕ) : (homotopyEquivFixed M hI h1).inv.f (n + 1) = 0 :=
  (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℕ) 0 _ (n + 1)
    (Nat.succ_ne_zero n)).eq_of_src _ _

/-- From degree `n + 1` to degree `n`, the homotopy from projection followed by inclusion
to the identity is the negative of the averaging contraction. -/
@[simp]
theorem homotopyEquivFixed_homotopyHomInvId_hom_succ {I : H →ₗ[R] R}
    (hI : I.IsLeftInvariantIntegral) (h1 : I 1 = 1) (n : ℕ) :
    (homotopyEquivFixed M hI h1).homotopyHomInvId.hom (n + 1) n =
      -ConcreteCategory.ofHom (C := ModuleCat R) (X := (hochschildComplex R H M).X (n + 1))
        (Y := (hochschildComplex R H M).X n) (signedContractLast M I n) := by
  unfold homotopyEquivFixed
  simp only [Homotopy.symm_hom]
  rw [← Homotopy.equivSubZero_apply_hom (Homotopy.equivSubZero.symm _), Equiv.apply_symm_apply,
    Homotopy.mkCochainComplex_hom_succ]

/-- All components of the homotopy from inclusion followed by projection to the identity
on the fixed submodule complex are zero. -/
@[simp]
theorem homotopyEquivFixed_homotopyInvHomId_hom {I : H →ₗ[R] R}
    (hI : I.IsLeftInvariantIntegral) (h1 : I 1 = 1) (i j : ℕ) :
    (homotopyEquivFixed M hI h1).homotopyInvHomId.hom i j = 0 := by
  unfold homotopyEquivFixed
  simp only [Homotopy.ofEq_hom, Pi.zero_apply]

/-- Inclusion followed by projection is the identity on the fixed submodule complex. -/
@[simp]
theorem homotopyEquivFixed_inv_hom_id {I : H →ₗ[R] R}
    (hI : I.IsLeftInvariantIntegral) (h1 : I 1 = 1) :
    (homotopyEquivFixed M hI h1).inv ≫ (homotopyEquivFixed M hI h1).hom = 𝟙 _ :=
  fixedInclusion_comp_fixedProjection M
    (LinearMap.isLeftInvariantIntegral_iff_isLeftCointegral.mp hI) h1

section Naturality

variable {M} {N : Type v} [AddCommGroup N] [Module R N] [Comodule R H N]

/-- The chain map given by the Reynolds projection is natural in the coefficient comodule. -/
theorem homotopyEquivFixed_hom_naturality {I : H →ₗ[R] R} (hI : I.IsLeftInvariantIntegral)
    (h1 : I 1 = 1) (f : Hom R H M N) :
    cochainComplexMap f ≫ (homotopyEquivFixed N hI h1).hom =
      (homotopyEquivFixed M hI h1).hom ≫
        (CochainComplex.single₀ (ModuleCat R)).map (ModuleCat.ofHom f.fixedMap) := by
  apply HomologicalComplex.to_single_hom_ext
  simp only [HomologicalComplex.comp_f, homotopyEquivFixed_hom_f_zero, cochainComplexMap_f,
    cochainsMap_zero, CochainComplex.single₀_map_f_zero]
  have hI' := LinearMap.isLeftInvariantIntegral_iff_isLeftCointegral.mp hI
  exact ModuleCat.hom_ext (hI'.fixedMap_comp_codRestrict_coactComponent h1 f).symm

/-- The inclusion of the fixed submodule complex is natural in the coefficient comodule. -/
theorem homotopyEquivFixed_inv_naturality {I : H →ₗ[R] R} (hI : I.IsLeftInvariantIntegral)
    (h1 : I 1 = 1) (f : Hom R H M N) :
    (CochainComplex.single₀ (ModuleCat R)).map (ModuleCat.ofHom f.fixedMap) ≫
        (homotopyEquivFixed N hI h1).inv =
      (homotopyEquivFixed M hI h1).inv ≫ cochainComplexMap f := by
  apply HomologicalComplex.from_single_hom_ext
  simp only [HomologicalComplex.comp_f, homotopyEquivFixed_inv_f_zero, cochainComplexMap_f,
    cochainsMap_zero, CochainComplex.single₀_map_f_zero]
  exact ModuleCat.hom_ext (LinearMap.ext f.fixedMap_apply)

end Naturality

end TauCeti.Comodule.Cohomology

namespace TauCeti.Coalgebra.IsLinearlyReductive

open Comodule.Cohomology

/-- Signed integration against the normalized Sweedler integral gives a primitive of every
positive-degree cocycle of a linearly reductive bialgebra. -/
theorem hochschildDifferential_signedContractLast_sweedlerIntegral_of_cocycle {k : Type u}
    [Field k] {H : Type v} [Ring H] [Bialgebra k H] (hH : IsLinearlyReductive.{u, v, u} k H)
    (M : Type v) [AddCommGroup M] [Module k M] [Comodule k H M] (n : ℕ)
    {z : Comodule.hochschildCochains k H M (n + 1)}
    (hz : Comodule.hochschildDifferential k H M (n + 1) z = 0) :
    Comodule.hochschildDifferential k H M n (signedContractLast M
      (sweedlerIntegral hH.sSup_simpleCoefficientSubmodules_eq_top) n z) = z := by
  simpa using hochschildDifferential_signedContractLast_of_cocycle M
    (isLeftInvariantIntegral_sweedlerIntegral hH.sSup_simpleCoefficientSubmodules_eq_top) n hz

/-- The positive-degree Hochschild cohomology of a linearly reductive bialgebra vanishes for
every coefficient comodule. -/
theorem isZero_cohomology_succ {k : Type u} [Field k] {H : Type v} [Ring H] [Bialgebra k H]
    (hH : IsLinearlyReductive.{u, v, u} k H) (M : Type v) [AddCommGroup M] [Module k M]
    [Comodule k H M] (n : ℕ) : Limits.IsZero (cohomology k H M (n + 1)) :=
  (exactAt_succ_of_isLeftInvariantIntegral_of_isUnit M
    (isLeftInvariantIntegral_sweedlerIntegral hH.sSup_simpleCoefficientSubmodules_eq_top)
    (by simp) n).isZero_homology

end TauCeti.Coalgebra.IsLinearlyReductive
