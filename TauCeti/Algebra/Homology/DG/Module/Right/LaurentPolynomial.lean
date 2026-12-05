/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.RingTheory.Flat.Basic
public import TauCeti.Algebra.Homology.DG.Algebra.Augmentation
public import TauCeti.Algebra.Homology.DG.Module.Right.Restriction.Basic
public import TauCeti.Algebra.Homology.DG.Module.Right.Truncation
public import TauCeti.Algebra.Homology.GradedCochainComplex
public import TauCeti.Algebra.Homology.HomologicalComplex.ZeroDifferential
public import TauCeti.Algebra.Module.GradedModule.Opposite
public import TauCeti.Algebra.MonoidAlgebra.Grading

/-!
# The differential graded module `⊕_{k ∈ ℤ} R[k]`

The module `⊕_{k ∈ ℤ} R[k]` with zero differential has one copy of `R` in every degree. It is the
ring `R[T;T⁻¹]` of Laurent polynomials graded by the exponent (`AddMonoidAlgebra.grade`), with zero
differential, a differential graded right module over the trivially graded ring `R`. Restricted
along an augmentation `ε : A → R`, it is a differential graded right module over `A` on which `a`
acts by the scalar `ε(a)`. For the chains on the Moore loops of a space and their augmentation,
this is a DG local system on which the loops act trivially.

Its cohomology is `R` in every degree, so it is bounded neither below nor above. These are the
test coefficients for statements about DG coefficients whose cohomology is unbounded on both
sides.

Over a DG algebra concentrated in nonpositive cohomological degrees, such as the chains on Moore
loops, its canonical truncation `τ^{≤ k}` (`TauCeti.DGRightModuleCat.truncLE`) is the sub-DG module
`⊕_{j ≤ k} R[j]`, one copy of `R` in each degree `j ≤ k`: its differential vanishes
(`TauCeti.DGAlgAugmentation.truncLE_laurentPolynomial_d_eq_zero`), its inclusion into
`⊕_{k ∈ ℤ} R[k]` is an isomorphism on cohomology in degrees `p ≤ k`
(`TauCeti.DGAlgAugmentation.isIso_homologyMap_toCochainMap_ιTruncLE_laurentPolynomial`), and its
cohomology vanishes above `k`
(`TauCeti.DGAlgAugmentation.isZero_truncLE_laurentPolynomial_homology`). In the homological grading
`C_j = C^{-j}` of DG local systems, the good truncation `τ_{≥ m}` of `⊕_k R[k]` is `R` in every
degree `≥ m`: its homology is bounded below, and the truncations increase to `⊕_k R[k]` as
`m → -∞`.

## Main definitions

* `TauCeti.DGAlgAugmentation.laurentPolynomialHomologyIso`: the cohomology of `⊕_k R[k]` is `R` in
  every degree.
* `TauCeti.DGAlgAugmentation.truncLELaurentPolynomialHomologyIso`: the cohomology of its
  truncation `τ^{≤ k}` is `R` in every degree `p ≤ k`.

## Main results

* `TauCeti.isDGRightModule_laurentPolynomial`: Laurent polynomials graded by the exponent, with zero
  differential, form a differential graded right module over the trivially graded ring.
* `TauCeti.DGAlgAugmentation.isDGRightModule_laurentPolynomial`: their restriction along an
  augmentation.
* `TauCeti.DGAlgAugmentation.op_smul_laurentPolynomial`: on the restriction, `a` acts by `ε(a)`.
* `TauCeti.DGAlgAugmentation.laurentPolynomialHomologyIso_hom_homologyπ_apply` and
  `TauCeti.DGAlgAugmentation.laurentPolynomialHomologyIso_inv_apply`: the class of a cycle of degree
  `p` goes to its coefficient of `T ^ p`, and `r` comes from the class of `r T ^ p`.
* `TauCeti.DGAlgAugmentation.truncLE_laurentPolynomial_d_eq_zero`: the truncation `τ^{≤ k}` has
  zero differential, and its terms are flat.
* `TauCeti.DGAlgAugmentation.isIso_homologyMap_toCochainMap_ιTruncLE_laurentPolynomial` and
  `TauCeti.DGAlgAugmentation.isZero_truncLE_laurentPolynomial_homology`: its cohomology is that of
  `⊕_k R[k]` in degrees `p ≤ k`, through the inclusion, and vanishes above `k`.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, Corollary 4.17.
-/

public section

noncomputable section

open CategoryTheory MulOpposite HomologicalComplex
open scoped LaurentPolynomial

namespace TauCeti

universe u uA

section LaurentPolynomial

variable (R : Type u) [CommRing R]

/-- **The module `⊕_{k ∈ ℤ} R[k]`.** The Laurent polynomials `R[T;T⁻¹]`, graded by the exponent
(`AddMonoidAlgebra.grade`), with zero differential, form a differential graded right module over
the trivially graded ring `R`: a copy of `R`, spanned by `T ^ k`, in every degree `k`. -/
theorem isDGRightModule_laurentPolynomial :
    IsDGRightModule (isDGAlgebra_trivialGrading R)
      (AddMonoidAlgebra.grade R : ℤ → Submodule R R[T;T⁻¹]) 0 :=
  isDGRightModule_zero _

end LaurentPolynomial

namespace DGAlgAugmentation

variable {R : Type u} {A : Type uA} [CommRing R] [Ring A] [Algebra R A]
  {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜] {d : A →ₗ[R] A} {h : IsDGAlgebra 𝒜 d}
  (e : DGAlgAugmentation h)

/-- The Laurent polynomials restricted along the augmentation. -/
local notation "𝓛" => DGRightModule.RestrictScalars e R[T;T⁻¹]

/-- Their grading by the exponent. -/
local notation "ℒ" => IsDGRightModule.restrictScalarsGrading
  (ℳ := (AddMonoidAlgebra.grade R : ℤ → Submodule R R[T;T⁻¹])) e

/-- Their zero differential. -/
local notation "δ" => IsDGRightModule.restrictScalarsDifferential
  (dM := (0 : R[T;T⁻¹] →ₗ[R] R[T;T⁻¹])) e

/-- **The module `⊕_{k ∈ ℤ} R[k]` acted on through an augmentation.** Restricting the Laurent
polynomials `R[T;T⁻¹]`, graded by the exponent with zero differential, along an augmentation
`ε : A → R` makes them a differential graded right module over `A`, on which `a` acts by the scalar
`ε(a)` (`TauCeti.DGAlgAugmentation.op_smul_laurentPolynomial`). -/
theorem isDGRightModule_laurentPolynomial : IsDGRightModule h ℒ δ :=
  (TauCeti.isDGRightModule_laurentPolynomial R).restrictScalars e

/-- An element `a` acts on `⊕_k R[k]` restricted along the augmentation by the scalar `ε(a)`. -/
@[simp]
theorem op_smul_laurentPolynomial (a : A) (α : 𝓛) : op a • α = e a • α :=
  DGRightModule.RestrictScalars.ext <| by
    rw [DGRightModule.RestrictScalars.val_op_smul, DGRightModule.RestrictScalars.val_smul]
    exact op_smul_eq_smul _ _

/-- Every term of `⊕_k R[k]` is a copy of `R`. -/
instance (q : ℤ) : Module.Flat R (ℒ q) :=
  Module.Flat.of_linearEquiv ((IsDGRightModule.restrictScalarsGradingEquiv e q).trans
    (AddMonoidAlgebra.gradeLinearEquiv R q))

/-- The underlying cochain complex of `⊕_k R[k]`. -/
local notation "𝒞" => gradedCochainComplex ℒ δ
  (IsDGRightModule.isHomogeneous (isDGRightModule_laurentPolynomial e))
  fun _ x ↦ IsDGRightModule.sq_zero (isDGRightModule_laurentPolynomial e) x

/-- The differential of `⊕_k R[k]` vanishes. -/
theorem laurentPolynomial_d_eq_zero (p q : ℤ) : (𝒞).d p q = 0 :=
  gradedCochainComplex_d_eq_zero_of_eq_zero (IsDGRightModule.restrictScalarsDifferential_zero e) _ _

/-- **The cohomology of `⊕_k R[k]` is `R` in every degree**: the differential vanishes and the term
of degree `p` is spanned by `T ^ p`. So this cohomology is bounded neither below nor above. -/
def laurentPolynomialHomologyIso (p : ℤ) : (𝒞).homology p ≅ ModuleCat.of R R :=
  ((𝒞).XIsoHomologyOfDEqZero p (e.laurentPolynomial_d_eq_zero _ _)
      (e.laurentPolynomial_d_eq_zero _ _)).symm ≪≫
    ((gradedCochainComplexXEquiv p).trans ((IsDGRightModule.restrictScalarsGradingEquiv e p).trans
      (AddMonoidAlgebra.gradeLinearEquiv R p))).toModuleIso

/-- `laurentPolynomialHomologyIso` sends the class of a cycle of degree `p` to its coefficient of
`T ^ p`. -/
@[simp]
theorem laurentPolynomialHomologyIso_hom_homologyπ_apply (p : ℤ) (z : (𝒞).cycles p) :
    (e.laurentPolynomialHomologyIso p).hom ((𝒞).homologyπ p z) =
      AddMonoidAlgebra.coeff
        ((gradedCochainComplexXEquiv p ((𝒞).iCycles p z) : 𝓛).val : R[T;T⁻¹]) p := by
  simp [laurentPolynomialHomologyIso, XIsoHomologyOfDEqZero_inv, ← ConcreteCategory.comp_apply]

/-- The inverse of `laurentPolynomialHomologyIso` sends `r` to the class of the term `r T ^ p` of
degree `p`. -/
theorem laurentPolynomialHomologyIso_inv_apply (p : ℤ) (r : R) :
    (e.laurentPolynomialHomologyIso p).inv r =
      ((𝒞).XIsoHomologyOfDEqZero p (e.laurentPolynomial_d_eq_zero _ _)
          (e.laurentPolynomial_d_eq_zero _ _)).hom
        ((gradedCochainComplexXEquiv p).symm ((IsDGRightModule.restrictScalarsGradingEquiv e p).symm
          ((AddMonoidAlgebra.gradeLinearEquiv R p).symm r))) := by
  rw [laurentPolynomialHomologyIso, Iso.trans_inv, Iso.symm_inv, ConcreteCategory.comp_apply]
  simp

/-! ### The canonical truncations -/

section Truncation

open DGRightModuleCat

variable (h𝒜 : ∀ n, 0 < n → 𝒜 n = ⊥)

/-- `⊕_k R[k]`, restricted along the augmentation, as a bundled DG right module. -/
local notation "𝓛'" => DGRightModuleCat.of (isDGRightModule_laurentPolynomial e)

/-- The differential of the truncation `τ^{≤ k}` of `⊕_k R[k]` vanishes, as that of `⊕_k R[k]`
does. -/
private theorem truncLE_laurentPolynomial_differential (k : ℤ) :
    ((𝓛').truncLE h𝒜 k).differential = 0 := by
  refine LinearMap.ext fun x ↦ ((𝓛').truncLEEquiv h𝒜 k).injective (Subtype.ext ?_)
  rw [coe_truncLEEquiv_differential, LinearMap.zero_apply, map_zero, ZeroMemClass.coe_zero]
  exact LinearMap.congr_fun (IsDGRightModule.restrictScalarsDifferential_zero e : δ = 0) _

/-- The differential of the truncation `τ^{≤ k}` of `⊕_k R[k]` vanishes. -/
theorem truncLE_laurentPolynomial_d_eq_zero (k p q : ℤ) :
    ((𝓛').truncLE h𝒜 k).toCochainComplex.d p q = 0 :=
  gradedCochainComplex_d_eq_zero_of_eq_zero (e.truncLE_laurentPolynomial_differential h𝒜 k) _ _

/-- In degrees `p ≤ k`, the inclusion of the truncation `τ^{≤ k}` of `⊕_k R[k]` is bijective: every
element of degree `p ≤ k` is a cycle, since the differential vanishes. -/
private theorem bijective_toCochainMap_ιTruncLE_f {k p : ℤ} (hp : p ≤ k) :
    Function.Bijective ((toCochainMap ((𝓛').ιTruncLE h𝒜 k)).f p).hom := by
  refine ⟨fun x y hxy ↦ ?_, fun y ↦ ?_⟩
  · refine (gradedCochainComplexXEquiv p).injective (Subtype.ext ((𝓛').ιTruncLE_injective k ?_))
    rw [← toCochainMap_f_apply, ← toCochainMap_f_apply, hxy]
  · have hy := (gradedCochainComplexXEquiv p y).property
    have hτ := (mem_truncLESubmodule_iff_of_mem (h𝒜 := h𝒜) (m := k) hy).2
      ⟨fun h ↦ absurd hp (not_le.2 h), fun _ ↦
        LinearMap.congr_fun (IsDGRightModule.restrictScalarsDifferential_zero e : δ = 0) _⟩
    refine ⟨(gradedCochainComplexXEquiv p).symm
      ⟨((𝓛').truncLEEquiv h𝒜 k).symm ⟨_, hτ⟩, ?_⟩, ?_⟩
    · rw [mem_truncLE_grading, LinearEquiv.apply_symm_apply]
      exact hy
    · refine (gradedCochainComplexXEquiv p).injective (Subtype.ext ?_)
      rw [toCochainMap_f_apply, LinearEquiv.apply_symm_apply, ιTruncLE_apply,
        LinearEquiv.apply_symm_apply]

/-- In degrees `p > k`, the truncation `τ^{≤ k}` of `⊕_k R[k]` vanishes. -/
private theorem truncLE_laurentPolynomial_X_eq_zero {k p : ℤ} (hp : k < p)
    (x : ((𝓛').truncLE h𝒜 k).toCochainComplex.X p) : x = 0 := by
  have hx := (gradedCochainComplexXEquiv p x).property
  rw [mem_truncLE_grading] at hx
  have h0 := ((mem_truncLESubmodule_iff_of_mem hx).1 ((𝓛').truncLEEquiv h𝒜 k _).property).1 hp
  refine (gradedCochainComplexXEquiv p).injective (Subtype.ext ?_)
  exact ((𝓛').truncLEEquiv h𝒜 k).injective (Subtype.ext (by simpa using h0))

/-- Every term of the truncation `τ^{≤ k}` of `⊕_k R[k]` is flat: a copy of `R` in degrees `p ≤ k`
and `0` above. -/
instance (k p : ℤ) : Module.Flat R (((𝓛').truncLE h𝒜 k).toCochainComplex.X p) := by
  rcases le_or_gt p k with hp | hp
  · have : Module.Flat R ((𝓛').toCochainComplex.X p) :=
      Module.Flat.of_linearEquiv (gradedCochainComplexXEquiv p)
    exact Module.Flat.of_linearEquiv
      (LinearEquiv.ofBijective _ (e.bijective_toCochainMap_ιTruncLE_f h𝒜 hp))
  · have : Subsingleton (((𝓛').truncLE h𝒜 k).toCochainComplex.X p) :=
      ⟨fun x y ↦ (e.truncLE_laurentPolynomial_X_eq_zero h𝒜 hp x).trans
        (e.truncLE_laurentPolynomial_X_eq_zero h𝒜 hp y).symm⟩
    infer_instance

/-- **In degrees `p ≤ k` the truncation `τ^{≤ k}` of `⊕_k R[k]` has the cohomology of `⊕_k R[k]`**:
its inclusion induces an isomorphism on cohomology in degree `p`. -/
theorem isIso_homologyMap_toCochainMap_ιTruncLE_laurentPolynomial {k p : ℤ} (hp : p ≤ k) :
    IsIso (homologyMap (toCochainMap ((𝓛').ιTruncLE h𝒜 k)) p) := by
  have : IsIso ((toCochainMap ((𝓛').ιTruncLE h𝒜 k)).f p) :=
    (ConcreteCategory.isIso_iff_bijective _).2 (e.bijective_toCochainMap_ιTruncLE_f h𝒜 hp)
  -- With zero differentials, the map on cohomology is the map of terms.
  rw [(Iso.eq_inv_comp _).2 (XIsoHomologyOfDEqZero_hom_naturality _ p
    (e.truncLE_laurentPolynomial_d_eq_zero h𝒜 k _ _)
    (e.truncLE_laurentPolynomial_d_eq_zero h𝒜 k _ _)
    (e.laurentPolynomial_d_eq_zero _ _) (e.laurentPolynomial_d_eq_zero _ _)).symm]
  infer_instance

/-- **The cohomology of the truncation `τ^{≤ k}` of `⊕_k R[k]` vanishes in degrees `p > k`.** -/
theorem isZero_truncLE_laurentPolynomial_homology {k p : ℤ} (hp : k < p) :
    Limits.IsZero (((𝓛').truncLE h𝒜 k).toCochainComplex.homology p) := by
  have : Subsingleton (((𝓛').truncLE h𝒜 k).toCochainComplex.X p) :=
    ⟨fun x y ↦ (e.truncLE_laurentPolynomial_X_eq_zero h𝒜 hp x).trans
      (e.truncLE_laurentPolynomial_X_eq_zero h𝒜 hp y).symm⟩
  exact (ModuleCat.isZero_of_subsingleton _).of_iso (XIsoHomologyOfDEqZero _ p
    (e.truncLE_laurentPolynomial_d_eq_zero h𝒜 k _ _)
    (e.truncLE_laurentPolynomial_d_eq_zero h𝒜 k _ _)).symm

/-- **The cohomology of the truncation `τ^{≤ k}` of `⊕_k R[k]` is `R` in every degree `p ≤ k`**,
through its inclusion into `⊕_k R[k]` and `laurentPolynomialHomologyIso`. -/
def truncLELaurentPolynomialHomologyIso {k p : ℤ} (hp : p ≤ k) :
    ((𝓛').truncLE h𝒜 k).toCochainComplex.homology p ≅ ModuleCat.of R R :=
  haveI := e.isIso_homologyMap_toCochainMap_ιTruncLE_laurentPolynomial h𝒜 hp
  asIso (homologyMap (toCochainMap ((𝓛').ιTruncLE h𝒜 k)) p) ≪≫ e.laurentPolynomialHomologyIso p

/-- `truncLELaurentPolynomialHomologyIso` is the map induced by the inclusion of the truncation,
followed by `laurentPolynomialHomologyIso`. -/
theorem truncLELaurentPolynomialHomologyIso_hom {k p : ℤ} (hp : p ≤ k) :
    (e.truncLELaurentPolynomialHomologyIso h𝒜 hp).hom =
      homologyMap (toCochainMap ((𝓛').ιTruncLE h𝒜 k)) p ≫
        (e.laurentPolynomialHomologyIso p).hom :=
  (rfl)

end Truncation

end DGAlgAugmentation

end TauCeti
