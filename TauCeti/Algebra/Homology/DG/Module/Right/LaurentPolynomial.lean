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

## Main definitions

* `TauCeti.DGAlgAugmentation.laurentPolynomialHomologyIso`: the cohomology of `⊕_k R[k]` is `R` in
  every degree.

## Main results

* `TauCeti.isDGRightModule_laurentPolynomial`: Laurent polynomials graded by the exponent, with zero
  differential, form a differential graded right module over the trivially graded ring.
* `TauCeti.DGAlgAugmentation.isDGRightModule_laurentPolynomial`: their restriction along an
  augmentation.
* `TauCeti.DGAlgAugmentation.op_smul_laurentPolynomial`: on the restriction, `a` acts by `ε(a)`.
* `TauCeti.DGAlgAugmentation.laurentPolynomialHomologyIso_hom_homologyπ_apply` and
  `TauCeti.DGAlgAugmentation.laurentPolynomialHomologyIso_inv_apply`: the class of a cycle of degree
  `p` goes to its coefficient of `T ^ p`, and `r` comes from the class of `r T ^ p`.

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

/-- **The cohomology of `⊕_k R[k]` is `R` in every degree**: the differential vanishes and the term
of degree `p` is spanned by `T ^ p`. So this cohomology is bounded neither below nor above. -/
def laurentPolynomialHomologyIso (p : ℤ) : (𝒞).homology p ≅ ModuleCat.of R R :=
  ((𝒞).XIsoHomologyOfDEqZero p
      (gradedCochainComplex_d_eq_zero_of_eq_zero
        (IsDGRightModule.restrictScalarsDifferential_zero e) _ _)
      (gradedCochainComplex_d_eq_zero_of_eq_zero
        (IsDGRightModule.restrictScalarsDifferential_zero e) _ _)).symm ≪≫
    ((gradedCochainComplexXEquiv p).trans ((IsDGRightModule.restrictScalarsGradingEquiv e p).trans
      (AddMonoidAlgebra.gradeLinearEquiv R p))).toModuleIso

/-- `laurentPolynomialHomologyIso` sends the class of a cycle of degree `p` to its coefficient of
`T ^ p`. -/
@[simp]
theorem laurentPolynomialHomologyIso_hom_homologyπ_apply (p : ℤ) (z : (𝒞).cycles p) :
    (e.laurentPolynomialHomologyIso p).hom ((𝒞).homologyπ p z) =
      AddMonoidAlgebra.coeff
        ((gradedCochainComplexXEquiv p ((𝒞).iCycles p z) : 𝓛).val : R[T;T⁻¹]) p := by
  rw [laurentPolynomialHomologyIso, Iso.trans_hom, Iso.symm_hom, XIsoHomologyOfDEqZero_inv,
    ← ConcreteCategory.comp_apply, Category.assoc, isoHomologyπ_hom_inv_id_assoc]
  simp

/-- The inverse of `laurentPolynomialHomologyIso` sends `r` to the class of the term `r T ^ p` of
degree `p`. -/
theorem laurentPolynomialHomologyIso_inv_apply (p : ℤ) (r : R) :
    (e.laurentPolynomialHomologyIso p).inv r =
      ((𝒞).XIsoHomologyOfDEqZero p
          (gradedCochainComplex_d_eq_zero_of_eq_zero
            (IsDGRightModule.restrictScalarsDifferential_zero e) _ _)
          (gradedCochainComplex_d_eq_zero_of_eq_zero
            (IsDGRightModule.restrictScalarsDifferential_zero e) _ _)).hom
        ((gradedCochainComplexXEquiv p).symm ((IsDGRightModule.restrictScalarsGradingEquiv e p).symm
          ((AddMonoidAlgebra.gradeLinearEquiv R p).symm r))) := by
  rw [laurentPolynomialHomologyIso, Iso.trans_inv, Iso.symm_inv, ConcreteCategory.comp_apply]
  simp

end DGAlgAugmentation

end TauCeti
