/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.CupProduct
public import TauCeti.AlgebraicGeometry.LineBundle.Twisted.DualCohomology
public import TauCeti.AlgebraicGeometry.Modules.Differentials.SerreDuality.Basic
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# The residue cup pairing for line bundles

Evaluation of `Ω_{X/k} ⊗ L⁻¹` on `L` sends the degree-zero cup product to differential
cohomology. Composing with the residue trace yields the perfect pairing for a line
bundle over an exact constant field.

## References

* J. Tate, *Residues of differentials on curves*, Section 4.
* R. Hartshorne, *Algebraic Geometry*, Chapter III, Section 7.
* The Stacks Project, Tag 0BS2.
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed AlgebraicGeometry Order
open AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry.Scheme.Modules

namespace TauCeti.AlgebraicGeometry

universe u

noncomputable section

variable {X : Scheme.{u}}

variable {k : Type u} [Field k] [X.Over (Spec (.of k))]
  [IsIntegral X] [IsNoetherian X] [X.IsSeparated]
  [∀ y : CodimensionOnePoint X, IsDiscreteValuationRing (X.presheaf.stalk (y : X))]
  [SheafOfModules.isInvertible X (X.relativeDifferentials k)]
  (hF : IsFunctionField k X.functionField) (hk : IsIntegrallyClosedIn k X.functionField)
  (hex : ValuativeCriterion.Existence (X ↘ Spec (.of k)))
  (hdim : ∀ y : X, coheight y ≤ 1)

namespace InvertibleSheaf

/-- The cup pairing of `H⁰(X, Ω ⊗ L⁻¹)` with `H¹(X, L)` followed by the residue trace. -/
def residueTraceCupPairing (L : InvertibleSheaf X) :
    Cohomology (X.relativeDifferentials k ⊗ L.dual.obj) 0 →ₗ[k]
      Module.Dual k (Cohomology L.obj 1) :=
  (cohomologyCupZeroLeft k _ L.obj 1).compr₂
    ((relativeDifferentialsResidueTrace hF hk hex hdim).comp
      (cohomologyMapBaseLinear k X (L.tensorDualEvaluation (X.relativeDifferentials k)) 1))

/-- The pairing evaluates the cup product in differential cohomology and takes its trace. -/
@[simp]
theorem residueTraceCupPairing_apply_apply (L : InvertibleSheaf X)
    (s : Cohomology (X.relativeDifferentials k ⊗ L.dual.obj) 0) (x : Cohomology L.obj 1) :
    L.residueTraceCupPairing hF hk hex hdim s x =
      relativeDifferentialsResidueTrace hF hk hex hdim
        (cohomologyMapBaseLinear k X (L.tensorDualEvaluation (X.relativeDifferentials k)) 1
          (cohomologyCupZeroLeft k _ L.obj 1 s x)) := by
  rw [residueTraceCupPairing, LinearMap.compr₂_apply, LinearMap.comp_apply]

/-- The cup pairing induces the trace duality map for the corresponding sheaf morphism. -/
theorem residueTraceCupPairing_apply_eq_residueTraceDualityHom (L : InvertibleSheaf X)
    (s : Cohomology (X.relativeDifferentials k ⊗ L.dual.obj) 0) :
    L.residueTraceCupPairing hF hk hex hdim s =
      residueTraceDualityHom hF hk hex hdim L.obj
        (L.cohomologyZeroTensorDualEquivHom _ s) := by
  ext a
  rw [residueTraceCupPairing_apply_apply, cohomologyCupZeroLeft_apply,
    cohomologyFunctionalHom_apply, L.cohomologyZeroTensorDualEquivHom_apply _ s,
    cohomologyZeroBaseLinearEquiv_apply,
    cohomologyMapBaseLinear_comp]
  simp only [LinearMap.comp_apply]

/-- The residue cup pairing is perfect in the degree-zero argument. -/
theorem bijective_residueTraceCupPairing (L : InvertibleSheaf X) :
    Function.Bijective (L.residueTraceCupPairing hF hk hex hdim) := by
  have h : ⇑(L.residueTraceCupPairing hF hk hex hdim) =
      residueTraceDualityHom hF hk hex hdim L.obj ∘
        L.cohomologyZeroTensorDualEquivHom (X.relativeDifferentials k) :=
    funext (L.residueTraceCupPairing_apply_eq_residueTraceDualityHom hF hk hex hdim)
  rw [h]
  exact (L.bijective_residueTraceDualityHom hF hk hex hdim).comp
    (L.cohomologyZeroTensorDualEquivHom _).bijective

/-- The canonical linear equivalence induced by the residue cup pairing. -/
def residueTraceCupEquiv (L : InvertibleSheaf X) :
    Cohomology (X.relativeDifferentials k ⊗ L.dual.obj) 0 ≃ₗ[k]
      Module.Dual k (Cohomology L.obj 1) :=
  LinearEquiv.ofBijective (L.residueTraceCupPairing hF hk hex hdim)
    (L.bijective_residueTraceCupPairing hF hk hex hdim)

/-- The canonical linear equivalence is the residue cup pairing. -/
@[simp]
theorem residueTraceCupEquiv_apply (L : InvertibleSheaf X)
    (s : Cohomology (X.relativeDifferentials k ⊗ L.dual.obj) 0) :
    L.residueTraceCupEquiv hF hk hex hdim s = L.residueTraceCupPairing hF hk hex hdim s := by
  rfl

/-- The pairing is perfect in the degree-one argument
`H¹(X, L) → H⁰(X, Ω ⊗ L⁻¹)ᵛ`. -/
theorem bijective_residueTraceCupPairing_flip (L : InvertibleSheaf X) :
    Function.Bijective (L.residueTraceCupPairing hF hk hex hdim).flip := by
  obtain ⟨D, ⟨e⟩⟩ := SchemeWeilDivisor.exists_nonempty_iso_sheaf hdim L
  have := SchemeWeilDivisor.finiteDimensional_cohomology_one_sheaf_of_isFunctionField hex hdim hF D
  have := (Scheme.Modules.finiteDimensional_cohomology_congr k e 1).mpr this
  exact LinearMap.flip_bijective_iff₂.mpr (L.bijective_residueTraceCupPairing hF hk hex hdim)

end InvertibleSheaf

end

end TauCeti.AlgebraicGeometry
