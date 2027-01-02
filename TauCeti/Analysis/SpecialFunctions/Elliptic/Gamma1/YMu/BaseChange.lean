/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Elliptic.Gamma1.YMu.Basic
public import TauCeti.Analysis.SpecialFunctions.Elliptic.Gamma1.YOne.BaseChange

/-!
# The same-curve comparison of `Y_μ(N)` and `Y₁(N)` over `ℂ`

For `N ≥ 4`, evaluating the multiplicative marking at `exp(2πi/N)` identifies the
representing scheme with the complex base change of `Y₁(N)`. The inverse carries
the point classified by `u₁(z)` to the point classified by `u_μ(z)`.
-/

public noncomputable section

open CategoryTheory Limits AlgebraicGeometry UpperHalfPlane

namespace TauCeti

open AlgebraicGeometry AlgebraicGeometry.ModuliProblem

variable {N : ℕ} [NeZero N] (hN : 4 ≤ N) {Y : EllObj (Spec (.of ℂ))}
  (h : (multiplicativeLevel (Spec (.of ℂ)) N).RepresentableBy Y)

/-- The same-curve comparison over `ℂ`, sending `(E, α)` to `(E, α(exp(2πi/N)))`. -/
def yMuIsoComplexYOne : Y.base ≅ complexYOne N :=
  (isPullback_multiplicativeLevelToYOne
    (Complex.isPrimitiveRoot_exp N (NeZero.ne N)).isPrimitiveSection hN h
    terminalIsTerminal (terminal.from _) (terminal.from _)).flip.isoIsPullback _ _
      (IsPullback.of_hasBinaryProduct' _ _)

/-- The comparison respects the structure maps to `Spec ℂ`. -/
@[reassoc (attr := simp)]
theorem yMuIsoComplexYOne_hom_fst :
    (yMuIsoComplexYOne hN h).hom ≫ prod.fst = Y.structureMap := by
  simp [yMuIsoComplexYOne]

/-- Forgetting the base change recovers the comparison with the integral model. -/
@[reassoc (attr := simp)]
theorem yMuIsoComplexYOne_hom_snd :
    (yMuIsoComplexYOne hN h).hom ≫ prod.snd =
      multiplicativeLevelToYOne (Complex.isPrimitiveRoot_exp N
        (NeZero.ne N)).isPrimitiveSection hN h := by
  simp [yMuIsoComplexYOne]

instance : (yMuIsoComplexYOne hN h).hom.IsOver (Spec (.of ℂ)) where
  comp_over := yMuIsoComplexYOne_hom_fst hN h

/-- The uniformisation `u_μ` is the pullback of `u₁` along the same-curve comparison. -/
@[reassoc (attr := simp)]
theorem complexYOnePoint_yMuIsoComplexYOne_inv (z : ℍ) :
    complexYOnePoint hN z ≫ (yMuIsoComplexYOne hN h).inv =
      (gamma1QuotientHomeomorphYMuPoints hN h ⟦z⟧).val := by
  rw [Iso.comp_inv_eq]
  ext1
  · simp only [complexYOnePoint_fst, Category.assoc, yMuIsoComplexYOne_hom_fst]
    simpa [Spec.algebraMap] using
      (gamma1QuotientHomeomorphYMuPoints hN h ⟦z⟧).property.symm
  · simp [gamma1QuotientHomeomorphYMuPoints_val_comp_multiplicativeLevelToYOne]

end TauCeti
