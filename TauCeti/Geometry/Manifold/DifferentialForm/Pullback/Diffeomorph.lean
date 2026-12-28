/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.MapCoeff

/-!
# Pullback of smooth forms along a diffeomorphism

Pullback of smooth forms along a diffeomorphism `Φ : M ≃ M'` is invertible, with inverse the
pullback along `Φ⁻¹` (`TauCeti.SmoothForm.mpullback_symm_mpullback` and
`TauCeti.SmoothForm.mpullback_mpullback_symm`). Since pullback is linear for scalars acting on the
coefficients, it is a linear equivalence over those scalars, for instance a complex-linear
equivalence of complex-valued forms (`TauCeti.SmoothForm.mpullbackEquiv`).
-/

public section

noncomputable section

open scoped Manifold ContDiff

namespace TauCeti

namespace SmoothForm

variable {E H M E' H' M' F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  [TopologicalSpace M'] [ChartedSpace H' M'] {I' : ModelWithCorners ℝ E' H'}
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [IsManifold I 1 M] [IsManifold I' 1 M'] {k : ℕ}
  (S : Type*) [Semiring S] [Module S F] [ContinuousConstSMul S F] [SMulCommClass ℝ S F]

/-- **Pullback along a diffeomorphism** `Φ : M ≃ M'`, as a linear equivalence of smooth forms over
scalars `S` acting on the coefficients. Its inverse is the pullback along `Φ⁻¹`. -/
def mpullbackEquiv (Φ : M ≃ₘ⟮I, I'⟯ M') : SmoothForm I' M' F k ≃ₗ[S] SmoothForm I M F k where
  toFun := mpullback Φ Φ.contMDiff
  map_add' := map_add _
  map_smul' := mpullback_smul Φ Φ.contMDiff
  invFun := mpullback Φ.symm Φ.symm.contMDiff
  left_inv := mpullback_symm_mpullback Φ
  right_inv := mpullback_mpullback_symm Φ

/-- The linear equivalence `TauCeti.SmoothForm.mpullbackEquiv` is pullback along `Φ`. -/
@[simp]
theorem mpullbackEquiv_apply (Φ : M ≃ₘ⟮I, I'⟯ M') (β : SmoothForm I' M' F k) :
    mpullbackEquiv S Φ β = mpullback Φ Φ.contMDiff β :=
  (rfl)

/-- The inverse of `TauCeti.SmoothForm.mpullbackEquiv` is pullback along `Φ⁻¹`. -/
@[simp]
theorem mpullbackEquiv_symm_apply (Φ : M ≃ₘ⟮I, I'⟯ M') (α : SmoothForm I M F k) :
    (mpullbackEquiv S Φ).symm α = mpullback Φ.symm Φ.symm.contMDiff α :=
  (rfl)

end SmoothForm

end TauCeti
