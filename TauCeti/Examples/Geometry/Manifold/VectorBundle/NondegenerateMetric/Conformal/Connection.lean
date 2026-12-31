/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Lorentzian.Model.Minkowski
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Conformal
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# The conformal connection tensor of the Minkowski metric

For the Minkowski metric `g = −dt² + ⟪dx, dx⟫` on `ℝ × E` and the function `u = t`, the sharp of
`dt` for `g` is `−∂_t`, so the conformal connection tensor of `u` takes the value
`A(∂_x, ∂_x) = −g(∂_x, ∂_x) g^♯(dt) = ∂_t` on a unit vector `∂_x` of `E`. By the conformal
connection formula
`TauCeti.Manifold.ContMDiffNondegenerateMetric.chartLeviCivitaConnection_conformal_apply`, the
Levi-Civita connection of `e^{2t} g` is `∇^ĝ_{∂_x} ∂_x = ∇^g_{∂_x} ∂_x + ∂_t`. This pins down
the sign of the last term of the tensor: with `+ g(X, Y) g^♯(du)` it would be `−∂_t`. Directly,
the Christoffel symbol of `ĝ = e^{2t}(−dt² + dx²)` is `Γ̂^t_xx = −½ ĝ^tt ∂_t ĝ_xx = 1`.
-/

public section

noncomputable section

open TauCeti TauCeti.Manifold TauCeti.Manifold.ContMDiffNondegenerateMetric
open scoped ContDiff Manifold InnerProductSpace

namespace TauCeti.Examples.ConformalConnection

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Check.** For the Minkowski metric `−dt² + ⟪dx, dx⟫` on `ℝ × E`, the sharp of the
differential of the time coordinate `t` is `−∂_t`. -/
theorem inverse_minkowski_mvfderiv_fst (k : ℕ∞ω) (p : ℝ × E) :
    ((minkowskiMetric E k).val p).inverse (mvfderiv 𝓘(ℝ, ℝ × E) Prod.fst p) =
      (NormedSpace.fromTangentSpace p).symm (-1, 0) := by
  refine (((minkowskiMetric E k).val.isStrong.eq_inverse_apply_iff p _ _).2 fun w ↦ ?_).symm
  obtain ⟨z, rfl⟩ := (NormedSpace.fromTangentSpace p).symm.surjective w
  rw [LorentzianMetric.val_apply, minkowskiMetric_apply, mvfderiv_eq_fderiv_apply, fderiv_fst]
  simp [NormedSpace.fromTangentSpace_symm_apply]

/-- **Check.** For the Minkowski metric `−dt² + ⟪dx, dx⟫` on `ℝ × E` and `u = t`, the conformal
connection tensor takes the value `A(∂_x, ∂_x) = ⟪∂_x, ∂_x⟫ ∂_t` on a spatial vector `∂_x`, read
in `ℝ × E` through `NormedSpace.fromTangentSpace`. -/
theorem conformalConnectionTensor_minkowski_fst (k : ℕ∞ω) (p : ℝ × E) (e : E) :
    (minkowskiMetric E k).val.conformalConnectionTensor Prod.fst p
        ((NormedSpace.fromTangentSpace p).symm (0, e))
        ((NormedSpace.fromTangentSpace p).symm (0, e)) =
      (NormedSpace.fromTangentSpace p).symm (⟪e, e⟫_ℝ, 0) := by
  apply (NormedSpace.fromTangentSpace p).injective
  rw [conformalConnectionTensor_apply, inverse_minkowski_mvfderiv_fst,
    LorentzianMetric.val_apply, minkowskiMetric_apply,
    mvfderiv_eq_fderiv_apply, fderiv_fst]
  simp only [map_sub, map_add, map_smul, ContinuousLinearEquiv.apply_symm_apply]
  simp [NormedSpace.fromTangentSpace_symm_apply]

end TauCeti.Examples.ConformalConnection
