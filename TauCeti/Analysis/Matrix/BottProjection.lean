/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Topology.Instances.Matrix
public import TauCeti.Geometry.Manifold.Instances.OnePoint.Projectivization
public import TauCeti.Geometry.RealAlgebraic.HermitianProjectorEmbedding
public import TauCeti.LinearAlgebra.Projectivization.HermitianProjector

/-!
# The Bott projection

The **Bott projection** `p(z) = (1 + |z|²)⁻¹ [[|z|², z], [conj z, 1]]` (`TauCeti.bottProjection`)
is the continuous family of rank-one projections in `M₂(ℂ)` over the plane whose class, together
with that of the trivial line, generates the K-theory `K⁰(S²)` of the two-sphere. It is the
Hermitian projector `TauCeti.rankOneHermitianProjector ![z, 1]` onto the line through `(z, 1)`,
so it is a self-adjoint idempotent of trace one with range that line
(`TauCeti.range_toLin'_bottProjection`), with `p(0) = diag(0, 1)`. It is the Hermitian projector
`Projectivization.hermitianProjector` of the point `[z : 1]` of the projective line
(`TauCeti.bottProjection_eq_hermitianProjector`), so it is continuous and extends continuously to
the Riemann sphere, where the point `∞ = [1 : 0]` gives `p(z) → diag(1, 0)` as `z → ∞`
(`TauCeti.tendsto_bottProjection_cocompact`). Any unit vector `(a, c)` on the line through `(z, 1)`
gives `p(z)` as the product of a column with its adjoint
(`TauCeti.bottProjection_eq_of_eq_mul`).

## References

* M. Rørdam, F. Larsen, N. Laustsen, *An Introduction to K-Theory for C*-Algebras*,
  Cambridge University Press, 2000, Chapter 11 (Bott periodicity).
* B. Blackadar, *K-Theory for Operator Algebras*, second edition, Cambridge University Press,
  1998, Chapter IX (Bott periodicity).
-/

public section

noncomputable section

open Complex Filter Topology
open scoped ComplexOrder Matrix OnePoint

namespace TauCeti

/-- The **Bott projection** `p(z) = (1 + |z|²)⁻¹ [[|z|², z], [conj z, 1]]`, the Hermitian
projector onto the line through `(z, 1)`. -/
def bottProjection (z : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  rankOneHermitianProjector ![z, 1]

theorem bottProjection_def (z : ℂ) : bottProjection z = rankOneHermitianProjector ![z, 1] :=
  (rfl)

/-- The Bott projection in coordinates. -/
theorem bottProjection_fin_two (z : ℂ) :
    bottProjection z =
      ((1 + ‖z‖ ^ 2 : ℝ) : ℂ)⁻¹ • !![(‖z‖ ^ 2 : ℂ), z; starRingEnd ℂ z, 1] := by
  rw [bottProjection_def, rankOneHermitianProjector_def, star_vec2_one_dotProduct_self,
    RCLike.ofReal_eq_complex_ofReal]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.vecMulVec_apply, mul_conj']

/-- The Bott projection is idempotent. -/
theorem isIdempotentElem_bottProjection (z : ℂ) : IsIdempotentElem (bottProjection z) :=
  isIdempotentElem_rankOneHermitianProjector _

/-- The Bott projection is self-adjoint. -/
theorem isSelfAdjoint_bottProjection (z : ℂ) : IsSelfAdjoint (bottProjection z) :=
  isSelfAdjoint_rankOneHermitianProjector _

/-- The Bott projection has trace one; together with idempotency this makes it a rank-one
projection. -/
@[simp]
theorem trace_bottProjection (z : ℂ) : (bottProjection z).trace = 1 :=
  trace_rankOneHermitianProjector (dotProduct_star_self_eq_zero.not.mpr (by simp))

/-- The Bott projection fixes `(z, 1)`, so its range contains the line through `(z, 1)`. -/
theorem bottProjection_mulVec_vec2_one (z : ℂ) : bottProjection z *ᵥ ![z, 1] = ![z, 1] :=
  rankOneHermitianProjector_mulVec_self (dotProduct_star_self_eq_zero.not.mpr (by simp))

/-- The range of the Bott projection is the line through `(z, 1)`. -/
theorem range_toLin'_bottProjection (z : ℂ) :
    LinearMap.range (Matrix.toLin' (bottProjection z)) = Submodule.span ℂ {![z, 1]} := by
  refine le_antisymm ?_ (Submodule.span_le.2 ?_)
  · rintro _ ⟨v, rfl⟩
    rw [Matrix.toLin'_apply', Matrix.mulVecLin_apply, bottProjection_def,
      rankOneHermitianProjector_mulVec]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  · rintro _ rfl
    exact ⟨![z, 1], by
      rw [Matrix.toLin'_apply', Matrix.mulVecLin_apply, bottProjection_mulVec_vec2_one]⟩

/-- At the origin the Bott projection is `diag(0, 1)`. -/
@[simp]
theorem bottProjection_zero : bottProjection 0 = !![0, 0; 0, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [bottProjection_fin_two]

/-- The Bott projection at `z` is the Hermitian projector of the point `[z : 1]` of the
projective line, the image of `z` under `OnePoint.equivProjectivization`. -/
theorem bottProjection_eq_hermitianProjector (z : ℂ) :
    bottProjection z =
      Projectivization.hermitianProjector (OnePoint.equivProjectivization ℂ z) := by
  rw [OnePoint.equivProjectivization_apply_coe, Projectivization.hermitianProjector_mk,
    bottProjection_def]

/-- The Bott projection is continuous. -/
@[fun_prop]
theorem continuous_bottProjection : Continuous bottProjection := by
  rw [funext bottProjection_eq_hermitianProjector]
  have hc := OnePoint.continuous_equivProjectivization (𝕜 := ℂ)
  exact (Projectivization.continuous_hermitianProjector.comp hc).comp OnePoint.continuous_coe

/-- **The Bott projection from a unit vector.** If the unit vector `(a, c)` spans the line through
`(z, 1)`, that is, `a = c z`, then the Bott projection at `z` is the product of the column `(a, c)`
with its adjoint. -/
theorem bottProjection_eq_of_eq_mul {a c z : ℂ} (h : a = c * z)
    (h₁ : a * star a + c * star c = 1) :
    bottProjection z = !![a * star a, a * star c; c * star a, c * star c] := by
  have hc : c ≠ 0 := by rintro rfl; simp [h] at h₁
  have hv : ![a, c] = c • ![z, 1] := by simp [h]
  have hn : star ![a, c] ⬝ᵥ ![a, c] = 1 := by
    rw [← h₁]; simp [dotProduct, Fin.sum_univ_two, mul_comm]
  rw [bottProjection_def, ← rankOneHermitianProjector_smul hc, ← hv, rankOneHermitianProjector_def,
    hn, inv_one, one_smul]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.vecMulVec_apply]

/-- The Hermitian projector of the point at infinity of the projective line is `diag(1, 0)`. -/
theorem hermitianProjector_equivProjectivization_infty :
    Projectivization.hermitianProjector (OnePoint.equivProjectivization ℂ ∞) = !![1, 0; 0, 0] := by
  rw [OnePoint.equivProjectivization_apply_infinity, Projectivization.hermitianProjector_mk]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rankOneHermitianProjector_apply, dotProduct, Fin.sum_univ_two]

/-- The matrix `diag(1, 0)`, the value of the Bott projection at infinity, is a projection. -/
theorem isStarProjection_diag_one_zero :
    IsStarProjection (!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [← hermitianProjector_equivProjectivization_infty]
  exact (mem_hermitianProjectorLocus.1
    (Projectivization.hermitianProjector_mem_hermitianProjectorLocus _)).1

/-- As `z → ∞`, the Bott projection tends to `diag(1, 0)`. -/
theorem tendsto_bottProjection_cocompact :
    Tendsto bottProjection (cocompact ℂ) (𝓝 !![1, 0; 0, 0]) := by
  have hc := OnePoint.continuous_equivProjectivization (𝕜 := ℂ)
  have h := ((Projectivization.continuous_hermitianProjector.comp hc).tendsto ∞).comp
    (OnePoint.tendsto_coe_infty (X := ℂ))
  rw [coclosedCompact_eq_cocompact, Function.comp_apply,
    hermitianProjector_equivProjectivization_infty] at h
  exact h.congr fun z ↦ (bottProjection_eq_hermitianProjector z).symm

end TauCeti
