/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Polar.Isometry
public import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Nuclear.Maximizers

/-!
# The polar factor is the nearest isometric embedding in Frobenius norm

Let `A : E →ₗ[𝕜] F` be a linear map between finite-dimensional inner product spaces. For a
linear isometry `V : E →ₗᵢ[𝕜] F` the squared Frobenius distance expands as
`‖A - V‖_F² = ‖A‖_F² + dim E - 2 ⟪V, A⟫` (`LinearMap.sq_frobenius_sub_linearIsometry`), so
minimizing it over isometries is maximizing the real trace pairing `⟪V, A⟫`. That pairing is at
most the nuclear seminorm `N₁(A)`, with equality exactly when `V ∘ |A| = A`. Hence, if an
isometry `W` satisfies `W ∘ |A| = A` (equivalently, `W` agrees with the canonical polar factor
on `(ker A)ᗮ`), then

`‖A - V‖_F² = ‖A - W‖_F² + 2 (N₁(A) - ⟪V, A⟫)`

for every isometry `V` (`LinearMap.sq_frobenius_sub_linearIsometry_eq_add`). So `W` is a nearest
isometry to `A`, and the nearest isometries are exactly the `V` with `V ∘ |A| = A`.

For injective `A` the canonical polar factor `U_A` is itself an isometric embedding, and it is the
unique isometric embedding nearest to `A` (`LinearMap.frobenius_sub_polarFactor_le`,
`LinearMap.frobenius_sub_eq_frobenius_sub_polarFactor_iff`). For surjective `A` it is the unique
nearest co-isometry, that is, map `V` with `V ∘ V† = 1`; this is the injective case applied to
`A†`.

## Main results

* `LinearMap.frobenius_sub_le_of_comp_operatorAbs_eq`: an isometry `W` with `W ∘ |A| = A` is
  nearest to `A` among all isometries.
* `LinearMap.frobenius_sub_eq_iff_comp_operatorAbs_eq`: the nearest isometries are exactly the
  isometries `V` with `V ∘ |A| = A`.
* `LinearMap.frobenius_sub_polarFactor_le`,
  `LinearMap.frobenius_sub_eq_frobenius_sub_polarFactor_iff`: for injective `A`, the polar factor
  is the unique nearest isometric embedding.
* `LinearMap.frobenius_sub_polarFactor_le_of_surjective`,
  `LinearMap.frobenius_sub_eq_frobenius_sub_polarFactor_iff_of_surjective`: for surjective `A`,
  the polar factor is the unique nearest co-isometry.

## References

* K. Fan and A. J. Hoffman, *Some metric inequalities in the space of matrices*, Proc. Amer.
  Math. Soc. 6 (1955), 111–116.
* J. Bernstein and L. Newhouse, *Old optimizer, new norm: an anthology*, 2024,
  arXiv:2409.20325, Proposition 4.
-/

public section

open LinearMap Module
open scoped InnerProductSpace

namespace TauCeti.UnitarilyInvariantSeminorm

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]

/-- The squared Frobenius distance from a map to a linear isometry `V` is
`‖A‖_F² + dim E - 2 ⟪V, A⟫`. -/
theorem _root_.LinearMap.sq_frobenius_sub_linearIsometry (A : E →ₗ[𝕜] F) (V : E →ₗᵢ[𝕜] F) :
    frobenius 𝕜 E F (A - V.toLinearMap) ^ 2 =
      frobenius 𝕜 E F A ^ 2 + finrank 𝕜 E - 2 * traceInner V.toLinearMap A := by
  rw [← traceInner_self_eq_sq_frobenius, ← traceInner_self_eq_sq_frobenius, traceInner_sub_left,
    traceInner_sub_right, traceInner_sub_right, V.traceInner_self,
    traceInner_comm A V.toLinearMap]
  ring

/-- **The Frobenius distance to an isometry.** If the isometry `W` factors `A` through its
modulus, `W ∘ |A| = A`, then every isometry `V` satisfies
`‖A - V‖_F² = ‖A - W‖_F² + 2 (N₁(A) - ⟪V, A⟫)`. -/
theorem _root_.LinearMap.sq_frobenius_sub_linearIsometry_eq_add {A : E →ₗ[𝕜] F}
    {W : E →ₗᵢ[𝕜] F} (hW : W.toLinearMap ∘ₗ A.operatorAbs = A) (V : E →ₗᵢ[𝕜] F) :
    frobenius 𝕜 E F (A - V.toLinearMap) ^ 2 =
      frobenius 𝕜 E F (A - W.toLinearMap) ^ 2 +
        2 * (nuclear 𝕜 E F A - traceInner V.toLinearMap A) := by
  have hWA : traceInner W.toLinearMap A = nuclear 𝕜 E F A := by
    rw [traceInner_def]
    exact (re_trace_adjoint_comp_eq_nuclear_iff W.opNorm_toLinearMap_le_one).mpr hW
  rw [A.sq_frobenius_sub_linearIsometry, A.sq_frobenius_sub_linearIsometry, hWA]
  ring

/-- **Nearest isometry in Frobenius norm.** If the isometry `W` factors `A` through its modulus,
`W ∘ |A| = A`, then `W` is a nearest isometry to `A`: `‖A - W‖_F ≤ ‖A - V‖_F` for every
isometry `V`. -/
theorem _root_.LinearMap.frobenius_sub_le_of_comp_operatorAbs_eq {A : E →ₗ[𝕜] F}
    {W : E →ₗᵢ[𝕜] F} (hW : W.toLinearMap ∘ₗ A.operatorAbs = A) (V : E →ₗᵢ[𝕜] F) :
    frobenius 𝕜 E F (A - W.toLinearMap) ≤ frobenius 𝕜 E F (A - V.toLinearMap) := by
  -- Trace duality: `⟪V, A⟫ ≤ ‖V‖_op N₁(A) ≤ N₁(A)`.
  have hVA : traceInner V.toLinearMap A ≤ nuclear 𝕜 E F A :=
    (le_abs_self _).trans <| (abs_traceInner_le_opNorm_mul_nuclear _ _).trans <|
      mul_le_of_le_one_left (apply_nonneg _ _) V.opNorm_toLinearMap_le_one
  refine (sq_le_sq₀ (apply_nonneg _ _) (apply_nonneg _ _)).mp ?_
  rw [A.sq_frobenius_sub_linearIsometry_eq_add hW V]
  linarith

/-- The nearest isometries to `A` in Frobenius norm are exactly the isometries `V` with
`V ∘ |A| = A`: if `W ∘ |A| = A`, then `‖A - V‖_F = ‖A - W‖_F` if and only if `V ∘ |A| = A`. -/
theorem _root_.LinearMap.frobenius_sub_eq_iff_comp_operatorAbs_eq {A : E →ₗ[𝕜] F}
    {W : E →ₗᵢ[𝕜] F} (hW : W.toLinearMap ∘ₗ A.operatorAbs = A) (V : E →ₗᵢ[𝕜] F) :
    frobenius 𝕜 E F (A - V.toLinearMap) = frobenius 𝕜 E F (A - W.toLinearMap) ↔
      V.toLinearMap ∘ₗ A.operatorAbs = A := by
  rw [← re_trace_adjoint_comp_eq_nuclear_iff V.opNorm_toLinearMap_le_one, ← traceInner_def,
    ← sq_eq_sq₀ (apply_nonneg _ _) (apply_nonneg _ _),
    A.sq_frobenius_sub_linearIsometry_eq_add hW V]
  constructor <;> intro h <;> linarith

variable {A : E →ₗ[𝕜] F}

/-- **The nearest isometric embedding.** For injective `A`, the canonical polar factor `U_A` is
an isometric embedding nearest to `A` in Frobenius norm: `‖A - U_A‖_F ≤ ‖A - V‖_F` for every
isometry `V`. -/
theorem _root_.LinearMap.frobenius_sub_polarFactor_le (hA : Function.Injective A)
    (V : E →ₗᵢ[𝕜] F) :
    frobenius 𝕜 E F (A - A.polarFactor) ≤ frobenius 𝕜 E F (A - V.toLinearMap) := by
  simpa using A.frobenius_sub_le_of_comp_operatorAbs_eq (W := A.polarIsometry hA) (by simp) V

/-- For injective `A`, the canonical polar factor is the only isometry nearest to `A` in
Frobenius norm. -/
theorem _root_.LinearMap.frobenius_sub_eq_frobenius_sub_polarFactor_iff
    (hA : Function.Injective A) (V : E →ₗᵢ[𝕜] F) :
    frobenius 𝕜 E F (A - V.toLinearMap) = frobenius 𝕜 E F (A - A.polarFactor) ↔
      V.toLinearMap = A.polarFactor := by
  have h := A.frobenius_sub_eq_iff_comp_operatorAbs_eq (W := A.polarIsometry hA) (by simp) V
  rw [polarIsometry_toLinearMap] at h
  rw [h, A.eq_polarFactor_iff, (ker_eq_bot (f := A)).2 hA]
  simp

/-- If `V ∘ V† = 1`, then the adjoint `V†` preserves inner products. -/
private theorem inner_adjoint_apply_adjoint_apply {V : E →ₗ[𝕜] F}
    (hV : V ∘ₗ V.adjoint = LinearMap.id) (x y : F) :
    ⟪V.adjoint x, V.adjoint y⟫_𝕜 = ⟪x, y⟫_𝕜 := by
  rw [adjoint_inner_right, ← comp_apply V, hV, id_apply]

/-- **The nearest co-isometry.** For surjective `A`, the canonical polar factor `U_A` is nearest
to `A` in Frobenius norm among the maps `V` with `V ∘ V† = 1`. -/
theorem _root_.LinearMap.frobenius_sub_polarFactor_le_of_surjective (hA : Function.Surjective A)
    {V : E →ₗ[𝕜] F} (hV : V ∘ₗ V.adjoint = LinearMap.id) :
    frobenius 𝕜 E F (A - A.polarFactor) ≤ frobenius 𝕜 E F (A - V) := by
  have hA' : Function.Injective A.adjoint := by
    rwa [← surjective_adjoint_iff_injective, adjoint_adjoint]
  have h := frobenius_sub_polarFactor_le hA'
    (V.adjoint.isometryOfInner (inner_adjoint_apply_adjoint_apply hV))
  rwa [isometryOfInner_toLinearMap, polarFactor_adjoint, ← map_sub, ← map_sub,
    frobenius_adjoint, frobenius_adjoint] at h

/-- For surjective `A`, the canonical polar factor is the only map `V` with `V ∘ V† = 1` nearest
to `A` in Frobenius norm. -/
theorem _root_.LinearMap.frobenius_sub_eq_frobenius_sub_polarFactor_iff_of_surjective
    (hA : Function.Surjective A) {V : E →ₗ[𝕜] F} (hV : V ∘ₗ V.adjoint = LinearMap.id) :
    frobenius 𝕜 E F (A - V) = frobenius 𝕜 E F (A - A.polarFactor) ↔ V = A.polarFactor := by
  have hA' : Function.Injective A.adjoint := by
    rwa [← surjective_adjoint_iff_injective, adjoint_adjoint]
  have h := frobenius_sub_eq_frobenius_sub_polarFactor_iff hA'
    (V.adjoint.isometryOfInner (inner_adjoint_apply_adjoint_apply hV))
  rwa [isometryOfInner_toLinearMap, polarFactor_adjoint, ← map_sub, ← map_sub,
    frobenius_adjoint, frobenius_adjoint, adjoint.injective.eq_iff] at h

end TauCeti.UnitarilyInvariantSeminorm
