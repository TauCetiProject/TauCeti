/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Comp
public import TauCeti.Analysis.InnerProductSpace.AlgebraicCurvature.Cone
public import TauCeti.Analysis.InnerProductSpace.AlgebraicCurvature.Reaction.Basic
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Data.Fin.Tuple.Reflection
import TauCeti.Analysis.InnerProductSpace.AlgebraicCurvature.Dimension
import TauCeti.Analysis.InnerProductSpace.ExteriorPower.ThreeDimensional
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Basic
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Extension
import TauCeti.Analysis.InnerProductSpace.Projection.OrthogonalVector

/-!
# Algebraic curvature tensors in dimension three

On a three-dimensional real inner product space `V`, the curvature operator
`R = curvatureEndomorphism r` of a pair-antisymmetric four-tensor `r` and its Ricci contraction
determine each other's positivity. The space of bivectors `⋀² V` is three-dimensional, and every
plane in it is `e ∧ V` for a unit vector `e`: for the unit normal `ω₃` of the plane, the skew map
`u ↦ u ⌟ ω₃` of the odd-dimensional space `V` has a kernel, and a unit `e` in it makes `e ∧ V`
orthogonal to `ω₃`. In an orthonormal basis `e, b₁, b₂` the trace of `R` on `e ∧ V` is
`r(e, b₁, e, b₁) + r(e, b₂, e, b₂) = Ric(e, e)`. Hence the sums `⟪R ω₁, ω₁⟫ + ⟪R ω₂, ω₂⟫` over
orthonormal pairs of bivectors are exactly the values `Ric(e, e)` on unit vectors. So the curvature
operator is 2-nonnegative exactly when the Ricci contraction is nonnegative, and 2-positive exactly
when it is positive definite. In particular the 2-nonnegative cone and the nonnegative-Ricci cone
coincide in dimension three.

The second result is the dimension-three identity. An orthonormal basis `b` of `V` gives the
orthonormal basis `b 1 ∧ b 2`, `b 2 ∧ b 0`, `b 0 ∧ b 1` of `⋀² V`, and in it the curvature
operator of a bivector-symmetric four-tensor has the matrix

`⟪R (b (i + 1) ∧ b (i + 2)), b (j + 1) ∧ b (j + 2)⟫ = (Scal / 2) δᵢⱼ - Ric(b i, b j)`,

so `R` is determined by the Ricci contraction. When `b` diagonalizes `Ric` with eigenvalues
`ρ₀, ρ₁, ρ₂`, the operator is diagonal with eigenvalues `(Scal / 2) - ρᵢ`.

The third result is Hamilton's computation of the reaction term on the boundary of the
nonnegative-Ricci cone. For an algebraic curvature tensor `r` and an orthonormal basis
`b₀, b₁, b₂` with `Ric(b₀, b₀) = 0`,

`Ric(Q(r))(b₀, b₀) = (Ric(b₁, b₁) - Ric(b₂, b₂))² + 4 Ric(b₁, b₂)²`,

where `Q = reactionTensor`. So `Ric(Q(r))(e, e) ≥ 0` at every null vector `e` of the Ricci
contraction. For a tensor with nonnegative Ricci curvature these null vectors are where it meets
the boundary of the nonnegative-Ricci cone, so this is the boundary inequality on which the
invariance of that cone under the reaction equation `R' = Q(R)`, and of nonnegative Ricci curvature
under the three-dimensional Ricci flow, rests.

## Main results

All in the namespace `TauCeti.FourTensor`:

* `IsBivectorSymmetric.inner_curvatureEndomorphism_ιMulti_two_add_one_add_two`: the matrix of the
  curvature operator in the bivector basis of an orthonormal basis is `(Scal / 2) I - Ric`.
* `exists_norm_eq_one_inner_curvatureEndomorphism_add_inner_eq_ricci_of_antisymm` and
  `exists_orthonormal_inner_curvatureEndomorphism_add_inner_eq_ricci_of_antisymm`: the sums over
  orthonormal pairs of bivectors are the Ricci curvatures of unit vectors.
* `forall_inner_curvatureEndomorphism_add_inner_nonneg_iff_forall_ricci_nonneg_of_antisymm` and
  `forall_inner_curvatureEndomorphism_add_inner_pos_iff_forall_ricci_pos_of_antisymm`:
  2-nonnegativity and 2-positivity of the curvature operator in terms of the Ricci contraction.
* `nonnegSectionalCurvatureCone_eq_nonnegCurvatureOperatorCone`: every unit bivector in dimension
  three represents an orthonormal pair, so the sectional and operator cones agree.
* `twoNonnegCurvatureOperatorCone_eq_nonnegRicciCone`: the two cones agree.
* `IsAlgebraicCurvature.ricci_add_ricci_eq_scalar_div_two_add_sectional`: the sum of the two
  diagonal Ricci entries of an orthonormal pair equals half the scalar plus the sectional curvature.
* `IsAlgebraicCurvature.scalar_eq_sectionalFinThree`: the scalar contraction is twice the
  sum of the three cyclic sectional curvatures.
* `IsBivectorSymmetric.ricci_reactionTensor_apply_self_finThree`: the Ricci reaction in an
  arbitrary orthonormal basis has diagonal entries `(b - c)^2 + a(b + c) + 4 Ric₁₂²`, where
  `Ric₁₂` is the complementary mixed entry.
* `IsAlgebraicCurvature.sectionalFinThree_reactionTensor_of_ricci_diagonal` and
  `IsAlgebraicCurvature.ricci_reactionTensor_apply_eq_zero_of_ricci_diagonal_finThree`:
  the reaction on a Ricci-diagonal basis preserves that diagonality and has cyclic sectional
  components `2 (λ² + μν)`.
* `IsBivectorSymmetric.ricci_reactionTensor_apply_self_of_ricci_apply_self_eq_zero` and
  `IsBivectorSymmetric.ricci_reactionTensor_apply_self_nonneg_of_ricci_apply_self_eq_zero`:
  Hamilton's formula and inequality for the reaction term at a null vector of the Ricci
  contraction.
* `IsBivectorSymmetric.ricci_reactionTensor_apply_self_nonneg_of_ricci_nonneg`:
  nonnegative Ricci contraction implies nonnegative Ricci contraction of the reaction.

## References

* R. S. Hamilton, *Three-manifolds with positive Ricci curvature*, J. Differential Geom. 17
  (1982), 255–306.
* R. S. Hamilton, *Four-manifolds with positive curvature operator*, J. Differential Geom. 24
  (1986), 153–179.
* P. Topping, *Lectures on the Ricci flow*, LMS Lecture Note Series 325, Cambridge University
  Press (2006), Chapter 9.
-/

public section

open Module
open scoped RealInnerProductSpace

noncomputable section

namespace TauCeti.FourTensor

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- In dimension three nonnegativity on all planes is equivalent to nonnegativity of
the associated operator on all bivectors. -/
theorem nonnegSectionalCurvatureCone_eq_nonnegCurvatureOperatorCone
    (hV : finrank ℝ V = 3) :
    nonnegSectionalCurvatureCone V = nonnegCurvatureOperatorCone V := by
  apply le_antisymm ?_ nonnegCurvatureOperatorCone_le_nonnegSectionalCurvatureCone
  intro r hr
  refine mem_nonnegCurvatureOperatorCone.mpr fun ω ↦ ?_
  obtain rfl | hω := eq_or_ne ω 0
  · simp
  let w := NormedSpace.normalize ω
  have hw : ‖w‖ = 1 := NormedSpace.norm_normalize hω
  obtain ⟨u, v, -, huv⟩ := exteriorPower.exists_orthonormal_ιMulti_two_of_finrank_eq_three hV hw
  have hs := mem_algebraicCurvatureSubmodule.mp r.property
  have h : 0 ≤ ⟪curvatureEndomorphism r.val w, w⟫ := by
    rw [← huv, hs.isBivectorSymmetric.inner_curvatureEndomorphism_ιMulti]
    exact mem_nonnegSectionalCurvatureCone.mp hr u v
  have heq : ‖ω‖ • w = ω := NormedSpace.norm_smul_normalize ω
  rw [← heq, map_smul, real_inner_smul_left, inner_smul_right]
  exact mul_nonneg (norm_nonneg _) (mul_nonneg (norm_nonneg _) h)

/-! ### The curvature operator in a bivector basis -/

/-- **The dimension-three identity.** For a bivector-symmetric four-tensor `r` on a space with an
orthonormal basis `b` indexed by `Fin 3`, the matrix of the curvature operator in the orthonormal
bivector basis `b 1 ∧ b 2, b 2 ∧ b 0, b 0 ∧ b 1` (see
`Orthonormal.orthonormal_ιMulti_two_add_one_add_two`) is `(Scal / 2) I - Ric`:
`⟪R (b (i + 1) ∧ b (i + 2)), b (j + 1) ∧ b (j + 2)⟫ = (Scal / 2) ⟪b i, b j⟫ - Ric(b i, b j)`. -/
theorem IsBivectorSymmetric.inner_curvatureEndomorphism_ιMulti_two_add_one_add_two
    {r : FourTensor V} (hr : IsBivectorSymmetric r) (b : OrthonormalBasis (Fin 3) ℝ V)
    (i j : Fin 3) :
    ⟪curvatureEndomorphism r (exteriorPower.ιMulti ℝ 2 ![b (i + 1), b (i + 2)]),
        exteriorPower.ιMulti ℝ 2 ![b (j + 1), b (j + 2)]⟫ =
      scalar r / 2 * ⟪b i, b j⟫ - ricci r (b i) (b j) := by
  have h₁ (x z w : V) : r ![x, x, z, w] = 0 :=
    CharZero.eq_neg_self_iff.mp (hr.antisymm_first x x z w)
  have h₂ (u v z : V) : r ![u, v, z, z] = 0 :=
    CharZero.eq_neg_self_iff.mp (hr.antisymm_last u v z z)
  rw [hr.inner_curvatureEndomorphism_ιMulti, scalar_apply_orthonormalBasis b,
    ricci_apply_orthonormalBasis b, b.inner_eq_ite]
  -- After expanding the traces, each of the nine entries is a linear identity between the
  -- components `r(b p, b q, b s, b t)`, closed by the pair symmetries listed below: the first six
  -- identify the sectional components `r(b p, b q, b p, b q)` with their transposes, the remaining
  -- ones match the off-diagonal entries with the mixed Ricci components.
  fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_three, h₁, h₂] <;>
    linarith [hr.antisymm_first (b 0) (b 1) (b 0) (b 1), hr.antisymm_first (b 0) (b 2) (b 0) (b 2),
      hr.antisymm_first (b 1) (b 2) (b 1) (b 2), hr.antisymm_last (b 1) (b 0) (b 0) (b 1),
      hr.antisymm_last (b 2) (b 0) (b 0) (b 2), hr.antisymm_last (b 2) (b 1) (b 1) (b 2),
      hr.swap_pairs (b 1) (b 2) (b 2) (b 0), hr.antisymm_last (b 2) (b 0) (b 1) (b 2),
      hr.swap_pairs (b 1) (b 2) (b 0) (b 1), hr.antisymm_first (b 0) (b 1) (b 1) (b 2),
      hr.swap_pairs (b 2) (b 1) (b 2) (b 0), hr.antisymm_last (b 2) (b 0) (b 2) (b 1),
      hr.swap_pairs (b 2) (b 0) (b 0) (b 1), hr.antisymm_last (b 0) (b 1) (b 2) (b 0),
      hr.swap_pairs (b 1) (b 2) (b 1) (b 0), hr.antisymm_first (b 1) (b 0) (b 1) (b 2),
      hr.swap_pairs (b 0) (b 2) (b 0) (b 1)]

/-! ### Ricci curvature and pairs of bivectors -/

omit [FiniteDimensional ℝ V] in
/-- The vectors of an orthonormal basis indexed by `Fin 3`, listed as `![b 0, b 1, b 2]`, are
orthonormal. -/
private theorem orthonormal_vecCons_orthonormalBasis (b : OrthonormalBasis (Fin 3) ℝ V) :
    Orthonormal ℝ ![b 0, b 1, b 2] := by
  have h := b.orthonormal
  -- `FinVec.etaExpand ⇑b` unfolds to `![b 0, b 1, b 2]`.
  rwa [← FinVec.etaExpand_eq ⇑b] at h

/-- In an orthonormal basis `b₀, b₁, b₂` of a three-dimensional space, the Ricci curvature of `b₀`
is the sum of the values of the curvature operator on `b₀ ∧ b₁` and `b₀ ∧ b₂`. -/
private theorem inner_add_inner_eq_ricci_of_antisymm {r : FourTensor V}
    (h₁ : ∀ u v z w, r ![u, v, z, w] = -r ![v, u, z, w])
    (h₂ : ∀ u v z w, r ![u, v, z, w] = -r ![u, v, w, z]) (b : OrthonormalBasis (Fin 3) ℝ V) :
    ⟪curvatureEndomorphism r (exteriorPower.ιMulti ℝ 2 ![b 0, b 1]),
        exteriorPower.ιMulti ℝ 2 ![b 0, b 1]⟫ +
      ⟪curvatureEndomorphism r (exteriorPower.ιMulti ℝ 2 ![b 0, b 2]),
        exteriorPower.ιMulti ℝ 2 ![b 0, b 2]⟫ = ricci r (b 0) (b 0) := by
  have hself : r ![b 0, b 0, b 0, b 0] = 0 := by linarith [h₁ (b 0) (b 0) (b 0) (b 0)]
  have hswap (j : Fin 3) : r ![b j, b 0, b j, b 0] = r ![b 0, b j, b 0, b j] := by
    rw [h₁, h₂, neg_neg]
  rw [ricci_apply_orthonormalBasis b, Fin.sum_univ_three, hself, hswap 1, hswap 2,
    inner_curvatureEndomorphism_ιMulti_of_antisymm h₁ h₂,
    inner_curvatureEndomorphism_ιMulti_of_antisymm h₁ h₂, zero_add]

/-- In dimension three, the Ricci curvature `Ric(e, e)` of every unit vector `e` is the sum
`⟪R ω₁, ω₁⟫ + ⟪R ω₂, ω₂⟫` of the curvature operator over some orthonormal pair of bivectors. -/
theorem exists_orthonormal_inner_curvatureEndomorphism_add_inner_eq_ricci_of_antisymm
    (hV : finrank ℝ V = 3) {r : FourTensor V}
    (h₁ : ∀ u v z w, r ![u, v, z, w] = -r ![v, u, z, w])
    (h₂ : ∀ u v z w, r ![u, v, z, w] = -r ![u, v, w, z]) {e : V} (he : ‖e‖ = 1) :
    ∃ ω₁ ω₂ : ⋀[ℝ]^2 V, Orthonormal ℝ ![ω₁, ω₂] ∧
      ⟪curvatureEndomorphism r ω₁, ω₁⟫ + ⟪curvatureEndomorphism r ω₂, ω₂⟫ = ricci r e e := by
  obtain ⟨b, rfl⟩ := exists_orthonormalBasis_fin_apply_zero_eq (n := 2) hV he
  exact ⟨_, _, exteriorPower.orthonormal_ιMulti_two_of_orthonormal
    (orthonormal_vecCons_orthonormalBasis b), inner_add_inner_eq_ricci_of_antisymm h₁ h₂ b⟩

/-- In dimension three, the sum `⟪R ω₁, ω₁⟫ + ⟪R ω₂, ω₂⟫` of the curvature operator over an
orthonormal pair of bivectors is the Ricci curvature `Ric(e, e)` of some unit vector `e`. -/
theorem exists_norm_eq_one_inner_curvatureEndomorphism_add_inner_eq_ricci_of_antisymm
    (hV : finrank ℝ V = 3) {r : FourTensor V}
    (h₁ : ∀ u v z w, r ![u, v, z, w] = -r ![v, u, z, w])
    (h₂ : ∀ u v z w, r ![u, v, z, w] = -r ![u, v, w, z]) {ω₁ ω₂ : ⋀[ℝ]^2 V}
    (hω : Orthonormal ℝ ![ω₁, ω₂]) :
    ∃ e : V, ‖e‖ = 1 ∧
      ⟪curvatureEndomorphism r ω₁, ω₁⟫ + ⟪curvatureEndomorphism r ω₂, ω₂⟫ = ricci r e e := by
  classical
  -- The trace of `R` is the sum of its diagonal values on any orthonormal triple of bivectors.
  have h₃ : finrank ℝ (⋀[ℝ]^2 V) = Fintype.card (Fin 3) := by
    simp [exteriorPower.finrank_eq_three_of_finrank_eq_three hV]
  have htrace {x y z : ⋀[ℝ]^2 V} (h : Orthonormal ℝ ![x, y, z]) :
      LinearMap.trace ℝ _ (curvatureEndomorphism r) = ⟪curvatureEndomorphism r x, x⟫ +
        ⟪curvatureEndomorphism r y, y⟫ + ⟪curvatureEndomorphism r z, z⟫ := by
    obtain ⟨B, hB⟩ := h.exists_orthonormalBasis_coe_eq h₃
    rw [LinearMap.trace_eq_sum_inner _ B, Fin.sum_univ_three]
    simp [hB, real_inner_comm]
  -- A unit bivector `ω₃` orthogonal to `ω₁` and `ω₂`.
  obtain ⟨ω₃, hω₃, hω₃o⟩ := exists_norm_eq_one_forall_inner_eq_zero_of_card_lt_finrank (𝕜 := ℝ)
    ({ω₁, ω₂} : Finset (⋀[ℝ]^2 V)) (by rw [h₃]; exact Finset.card_le_two.trans_lt (by simp))
  -- The skew map `u ↦ u ⌟ ω₃` of the odd-dimensional space `V` kills some unit vector, which
  -- starts an orthonormal basis `b` of `V`; then `b₀ ∧ b₁` and `b₀ ∧ b₂` are orthogonal to `ω₃`.
  obtain ⟨b, hperp⟩ := exteriorPower.exists_orthonormalBasis_inner_ιMulti_eq_zero hV ω₃
  -- Computing the trace of `R` in the orthonormal triples `ω₃, ω₁, ω₂` and
  -- `ω₃, b₀ ∧ b₁, b₀ ∧ b₂`, the common term `⟪R ω₃, ω₃⟫` cancels.
  have h₁₂ : Orthonormal ℝ ![ω₃, ω₁, ω₂] := by
    refine orthonormal_vecCons_iff.mpr ⟨hω₃, fun i ↦ ?_, hω⟩
    rw [real_inner_comm]
    fin_cases i <;> exact hω₃o _ (by simp)
  have h₀ : Orthonormal ℝ ![ω₃, exteriorPower.ιMulti ℝ 2 ![b 0, b 1],
      exteriorPower.ιMulti ℝ 2 ![b 0, b 2]] :=
    orthonormal_vecCons_iff.mpr ⟨hω₃, fun i ↦ by fin_cases i <;> exact hperp _,
      exteriorPower.orthonormal_ιMulti_two_of_orthonormal
        (orthonormal_vecCons_orthonormalBasis b)⟩
  have htr := (htrace h₁₂).symm.trans (htrace h₀)
  refine ⟨b 0, b.orthonormal.1 0, ?_⟩
  rw [← inner_add_inner_eq_ricci_of_antisymm h₁ h₂ b]
  linarith

/-! ### 2-nonnegativity and 2-positivity -/

/-- In dimension three, the curvature operator of a pair-antisymmetric four-tensor is
2-nonnegative, `⟪R ω₁, ω₁⟫ + ⟪R ω₂, ω₂⟫ ≥ 0` for every orthonormal pair of bivectors, exactly
when its Ricci contraction is nonnegative. -/
theorem forall_inner_curvatureEndomorphism_add_inner_nonneg_iff_forall_ricci_nonneg_of_antisymm
    (hV : finrank ℝ V = 3) {r : FourTensor V}
    (h₁ : ∀ u v z w, r ![u, v, z, w] = -r ![v, u, z, w])
    (h₂ : ∀ u v z w, r ![u, v, z, w] = -r ![u, v, w, z]) :
    (∀ ω₁ ω₂ : ⋀[ℝ]^2 V, Orthonormal ℝ ![ω₁, ω₂] →
      0 ≤ ⟪curvatureEndomorphism r ω₁, ω₁⟫ + ⟪curvatureEndomorphism r ω₂, ω₂⟫) ↔
      ∀ u : V, 0 ≤ ricci r u u := by
  refine ⟨fun h u ↦ ?_, fun h ω₁ ω₂ hω ↦ ?_⟩
  · rcases eq_or_ne u 0 with rfl | hu
    · simp
    obtain ⟨ω₁, ω₂, hω, he⟩ :=
      exists_orthonormal_inner_curvatureEndomorphism_add_inner_eq_ricci_of_antisymm hV h₁ h₂
        (show ‖‖u‖⁻¹ • u‖ = 1 by simpa using norm_smul_inv_norm (𝕜 := ℝ) hu)
    rw [ricci_apply_self_eq_norm_sq_mul r u, ← he]
    exact mul_nonneg (sq_nonneg _) (h ω₁ ω₂ hω)
  · obtain ⟨e, -, he⟩ :=
      exists_norm_eq_one_inner_curvatureEndomorphism_add_inner_eq_ricci_of_antisymm hV h₁ h₂ hω
    exact he ▸ h e

/-- In dimension three, the curvature operator of a pair-antisymmetric four-tensor is 2-positive,
`⟪R ω₁, ω₁⟫ + ⟪R ω₂, ω₂⟫ > 0` for every orthonormal pair of bivectors, exactly when its Ricci
contraction is positive definite. -/
theorem forall_inner_curvatureEndomorphism_add_inner_pos_iff_forall_ricci_pos_of_antisymm
    (hV : finrank ℝ V = 3) {r : FourTensor V}
    (h₁ : ∀ u v z w, r ![u, v, z, w] = -r ![v, u, z, w])
    (h₂ : ∀ u v z w, r ![u, v, z, w] = -r ![u, v, w, z]) :
    (∀ ω₁ ω₂ : ⋀[ℝ]^2 V, Orthonormal ℝ ![ω₁, ω₂] →
      0 < ⟪curvatureEndomorphism r ω₁, ω₁⟫ + ⟪curvatureEndomorphism r ω₂, ω₂⟫) ↔
      ∀ u : V, u ≠ 0 → 0 < ricci r u u := by
  refine ⟨fun h u hu ↦ ?_, fun h ω₁ ω₂ hω ↦ ?_⟩
  · obtain ⟨ω₁, ω₂, hω, he⟩ :=
      exists_orthonormal_inner_curvatureEndomorphism_add_inner_eq_ricci_of_antisymm hV h₁ h₂
        (show ‖‖u‖⁻¹ • u‖ = 1 by simpa using norm_smul_inv_norm (𝕜 := ℝ) hu)
    rw [ricci_apply_self_eq_norm_sq_mul r u, ← he]
    exact mul_pos (pow_pos (norm_pos_iff.mpr hu) 2) (h ω₁ ω₂ hω)
  · obtain ⟨e, he₁, he⟩ :=
      exists_norm_eq_one_inner_curvatureEndomorphism_add_inner_eq_ricci_of_antisymm hV h₁ h₂ hω
    exact he ▸ h e (norm_ne_zero_iff.mp (he₁.trans_ne one_ne_zero))

/-- In dimension three, an algebraic curvature tensor has 2-nonnegative curvature operator exactly
when it has nonnegative Ricci curvature. -/
theorem twoNonnegCurvatureOperatorCone_eq_nonnegRicciCone (hV : finrank ℝ V = 3) :
    twoNonnegCurvatureOperatorCone V = nonnegRicciCone V := by
  ext r
  have hR := mem_algebraicCurvatureSubmodule.mp r.property
  rw [mem_twoNonnegCurvatureOperatorCone, mem_nonnegRicciCone,
    forall_inner_curvatureEndomorphism_add_inner_nonneg_iff_forall_ricci_nonneg_of_antisymm hV
      hR.antisymm_first hR.antisymm_last]

/-! ### The diagonal Ricci reaction and its restriction to a null vector -/

private theorem IsBivectorSymmetric.ricci_reactionTensor_apply_self_zero
    {r : FourTensor V} (hr : IsBivectorSymmetric r) (b : OrthonormalBasis (Fin 3) ℝ V) :
    ricci (FourTensor.reactionTensor r) (b 0) (b 0) =
      (ricci r (b 1) (b 1) - ricci r (b 2) (b 2)) ^ 2 +
      ricci r (b 0) (b 0) * (ricci r (b 1) (b 1) + ricci r (b 2) (b 2)) +
      4 * ricci r (b 1) (b 2) ^ 2 := by
  have hdim : finrank ℝ V < 4 := (Module.finrank_eq_card_basis b.toBasis).trans_lt (by decide)
  have hac := hr.isAlgebraicCurvature_of_finrank_lt_four hdim
  -- Expand every Ricci value into the components `r(bᵢ, bⱼ, bₖ, bₗ)` and bring these to the
  -- three sectional components `r(bᵢ, bⱼ, bᵢ, bⱼ)`, `i < j`, and `r(b₀, b₁, b₀, b₂)`.
  rw [hac.ricci_reactionTensor_apply_orthonormalBasis b]
  simp only [ricci_apply_orthonormalBasis b, Fin.sum_univ_three, hr.self_first, hr.self_last]
  rw [hac.swap_first_last (b 1) (b 0) (b 1) (b 0), hac.swap_first_last (b 2) (b 0) (b 2) (b 0),
    hac.swap_first_last (b 1) (b 0) (b 2) (b 0), hac.swap_first_last (b 2) (b 0) (b 1) (b 0),
    hac.swap_first_last (b 2) (b 1) (b 2) (b 1), hr.swap_pairs (b 0) (b 2) (b 0) (b 1)]
  ring

/-- In any three-dimensional orthonormal basis, the diagonal Ricci reaction in direction `i`
is `(b - c)^2 + a * (b + c) + 4 * d^2`, where `a` is the Ricci entry in that direction,
`b` and `c` are the other diagonal entries, and `d` is their mixed Ricci entry. -/
theorem IsBivectorSymmetric.ricci_reactionTensor_apply_self_finThree
    {r : FourTensor V} (hr : IsBivectorSymmetric r) (e : OrthonormalBasis (Fin 3) ℝ V)
    (i : Fin 3) :
    ricci (FourTensor.reactionTensor r) (e i) (e i) =
      (ricci r (e (i + 1)) (e (i + 1)) - ricci r (e (i + 2)) (e (i + 2))) ^ 2 +
      ricci r (e i) (e i) * (ricci r (e (i + 1)) (e (i + 1)) +
        ricci r (e (i + 2)) (e (i + 2))) +
      4 * ricci r (e (i + 1)) (e (i + 2)) ^ 2 := by
  have h (j : Fin 3) : (e.reindex (Equiv.addLeft i).symm) j = e (i + j) := by
    rw [OrthonormalBasis.reindex_apply, Equiv.symm_symm, Equiv.coe_addLeft]
  simpa only [h, add_zero] using
    hr.ricci_reactionTensor_apply_self_zero (e.reindex (Equiv.addLeft i).symm)

/-- **Hamilton's formula.** For a bivector-symmetric tensor `r` and an orthonormal basis
`b₀, b₁, b₂` of a three-dimensional space with `Ric(b₀, b₀) = 0`, the Ricci contraction of the
reaction term `Q(r)` at `b₀` is
`Ric(Q(r))(b₀, b₀) = (Ric(b₁, b₁) - Ric(b₂, b₂))² + 4 Ric(b₁, b₂)²`. -/
theorem IsBivectorSymmetric.ricci_reactionTensor_apply_self_of_ricci_apply_self_eq_zero
    {r : FourTensor V} (hr : IsBivectorSymmetric r) (b : OrthonormalBasis (Fin 3) ℝ V)
    (h₀ : ricci r (b 0) (b 0) = 0) :
    ricci (FourTensor.reactionTensor r) (b 0) (b 0) =
      (ricci r (b 1) (b 1) - ricci r (b 2) (b 2)) ^ 2 + 4 * ricci r (b 1) (b 2) ^ 2 := by
  simpa [h₀] using hr.ricci_reactionTensor_apply_self_finThree b 0

private theorem exists_orthonormalBasis_finThree_ricci_apply_self
    (hV : finrank ℝ V = 3) {u : V} (hu : u ≠ 0) :
    ∃ b : OrthonormalBasis (Fin 3) ℝ V, ∀ r : FourTensor V,
      ricci r u u = ‖u‖ ^ 2 * ricci r (b 0) (b 0) := by
  have hunit : ‖‖u‖⁻¹ • u‖ = 1 := by simpa using norm_smul_inv_norm (𝕜 := ℝ) hu
  obtain ⟨b, hb⟩ := exists_orthonormalBasis_fin_apply_zero_eq (n := 2) hV hunit
  exact ⟨b, fun r ↦ hb ▸ ricci_apply_self_eq_norm_sq_mul r u⟩

/-- **Hamilton's inequality.** In dimension three, at every null vector `e` of the Ricci
contraction of a bivector-symmetric tensor `r`, the reaction term has nonnegative Ricci
curvature: `Ric(Q(r))(e, e) ≥ 0`. -/
theorem IsBivectorSymmetric.ricci_reactionTensor_apply_self_nonneg_of_ricci_apply_self_eq_zero
    (hV : finrank ℝ V = 3) {r : FourTensor V} (hr : IsBivectorSymmetric r) {e : V}
    (he : ricci r e e = 0) : 0 ≤ ricci (FourTensor.reactionTensor r) e e := by
  rcases eq_or_ne e 0 with rfl | he₀
  · simp
  obtain ⟨b, hb⟩ := exists_orthonormalBasis_finThree_ricci_apply_self hV he₀
  have hb₀ : ricci r (b 0) (b 0) = 0 := by
    rw [hb r] at he
    exact (mul_eq_zero.mp he).resolve_left (pow_ne_zero 2 (norm_ne_zero_iff.mpr he₀))
  rw [hb (reactionTensor r),
    hr.ricci_reactionTensor_apply_self_of_ricci_apply_self_eq_zero b hb₀]
  positivity

/-- In dimension three, nonnegativity of the Ricci contraction is preserved by the reaction
polynomial. -/
theorem IsBivectorSymmetric.ricci_reactionTensor_apply_self_nonneg_of_ricci_nonneg
    {r : FourTensor V} (hr : IsBivectorSymmetric r) (hV : finrank ℝ V = 3)
    (hric : ∀ u, 0 ≤ ricci r u u) (u : V) : 0 ≤ ricci (reactionTensor r) u u := by
  rcases eq_or_ne u 0 with rfl | hu
  · simp
  obtain ⟨b, hb⟩ := exists_orthonormalBasis_finThree_ricci_apply_self hV hu
  rw [hb (reactionTensor r), hr.ricci_reactionTensor_apply_self_finThree b 0]
  exact mul_nonneg (sq_nonneg _) (add_nonneg
    (add_nonneg (sq_nonneg _) (mul_nonneg (hric _) (add_nonneg (hric _) (hric _))))
    (mul_nonneg (by norm_num) (sq_nonneg _)))

/-! ### The reaction in a Ricci-diagonal basis -/

omit [FiniteDimensional ℝ V] in
/-- Continuous linear evaluation on the cyclic coordinate plane opposite basis index `i`. -/
def sectionalFinThreeCLM (e : OrthonormalBasis (Fin 3) ℝ V) (i : Fin 3) :
    FourTensor V →L[ℝ] ℝ :=
  ContinuousMultilinearMap.apply ℝ (fun _ : Fin 4 ↦ V) ℝ
    ![e (i + 1), e (i + 2), e (i + 1), e (i + 2)]

omit [FiniteDimensional ℝ V] in
/-- The sectional curvature of the cyclic coordinate plane opposite basis index `i`. -/
def sectionalFinThree (r : FourTensor V) (e : OrthonormalBasis (Fin 3) ℝ V)
    (i : Fin 3) : ℝ :=
  sectionalFinThreeCLM e i r

omit [FiniteDimensional ℝ V] in
/-- Applying the continuous linear evaluation gives the cyclic sectional curvature. -/
@[simp] theorem sectionalFinThreeCLM_apply (e : OrthonormalBasis (Fin 3) ℝ V) (i : Fin 3)
    (r : FourTensor V) : sectionalFinThreeCLM e i r = r.sectionalFinThree e i :=
  (rfl)

omit [FiniteDimensional ℝ V] in
/-- Cyclic sectional evaluation sends the zero tensor to zero. -/
@[simp] theorem sectionalFinThree_zero (e : OrthonormalBasis (Fin 3) ℝ V) (i : Fin 3) :
    (0 : FourTensor V).sectionalFinThree e i = 0 :=
  (sectionalFinThreeCLM e i).map_zero

omit [FiniteDimensional ℝ V] in
/-- Cyclic sectional evaluation preserves addition. -/
@[simp] theorem sectionalFinThree_add (r s : FourTensor V)
    (e : OrthonormalBasis (Fin 3) ℝ V) (i : Fin 3) :
    (r + s).sectionalFinThree e i = r.sectionalFinThree e i + s.sectionalFinThree e i :=
  (sectionalFinThreeCLM e i).map_add r s

omit [FiniteDimensional ℝ V] in
/-- Cyclic sectional evaluation preserves negation. -/
@[simp] theorem sectionalFinThree_neg (r : FourTensor V)
    (e : OrthonormalBasis (Fin 3) ℝ V) (i : Fin 3) :
    (-r).sectionalFinThree e i = -r.sectionalFinThree e i :=
  (sectionalFinThreeCLM e i).map_neg r

omit [FiniteDimensional ℝ V] in
/-- Cyclic sectional evaluation preserves subtraction. -/
@[simp] theorem sectionalFinThree_sub (r s : FourTensor V)
    (e : OrthonormalBasis (Fin 3) ℝ V) (i : Fin 3) :
    (r - s).sectionalFinThree e i = r.sectionalFinThree e i - s.sectionalFinThree e i :=
  (sectionalFinThreeCLM e i).map_sub r s

omit [FiniteDimensional ℝ V] in
/-- Cyclic sectional evaluation commutes with real scalar multiplication. -/
@[simp] theorem sectionalFinThree_smul (a : ℝ) (r : FourTensor V)
    (e : OrthonormalBasis (Fin 3) ℝ V) (i : Fin 3) :
    (a • r).sectionalFinThree e i = a * r.sectionalFinThree e i :=
  (sectionalFinThreeCLM e i).map_smul a r

omit [FiniteDimensional ℝ V] in
/-- Evaluate the cyclic coordinate sectional curvature on the two basis vectors. -/
theorem sectionalFinThree_apply (r : FourTensor V) (e : OrthonormalBasis (Fin 3) ℝ V)
    (i : Fin 3) :
    r.sectionalFinThree e i = r ![e (i + 1), e (i + 2), e (i + 1), e (i + 2)] :=
  (rfl)

omit [FiniteDimensional ℝ V] in
/-- The cyclic sectional curvature is continuous along a continuous family of tensors. -/
theorem continuousOn_sectionalFinThree {X : Type*} [TopologicalSpace X] {s : Set X}
    {R : X → FourTensor V} (hR : ContinuousOn R s)
    (e : OrthonormalBasis (Fin 3) ℝ V) (i : Fin 3) :
    ContinuousOn (fun t ↦ (R t).sectionalFinThree e i) s :=
  (sectionalFinThreeCLM e i).continuous.comp_continuousOn hR

omit [FiniteDimensional ℝ V] in
/-- The within-set derivative of the cyclic sectional curvature evaluates the tensor derivative
on the same coordinate plane. -/
theorem hasDerivWithinAt_sectionalFinThree {R : ℝ → FourTensor V} {R' : FourTensor V}
    {s : Set ℝ} {t : ℝ} (hR : HasDerivWithinAt R R' s t)
    (e : OrthonormalBasis (Fin 3) ℝ V) (i : Fin 3) :
    HasDerivWithinAt (fun q ↦ (R q).sectionalFinThree e i) (R'.sectionalFinThree e i) s t :=
  (sectionalFinThreeCLM e i).hasFDerivAt.comp_hasDerivWithinAt t hR

/-- Each diagonal Ricci entry in an orthonormal basis of dimension three is the sum of
its two incident sectional curvatures. -/
theorem IsAlgebraicCurvature.ricci_apply_self_finThree {r : FourTensor V}
    (hr : IsAlgebraicCurvature r) (e : OrthonormalBasis (Fin 3) ℝ V) (i : Fin 3) :
    ricci r (e i) (e i) = r.sectionalFinThree e (i + 1) + r.sectionalFinThree e (i + 2) := by
  rw [ricci_apply_orthonormalBasis e]
  fin_cases i <;>
    simp [sectionalFinThree_apply, Fin.sum_univ_three, hr.isBivectorSymmetric.self_first,
      hr.swap_first_last (e 1) (e 0) (e 1) (e 0),
      hr.swap_first_last (e 0) (e 2) (e 0) (e 2),
      hr.swap_first_last (e 2) (e 1) (e 2) (e 1), add_comm]

/-- The scalar contraction in a three-dimensional orthonormal basis is twice the sum of
the three cyclic sectional curvatures. -/
theorem IsAlgebraicCurvature.scalar_eq_sectionalFinThree {r : FourTensor V}
    (hr : IsAlgebraicCurvature r) (e : OrthonormalBasis (Fin 3) ℝ V) :
    scalar r = 2 * (r.sectionalFinThree e 0 + r.sectionalFinThree e 1 +
      r.sectionalFinThree e 2) := by
  rw [scalar_apply, LinearMap.BilinMap.metricTrace_eq_sum _ e]
  simp_rw [hr.ricci_apply_self_finThree e]
  have hsum (i : Fin 3) : (∑ j, r.sectionalFinThree e (j + i)) =
      ∑ j, r.sectionalFinThree e j :=
    Equiv.sum_comp (Equiv.addRight i) (r.sectionalFinThree e)
  rw [Finset.sum_add_distrib, hsum 1, hsum 2, ← two_mul, Fin.sum_univ_three]

/-- On an orthonormal plane in dimension three, the two Ricci entries sum to half the scalar
curvature plus the sectional curvature of the plane. -/
theorem IsAlgebraicCurvature.ricci_add_ricci_eq_scalar_div_two_add_sectional
    {r : FourTensor V} (hr : IsAlgebraicCurvature r) (hV : finrank ℝ V = 3)
    {u v : V} (huv : Orthonormal ℝ ![u, v]) :
    ricci r u u + ricci r v v = scalar r / 2 + r ![u, v, u, v] := by
  obtain ⟨e, he⟩ := exists_orthonormalBasis_fin_apply_castLE_eq hV (by decide : 2 ≤ 3) huv
  have he₀ : e 0 = u := he 0
  have he₁ : e 1 = v := he 1
  have h₀ : ricci r u u = r.sectionalFinThree e 1 + r.sectionalFinThree e 2 := by
    rw [← he₀]
    exact hr.ricci_apply_self_finThree e 0
  have h₁ : ricci r v v = r.sectionalFinThree e 2 + r.sectionalFinThree e 0 := by
    rw [← he₁]
    exact hr.ricci_apply_self_finThree e 1
  have ht : r.sectionalFinThree e 2 = r ![u, v, u, v] :=
    (r.sectionalFinThree_apply e 2).trans (by rw [← he₀, ← he₁]; rfl)
  linarith only [h₀, h₁, hr.scalar_eq_sectionalFinThree e, ht]

/-- In a three-dimensional Ricci-diagonal orthonormal basis, the reaction of the sectional
curvature of each coordinate plane is twice its square plus twice the product of the other
two sectional curvatures. -/
theorem IsAlgebraicCurvature.sectionalFinThree_reactionTensor_of_ricci_diagonal
    {r : FourTensor V} (hr : IsAlgebraicCurvature r) (e : OrthonormalBasis (Fin 3) ℝ V)
    (hdiag : ∀ i j : Fin 3, i ≠ j → ricci r (e i) (e j) = 0) (i : Fin 3) :
    (FourTensor.reactionTensor r).sectionalFinThree e i =
      2 * (r.sectionalFinThree e i ^ 2 +
        r.sectionalFinThree e (i + 1) * r.sectionalFinThree e (i + 2)) := by
  have h := hr.reactionTensor.isBivectorSymmetric
    |>.inner_curvatureEndomorphism_ιMulti_two_add_one_add_two e i i
  rw [hr.reactionTensor.isBivectorSymmetric.inner_curvatureEndomorphism_ιMulti,
    e.inner_eq_ite, ite_eq_left rfl, mul_one,
    hr.scalar_reactionTensor_of_ricci_diagonal e hdiag, mul_div_cancel_left₀ _ two_ne_zero,
    hr.ricci_reactionTensor_of_ricci_diagonal e hdiag] at h
  simp_rw [hr.ricci_apply_self_finThree e] at h
  rw [sectionalFinThree_apply, h]
  fin_cases i <;>
    simp [sectionalFinThree_apply, Fin.sum_univ_three, hr.isBivectorSymmetric.self_first,
      hr.swap_first_last (e 1) (e 0) (e 1) (e 0),
      hr.swap_first_last (e 0) (e 2) (e 0) (e 2),
      hr.swap_first_last (e 2) (e 1) (e 2) (e 1)] <;> ring

private theorem mixed_sectional_eq_zero_of_ricci_diagonal {r : FourTensor V}
    (hr : IsAlgebraicCurvature r) (e : OrthonormalBasis (Fin 3) ℝ V)
    (hdiag : ∀ i j : Fin 3, i ≠ j → ricci r (e i) (e j) = 0)
    (p i j : Fin 3) (hij : i ≠ j) : r ![e p, e i, e p, e j] = 0 := by
  rcases eq_or_ne p i with rfl | hpi
  · exact hr.isBivectorSymmetric.self_first _ _ _
  rcases eq_or_ne p j with rfl | hpj
  · exact hr.isBivectorSymmetric.self_last _ _ _
  have hcross (i j : Fin 3) (hij : i ≠ j) :
      r ![e (i + 1), e (i + 2), e (j + 1), e (j + 2)] = 0 := by
    have h := hr.isBivectorSymmetric.inner_curvatureEndomorphism_ιMulti_two_add_one_add_two e i j
    rw [hr.isBivectorSymmetric.inner_curvatureEndomorphism_ιMulti, e.inner_eq_ite,
      ite_eq_right hij, hdiag i j hij, mul_zero, sub_zero] at h
    exact h
  -- For distinct indices exactly one of the two pairs reverses its cyclic orientation.
  have halign : r ![e p, e i, e p, e j] =
      -r ![e (j + 1), e (j + 2), e (i + 1), e (i + 2)] := by
    fin_cases p <;> fin_cases i <;> fin_cases j <;>
      first
      | exact (hpi rfl).elim
      | exact (hpj rfl).elim
      | exact (hij rfl).elim
      | exact hr.antisymm_first ..
      | exact hr.antisymm_last ..
  rw [halign, hcross j i hij.symm, neg_zero]

/-- A diagonal Ricci contraction in a three-dimensional orthonormal basis remains diagonal
under the reaction polynomial. -/
theorem IsAlgebraicCurvature.ricci_reactionTensor_apply_eq_zero_of_ricci_diagonal_finThree
    {r : FourTensor V} (hr : IsAlgebraicCurvature r) (e : OrthonormalBasis (Fin 3) ℝ V)
    (hdiag : ∀ i j : Fin 3, i ≠ j → ricci r (e i) (e j) = 0)
    (i j : Fin 3) (hij : i ≠ j) :
    ricci (FourTensor.reactionTensor r) (e i) (e j) = 0 := by
  rw [hr.ricci_reactionTensor_of_ricci_diagonal e hdiag]
  simp only [mixed_sectional_eq_zero_of_ricci_diagonal hr e hdiag _ i j hij,
    mul_zero, Finset.sum_const_zero]

end TauCeti.FourTensor
