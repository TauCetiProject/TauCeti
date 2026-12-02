/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Examples.Dynamics.HyperbolicSet.Linear
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.Basic

/-!
# The splitting of the hyperbolic fixed point of `diag(2, 1/2)`

For the linear map `f = diag(2, 1/2)` of `ℝ²`, the fixed point `0` is a hyperbolic set
(`TauCeti.Examples.isHyperbolicSet_diag_two_half`). Its splitting is determined by the dynamics:
for every hyperbolic splitting of `{0}`, `E^s` is exactly the second axis and `E^u` exactly the
first (`TauCeti.Examples.stable_diag_two_half`, `TauCeti.Examples.unstable_diag_two_half`). Along
the first axis `(1, 0)` grows like `2ⁿ`, along the second `(0, 1)` decays like `2⁻ⁿ`, and the
diagonal vector `(1, 1)` has unbounded forward orbit and lies in neither subspace
(`TauCeti.Examples.not_bddAbove_norm_iterate_diag_two_half_one_one`,
`TauCeti.Examples.one_one_notMem_stable_diag_two_half`).
-/

public section

noncomputable section

open Bundle Filter Function Set
open scoped Manifold Topology

namespace TauCeti.Examples

/-- The linear map `diag(2, 1/2)` of `ℝ²`. -/
abbrev diagTwoHalf : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  diagCLE ![2, 1 / 2] two_half_ne_zero

/-- The norm of the derivative of an iterate of a linear map of `ℝ²`, on a tangent vector, is
the norm of the iterate. -/
private theorem norm_mfderiv_iterate_apply
    (A : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2)) (n : ℕ)
    (x : EuclideanSpace ℝ (Fin 2)) (v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x) :
    ‖mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (⇑A)^[n] x v‖ =
      ‖(⇑A)^[n] v‖ := by
  rw [← ContinuousLinearEquiv.coe_coe, norm_tangentSpace_vectorSpace,
    NormedSpace.fromTangentSpace_apply, ContinuousLinearMap.mfderiv_iterate_apply]

private theorem norm_mfderiv_iterate_diag (n : ℕ) (x : EuclideanSpace ℝ (Fin 2))
    (v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x) :
    ‖mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      (⇑(diagTwoHalf.toContDiffDiffeomorph 1))^[n] x v‖ = ‖(⇑diagTwoHalf)^[n] v‖ := by
  rw [ContinuousLinearEquiv.coe_toContDiffDiffeomorph]
  exact norm_mfderiv_iterate_apply _ n x v

private theorem norm_mfderiv_iterate_diag_symm (n : ℕ) (x : EuclideanSpace ℝ (Fin 2))
    (v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x) :
    ‖mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      (⇑(diagTwoHalf.toContDiffDiffeomorph 1).symm)^[n] x v‖ = ‖(⇑diagTwoHalf.symm)^[n] v‖ := by
  rw [ContinuousLinearEquiv.coe_toContDiffDiffeomorph_symm]
  exact norm_mfderiv_iterate_apply _ n x v

/-- A vector whose coordinate `i` is multiplied by `c ^ n` with `1 < c` along an orbit has a
bounded orbit only if that coordinate vanishes. -/
private theorem coord_eq_zero_of_bounded {u : ℕ → EuclideanSpace ℝ (Fin 2)} {i : Fin 2} {c a : ℝ}
    (hc : 1 < c) (hu : ∀ n, u n i = c ^ n * a) {B : ℝ} (hB : ∀ n, ‖u n‖ ≤ B) : a = 0 := by
  by_contra ha
  have hpos : 0 < |a| := abs_pos.2 ha
  obtain ⟨n, hn⟩ := ((tendsto_pow_atTop_atTop_of_one_lt hc).atTop_mul_const hpos).eventually
    (eventually_gt_atTop B) |>.exists
  have h := (PiLp.norm_apply_le (u n) i).trans (hB n)
  rw [hu n, Real.norm_eq_abs, abs_mul, abs_of_pos (pow_pos (zero_lt_one.trans hc) n)] at h
  linarith

/-- The forward orbit of `w` under `diag(2, 1/2)` is bounded exactly when `w` lies on the second
axis. -/
private theorem bddAbove_iterate_diag_iff (w : EuclideanSpace ℝ (Fin 2)) :
    (∃ B : ℝ, ∀ n : ℕ, ‖(⇑diagTwoHalf)^[n] w‖ ≤ B) ↔ w 0 = 0 := by
  constructor
  · rintro ⟨B, hB⟩
    exact coord_eq_zero_of_bounded (u := fun n ↦ (⇑diagTwoHalf)^[n] w) (i := 0) one_lt_two
      (fun n ↦ by simp [diagTwoHalf]) hB
  · intro hw
    refine ⟨‖w‖, fun n ↦ ?_⟩
    have : (⇑diagTwoHalf)^[n] w = (1 / 2 : ℝ) ^ n • w := by
      ext i
      fin_cases i <;> simp [diagTwoHalf, hw]
    rw [this, norm_smul]
    exact mul_le_of_le_one_left (norm_nonneg _)
      (by rw [norm_pow]; exact pow_le_one₀ (by positivity) (by norm_num))

/-- The backward orbit of `w` under `diag(2, 1/2)` is bounded exactly when `w` lies on the first
axis. -/
private theorem bddAbove_iterate_diag_symm_iff (w : EuclideanSpace ℝ (Fin 2)) :
    (∃ B : ℝ, ∀ n : ℕ, ‖(⇑diagTwoHalf.symm)^[n] w‖ ≤ B) ↔ w 1 = 0 := by
  constructor
  · rintro ⟨B, hB⟩
    exact coord_eq_zero_of_bounded (u := fun n ↦ (⇑diagTwoHalf.symm)^[n] w) (i := 1) one_lt_two
      (fun n ↦ by simp [diagTwoHalf]) hB
  · intro hw
    refine ⟨‖w‖, fun n ↦ ?_⟩
    have : (⇑diagTwoHalf.symm)^[n] w = (1 / 2 : ℝ) ^ n • w := by
      ext i
      fin_cases i <;> simp [diagTwoHalf, hw]
    rw [this, norm_smul]
    exact mul_le_of_le_one_left (norm_nonneg _)
      (by rw [norm_pow]; exact pow_le_one₀ (by positivity) (by norm_num))

variable (S : HyperbolicSplitting 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
  (diagTwoHalf.toContDiffDiffeomorph 1) {0}) (x : ({0} : Set (EuclideanSpace ℝ (Fin 2))))

/-- **The stable subspace of `diag(2, 1/2)` is the second axis**, for every hyperbolic splitting
of the fixed point `0`. -/
theorem stable_diag_two_half : S.stable x = axisKer 0 := by
  ext v
  refine (S.mem_stable_iff_exists_bound_norm_mfderiv_iterate x v).trans ?_
  simp only [norm_mfderiv_iterate_diag]
  exact (bddAbove_iterate_diag_iff v).trans (mem_axisKer (x := (v : EuclideanSpace ℝ (Fin 2)))).symm

/-- **The unstable subspace of `diag(2, 1/2)` is the first axis**, for every hyperbolic splitting
of the fixed point `0`. -/
theorem unstable_diag_two_half : S.unstable x = axisKer 1 := by
  ext v
  refine (S.mem_unstable_iff_exists_bound_norm_mfderiv_iterate (by simp [MapsTo]) x v).trans ?_
  simp only [norm_mfderiv_iterate_diag_symm]
  exact (bddAbove_iterate_diag_symm_iff v).trans
    (mem_axisKer (x := (v : EuclideanSpace ℝ (Fin 2)))).symm

/-- The diagonal vector `(1, 1)` of `ℝ²`. -/
abbrev oneOne : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1

/-- **The diagonal vector has unbounded forward orbit** under `diag(2, 1/2)`. -/
theorem not_bddAbove_norm_iterate_diag_two_half_one_one :
    ¬ BddAbove (range fun n : ℕ ↦ ‖(⇑diagTwoHalf)^[n] oneOne‖) := by
  rintro ⟨B, hB⟩
  have := coord_eq_zero_of_bounded (u := fun n ↦ (⇑diagTwoHalf)^[n] oneOne) (i := 0) (c := 2)
    (a := 1) one_lt_two (fun n ↦ by simp) fun n ↦ hB (mem_range_self n)
  norm_num at this

/-- **The diagonal vector lies in neither subspace** of a hyperbolic splitting of
`diag(2, 1/2)` at `0`. -/
theorem one_one_notMem_stable_diag_two_half :
    oneOne ∉ S.stable x ∧ oneOne ∉ S.unstable x := by
  rw [stable_diag_two_half, unstable_diag_two_half]
  exact ⟨fun h ↦ by simpa using (mem_axisKer (x := oneOne)).1 h,
    fun h ↦ by simpa using (mem_axisKer (x := oneOne)).1 h⟩

end TauCeti.Examples
