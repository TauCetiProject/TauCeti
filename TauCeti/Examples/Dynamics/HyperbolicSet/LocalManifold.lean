/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.HyperbolicSet.LocalManifold.Existence
public import TauCeti.Examples.Dynamics.HyperbolicSet.Linear.Basic
import Mathlib.Analysis.Real.Sqrt

/-!
# Local stable manifolds of linear hyperbolic fixed points

The fixed point `0` of a linear automorphism without complex eigenvalues of modulus one has families
of local stable and local unstable manifolds, by the general theorem for hyperbolic sets
`TauCeti.IsHyperbolicSet.exists_isLocalStableManifoldFamily`. The plaques of such a family are
compared with the local stable sets `W_ε(0) = {y | |fⁿ y| ≤ ε for all n ≥ 0}` only up to a constant
`K` in the radius. Two maps of the Euclidean plane illustrate this comparison.

* For `diag(2, 1/2)` the local stable set of `0` of radius `ε` is the segment of length `2 ε` of the
  second axis (`TauCeti.Examples.localStableSet_diag_two_half`), and the plaques of every family of
  local stable manifolds are neighbourhoods of `0` in this axis
  (`TauCeti.Examples.localPlaque_diag_two_half_subset`,
  `TauCeti.Examples.subset_localPlaque_diag_two_half`).
* For the Jordan block `B (x, y) = (x / 2 + y, y / 2)` the vector `v = (1, √7 - 2)` has
  `|B v| = |v|`. For `ε ≥ 0` the local stable set of `0` of radius `ε |v|` contains `ε v`
  (`TauCeti.Examples.smul_wedgeVertex_mem_localStableSet_jordanHalf`) and lies in a wedge of angle
  less than `π` with vertex `ε v`, the intersection of two half-planes whose boundary lines pass
  through `ε v` (`TauCeti.Examples.localStableSet_jordanHalf_subset_wedge`) and are different
  (`TauCeti.Examples.linearIndependent_wedgeVertex_wedgeNormal`).

  The point of this example is that a local stable set can have a corner, here at `ε v` for `ε > 0`,
  whereas plaques are images of closed balls under `C¹` embeddings. This is why plaques are only
  compared with local stable sets up to the constant `K`. Only the wedge is proved here. That it
  gives a corner also uses that the local stable set is a neighbourhood of `0`, which is not proved
  in this file, and neither is the fact that `{0}` is a hyperbolic set of `B` with stable subspace
  the whole plane.
-/

public section

open Function Set
open scoped InnerProductSpace Manifold NNReal

namespace TauCeti

/-- A linear automorphism of a Euclidean space without complex eigenvalues of modulus one has local
stable and local unstable manifolds at the fixed point `0`. -/
example {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (A : F ≃L[ℝ] F) (hA : ∀ z ∈ (A : F →ₗ[ℝ] F).charpoly.aroots ℂ, ‖z‖ ≠ 1) :
    ∃ (S : HyperbolicSplitting 𝓘(ℝ, F) (A.toContDiffDiffeomorph 1) {0})
      (g : Bundle.ContinuousRiemannianMetric F (TangentSpace 𝓘(ℝ, F) : F → Type _)) (r₀ : ℝ)
      (K C lam : ℝ≥0) (φs : ∀ x : ({0} : Set F), S.stable x → F)
      (φu : ∀ x : ({0} : Set F), S.unstable x → F),
      IsLocalStableManifoldFamily g.toRiemannianMetric S.mapsTo S.stable r₀ K C lam φs ∧
        IsLocalStableManifoldFamily g.toRiemannianMetric
          ((A.isHyperbolicSet_singleton_zero_iff).2 hA).mapsTo_symm S.unstable r₀ K C lam φu :=
  ((A.isHyperbolicSet_singleton_zero_iff).2 hA).exists_isLocalStableManifoldFamily

namespace Examples

/-! ### The diagonal matrix `diag(2, 1/2)` -/

/-- For `diag(2, 1/2)` on `ℝ²` the local stable set of `0` of radius `ε` is the segment
`{0} × [-ε, ε]` of the second axis. -/
theorem localStableSet_diag_two_half (ε : ℝ) :
    localStableSet (diagCLE ![2, 1 / 2] two_half_ne_zero) 0 ε = {x | x 0 = 0 ∧ |x 1| ≤ ε} := by
  ext x
  have h0 (n : ℕ) : (⇑(diagCLE ![2, 1 / 2] two_half_ne_zero))^[n] 0 = 0 :=
    iterate_fixed (map_zero _) n
  simp only [mem_localStableSet_iff, h0, dist_zero_left, mem_ofPred_eq]
  constructor
  · intro h
    exact ⟨(exists_bound_norm_iterate_diagCLE_iff _ two_half_ne_zero zero_ne_one (by simp)
      (by norm_num [abs_of_pos]) x).1 ⟨ε, h⟩, (PiLp.norm_apply_le x 1).trans (h 0)⟩
  · rintro ⟨hx, hε⟩ n
    have hnorm : ‖x‖ = |x 1| := by simp [EuclideanSpace.norm_eq, hx, Real.sqrt_sq_eq_abs]
    rw [iterate_diagCLE_eq_smul _ _ zero_ne_one hx, norm_smul, hnorm, norm_pow]
    exact (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ (norm_nonneg _) (by norm_num))).trans
      hε

section Plaque

variable {g : Bundle.RiemannianMetric
    (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) → Type _)}
  {r₀ r : ℝ} {K C lam : ℝ≥0}
  {φ : ∀ x : ({0} : Set (EuclideanSpace ℝ (Fin 2))),
    diagTwoHalfSplitting.stable x → EuclideanSpace ℝ (Fin 2)}

/-- The plaques at `0` of a family of local stable manifolds of `diag(2, 1/2)` lie in the second
axis. -/
theorem localPlaque_diag_two_half_subset
    (h : IsLocalStableManifoldFamily g diagTwoHalfSplitting.mapsTo diagTwoHalfSplitting.stable r₀ K
      C lam φ) (hr : r ≤ r₀) :
    localPlaque g φ ⟨0, rfl⟩ r ⊆ {x | x 0 = 0 ∧ |x 1| ≤ K * r} := by
  have h' := h.localPlaque_subset_localStableSet ⟨0, rfl⟩ hr
  rwa [ContinuousLinearEquiv.coe_toContDiffDiffeomorph, localStableSet_diag_two_half] at h'

/-- The plaques at `0` of a family of local stable manifolds of `diag(2, 1/2)` are neighbourhoods of
`0` in the second axis. -/
theorem subset_localPlaque_diag_two_half
    (h : IsLocalStableManifoldFamily g diagTwoHalfSplitting.mapsTo diagTwoHalfSplitting.stable r₀ K
      C lam φ) (hr₀ : 0 < r) (hr : r ≤ r₀) :
    {x | x 0 = 0 ∧ |x 1| ≤ r / K} ⊆ localPlaque g φ ⟨0, rfl⟩ r := by
  have h' := h.localStableSet_subset_localPlaque ⟨0, rfl⟩ hr₀ hr
  rwa [ContinuousLinearEquiv.coe_toContDiffDiffeomorph, localStableSet_diag_two_half] at h'

end Plaque

/-! ### A Jordan block -/

noncomputable section

/-- The Jordan block `(x, y) ↦ (x / 2 + y, y / 2)` of `ℝ²`, with eigenvalue `1/2`, as a continuous
linear automorphism. -/
def jordanHalf : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun x := !₂[x 0 / 2 + x 1, x 1 / 2]
      invFun x := !₂[2 * x 0 - 4 * x 1, 2 * x 1]
      map_add' x y := by ext i; fin_cases i <;> simp <;> ring
      map_smul' c x := by ext i; fin_cases i <;> simp <;> ring
      left_inv x := by ext i; fin_cases i <;> simp <;> ring
      right_inv x := by ext i; (fin_cases i <;> simp); ring }

@[simp]
theorem jordanHalf_apply_zero (x : EuclideanSpace ℝ (Fin 2)) : jordanHalf x 0 = x 0 / 2 + x 1 := by
  simp [jordanHalf]

@[simp]
theorem jordanHalf_apply_one (x : EuclideanSpace ℝ (Fin 2)) : jordanHalf x 1 = x 1 / 2 := by
  simp [jordanHalf]

@[simp]
theorem jordanHalf_symm_apply_zero (x : EuclideanSpace ℝ (Fin 2)) :
    jordanHalf.symm x 0 = 2 * x 0 - 4 * x 1 := by
  simp [jordanHalf]

@[simp]
theorem jordanHalf_symm_apply_one (x : EuclideanSpace ℝ (Fin 2)) :
    jordanHalf.symm x 1 = 2 * x 1 := by
  simp [jordanHalf]

theorem iterate_jordanHalf (n : ℕ) (x : EuclideanSpace ℝ (Fin 2)) :
    (⇑jordanHalf)^[n] x = (1 / 2 : ℝ) ^ n • !₂[x 0 + 2 * n * x 1, x 1] := by
  induction n with
  | zero => ext i; fin_cases i <;> simp
  | succ n ih =>
    rw [iterate_succ_apply', ih]
    ext i
    fin_cases i <;> simp <;> ring

/-- The vector `(1, √7 - 2)`, which the Jordan block maps to a vector of the same norm. Its multiple
by `ε` is the vertex of the wedge in `localStableSet_jordanHalf_subset_wedge`. -/
def wedgeVertex : EuclideanSpace ℝ (Fin 2) :=
  !₂[1, √7 - 2]

@[simp]
theorem wedgeVertex_apply_zero : wedgeVertex 0 = 1 := by
  simp [wedgeVertex]

@[simp]
theorem wedgeVertex_apply_one : wedgeVertex 1 = √7 - 2 := by
  simp [wedgeVertex]

/-- The normal `Bᵀ B v` at `v = (1, √7 - 2)` of the ellipse `|B x| = |B v|`, where `B` is the Jordan
block. -/
def wedgeNormal : EuclideanSpace ℝ (Fin 2) :=
  !₂[(√7 - 2) / 2 + 1 / 4, 5 / 4 * (√7 - 2) + 1 / 2]

@[simp]
theorem wedgeNormal_apply_zero : wedgeNormal 0 = (√7 - 2) / 2 + 1 / 4 := by
  simp [wedgeNormal]

@[simp]
theorem wedgeNormal_apply_one : wedgeNormal 1 = 5 / 4 * (√7 - 2) + 1 / 2 := by
  simp [wedgeNormal]

private theorem sq_sqrt_seven_sub_two : (√7 - 2) ^ 2 = 3 - 4 * (√7 - 2) := by
  have := Real.sq_sqrt (show (0 : ℝ) ≤ 7 by norm_num)
  linarith

private theorem sqrt_seven_sub_two_mem : √7 - 2 ∈ Ioo (3 / 5 : ℝ) (7 / 10) := by
  constructor
  · linarith [(Real.lt_sqrt (by norm_num)).2 (show (13 / 5 : ℝ) ^ 2 < 7 by norm_num)]
  · linarith [(Real.sqrt_lt' (by norm_num)).2 (show (7 : ℝ) < (27 / 10) ^ 2 by norm_num)]

theorem inner_wedgeNormal (y : EuclideanSpace ℝ (Fin 2)) :
    ⟪wedgeNormal, y⟫_ℝ = ⟪jordanHalf wedgeVertex, jordanHalf y⟫_ℝ := by
  simp [PiLp.inner_apply, Fin.sum_univ_two]
  ring

private theorem norm_sq_wedgeVertex : ‖wedgeVertex‖ ^ 2 = 1 + (√7 - 2) ^ 2 := by
  simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]

/-- The Jordan block preserves the norm of `(1, √7 - 2)`. -/
theorem norm_jordanHalf_wedgeVertex : ‖jordanHalf wedgeVertex‖ = ‖wedgeVertex‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_wedgeVertex]
  simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  linarith [sq_sqrt_seven_sub_two]

/-- The iterates of the Jordan block do not increase the norm of `(1, √7 - 2)`. -/
theorem norm_iterate_jordanHalf_wedgeVertex_le (n : ℕ) :
    ‖(⇑jordanHalf)^[n] wedgeVertex‖ ≤ ‖wedgeVertex‖ := by
  have hs := sq_sqrt_seven_sub_two
  obtain ⟨hs₁, hs₂⟩ := sqrt_seven_sub_two_mem
  have key : (1 + 2 * n * (√7 - 2)) ^ 2 + (√7 - 2) ^ 2 ≤ 4 ^ n * (1 + (√7 - 2) ^ 2) := by
    generalize √7 - 2 = s at hs hs₁ hs₂
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    induction n, hn using Nat.le_induction with
    | base => norm_num; nlinarith
    | succ n hn ih =>
      have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have h₁ : 0 ≤ (12 * (n : ℝ) ^ 2 - 8 * n - 1) * s ^ 2 :=
        mul_nonneg (by nlinarith) (sq_nonneg s)
      have h₂ : 0 ≤ (n - 1 : ℝ) * s := mul_nonneg (sub_nonneg.2 hn') (by linarith)
      rw [pow_succ (4 : ℝ) n]
      push_cast
      nlinarith
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), iterate_jordanHalf, norm_smul, mul_pow,
    norm_sq_wedgeVertex, norm_pow, ← pow_mul, mul_comm n 2, pow_mul]
  have h4 : ‖(1 / 2 : ℝ)‖ ^ 2 = 4⁻¹ := by norm_num
  rw [h4, inv_pow, inv_mul_le_iff₀ (by positivity)]
  simpa [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] using key

/-- For `ε ≥ 0` the point `ε v`, where `v = (1, √7 - 2)`, lies in the local stable set of `0` of
radius `ε |v|` of the Jordan block. -/
theorem smul_wedgeVertex_mem_localStableSet_jordanHalf {ε : ℝ} (hε : 0 ≤ ε) :
    ε • wedgeVertex ∈ localStableSet jordanHalf 0 (ε * ‖wedgeVertex‖) := by
  refine mem_localStableSet_iff.2 fun n ↦ ?_
  have hsmul : (⇑jordanHalf)^[n] (ε • wedgeVertex) = ε • (⇑jordanHalf)^[n] wedgeVertex :=
    ((Semiconj.iterate_right (f := (ε • ·)) (fun y ↦ (map_smul jordanHalf ε y).symm) n) _).symm
  rw [iterate_fixed (map_zero jordanHalf) n, dist_zero_left, hsmul, norm_smul,
    Real.norm_of_nonneg hε]
  exact mul_le_mul_of_nonneg_left (norm_iterate_jordanHalf_wedgeVertex_le n) hε

/-- **The local stable set of a Jordan block lies in a wedge.** Let `B` be the Jordan block with
eigenvalue `1/2`, `v = (1, √7 - 2)` and `w = Bᵀ B v`. The local stable set of `0` of radius `ε |v|`
lies in the two half-planes `⟪v, y⟫ ≤ ⟪v, ε v⟫` and `⟪w, y⟫ ≤ ⟪w, ε v⟫`. Their normals `v` and `w`
are linearly independent (`linearIndependent_wedgeVertex_wedgeNormal`), and for `ε ≥ 0` the point
`ε v` on both boundary lines lies in the set (`smul_wedgeVertex_mem_localStableSet_jordanHalf`). -/
theorem localStableSet_jordanHalf_subset_wedge (ε : ℝ) :
    localStableSet jordanHalf 0 (ε * ‖wedgeVertex‖) ⊆
      {y | ⟪wedgeVertex, y⟫_ℝ ≤ ⟪wedgeVertex, ε • wedgeVertex⟫_ℝ ∧
        ⟪wedgeNormal, y⟫_ℝ ≤ ⟪wedgeNormal, ε • wedgeVertex⟫_ℝ} := by
  refine fun y hy ↦ ⟨?_, ?_⟩
  · have h := mem_localStableSet_iff.1 hy 0
    rw [iterate_zero_apply, iterate_zero_apply, dist_zero_left] at h
    rw [real_inner_smul_right, real_inner_self_eq_norm_mul_norm]
    calc _ ≤ ‖wedgeVertex‖ * ‖y‖ := real_inner_le_norm _ _
      _ ≤ ‖wedgeVertex‖ * (ε * ‖wedgeVertex‖) := by gcongr
      _ = _ := by ring
  · have h := mem_localStableSet_iff.1 hy 1
    rw [iterate_one, map_zero, dist_zero_left] at h
    rw [real_inner_smul_right, inner_wedgeNormal, inner_wedgeNormal,
      real_inner_self_eq_norm_mul_norm, norm_jordanHalf_wedgeVertex]
    calc _ ≤ ‖jordanHalf wedgeVertex‖ * ‖jordanHalf y‖ := real_inner_le_norm _ _
      _ ≤ ‖wedgeVertex‖ * (ε * ‖wedgeVertex‖) := by
        rw [norm_jordanHalf_wedgeVertex]
        gcongr
      _ = _ := by ring

/-- The normals `v = (1, √7 - 2)` and `Bᵀ B v` of the two half-planes in
`localStableSet_jordanHalf_subset_wedge` are linearly independent, so the boundary lines are
different. -/
theorem linearIndependent_wedgeVertex_wedgeNormal :
    LinearIndependent ℝ ![wedgeVertex, wedgeNormal] := by
  rw [LinearIndependent.pair_iff]
  intro a b hab
  have h₀ := congrArg (· 0) hab
  have h₁ := congrArg (· 1) hab
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply,
    wedgeVertex_apply_zero, wedgeVertex_apply_one, wedgeNormal_apply_zero,
    wedgeNormal_apply_one, mul_one] at h₀ h₁
  have hs := sq_sqrt_seven_sub_two
  obtain ⟨hs₁, -⟩ := sqrt_seven_sub_two_mem
  generalize √7 - 2 = s at *
  have hb : b * (3 * s - 1) = 0 := by linear_combination h₁ - s * h₀ + b / 2 * hs
  have hb0 : b = 0 := (mul_eq_zero.1 hb).resolve_right (by linarith)
  subst hb0
  exact ⟨by simpa using h₀, rfl⟩

end

end Examples

end TauCeti
