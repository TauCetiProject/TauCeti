/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.ContinuousMap
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.UnitInterval
public import TauCeti.Analysis.Normed.Module.Predual.Basic

/-!
# Continuous functions on the unit interval have no predual

The space of continuous complex functions on `[0, 1]` is not isometrically isomorphic to the dual
of a Banach space (`TauCeti.not_exists_isPredual_continuousMap_unitInterval`), so it is not a
W⋆-algebra (`TauCeti.not_wStarAlgebra_continuousMap_unitInterval`).

With a predual, closed balls would be weak-* compact. The functions between the increasing sequence
`leftRamp n`, with supremum the indicator function of `[0, 1/2)`, and the decreasing sequence
`rightRamp n`, with infimum the indicator function of `[0, 1/2]`, form an intersection of closed
balls of radius `1/2` with the finite intersection property. A common point would be a continuous
function equal to `1` on `[0, 1/2)` and to `0` on `(1/2, 1]`.

## References

* S. Sakai, *C*-algebras and W*-algebras*, Springer, 1971.
-/

public section

noncomputable section

open Metric Topology unitInterval

namespace TauCeti

/-- The piecewise linear function that is `0` from `1/2` on and has slope `-n` or `0` before. -/
private def leftRamp (n : ℕ) (x : I) : ℝ := max 0 (min 1 (n * (1 / 2 - x)))

/-- The piecewise linear function that is `1` up to `1/2` and has slope `-n` or `0` after. -/
private def rightRamp (n : ℕ) (x : I) : ℝ := max 0 (min 1 (1 - n * (x - 1 / 2)))

private theorem continuous_leftRamp (n : ℕ) : Continuous (leftRamp n) := by
  unfold leftRamp; fun_prop

private theorem continuous_rightRamp (n : ℕ) : Continuous (rightRamp n) := by
  unfold rightRamp; fun_prop

private theorem leftRamp_nonneg (n : ℕ) (x : I) : 0 ≤ leftRamp n x := le_max_left _ _

private theorem rightRamp_nonneg (n : ℕ) (x : I) : 0 ≤ rightRamp n x := le_max_left _ _

private theorem leftRamp_le_one (n : ℕ) (x : I) : leftRamp n x ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

private theorem rightRamp_le_one (n : ℕ) (x : I) : rightRamp n x ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

private theorem leftRamp_eq_zero (n : ℕ) {x : I} (hx : 1 / 2 ≤ (x : ℝ)) : leftRamp n x = 0 :=
  max_eq_left ((min_le_right _ _).trans
    (mul_nonpos_of_nonneg_of_nonpos n.cast_nonneg (by linarith)))

private theorem rightRamp_eq_one (n : ℕ) {x : I} (hx : (x : ℝ) ≤ 1 / 2) : rightRamp n x = 1 := by
  have : (n : ℝ) * (x - 1 / 2) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos n.cast_nonneg (by linarith)
  rw [rightRamp, min_eq_left (by linarith), max_eq_right zero_le_one]

private theorem leftRamp_mono {m n : ℕ} (h : m ≤ n) (x : I) : leftRamp m x ≤ leftRamp n x := by
  rcases le_total (x : ℝ) (1 / 2) with hx | hx
  · have : (0 : ℝ) ≤ 1 / 2 - x := by linarith
    unfold leftRamp; gcongr
  · rw [leftRamp_eq_zero m hx]; exact leftRamp_nonneg n x

private theorem leftRamp_le_rightRamp (m n : ℕ) (x : I) : leftRamp m x ≤ rightRamp n x := by
  rcases le_total (x : ℝ) (1 / 2) with hx | hx
  · rw [rightRamp_eq_one n hx]; exact leftRamp_le_one m x
  · rw [leftRamp_eq_zero m hx]; exact rightRamp_nonneg n x

private theorem exists_leftRamp_eq_one {x : I} (hx : (x : ℝ) < 1 / 2) : ∃ n, leftRamp n x = 1 := by
  obtain ⟨n, hn⟩ := exists_nat_ge (1 / (1 / 2 - x : ℝ))
  have : (1 : ℝ) ≤ n * (1 / 2 - x) := by rwa [div_le_iff₀ (by linarith)] at hn
  exact ⟨n, by rw [leftRamp, min_eq_left this, max_eq_right zero_le_one]⟩

private theorem exists_rightRamp_eq_zero {x : I} (hx : 1 / 2 < (x : ℝ)) :
    ∃ n, rightRamp n x = 0 := by
  obtain ⟨n, hn⟩ := exists_nat_ge (1 / (x - 1 / 2 : ℝ))
  rw [div_le_iff₀ (by linarith)] at hn
  exact ⟨n, max_eq_left ((min_le_right _ _).trans (by linarith))⟩

/-- Two closed discs of radius `1/2` with centres at distance `1` meet in one point. -/
private theorem eq_of_norm_sub_le_half {z : ℂ} {t : ℝ} (h₁ : ‖z - ((t + 1 / 2 : ℝ) : ℂ)‖ ≤ 1 / 2)
    (h₂ : ‖z - ((t - 1 / 2 : ℝ) : ℂ)‖ ≤ 1 / 2) : z = t := by
  rw [← sq_le_sq₀ (norm_nonneg _) (by norm_num), ← Complex.normSq_eq_norm_sq,
    Complex.normSq_apply] at h₁ h₂
  simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im] at h₁ h₂
  apply Complex.ext
  · simp only [Complex.ofReal_re]; nlinarith [sq_nonneg (z.re - t), sq_nonneg z.im]
  · simp only [Complex.ofReal_im]; nlinarith [sq_nonneg (z.re - t), sq_nonneg z.im]

/-- The centres of the balls: `leftRamp n + 1/2` and `rightRamp n - 1/2`. -/
private def rampCentre : ℕ ⊕ ℕ → C(I, ℂ) :=
  Sum.elim
    (fun n ↦ ⟨fun x ↦ ((leftRamp n x + 1 / 2 : ℝ) : ℂ), by
      have := continuous_leftRamp n; fun_prop⟩)
    fun n ↦ ⟨fun x ↦ ((rightRamp n x - 1 / 2 : ℝ) : ℂ), by
      have := continuous_rightRamp n; fun_prop⟩

private theorem mem_closedBall_rampCentre {f : C(I, ℂ)} {i : ℕ ⊕ ℕ} :
    f ∈ closedBall (rampCentre i) (1 / 2) ↔ ∀ x, ‖f x - rampCentre i x‖ ≤ 1 / 2 := by
  rw [mem_closedBall, ContinuousMap.dist_le (by norm_num)]
  simp [dist_eq_norm]

/-- Finitely many of the balls contain a common function, namely `leftRamp N` for `N` large. -/
private theorem nonempty_iInter_closedBall_rampCentre (s : Finset (ℕ ⊕ ℕ)) :
    (⋂ i ∈ s, closedBall (rampCentre i) (1 / 2)).Nonempty := by
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ n, Sum.inl n ∈ s → n ≤ N :=
    ⟨s.sup (Sum.elim id fun _ ↦ 0), fun n hn ↦ Finset.le_sup (f := Sum.elim id fun _ ↦ 0) hn⟩
  refine ⟨⟨fun x ↦ (leftRamp N x : ℂ), by have := continuous_leftRamp N; fun_prop⟩,
    Set.mem_iInter₂.2 fun i hi ↦ mem_closedBall_rampCentre.2 fun x ↦ ?_⟩
  have h₀ := leftRamp_nonneg N x
  have h₁ := leftRamp_le_one N x
  rcases i with n | n
  · have h₂ := leftRamp_mono (hN n hi) x
    have h₃ := leftRamp_nonneg n x
    simp only [rampCentre, Sum.elim_inl, ContinuousMap.coe_mk, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  · have h₂ := leftRamp_le_rightRamp N n x
    have h₃ := rightRamp_le_one n x
    simp only [rampCentre, Sum.elim_inr, ContinuousMap.coe_mk, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs, abs_le]
    constructor <;> linarith

/-- No continuous function on `[0, 1]` is `1` before `1/2` and `0` after `1/2`. -/
private theorem not_forall_eq_one_and_eq_zero (f : C(I, ℂ))
    (hl : ∀ x : I, (x : ℝ) < 1 / 2 → f x = 1) (hr : ∀ x : I, 1 / 2 < (x : ℝ) → f x = 0) :
    False := by
  let F : ℝ → ℂ := fun t ↦ f (Set.projIcc 0 1 zero_le_one t)
  have hF : Continuous F := f.continuous.comp continuous_projIcc
  have h₁ : F (1 / 2) = 1 := by
    refine tendsto_nhds_unique (l := 𝓝[<] (1 / 2 : ℝ))
      (hF.tendsto _ |>.mono_left nhdsWithin_le_nhds)
      (tendsto_const_nhds.congr' (f₁ := fun _ ↦ (1 : ℂ)) ?_)
    filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 / 2 by norm_num)] with t ht
    exact (hl _ (by simpa [Set.projIcc_of_mem zero_le_one (x := t) ⟨ht.1.le, by linarith [ht.2]⟩]
      using ht.2)).symm
  have h₀ : F (1 / 2) = 0 := by
    refine tendsto_nhds_unique (l := 𝓝[>] (1 / 2 : ℝ))
      (hF.tendsto _ |>.mono_left nhdsWithin_le_nhds)
      (tendsto_const_nhds.congr' (f₁ := fun _ ↦ (0 : ℂ)) ?_)
    filter_upwards [Ioo_mem_nhdsGT (show (1 / 2 : ℝ) < 1 by norm_num)] with t ht
    exact (hr _ (by simpa [Set.projIcc_of_mem zero_le_one (x := t) ⟨by linarith [ht.1], ht.2.le⟩]
      using ht.1)).symm
  exact one_ne_zero (h₁.symm.trans h₀)

/-- **The space of continuous complex functions on `[0, 1]` has no predual.** -/
theorem not_exists_isPredual_continuousMap_unitInterval :
    ¬ ∃ P : Submodule ℂ (StrongDual ℂ C(I, ℂ)), P.IsPredual := by
  rintro ⟨P, hP⟩
  obtain ⟨f, hf⟩ := hP.nonempty_iInter_closedBall rampCentre (fun _ ↦ 1 / 2)
    nonempty_iInter_closedBall_rampCentre
  have key (m n : ℕ) (x : I) (h : leftRamp m x = rightRamp n x) : f x = (leftRamp m x : ℂ) := by
    refine eq_of_norm_sub_le_half
      (mem_closedBall_rampCentre.1 (Set.mem_iInter.1 hf (.inl m)) x) ?_
    rw [h]
    exact mem_closedBall_rampCentre.1 (Set.mem_iInter.1 hf (.inr n)) x
  refine not_forall_eq_one_and_eq_zero f (fun x hx ↦ ?_) fun x hx ↦ ?_
  · obtain ⟨m, hm⟩ := exists_leftRamp_eq_one hx
    rw [key m 0 x (hm.trans (rightRamp_eq_one 0 hx.le).symm), hm, Complex.ofReal_one]
  · obtain ⟨n, hn⟩ := exists_rightRamp_eq_zero hx
    rw [key 0 n x ((leftRamp_eq_zero 0 hx.le).trans hn.symm), leftRamp_eq_zero 0 hx.le,
      Complex.ofReal_zero]

/-- The C⋆-algebra of continuous complex functions on `[0, 1]` is not a W⋆-algebra. -/
theorem not_wStarAlgebra_continuousMap_unitInterval : ¬ WStarAlgebra C(I, ℂ) := fun _ ↦
  not_exists_isPredual_continuousMap_unitInterval (WStarAlgebra.exists_isPredual _)

end TauCeti
