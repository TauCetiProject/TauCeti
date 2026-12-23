/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Seminorm.Norm
public import Mathlib.Analysis.Normed.Operator.Basic
import TauCeti.Analysis.Normed.Module.Seminorm.Comparison

/-!
# The operator norm of a linear map for two given seminorms

For seminorms `ν` and `ν'` on vector spaces `V` and `W` over a normed field, and a linear map
`A : V → W`, `ν.opNorm ν' A` is the least constant `c ≥ 0` with `ν' (A v) ≤ c * ν v` for all `v`.
The seminorms are arguments, not instances, so that
one linear map can be measured with varying norms, as is the differential of a map between
manifolds with the norms of the tangent spaces at `x` and at `f x`. As for
`ContinuousLinearMap.opNorm`, it is an infimum, and it is `0` when no bound exists.

## Main results

* `Seminorm.apply_le_opNorm_mul`, `Seminorm.opNorm_le_bound`: the bound and its optimality.
* `Seminorm.opNorm_normSeminorm`: for the norms of two normed spaces this is the usual operator
  norm.
* `Seminorm.opNorm_comp_comp`: invariance under surjective linear changes of variable, in particular
  under linear coordinates.
* `Seminorm.opNorm_smul_left`, `Seminorm.opNorm_smul_right`, `Seminorm.opNorm_le_mul_opNorm`:
  rescaling the seminorms, and comparison of the operator norms for comparable seminorms.
* `Seminorm.mul_norm_le_opNorm`, `Seminorm.opNorm_le_mul_norm`: comparison with the usual operator
  norm, for seminorms comparable with the given norms.
* `Seminorm.opNorm_comp_le`, `Seminorm.opNorm_smul`: composites and scalar multiples of linear maps.
* `Seminorm.abs_opNorm_sub_le`: a quantitative perturbation estimate.
* `Seminorm.tendsto_opNorm`: joint continuity in the two seminorms, for uniform convergence on the
  unit ball, and in the linear map, for the operator norm.
-/

public section

open Filter Topology
open scoped NNReal Pointwise

namespace Seminorm

section Algebra

variable {𝕜 V W V₂ W₂ : Type*} [NormedField 𝕜] [AddCommGroup V] [Module 𝕜 V]
  [AddCommGroup W] [Module 𝕜 W]
  [AddCommGroup V₂] [Module 𝕜 V₂] [AddCommGroup W₂] [Module 𝕜 W₂]
  {ν : Seminorm 𝕜 V} {ν' : Seminorm 𝕜 W} {A : V →ₗ[𝕜] W} {c : ℝ}

/-- The operator norm of a linear map `A` for the seminorm `ν` on the source and `ν'` on the
target: the infimum of the `c ≥ 0` with `ν' (A v) ≤ c * ν v` for all `v`. -/
noncomputable def opNorm (ν : Seminorm 𝕜 V) (ν' : Seminorm 𝕜 W) (A : V →ₗ[𝕜] W) : ℝ :=
  sInf {c | 0 ≤ c ∧ ∀ v, ν' (A v) ≤ c * ν v}

/-- Unfolding characterization of `Seminorm.opNorm`. -/
theorem opNorm_def : ν.opNorm ν' A = sInf {c | 0 ≤ c ∧ ∀ v, ν' (A v) ≤ c * ν v} := by rfl

private theorem bddBelow_opNorm : BddBelow {c | 0 ≤ c ∧ ∀ v, ν' (A v) ≤ c * ν v} :=
  ⟨0, fun _ h ↦ h.1⟩

/-- The operator norm for two seminorms is nonnegative. -/
theorem opNorm_nonneg : 0 ≤ ν.opNorm ν' A :=
  Real.sInf_nonneg fun _ h ↦ h.1

/-- A bound for the linear map bounds the operator norm. -/
theorem opNorm_le_bound (hc : 0 ≤ c) (h : ∀ v, ν' (A v) ≤ c * ν v) : ν.opNorm ν' A ≤ c :=
  csInf_le bddBelow_opNorm ⟨hc, h⟩

/-- A linear map which is bounded for the two seminorms is bounded with constant its operator
norm. -/
theorem apply_le_opNorm_mul (h : ∀ v, ν' (A v) ≤ c * ν v) (v : V) :
    ν' (A v) ≤ ν.opNorm ν' A * ν v := by
  rcases (apply_nonneg ν v).eq_or_lt with hv | hv
  · simpa [← hv] using h v
  · rw [← div_le_iff₀ hv]
    refine le_csInf ⟨max c 0, le_max_right _ _, fun w ↦ (h w).trans ?_⟩ fun b hb ↦
      (div_le_iff₀ hv).2 (hb.2 v)
    gcongr
    exact le_max_left _ _

/-- If no constant bounds the linear map for the two seminorms, its operator norm is zero. -/
theorem opNorm_eq_zero_of_not_bounded (h : ¬∃ c, ∀ v, ν' (A v) ≤ c * ν v) :
    ν.opNorm ν' A = 0 := by
  have hS : {c | 0 ≤ c ∧ ∀ v, ν' (A v) ≤ c * ν v} = ∅ :=
    Set.eq_empty_of_forall_notMem fun c hc ↦ h ⟨c, hc.2⟩
  rw [opNorm_def, hS, Real.sInf_empty]

/-- A linear map which multiplies the seminorm by the constant `c` has operator norm `c`, unless
the seminorm of the source is zero. -/
theorem opNorm_eq_of_forall_apply_eq (h : ∀ v, ν' (A v) = c * ν v) (hν : ∃ v, ν v ≠ 0) :
    ν.opNorm ν' A = c := by
  obtain ⟨v, hv⟩ := hν
  have hv' : 0 < ν v := lt_of_le_of_ne (apply_nonneg ν v) hv.symm
  have hc : 0 ≤ c := nonneg_of_mul_nonneg_left ((apply_nonneg ν' (A v)).trans_eq (h v)) hv'
  exact (opNorm_le_bound hc fun w ↦ (h w).le).antisymm
    (le_of_mul_le_mul_right ((h v).ge.trans (apply_le_opNorm_mul (fun w ↦ (h w).le) v)) hv')

/-- The operator norm of the zero map is zero. -/
@[simp]
theorem opNorm_zero : ν.opNorm ν' (0 : V →ₗ[𝕜] W) = 0 :=
  (opNorm_le_bound le_rfl fun v ↦ by simp).antisymm opNorm_nonneg

/-- **Change of variables.** The operator norm does not change when the source and the target are
read through linear maps `e` and `e'` intertwining `A'` with `A`, if `e` is surjective. -/
theorem opNorm_comp_comp {e : V₂ →ₗ[𝕜] V} (he : Function.Surjective e) {e' : W₂ →ₗ[𝕜] W}
    {A' : V₂ →ₗ[𝕜] W₂} (h : ∀ v, e' (A' v) = A (e v)) :
    (ν.comp e).opNorm (ν'.comp e') A' = ν.opNorm ν' A := by
  simp only [opNorm_def, Seminorm.comp_apply, h]
  congr! 4 with c
  exact (he.forall (p := fun v ↦ ν' (A v) ≤ c * ν v)).symm

/-- Multiplying the seminorm of the source by `r` divides the operator norm by `r`. -/
@[simp]
theorem opNorm_smul_left (r : ℝ≥0) : (r • ν).opNorm ν' A = (r : ℝ)⁻¹ * ν.opNorm ν' A := by
  rcases eq_or_ne r 0 with rfl | hr
  · by_cases h : ∃ c, ∀ v, ν' (A v) ≤ c * ((0 : ℝ≥0) • ν) v
    · obtain ⟨c, h⟩ := h
      simpa using (opNorm_le_bound le_rfl fun v ↦ by simpa using h v).antisymm opNorm_nonneg
    · rw [opNorm_eq_zero_of_not_bounded h]
      simp
  · have hr' : (0 : ℝ) < r := by positivity
    rw [opNorm_def, opNorm_def, ← smul_eq_mul, ← Real.sInf_smul_of_nonneg (by positivity)]
    congr 1
    ext c
    simp [Set.mem_smul_set_iff_inv_smul_mem₀ (inv_ne_zero hr'.ne'), NNReal.smul_def, hr',
      mul_left_comm, mul_assoc]

/-- Multiplying the seminorm of the target by `r` multiplies the operator norm by `r`. -/
@[simp]
theorem opNorm_smul_right (r : ℝ≥0) : ν.opNorm (r • ν') A = r * ν.opNorm ν' A := by
  rcases eq_or_ne r 0 with rfl | hr
  · simpa using (opNorm_le_bound (ν := ν) (ν' := (0 : ℝ≥0) • ν') (A := A) le_rfl
      fun v ↦ by simp).antisymm opNorm_nonneg
  · have hr' : (0 : ℝ) < r := by positivity
    rw [opNorm_def, opNorm_def, ← smul_eq_mul, ← Real.sInf_smul_of_nonneg hr'.le]
    congr 1
    ext c
    simp [Set.mem_smul_set_iff_inv_smul_mem₀ hr'.ne', NNReal.smul_def, mul_assoc,
      le_inv_mul_iff₀ hr']

/-- **Comparison of operator norms.** If `ν ≤ a • ν₂` on the source and `ν₂' ≤ b • ν'` on the
target, then a linear map bounded for `ν` and `ν'` has operator norm for `ν₂` and `ν₂'` at most
`a * b` times that for `ν` and `ν'`. -/
theorem opNorm_le_mul_opNorm {ν₂ : Seminorm 𝕜 V} {ν₂' : Seminorm 𝕜 W} {a b : ℝ≥0}
    (hν : ν ≤ a • ν₂) (hν' : ν₂' ≤ b • ν') (h : ∀ v, ν' (A v) ≤ c * ν v) :
    ν₂.opNorm ν₂' A ≤ a * b * ν.opNorm ν' A := by
  have hq : 0 ≤ ν.opNorm ν' A := opNorm_nonneg
  refine opNorm_le_bound (by positivity) fun v ↦ ?_
  calc ν₂' (A v) ≤ b * ν' (A v) := hν' (A v)
    _ ≤ b * (ν.opNorm ν' A * (a * ν₂ v)) := by
        gcongr
        exact (apply_le_opNorm_mul h v).trans (mul_le_mul_of_nonneg_left (hν v) hq)
    _ = a * b * ν.opNorm ν' A * ν₂ v := by ring

/-- Multiplying the linear map by a scalar `r` multiplies its operator norm by `‖r‖`. -/
@[simp]
theorem opNorm_smul (r : 𝕜) : ν.opNorm ν' (r • A) = ‖r‖ * ν.opNorm ν' A := by
  rw [← coe_nnNorm, ← opNorm_smul_right]
  simp only [opNorm_def, LinearMap.smul_apply, map_smul_eq_mul, smul_apply,
    NNReal.smul_def, coe_nnNorm, smul_eq_mul]

/-- **Submultiplicativity.** The operator norm of a composite of bounded linear maps is at most the
product of their operator norms. -/
theorem opNorm_comp_le {ν₂ : Seminorm 𝕜 V₂} {B : W →ₗ[𝕜] V₂} {b : ℝ}
    (hA : ∀ v, ν' (A v) ≤ c * ν v) (hB : ∀ w, ν₂ (B w) ≤ b * ν' w) :
    ν.opNorm ν₂ (B ∘ₗ A) ≤ ν'.opNorm ν₂ B * ν.opNorm ν' A := by
  refine opNorm_le_bound (mul_nonneg opNorm_nonneg opNorm_nonneg) fun v ↦ ?_
  calc ν₂ (B (A v)) ≤ ν'.opNorm ν₂ B * ν' (A v) := apply_le_opNorm_mul hB (A v)
    _ ≤ ν'.opNorm ν₂ B * (ν.opNorm ν' A * ν v) :=
        mul_le_mul_of_nonneg_left (apply_le_opNorm_mul hA v) opNorm_nonneg
    _ = ν'.opNorm ν₂ B * ν.opNorm ν' A * ν v := (mul_assoc _ _ _).symm

end Algebra

section Normed

variable {𝕜 V W : Type*} [NontriviallyNormedField 𝕜] [SeminormedAddCommGroup V]
  [NormedSpace 𝕜 V] [SeminormedAddCommGroup W]
  [NormedSpace 𝕜 W]

/-- For the norms of two normed spaces, `Seminorm.opNorm` is the usual operator norm. -/
@[simp]
theorem opNorm_normSeminorm (A : V →L[𝕜] W) :
    (normSeminorm 𝕜 V).opNorm (normSeminorm 𝕜 W) A.toLinearMap = ‖A‖ := by
  simp only [opNorm_def, ContinuousLinearMap.norm_def, coe_normSeminorm,
    ContinuousLinearMap.coe_coe]

variable {ν : Seminorm 𝕜 V} {ν' : Seminorm 𝕜 W} {A : V →L[𝕜] W} {c C c' C' : ℝ}

/-- If `ν` is bounded below and `ν'` above by multiples of the norms, then a continuous linear map
is bounded for `ν` and `ν'`. -/
theorem apply_le_mul_norm_mul (hc : 0 < c) (hC' : 0 ≤ C') (hν : ∀ v, c * ‖v‖ ≤ ν v)
    (hν' : ∀ w, ν' w ≤ C' * ‖w‖) (v : V) : ν' (A.toLinearMap v) ≤ C' / c * ‖A‖ * ν v := by
  have h : ‖v‖ ≤ ν v / c := (le_div_iff₀ hc).2 (by rw [mul_comm]; exact hν v)
  calc ν' (A v) ≤ C' * ‖A v‖ := hν' _
    _ ≤ C' * (‖A‖ * (ν v / c)) := by gcongr; exact A.le_opNorm_of_le h
    _ = C' / c * ‖A‖ * ν v := by ring

/-- If `ν` is bounded below and `ν'` above by multiples of the norms, then `ν.opNorm ν' A` is
bounded above by a multiple of `‖A‖`. -/
theorem opNorm_le_mul_norm (hc : 0 < c) (hC' : 0 ≤ C') (hν : ∀ v, c * ‖v‖ ≤ ν v)
    (hν' : ∀ w, ν' w ≤ C' * ‖w‖) : ν.opNorm ν' A.toLinearMap ≤ C' / c * ‖A‖ :=
  opNorm_le_bound (by positivity) (apply_le_mul_norm_mul hc hC' hν hν')

/-- If `ν` and `ν'` are comparable with the norms, then `ν.opNorm ν' A` is bounded below by a
positive multiple of `‖A‖`. -/
theorem mul_norm_le_opNorm (hc : 0 < c) (hC : 0 < C) (hν : ∀ v, c * ‖v‖ ≤ ν v ∧ ν v ≤ C * ‖v‖)
    (hc' : 0 < c') (hC' : 0 ≤ C') (hν' : ∀ w, c' * ‖w‖ ≤ ν' w ∧ ν' w ≤ C' * ‖w‖) :
    c' / C * ‖A‖ ≤ ν.opNorm ν' A.toLinearMap := by
  have hb := apply_le_opNorm_mul
    (apply_le_mul_norm_mul (A := A) hc hC' (fun v ↦ (hν v).1) fun w ↦ (hν' w).2)
  have hle : ‖A‖ ≤ C / c' * ν.opNorm ν' A.toLinearMap := by
    refine A.opNorm_le_bound (mul_nonneg (by positivity) opNorm_nonneg) fun v ↦ ?_
    have h : ‖A v‖ ≤ ν.opNorm ν' A.toLinearMap * (C * ‖v‖) / c' :=
      (le_div_iff₀ hc').2 <| by
        rw [mul_comm]
        exact ((hν' _).1.trans (hb v)).trans
          (mul_le_mul_of_nonneg_left (hν v).2 opNorm_nonneg)
    exact h.trans_eq (by ring)
  calc c' / C * ‖A‖ ≤ c' / C * (C / c' * ν.opNorm ν' A.toLinearMap) := by gcongr
    _ = ν.opNorm ν' A.toLinearMap := by field_simp

/-- **Perturbation of the operator norm.** Let `N₀` be bounded below by `c * ‖v‖` with `0 < c`, let
`A₀` be bounded for `N₀` and `P₀`, and let `0 ≤ δ ≤ c / 2`. If `N` differs from `N₀`, and
`v ↦ P (A v)` from `v ↦ P₀ (A₀ v)`, by at most `δ * ‖v‖`, then the operator norm of `A` for `N` and
`P` differs from the operator norm `q` of `A₀` for `N₀` and `P₀` by at most
`2 * δ / c * (q + 1)`. -/
theorem abs_opNorm_sub_le {W₁ W₂ : Type*} [AddCommGroup W₁] [Module 𝕜 W₁] [AddCommGroup W₂]
    [Module 𝕜 W₂] {N N₀ : Seminorm 𝕜 V} {P : Seminorm 𝕜 W₁} {P₀ : Seminorm 𝕜 W₂}
    {A : V →ₗ[𝕜] W₁} {A₀ : V →ₗ[𝕜] W₂} {K δ : ℝ} (hc : 0 < c) (hN₀ : ∀ v, c * ‖v‖ ≤ N₀ v)
    (hP₀ : ∀ v, P₀ (A₀ v) ≤ K * N₀ v) (hδ : 0 ≤ δ) (hδc : δ ≤ c / 2)
    (hN : ∀ v, |N v - N₀ v| ≤ δ * ‖v‖) (hP : ∀ v, |P (A v) - P₀ (A₀ v)| ≤ δ * ‖v‖) :
    |N.opNorm P A - N₀.opNorm P₀ A₀| ≤ 2 * δ / c * (N₀.opNorm P₀ A₀ + 1) := by
  set q := N₀.opNorm P₀ A₀
  have hq : 0 ≤ q := opNorm_nonneg
  have hq₀ := apply_le_opNorm_mul hP₀
  have hv (v : V) : ‖v‖ ≤ 2 / c * N v := by
    have h1 := abs_le.1 (hN v)
    have h2 := hN₀ v
    have h3 : δ * ‖v‖ ≤ c / 2 * ‖v‖ := by gcongr
    have h4 : c * ‖v‖ ≤ 2 * N v := by linarith
    calc ‖v‖ = c * ‖v‖ / c := by field_simp
      _ ≤ 2 * N v / c := by gcongr
      _ = 2 / c * N v := by ring
  -- The bound of `A` for `N` and `P`.
  have h₁ (v : V) : P (A v) ≤ (q + 2 * δ / c * (q + 1)) * N v := by
    have h1 := (abs_le.1 (hP v)).2
    have h2 := (abs_le.1 (hN v)).1
    have h3 : q * N₀ v ≤ q * (N v + δ * ‖v‖) := by gcongr; linarith
    calc P (A v) ≤ q * N v + δ * (q + 1) * ‖v‖ := by linarith [hq₀ v]
      _ ≤ q * N v + δ * (q + 1) * (2 / c * N v) := by gcongr; exact hv v
      _ = (q + 2 * δ / c * (q + 1)) * N v := by ring
  have hle : N.opNorm P A ≤ q + 2 * δ / c * (q + 1) := opNorm_le_bound (by positivity) h₁
  have hδ1 : 2 * δ / c ≤ 1 := (div_le_one hc).2 (by linarith)
  have hle' : N.opNorm P A ≤ 2 * q + 1 := hle.trans <| by
    nlinarith [mul_le_mul_of_nonneg_right hδ1 (by linarith : 0 ≤ q + 1)]
  -- The bound of `A₀` for `N₀` and `P₀`.
  have hq' : q ≤ N.opNorm P A + 2 * δ / c * (q + 1) := by
    have hr : 0 ≤ N.opNorm P A := opNorm_nonneg
    refine opNorm_le_bound (by positivity) fun v ↦ ?_
    have h1 := (abs_le.1 (hP v)).1
    have h2 := (abs_le.1 (hN v)).2
    have h3 : N.opNorm P A * N v ≤ N.opNorm P A * (N₀ v + δ * ‖v‖) := by gcongr; linarith
    have h4 : ‖v‖ ≤ N₀ v / c := (le_div_iff₀ hc).2 (by rw [mul_comm]; exact hN₀ v)
    calc P₀ (A₀ v) ≤ N.opNorm P A * N₀ v + δ * (N.opNorm P A + 1) * ‖v‖ := by
          linarith [apply_le_opNorm_mul h₁ v]
      _ ≤ N.opNorm P A * N₀ v + δ * (2 * q + 1 + 1) * (N₀ v / c) := by gcongr
      _ = (N.opNorm P A + 2 * δ / c * (q + 1)) * N₀ v := by ring
  rw [abs_le]
  constructor <;> linarith

/-- **Joint continuity of the operator norm.** Let seminorms `N x` on `V` and `P x` on `W` converge
to `N₀` and `P₀` uniformly on the unit balls, let `N₀` be bounded below and `P₀` above by positive
multiples of the norms, and let continuous linear maps `T x : V →L[𝕜] W` converge to `T₀`. Then the
operator norms of `T x` for `N x` and `P x` converge to that of `T₀` for `N₀` and `P₀`. -/
theorem tendsto_opNorm {X : Type*} {l : Filter X} {N : X → Seminorm 𝕜 V} {N₀ : Seminorm 𝕜 V}
    {P : X → Seminorm 𝕜 W} {P₀ : Seminorm 𝕜 W} {T : X → V →L[𝕜] W} {T₀ : V →L[𝕜] W}
    (hc : 0 < c) (hN₀ : ∀ v, c * ‖v‖ ≤ N₀ v) (hP₀ : ∀ w, P₀ w ≤ C * ‖w‖)
    (hN : ∀ ε > 0, ∀ᶠ x in l, ∀ v, |N x v - N₀ v| ≤ ε * ‖v‖)
    (hP : ∀ ε > 0, ∀ᶠ x in l, ∀ w, |P x w - P₀ w| ≤ ε * ‖w‖) (hT : Tendsto T l (𝓝 T₀)) :
    Tendsto (fun x ↦ (N x).opNorm (P x) (T x).toLinearMap) l
      (𝓝 (N₀.opNorm P₀ T₀.toLinearMap)) := by
  set C₁ := max C 0
  have hC₁ : 0 ≤ C₁ := le_max_right _ _
  have hP₁ (w : W) : P₀ w ≤ C₁ * ‖w‖ := (hP₀ w).trans (by gcongr; exact le_max_left _ _)
  set q := N₀.opNorm P₀ T₀.toLinearMap
  have hq : 0 ≤ q := opNorm_nonneg
  refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  set δ := min (c / 2) (ε * c / (4 * (q + 1)))
  have hδ : 0 < δ := by positivity
  filter_upwards [hN δ hδ,
    TauCeti.eventually_abs_sub_le_comp_continuousLinearMap hP₀ hP hT hδ] with x hNx hPx
  rw [Real.dist_eq]
  refine (abs_opNorm_sub_le hc hN₀ (apply_le_mul_norm_mul hc hC₁ hN₀ hP₁) hδ.le (min_le_left _ _)
    hNx hPx).trans_lt ?_
  have hδ' : δ * (4 * (q + 1)) ≤ ε * c := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
  rw [div_mul_eq_mul_div, div_lt_iff₀ hc]
  nlinarith [mul_pos hε hc]

end Normed

end Seminorm
