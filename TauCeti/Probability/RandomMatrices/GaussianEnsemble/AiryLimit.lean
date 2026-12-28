/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.RandomMatrices.BetaEnsemble.Determinantal
public import TauCeti.Analysis.SpecialFunctions.Airy.Kernel
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Analysis.Real.Sqrt
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Edge
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Kernel
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence

/-!
# The soft-edge limit of the Hermite kernel

The Hermite kernel `Kₙ = TauCeti.Probability.hermiteKernel n`, the correlation kernel of the GUE
eigenvalues at the scale where the spectrum fills `[-2, 2]`, converges at the upper edge to the
Airy kernel, locally uniformly in `(σ, σ') ∈ ℝ²`:

`n^{-2/3} Kₙ(2 + σ n^{-2/3}, 2 + σ' n^{-2/3}) → K_Ai(σ, σ')`,

and for every `s` the rescaled kernels are bounded by `C e^{-σ/2} e^{-σ'/2}` on `[s, ∞)²`,
uniformly in large `n`. Together with a Fredholm-determinant formula for the law of the largest
eigenvalue, these give the Tracy–Widom limit.

The proof writes the kernel as an integral along the diagonal
(`TauCeti.sum_hermiteFunction_mul_eq_integral_Ioi`); after the edge rescaling it is
`½ ∫₀^∞ (χₙ(σ + ζ) φₙ(σ' + ζ) + φₙ(σ + ζ) χₙ(σ' + ζ)) dζ` for the rescaled Hermite functions
`φₙ`, `χₙ` of indices `n` and `n - 1` at the centre `√(2n)`. Both converge to `Ai` with uniform
exponential bounds (`TauCeti.tendsto_hermiteFunction_edge`,
`TauCeti.exists_abs_hermiteFunction_edge_le`). Both limits hold jointly in `n` and the point, so
dominated convergence, with one majorant for all `(σ, σ')` near `(σ₀, σ₀')`, gives the joint limit
`∫₀^∞ Ai(σ₀ + ζ) Ai(σ₀' + ζ) dζ = K_Ai(σ₀, σ₀')`; since `K_Ai` is continuous, this joint limit is
the locally uniform convergence.

## Main results

* `TauCeti.Probability.tendsto_hermiteKernel_edge`: convergence to the Airy kernel, jointly in
  `n` and the points;
* `TauCeti.Probability.tendstoLocallyUniformly_hermiteKernel_edge`: locally uniform convergence
  to the Airy kernel;
* `TauCeti.Probability.exists_abs_hermiteKernel_edge_le`: the uniform exponential bound.

## References

* G. W. Anderson, A. Guionnet, O. Zeitouni, *An Introduction to Random Matrices*, Cambridge
  University Press (2010), §3.7.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace TauCeti.Probability

/-- The edge-rescaled Hermite function of index `m` at the centre `√(2n)`. -/
private def edgeFn (m n : ℕ) (σ : ℝ) : ℝ :=
  2 ^ (-(1 / 4 : ℝ)) * (n : ℝ) ^ ((1 : ℝ) / 12) *
    hermiteFunction m (√(2 * n) + σ / (√2 * (n : ℝ) ^ ((1 : ℝ) / 6)))

/-- `(2^{-1/4})² = 1/√2`. -/
private theorem two_rpow_neg_quarter_mul_self :
    (2 : ℝ) ^ (-(1 / 4 : ℝ)) * 2 ^ (-(1 / 4 : ℝ)) = (√2)⁻¹ := by
  rw [← Real.rpow_add two_pos, Real.sqrt_eq_rpow, ← Real.rpow_neg zero_le_two]
  norm_num

/-- `√(2n) = √2 r³` for `r⁶ = n`. -/
private theorem sqrt_two_mul_eq_of_pow_six {n : ℕ} {r : ℝ} (hr : 0 ≤ r) (h6 : r ^ 6 = n) :
    √(2 * (n : ℝ)) = √2 * r ^ 3 := by
  rw [Real.sqrt_mul zero_le_two, ← h6, show r ^ 6 = (r ^ 3) ^ 2 by ring,
    Real.sqrt_sq (by positivity)]

/-- `√(n/2) = r³/√2` for `r⁶ = n`. -/
private theorem sqrt_div_two_eq_of_pow_six {n : ℕ} {r : ℝ} (hr : 0 ≤ r) (h6 : r ^ 6 = n) :
    √((n : ℝ) / 2) = r ^ 3 / √2 := by
  rw [Real.sqrt_div' _ zero_le_two, ← h6, show r ^ 6 = (r ^ 3) ^ 2 by ring,
    Real.sqrt_sq (by positivity)]

/-- At the edge points `2 + σ r⁻⁴` (with `r⁶ = n`), the Hermite kernel is `√(n/2) ∑ ψₖ ψₖ` at the
points `√(2n) + σ / (√2 r)` of the variable of `TauCeti.hermiteFunction`. -/
private theorem hermiteKernel_edge_eq_sum {n : ℕ} {r : ℝ} (hr : 0 < r) (h6 : r ^ 6 = n)
    (σ σ' : ℝ) :
    hermiteKernel n (2 + σ * (r ^ 4)⁻¹) (2 + σ' * (r ^ 4)⁻¹) =
      √((n : ℝ) / 2) * ∑ k ∈ Finset.range n, hermiteFunction k (√(2 * n) + σ / (√2 * r)) *
        hermiteFunction k (√(2 * n) + σ' / (√2 * r)) := by
  have hs : √2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have hs0 : √2 ≠ 0 := Real.sqrt_ne_zero'.2 two_pos
  have hu (t : ℝ) : √((n : ℝ) / 2) * (2 + t * (r ^ 4)⁻¹) = √(2 * n) + t / (√2 * r) := by
    rw [sqrt_div_two_eq_of_pow_six hr.le h6, sqrt_two_mul_eq_of_pow_six hr.le h6]
    field_simp
    linear_combination (-(r ^ 4)) * hs
  rw [hermiteKernel_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hermiteEnsembleFunction_def, hermiteEnsembleFunction_def, hu, hu, mul_mul_mul_comm,
    Real.mul_self_sqrt (Real.sqrt_nonneg _)]

/-- The constant of the edge rescaling: `r⁻⁴ √(n/2)² / (√2 r) = ½ (2^{-1/4} √r)²` for `r⁶ = n`. -/
private theorem edge_const_eq {n : ℕ} {r : ℝ} (hr : 0 < r) (h6 : r ^ 6 = n) (A B C D : ℝ) :
    (r ^ 4)⁻¹ * (√((n : ℝ) / 2) * (1 / (√2 * r) * (√((n : ℝ) / 2) * (A * B + C * D)))) =
      2⁻¹ * (2 ^ (-(1 / 4 : ℝ)) * √r * A * (2 ^ (-(1 / 4 : ℝ)) * √r * B) +
        2 ^ (-(1 / 4 : ℝ)) * √r * C * (2 ^ (-(1 / 4 : ℝ)) * √r * D)) := by
  have hs : √2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have hs0 : √2 ≠ 0 := Real.sqrt_ne_zero'.2 two_pos
  have hr2 : √r * √r = r := Real.mul_self_sqrt hr.le
  have h2' : (2 : ℝ) ^ (-(1 / 4 : ℝ)) * 2 ^ (-(1 / 4 : ℝ)) * √2 = 1 := by
    rw [two_rpow_neg_quarter_mul_self, inv_mul_cancel₀ hs0]
  rw [sqrt_div_two_eq_of_pow_six hr.le h6]
  generalize (2 : ℝ) ^ (-(1 / 4 : ℝ)) = a at h2'
  generalize √r = q at hr2
  field_simp
  linear_combination (-(√2 ^ 2 * (A * B + C * D) * q ^ 2)) * h2' - ((A * B + C * D) * q ^ 2) * hs -
    (2 * (A * B + C * D)) * hr2

/-- **The rescaled kernel along the diagonal**:
`n^{-2/3} Kₙ(2 + σ n^{-2/3}, 2 + σ' n^{-2/3})` equals
`½ ∫₀^∞ (χ(σ + ζ) φ(σ' + ζ) + φ(σ + ζ) χ(σ' + ζ)) dζ`. -/
private theorem edge_kernel_eq {n : ℕ} (hn : n ≠ 0) (σ σ' : ℝ) :
    (n : ℝ) ^ (-(2 / 3 : ℝ)) * hermiteKernel n (2 + σ * (n : ℝ) ^ (-(2 / 3 : ℝ)))
      (2 + σ' * (n : ℝ) ^ (-(2 / 3 : ℝ))) =
      2⁻¹ * ∫ ζ in Ioi (0 : ℝ), (edgeFn (n - 1) n (σ + ζ) * edgeFn n n (σ' + ζ) +
        edgeFn n n (σ + ζ) * edgeFn (n - 1) n (σ' + ζ)) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hr : 0 < (n : ℝ) ^ ((1 : ℝ) / 6) := Real.rpow_pos_of_pos hn0 _
  have h6 : ((n : ℝ) ^ ((1 : ℝ) / 6)) ^ 6 = n := by
    simpa [one_div] using Real.rpow_inv_natCast_pow hn0.le (by norm_num : (6 : ℕ) ≠ 0)
  have h23 : (n : ℝ) ^ (-(2 / 3 : ℝ)) = (((n : ℝ) ^ ((1 : ℝ) / 6)) ^ 4)⁻¹ := by
    rw [Real.rpow_neg hn0.le, ← Real.rpow_natCast, ← Real.rpow_mul hn0.le]
    norm_num
  have h12 : (n : ℝ) ^ ((1 : ℝ) / 12) = √((n : ℝ) ^ ((1 : ℝ) / 6)) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hn0.le]
    norm_num
  simp only [edgeFn, h12, h23]
  generalize (n : ℝ) ^ ((1 : ℝ) / 6) = r at hr h6 ⊢
  rw [hermiteKernel_edge_eq_sum hr h6, sum_hermiteFunction_mul_eq_integral_Ioi]
  -- the substitution `z = ζ / (√2 r)`
  set G : ℝ → ℝ := fun z => √((n : ℝ) / 2) *
    (hermiteFunction (n - 1) (√(2 * n) + σ / (√2 * r) + z) *
      hermiteFunction n (√(2 * n) + σ' / (√2 * r) + z) +
    hermiteFunction n (√(2 * n) + σ / (√2 * r) + z) *
      hermiteFunction (n - 1) (√(2 * n) + σ' / (√2 * r) + z)) with hG
  have hc : (0 : ℝ) < 1 / (√2 * r) := by positivity
  have hsub' : ∫ z in Ioi (0 : ℝ), G z =
      1 / (√2 * r) * ∫ ζ in Ioi (0 : ℝ), G (1 / (√2 * r) * ζ) := by
    simpa only [mul_zero, smul_eq_mul] using (integral_comp_mul_left_Ioi' G 0 hc).symm
  rw [hsub', ← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
    ← integral_const_mul]
  congr 1
  funext ζ
  have hpt (t : ℝ) : √(2 * (n : ℝ)) + (t + ζ) / (√2 * r) =
      √(2 * n) + t / (√2 * r) + 1 / (√2 * r) * ζ := by
    field_simp
    ring
  rw [hpt σ, hpt σ', hG]
  exact edge_const_eq hr h6 _ _ _ _

/-! ### The rescaled Hermite functions of indices `n` and `n - 1` -/

/-- The edge variable of index `m` that reaches the edge point of the centre `√(2(m+1))`:
`√(2m) + σ'/(√2 m^{1/6}) = √(2(m+1)) + σ/(√2 (m+1)^{1/6})`. -/
private def edgeShift (m : ℕ) (σ : ℝ) : ℝ :=
  √2 * (m : ℝ) ^ ((1 : ℝ) / 6) * (√(2 * (m + 1 : ℝ)) - √(2 * m)) +
    σ * ((m : ℝ) / (m + 1)) ^ ((1 : ℝ) / 6)

/-- The rescaled Hermite function of index `m` at the centre `√(2(m+1))` is a rescaled Hermite
function of index `m` at its own centre, at the shifted edge variable. -/
private theorem edgeFn_succ_eq {m : ℕ} (hm : m ≠ 0) (σ : ℝ) :
    edgeFn m (m + 1) σ = (((m + 1 : ℝ) / m) ^ ((1 : ℝ) / 12)) * edgeFn m m (edgeShift m σ) := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero hm
  have hm1 : (0 : ℝ) < m + 1 := by positivity
  have hs0 : √2 ≠ 0 := Real.sqrt_ne_zero'.2 two_pos
  have harg : √(2 * (m : ℝ)) + edgeShift m σ / (√2 * (m : ℝ) ^ ((1 : ℝ) / 6)) =
      √(2 * ((m + 1 : ℕ) : ℝ)) + σ / (√2 * ((m + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 6)) := by
    rw [edgeShift, Real.div_rpow hm0.le hm1.le]
    push_cast
    field_simp
    ring
  have h12 : ((m + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 12) =
      ((m + 1 : ℝ) / m) ^ ((1 : ℝ) / 12) * (m : ℝ) ^ ((1 : ℝ) / 12) := by
    rw [Real.div_rpow hm1.le hm0.le, div_mul_cancel₀ _ (Real.rpow_pos_of_pos hm0 _).ne']
    push_cast
    rfl
  simp only [edgeFn]
  rw [harg, h12]
  ring

/-- The shifted edge variable tends to `σ₀`: its first term
`√2 m^{1/6} (√(2(m+1)) - √(2m)) = 2 m^{-1/3} · √m (√(m+1) - √m)` tends to `0 · 1/2`, and the
factor `(m/(m+1))^{1/6}` of `σ` tends to `1`. -/
private theorem tendsto_edgeShift (σ₀ : ℝ) :
    Tendsto (fun p : ℕ × ℝ => edgeShift p.1 p.2) (atTop ×ˢ 𝓝 σ₀) (𝓝 σ₀) := by
  have hq : Tendsto (fun m : ℕ => ((m : ℝ) / (m + 1)) ^ ((1 : ℝ) / 6)) atTop (𝓝 1) := by
    have h := ((Real.continuousAt_rpow_const 1 ((1 : ℝ) / 6) (Or.inl one_ne_zero)).tendsto.comp
      (tendsto_natCast_div_add_atTop (1 : ℝ)))
    rwa [Real.one_rpow] at h
  have hw : Tendsto (fun m : ℕ => √2 * (m : ℝ) ^ ((1 : ℝ) / 6) *
      (√(2 * (m + 1 : ℝ)) - √(2 * m))) atTop (𝓝 0) := by
    have h := ((((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp
      tendsto_natCast_atTop_atTop).const_mul 2).mul
        (Real.tendsto_sqrt_mul_sqrt_add_one_sub_sqrt.comp tendsto_natCast_atTop_atTop))
    rw [mul_zero, zero_mul] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with m hm
    have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
    have h6 : (m : ℝ) ^ ((1 : ℝ) / 6) = (m : ℝ) ^ (-(1 / 3 : ℝ)) * √m := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hm0]
      norm_num
    simp only [Function.comp_apply]
    rw [h6, Real.sqrt_mul zero_le_two, Real.sqrt_mul zero_le_two]
    linear_combination (-((m : ℝ) ^ (-(1 / 3 : ℝ)) * √m * (√(m + 1 : ℝ) - √m))) *
      Real.mul_self_sqrt zero_le_two
  have := (hw.comp (tendsto_fst (f := atTop) (g := 𝓝 σ₀))).add
    ((tendsto_snd (f := atTop) (g := 𝓝 σ₀)).mul (hq.comp tendsto_fst))
  rw [zero_add, mul_one] at this
  exact this

/-- `edgeFn n n t → Ai t₀`, jointly in `(n, t)`. -/
private theorem tendsto_edgeFn_self (t₀ : ℝ) :
    Tendsto (fun p : ℕ × ℝ => edgeFn p.1 p.1 p.2) (atTop ×ˢ 𝓝 t₀) (𝓝 (Real.airyAi t₀)) :=
  tendsto_hermiteFunction_edge t₀

/-- `edgeFn (n - 1) n t → Ai t₀`, jointly in `(n, t)`: the index `n - 1` at the centre `√(2n)`. -/
private theorem tendsto_edgeFn_pred (t₀ : ℝ) :
    Tendsto (fun p : ℕ × ℝ => edgeFn (p.1 - 1) p.1 p.2) (atTop ×ˢ 𝓝 t₀) (𝓝 (Real.airyAi t₀)) := by
  have hratio : Tendsto (fun m : ℕ => (((m + 1 : ℝ) / m) ^ ((1 : ℝ) / 12))) atTop (𝓝 1) := by
    have h1 : Tendsto (fun m : ℕ => ((m + 1 : ℝ) / m)) atTop (𝓝 1) := by
      have := (tendsto_natCast_div_add_atTop (1 : ℝ)).inv₀ one_ne_zero
      rw [inv_one] at this
      exact this.congr fun m => by rw [inv_div]
    have h := (Real.continuousAt_rpow_const 1 ((1 : ℝ) / 12) (Or.inl one_ne_zero)).tendsto.comp h1
    rwa [Real.one_rpow] at h
  have hlim := (hratio.comp tendsto_fst).mul
    ((tendsto_hermiteFunction_edge t₀).comp (tendsto_fst.prodMk (tendsto_edgeShift t₀)))
  rw [one_mul] at hlim
  have hsucc : Tendsto (fun p : ℕ × ℝ => edgeFn p.1 (p.1 + 1) p.2) (atTop ×ˢ 𝓝 t₀)
      (𝓝 (Real.airyAi t₀)) := by
    refine hlim.congr' ?_
    filter_upwards [(eventually_ne_atTop 0).prod_inl (𝓝 t₀)] with p hp
    rw [edgeFn_succ_eq hp]
    rfl
  refine (hsucc.comp ((tendsto_sub_atTop_nat 1).prodMap tendsto_id)).congr' ?_
  filter_upwards [(eventually_ge_atTop 1).prod_inl (𝓝 t₀)] with p hp
  simp only [Function.comp_apply, Prod.map_fst, Prod.map_snd, id, Nat.sub_add_cancel hp]

/-- An exponential comparison used for both bounds of `exists_abs_edgeFn_le`. -/
private theorem mul_exp_neg_le {C₀ s t u : ℝ} (hu : -u ≤ |s| - t / 2) :
    C₀ * Real.exp (-u) ≤ |C₀| * Real.exp |s| * Real.exp (-(t / 2)) := by
  rw [mul_assoc, ← Real.exp_add]
  exact mul_le_mul (le_abs_self _) (Real.exp_le_exp.2 (by linarith)) (Real.exp_pos _).le
    (abs_nonneg _)

/-- The bound for the index `m` at the centre `√(2(m+1))`, from the bound at its own centre:
the shifted edge variable is at least `t q` with `q ∈ [1/2, 1]`, and the ratio is at most `2`. -/
private theorem abs_edgeFn_succ_le {m : ℕ} (hm : m ≠ 0) {C₀ s t : ℝ} (ht : s ≤ t)
    (h₀ : ∀ σ ≥ min s 0, |edgeFn m m σ| ≤ C₀ * Real.exp (-σ)) :
    |edgeFn m (m + 1) t| ≤ 2 * |C₀| * Real.exp |s| * Real.exp (-(t / 2)) := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero hm
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hm
  have hs : -|s| ≤ t := (neg_abs_le s).trans ht
  rw [edgeFn_succ_eq hm]
  set q := ((m : ℝ) / (m + 1)) ^ ((1 : ℝ) / 6)
  have hx1 : (m : ℝ) / (m + 1) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
  have hx2 : (1 : ℝ) / 2 ≤ (m : ℝ) / (m + 1) := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    linarith
  have hq1 : q ≤ 1 := Real.rpow_le_one (by positivity) hx1 (by norm_num)
  have hq2 : 1 / 2 ≤ q := hx2.trans (Real.self_le_rpow_of_le_one (by positivity) hx1 (by norm_num))
  have hw : 0 ≤ √2 * (m : ℝ) ^ ((1 : ℝ) / 6) * (√(2 * (m + 1 : ℝ)) - √(2 * m)) := by
    have : √(2 * (m : ℝ)) ≤ √(2 * (m + 1 : ℝ)) := Real.sqrt_le_sqrt (by linarith)
    have : 0 ≤ (m : ℝ) ^ ((1 : ℝ) / 6) := Real.rpow_nonneg hm0.le _
    positivity
  have hshift : t * q ≤ edgeShift m t := by
    simp only [edgeShift, q]
    linarith
  have hratio : ((m + 1 : ℝ) / m) ^ ((1 : ℝ) / 12) ≤ 2 :=
    (Real.rpow_le_self_of_one_le ((le_div_iff₀ hm0).2 (by linarith)) (by norm_num)).trans
      ((div_le_iff₀ hm0).2 (by linarith))
  have hq0 : 0 ≤ q := by linarith
  have hge : min s 0 ≤ edgeShift m t := by
    rcases le_or_gt 0 t with h | h
    · exact (min_le_right _ _).trans (by nlinarith [mul_nonneg h hq0])
    · exact (min_le_left _ _).trans (ht.trans (by nlinarith [mul_le_mul_of_nonpos_left hq1 h.le]))
  have hu : -edgeShift m t ≤ |s| - t / 2 := by
    rcases le_or_gt 0 t with h | h
    · nlinarith [mul_le_mul_of_nonneg_left hq2 h, abs_nonneg s]
    · nlinarith [mul_le_mul_of_nonpos_left hq1 h.le, abs_nonneg s]
  rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (by positivity) _)]
  calc ((m + 1 : ℝ) / m) ^ ((1 : ℝ) / 12) * |edgeFn m m (edgeShift m t)|
      ≤ 2 * (|C₀| * Real.exp |s| * Real.exp (-(t / 2))) :=
        mul_le_mul hratio ((h₀ _ hge).trans (mul_exp_neg_le hu)) (abs_nonneg _) zero_le_two
    _ = _ := by ring

/-- **Uniform bounds for the rescaled Hermite functions of indices `n` and `n - 1`** at the
centre `√(2n)`: on `[s, ∞)` both are at most `C e^{-t/2}` for large `n`. -/
private theorem exists_abs_edgeFn_le (s : ℝ) :
    ∃ C : ℝ, ∃ N : ℕ, ∀ n ≥ N, ∀ t ≥ s, |edgeFn n n t| ≤ C * Real.exp (-(t / 2)) ∧
      |edgeFn (n - 1) n t| ≤ C * Real.exp (-(t / 2)) := by
  obtain ⟨C₀, N₀, h₀⟩ := exists_abs_hermiteFunction_edge_le (min s 0)
  refine ⟨2 * |C₀| * Real.exp |s|, N₀ + 2, fun n hn t ht => ⟨?_, ?_⟩⟩
  · refine (h₀ n (by omega) t ((min_le_left _ _).trans ht)).trans
      ((mul_exp_neg_le (C₀ := C₀) (s := s) (t := t) (u := t)
        (by linarith [abs_nonneg s, (neg_abs_le s).trans ht])).trans ?_)
    have : 0 ≤ |C₀| * Real.exp |s| * Real.exp (-(t / 2)) := by positivity
    nlinarith
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [Nat.add_sub_cancel]
    exact abs_edgeFn_succ_le (by omega) ht fun σ hσ => h₀ m (by omega) σ hσ

/-- The integrand of `edge_kernel_eq` is dominated by `2 C² e^{-σ/2} e^{-σ'/2} e^{-ζ}`. -/
private theorem norm_edgeIntegrand_le {C s : ℝ} {n : ℕ}
    (h : ∀ t ≥ s, |edgeFn n n t| ≤ C * Real.exp (-(t / 2)) ∧
      |edgeFn (n - 1) n t| ≤ C * Real.exp (-(t / 2)))
    {σ σ' ζ : ℝ} (hσ : s ≤ σ) (hσ' : s ≤ σ') (hζ : 0 ≤ ζ) :
    ‖edgeFn (n - 1) n (σ + ζ) * edgeFn n n (σ' + ζ) +
        edgeFn n n (σ + ζ) * edgeFn (n - 1) n (σ' + ζ)‖ ≤
      2 * C ^ 2 * Real.exp (-(σ / 2)) * Real.exp (-(σ' / 2)) * Real.exp (-ζ) := by
  obtain ⟨h1, h2⟩ := h (σ + ζ) (by linarith)
  obtain ⟨h3, h4⟩ := h (σ' + ζ) (by linarith)
  have hC : 0 ≤ C := by
    by_contra hC
    have : C * Real.exp (-((σ + ζ) / 2)) < 0 :=
      mul_neg_of_neg_of_pos (not_le.1 hC) (Real.exp_pos _)
    linarith [abs_nonneg (edgeFn n n (σ + ζ))]
  have he : Real.exp (-((σ + ζ) / 2)) * Real.exp (-((σ' + ζ) / 2)) =
      Real.exp (-(σ / 2)) * Real.exp (-(σ' / 2)) * Real.exp (-ζ) := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  rw [Real.norm_eq_abs]
  calc |edgeFn (n - 1) n (σ + ζ) * edgeFn n n (σ' + ζ) +
        edgeFn n n (σ + ζ) * edgeFn (n - 1) n (σ' + ζ)|
      ≤ |edgeFn (n - 1) n (σ + ζ)| * |edgeFn n n (σ' + ζ)| +
          |edgeFn n n (σ + ζ)| * |edgeFn (n - 1) n (σ' + ζ)| := by
        rw [← abs_mul, ← abs_mul]
        exact abs_add_le _ _
    _ ≤ C * Real.exp (-((σ + ζ) / 2)) * (C * Real.exp (-((σ' + ζ) / 2))) +
          C * Real.exp (-((σ + ζ) / 2)) * (C * Real.exp (-((σ' + ζ) / 2))) := by
        gcongr
    _ = 2 * C ^ 2 * (Real.exp (-((σ + ζ) / 2)) * Real.exp (-((σ' + ζ) / 2))) := by ring
    _ = _ := by rw [he]; ring

/-- The edge-rescaled Hermite functions are continuous. -/
private theorem continuous_edgeFn (m n : ℕ) : Continuous (edgeFn m n) :=
  continuous_const.mul ((continuous_hermiteFunction m).comp
    (continuous_const.add (continuous_id.div_const _)))

/-- The majorant `2 C² e^{-σ/2} e^{-σ'/2} e^{-ζ}` is integrable on `(0, ∞)`. -/
private theorem integrableOn_edgeMajorant (C σ σ' : ℝ) :
    IntegrableOn (fun ζ : ℝ => 2 * C ^ 2 * Real.exp (-(σ / 2)) * Real.exp (-(σ' / 2)) *
      Real.exp (-ζ)) (Ioi 0) := by
  have h : IntegrableOn (fun ζ : ℝ => Real.exp (-ζ)) (Ioi 0) := by
    simpa using exp_neg_integrableOn_Ioi 0 one_pos
  exact h.const_mul _

/-- The integrand of `edge_kernel_eq` converges jointly in the size and the points. -/
private theorem tendsto_edgeIntegrand (σ₀ σ₀' ζ : ℝ) :
    Tendsto (fun p : ℕ × (ℝ × ℝ) =>
      edgeFn (p.1 - 1) p.1 (p.2.1 + ζ) * edgeFn p.1 p.1 (p.2.2 + ζ) +
        edgeFn p.1 p.1 (p.2.1 + ζ) * edgeFn (p.1 - 1) p.1 (p.2.2 + ζ)) (atTop ×ˢ 𝓝 (σ₀, σ₀'))
      (𝓝 (Real.airyAi (σ₀ + ζ) * Real.airyAi (σ₀' + ζ) +
        Real.airyAi (σ₀ + ζ) * Real.airyAi (σ₀' + ζ))) := by
  have h₁ : Tendsto (fun p : ℕ × (ℝ × ℝ) => (p.1, p.2.1 + ζ)) (atTop ×ˢ 𝓝 (σ₀, σ₀'))
      (atTop ×ˢ 𝓝 (σ₀ + ζ)) :=
    tendsto_fst.prodMk (((continuous_fst.tendsto _).comp tendsto_snd).add_const ζ)
  have h₂ : Tendsto (fun p : ℕ × (ℝ × ℝ) => (p.1, p.2.2 + ζ)) (atTop ×ˢ 𝓝 (σ₀, σ₀'))
      (atTop ×ˢ 𝓝 (σ₀' + ζ)) :=
    tendsto_fst.prodMk (((continuous_snd.tendsto _).comp tendsto_snd).add_const ζ)
  have e₁ := (tendsto_edgeFn_pred (σ₀ + ζ)).comp h₁
  have e₂ := (tendsto_edgeFn_self (σ₀' + ζ)).comp h₂
  have e₃ := (tendsto_edgeFn_self (σ₀ + ζ)).comp h₁
  have e₄ := (tendsto_edgeFn_pred (σ₀' + ζ)).comp h₂
  simp only [Function.comp_def] at e₁ e₂ e₃ e₄
  exact (e₁.mul e₂).add (e₃.mul e₄)

/-! ### The edge limit of the Hermite kernel -/

/-- **The soft-edge limit of the Hermite kernel**, jointly in the size and the points:
`n^{-2/3} Kₙ(2 + σ n^{-2/3}, 2 + σ' n^{-2/3}) → K_Ai(σ₀, σ₀')` as `n → ∞` and
`(σ, σ') → (σ₀, σ₀')`. -/
theorem tendsto_hermiteKernel_edge (σ₀ σ₀' : ℝ) :
    Tendsto (fun p : ℕ × (ℝ × ℝ) => (p.1 : ℝ) ^ (-(2 / 3 : ℝ)) *
      hermiteKernel p.1 (2 + p.2.1 * (p.1 : ℝ) ^ (-(2 / 3 : ℝ)))
        (2 + p.2.2 * (p.1 : ℝ) ^ (-(2 / 3 : ℝ))))
      (atTop ×ˢ 𝓝 (σ₀, σ₀')) (𝓝 (airyKernel σ₀ σ₀')) := by
  set s := min σ₀ σ₀' - 1
  obtain ⟨C, N, hC⟩ := exists_abs_edgeFn_le s
  have hs : s < σ₀ ∧ s < σ₀' :=
    ⟨by linarith [min_le_left σ₀ σ₀'], by linarith [min_le_right σ₀ σ₀']⟩
  have hnear : ∀ᶠ q : ℝ × ℝ in 𝓝 (σ₀, σ₀'), s ≤ q.1 ∧ s ≤ q.2 :=
    ((continuous_fst.tendsto _).eventually (le_mem_nhds hs.1)).and
      ((continuous_snd.tendsto _).eventually (le_mem_nhds hs.2))
  set F : ℕ × (ℝ × ℝ) → ℝ → ℝ := fun p ζ =>
    edgeFn (p.1 - 1) p.1 (p.2.1 + ζ) * edgeFn p.1 p.1 (p.2.2 + ζ) +
      edgeFn p.1 p.1 (p.2.1 + ζ) * edgeFn (p.1 - 1) p.1 (p.2.2 + ζ) with hF
  have hmeas (p : ℕ × (ℝ × ℝ)) : AEStronglyMeasurable (F p) (volume.restrict (Ioi 0)) :=
    Continuous.aestronglyMeasurable
      ((((continuous_edgeFn _ _).comp (continuous_const.add continuous_id)).mul
        ((continuous_edgeFn _ _).comp (continuous_const.add continuous_id))).add
      (((continuous_edgeFn _ _).comp (continuous_const.add continuous_id)).mul
        ((continuous_edgeFn _ _).comp (continuous_const.add continuous_id))))
  have hbound : ∀ᶠ p in atTop ×ˢ 𝓝 (σ₀, σ₀'), ∀ᵐ ζ ∂volume.restrict (Ioi 0),
      ‖F p ζ‖ ≤ 2 * C ^ 2 * Real.exp (-(s / 2)) * Real.exp (-(s / 2)) * Real.exp (-ζ) := by
    filter_upwards [(eventually_ge_atTop N).prod_mk hnear] with p hp
    refine (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun ζ hζ => ?_)
    refine (norm_edgeIntegrand_le (hC p.1 hp.1) hp.2.1 hp.2.2 (le_of_lt hζ)).trans ?_
    gcongr
    exacts [hp.2.1, hp.2.2]
  have hH := tendsto_integral_filter_of_dominated_convergence _
    (Eventually.of_forall hmeas) hbound (integrableOn_edgeMajorant C s s)
    (ae_of_all _ (tendsto_edgeIntegrand σ₀ σ₀'))
  have hval : 2⁻¹ * ∫ ζ in Ioi (0 : ℝ), (Real.airyAi (σ₀ + ζ) * Real.airyAi (σ₀' + ζ) +
      Real.airyAi (σ₀ + ζ) * Real.airyAi (σ₀' + ζ)) = airyKernel σ₀ σ₀' := by
    simp_rw [← two_mul]
    rw [integral_const_mul, airyKernel_def]
    ring
  rw [← hval]
  refine (hH.const_mul 2⁻¹).congr' ?_
  filter_upwards [(eventually_ne_atTop 0).prod_inl (𝓝 (σ₀, σ₀'))] with p hp
  rw [hF]
  exact (edge_kernel_eq hp p.2.1 p.2.2).symm

/-- **Locally uniform soft-edge limit of the Hermite kernel**:
`n^{-2/3} Kₙ(2 + σ n^{-2/3}, 2 + σ' n^{-2/3}) → K_Ai(σ, σ')` uniformly on compact subsets of
`ℝ²`. -/
theorem tendstoLocallyUniformly_hermiteKernel_edge :
    TendstoLocallyUniformly (fun n : ℕ => Function.uncurry fun σ σ' : ℝ =>
      (n : ℝ) ^ (-(2 / 3 : ℝ)) *
        hermiteKernel n (2 + σ * (n : ℝ) ^ (-(2 / 3 : ℝ))) (2 + σ' * (n : ℝ) ^ (-(2 / 3 : ℝ))))
      (Function.uncurry airyKernel) atTop := by
  rw [← tendstoLocallyUniformlyOn_univ,
    isOpen_univ.tendstoLocallyUniformlyOn_iff_forall_tendsto_of_continuousOn
      continuous_airyKernel.continuousOn]
  exact fun x _ => tendsto_hermiteKernel_edge x.1 x.2

/-- **Uniform exponential bound for the edge-rescaled Hermite kernel**: for every `s` there are
`C` and `N` with `|n^{-2/3} Kₙ(2 + σ n^{-2/3}, 2 + σ' n^{-2/3})| ≤ C e^{-σ/2} e^{-σ'/2}` for all
`n ≥ N` and `σ, σ' ≥ s`. -/
theorem exists_abs_hermiteKernel_edge_le (s : ℝ) :
    ∃ C : ℝ, ∃ N : ℕ, ∀ n ≥ N, ∀ σ σ' : ℝ, s ≤ σ → s ≤ σ' →
      |(n : ℝ) ^ (-(2 / 3 : ℝ)) *
        hermiteKernel n (2 + σ * (n : ℝ) ^ (-(2 / 3 : ℝ))) (2 + σ' * (n : ℝ) ^ (-(2 / 3 : ℝ)))| ≤
        C * Real.exp (-(σ / 2)) * Real.exp (-(σ' / 2)) := by
  obtain ⟨C, N, hC⟩ := exists_abs_edgeFn_le s
  refine ⟨C ^ 2, N + 1, fun n hn σ σ' hσ hσ' => ?_⟩
  rw [edge_kernel_eq (by omega) σ σ', abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹),
    ← Real.norm_eq_abs]
  have h := norm_integral_le_of_norm_le (integrableOn_edgeMajorant C σ σ')
    ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun ζ hζ =>
      norm_edgeIntegrand_le (hC n (by omega)) hσ hσ' (le_of_lt hζ)))
  rw [integral_const_mul, integral_exp_neg_Ioi_zero, mul_one] at h
  calc 2⁻¹ * ‖∫ ζ in Ioi (0 : ℝ), (edgeFn (n - 1) n (σ + ζ) * edgeFn n n (σ' + ζ) +
        edgeFn n n (σ + ζ) * edgeFn (n - 1) n (σ' + ζ))‖
      ≤ 2⁻¹ * (2 * C ^ 2 * Real.exp (-(σ / 2)) * Real.exp (-(σ' / 2))) := by gcongr
    _ = _ := by ring

end TauCeti.Probability
