/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumericalAnalysis.GradedMesh
public import TauCeti.MeasureTheory.Integral.RpowLaplace
import TauCeti.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.SpecialFunctions.Pow.Bounds
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Partition
import TauCeti.MeasureTheory.Integral.IntervalIntegral.PowerBounds
import TauCeti.Order.Fin.Basic

/-!
# Error propagation for weakly singular Volterra collocation

At a collocation point the error is the integral of the earlier errors against a kernel
row. An integrable majorant permits a singularity at that point. Weighting by an exponential
as in `TauCeti.volterra_weaklySingular_existsUnique_solution_clm` makes this integral small
by `TauCeti.integral_sub_rpow_mul_exp_neg_le`. The weight varies by a bounded factor within
each sufficiently short cell, so the estimate controls both traces at every mesh point.

* `IsVolterraCollocation.abs_sub_eval_le_of_nodal_bound` converts a local interpolation
  estimate into a global bound on any sufficiently fine mesh.
* `exists_graded_volterraCollocation_error_le_of_rpow_bound` applies this to a power mesh.
* `exists_graded_volterraCollocation_error_le_of_deriv_bound` derives the initial variation
  estimate from the equation for a Lipschitz right-hand side.

For a solution with power growth at zero and a corresponding bound on its highest
derivative, this gives the graded mesh rate of H. Brunner, *Collocation Methods for
Volterra Integral and Related Functional Differential Equations*, Cambridge University Press,
2004, Theorem 6.2.9, p. 377. The derivative estimate on the solution is a hypothesis here.
-/

public section

open Set Finset MeasureTheory Polynomial Filter Real

namespace TauCeti

variable {N m : ℕ} {T h α : ℝ} {t : Fin (N + 1) → ℝ} {c : Fin m → ℝ}
  {K : ℝ → ℝ → ℝ} {g y : ℝ → ℝ} {p : Fin N → ℝ[X]}

/-- A common integrable majorant of the absolute kernel-weighted errors on the cells
up to a collocation point bounds the nodal error by its integral. -/
theorem IsVolterraCollocation.abs_sub_eval_le_integral (hp : IsVolterraCollocation t c K g p)
    (ht : Monotone t) (h0 : t 0 = 0) {i : Fin N} {j : Fin m} {τ : ℝ}
    (hτ : t i.castSucc + c j * (t i.succ - t i.castSucc) = τ) (ha : t i.castSucc ≤ τ)
    (hb : τ ≤ t i.succ) (hK : IntervalIntegrable (K τ) volume 0 τ)
    (hy : IntervalIntegrable (fun s ↦ K τ s * y s) volume 0 τ)
    (heq : y τ = g τ + ∫ s in (0 : ℝ)..τ, K τ s * y s)
    {F : ℝ → ℝ} (hF : IntervalIntegrable F volume 0 τ)
    (he : ∀ k ≤ i, ∀ s ∈ Icc (t k.castSucc) (t k.succ), s ≤ τ →
      |K τ s * (y s - (p k).eval s)| ≤ F s) :
    |y τ - (p i).eval τ| ≤ ∫ s in (0 : ℝ)..τ, F s := by
  have hcell (k : Fin N) (hk : k ≤ i) {b : ℝ} (ha' : t k.castSucc ≤ b) (hb' : b ≤ t k.succ)
      (hbτ : b ≤ τ) : |∫ s in t k.castSucc..b, K τ s * (y s - (p k).eval s)| ≤
        ∫ s in t k.castSucc..b, F s := by
    have hn := h0.ge.trans (ht (Fin.zero_le k.castSucc))
    rw [← Real.norm_eq_abs]
    refine intervalIntegral.norm_integral_le_of_norm_le ha' (ae_of_all _ fun s hs ↦ ?_)
      (hF.mono_set ?_)
    · rw [Real.norm_eq_abs]
      exact he k hk s ⟨hs.1.le, hs.2.trans hb'⟩ (hs.2.trans hbτ)
    · rw [uIcc_of_le ha', uIcc_of_le (hn.trans (ha'.trans hbτ))]
      exact Icc_subset_Icc hn hbτ
  have hsplit := ht.integral_eq_sum_add ha (f := F) (μ := volume) (by rwa [h0])
  rw [h0] at hsplit
  rw [hp.sub_eval_eq ht h0 hτ ha hK hy heq, hsplit]
  refine (abs_add_le _ _).trans (add_le_add ((abs_sum_le_sum_abs _ _).trans ?_)
    (hcell i le_rfl ha hb le_rfl))
  refine sum_le_sum fun k hk ↦ ?_
  have hki : k < i := (mem_filter.mp hk).2
  obtain ⟨hk₁, hk₂⟩ := ht.succ_mem_Icc_of_lt hki ha
  exact hcell k hki.le hk₁ le_rfl hk₂

/-- For a weakly singular kernel bounded by `B (τ - s)^(-α)`, if all earlier errors
are at most `E exp(Ls)`, the corresponding nodal error divided by `exp(Lτ)` is at most
`B E Γ(1 - α) / L^(1 - α)`. -/
theorem IsVolterraCollocation.abs_sub_eval_le_mul_exp
    (hp : IsVolterraCollocation t c (fun x s ↦ (x - s) ^ (-α) * K x s) g p)
    (ht : IsVolterraMesh T h t) (hα : α < 1)
    (hK : ContinuousOn (Function.uncurry K) (volterraTriangle T))
    {i : Fin N} {j : Fin m} {τ B L E : ℝ} (hy : ContinuousOn y (Icc 0 τ))
    (hτ : t i.castSucc + c j * (t i.succ - t i.castSucc) = τ)
    (hi : τ ∈ Icc (t i.castSucc) (t i.succ))
    (heq : y τ = g τ + ∫ s in (0 : ℝ)..τ, (τ - s) ^ (-α) * K τ s * y s)
    (hB : ∀ s ∈ Icc 0 τ, |K τ s| ≤ B) (hL : 0 < L)
    (he : ∀ k ≤ i, ∀ s ∈ Icc (t k.castSucc) (t k.succ), s ≤ τ →
      |y s - (p k).eval s| ≤ E * exp (L * s)) :
    |y τ - (p i).eval τ| ≤ B * E * exp (L * τ) * ((1 / L) ^ (1 - α) * Gamma (1 - α)) := by
  have ht₀ := (ht.nonneg _).trans hi.1
  have htT := hi.2.trans (ht.le _)
  have hint {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 τ)) :=
    intervalIntegrable_sub_rpow_mul_volterra_mul hα hK le_rfl ht₀ le_rfl htT hf
  have hk : IntervalIntegrable (fun s ↦ (τ - s) ^ (-α) * K τ s) volume 0 τ := by
    simpa only [mul_one] using hint (f := fun _ ↦ 1) continuousOn_const
  have hB₀ := (abs_nonneg _).trans (hB τ ⟨ht₀, le_rfl⟩)
  have := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (he i le_rfl τ hi le_rfl))
    (exp_pos _)
  have hF : IntervalIntegrable (fun s ↦ (τ - s) ^ (-α) * exp (-(L * (τ - s)))) volume 0 τ :=
    (intervalIntegrable_sub_rpow (by linarith) 0 τ).mul_continuousOn (by fun_prop)
  refine (hp.abs_sub_eval_le_integral ht.strictMono.monotone ht.apply_zero hτ hi.1 hi.2 hk
    (hint hy) heq
    (hF.const_mul (B * E * exp (L * τ))) ?_).trans ?_
  · intro k hk' s hs hsτ
    have h₀ := Real.rpow_nonneg (sub_nonneg.mpr hsτ) (-α)
    rw [abs_mul, abs_mul, abs_of_nonneg h₀]
    refine (mul_le_mul (mul_le_mul_of_nonneg_left (hB s ⟨(ht.nonneg _).trans hs.1, hsτ⟩) h₀)
      (he k hk' s hs hsτ) (abs_nonneg _) (mul_nonneg h₀ hB₀)).trans_eq ?_
    rw [show L * s = L * τ + -(L * (τ - s)) by ring, exp_add]
    ring
  · rw [intervalIntegral.integral_const_mul]
    exact mul_le_mul_of_nonneg_left (integral_sub_rpow_mul_exp_neg_le hα hL ht₀) (by positivity)

/-- Maximize over the disjoint union of closed cells, retaining both endpoint traces. -/
private theorem exists_max_weighted_error (ht : IsVolterraMesh T h t)
    (hy : ContinuousOn y (Icc 0 T)) (p : Fin N → ℝ[X]) (L : ℝ) [Nonempty (Fin N)] :
    ∃ E ≥ 0, (∀ k : Fin N, ∀ s ∈ Icc (t k.castSucc) (t k.succ),
      |y s - (p k).eval s| ≤ E * exp (L * s)) ∧
      ∃ i : Fin N, ∃ x ∈ Icc (t i.castSucc) (t i.succ),
        |y x - (p i).eval x| = E * exp (L * x) := by
  let e (k : Fin N) (s : ℝ) := |y s - (p k).eval s| / exp (L * s)
  have hcont (k : Fin N) : ContinuousOn (e k) (Icc (t k.castSucc) (t k.succ)) := by
    have hsub := Icc_subset_Icc (ht.nonneg k.castSucc) (ht.le k.succ)
    exact ((hy.mono hsub).sub (p k).continuous.continuousOn).abs.div
      (by fun_prop) (fun _ _ ↦ (exp_pos _).ne')
  choose x hx hmax using fun k ↦ isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr (sub_pos.mp (ht.sub_pos k)).le) (hcont k)
  obtain ⟨i, _, hi⟩ := univ.exists_max_image (fun k ↦ e k (x k)) univ_nonempty
  refine ⟨e i (x i), by unfold e; positivity, fun k s hs ↦ ?_, i, x i, hx i, ?_⟩
  · exact (div_le_iff₀ (exp_pos _)).mp ((isMaxOn_iff.mp (hmax k) s hs).trans (hi k (mem_univ _)))
  · exact (div_eq_iff (exp_pos _).ne').mp rfl

/-- Stability of weakly singular collocation on fine meshes. Suppose the cell error is at
most `D` plus `A` times any bound on the nodal errors in that cell. When exponential damping
at rate `L` reduces the amplified integral to at most one half and every step is at most
`1/L`, the error on all cells is at most `2D exp(LT)`. -/
theorem IsVolterraCollocation.abs_sub_eval_le_of_nodal_bound
    (hp : IsVolterraCollocation t c (fun x s ↦ (x - s) ^ (-α) * K x s) g p)
    (ht : IsVolterraMesh T h t) (hc01 : ∀ j, c j ∈ Icc (0 : ℝ) 1)
    (hα : α < 1) (hK : ContinuousOn (Function.uncurry K) (volterraTriangle T))
    (hy : ContinuousOn y (Icc 0 T))
    (heq : ∀ x ∈ Icc 0 T, y x = g x + ∫ s in (0 : ℝ)..x, (x - s) ^ (-α) * K x s * y s)
    {A B D L : ℝ} (hB : ∀ x ∈ volterraTriangle T, |K x.1 x.2| ≤ B)
    (hL : 0 < L) (hh : h ≤ 1 / L)
    (hsmall : A * B * exp 1 * Gamma (1 - α) * (1 / L) ^ (1 - α) ≤ 1 / 2)
    (hlocal : ∀ (i : Fin N) (ε : ℝ),
      (∀ j, let τ := t i.castSucc + c j * (t i.succ - t i.castSucc)
            |y τ - (p i).eval τ| ≤ ε) →
      ∀ x ∈ Icc (t i.castSucc) (t i.succ), |y x - (p i).eval x| ≤ D + A * ε)
    (k : Fin N) {s : ℝ} (hs : s ∈ Icc (t k.castSucc) (t k.succ)) :
    |y s - (p k).eval s| ≤ 2 * D * exp (L * T) := by
  have : Nonempty (Fin N) := ⟨k⟩
  obtain ⟨E, hE, hbound, i, x, hx, hmax⟩ := exists_max_weighted_error ht hy p L
  have hB₀ := (abs_nonneg _).trans (hB (x, x) (mem_volterraTriangle.mpr
    ⟨(ht.nonneg _).trans hx.1, le_rfl, hx.2.trans (ht.le _)⟩))
  let ε := B * E * exp (1 + L * x) * ((1 / L) ^ (1 - α) * Gamma (1 - α))
  have hnode (j : Fin m) :
      let τ := t i.castSucc + c j * (t i.succ - t i.castSucc)
      |y τ - (p i).eval τ| ≤ ε := by
    intro τ
    have hτ : τ ∈ Icc (t i.castSucc) (t i.succ) := by
      have hab := (sub_pos.mp (ht.sub_pos i)).le
      simp only [τ]
      simpa only [smul_eq_mul] using (convex_Icc _ _).add_smul_sub_mem
        (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) (hc01 j)
    have hτT := Icc_subset_Icc (ht.nonneg i.castSucc) (ht.le i.succ) hτ
    refine (hp.abs_sub_eval_le_mul_exp ht hα hK
      (hy.mono (Icc_subset_Icc_right hτT.2)) rfl hτ (heq _ hτT)
      (fun z hz ↦ hB (τ, z) (mem_volterraTriangle.mpr ⟨hz.1, hz.2, hτT.2⟩))
      hL (fun l _ z hz _ ↦ hbound l z hz)).trans ?_
    have hstep := (le_div_iff₀ hL).mp ((ht.sub_le i).trans hh)
    have := Gamma_pos_of_pos (sub_pos.mpr hα)
    unfold ε
    gcongr
    nlinarith [hx.1, hτ.2]
  have herror := hlocal i ε hnode x hx
  have hhalf : A * ε ≤ E * exp (L * x) / 2 := by
    unfold ε
    rw [exp_add]
    linarith only [mul_le_mul_of_nonneg_right hsmall
      (by positivity : 0 ≤ E * exp (L * x))]
  have hlow : E ≤ E * exp (L * x) :=
    le_mul_of_one_le_right hE (one_le_exp (mul_nonneg hL.le ((ht.nonneg _).trans hx.1)))
  have hED : E ≤ 2 * D := by linarith only [hmax, herror, hhalf, hlow]
  exact (hbound k s hs).trans (mul_le_mul hED
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hs.2.trans (ht.le _)) hL.le))
    (exp_pos _).le (hE.trans hED))

/-- Graded collocation for a solution with a power singularity. For grading `r ≥ 1`,
a solution varying by `O(t^β)` at zero with `m`-th derivative of size `O(t^(β-m))` on
`(0,T]` has uniform collocation error of order `min(rβ,m)`. In particular the grading
`r = μ / (1 - α)` gives order `min(μ,m)` when `β = 1 - α`. -/
theorem exists_graded_volterraCollocation_error_le_of_rpow_bound
    (hm : 0 < m) (hT : 0 < T) {r : ℝ} (hr : 1 ≤ r) (hα : α < 1)
    (hc : Function.Injective c) (hc01 : ∀ j, c j ∈ Icc (0 : ℝ) 1)
    (hK : ContinuousOn (Function.uncurry K) (volterraTriangle T))
    (hy : ContinuousOn y (Icc 0 T))
    (heq : ∀ x ∈ Icc 0 T, y x = g x + ∫ s in (0 : ℝ)..x, (x - s) ^ (-α) * K x s * y s)
    {β B M : ℝ} (hβ : 0 ≤ β) (hβm : β ≤ m)
    (hy₀ : ∀ s ∈ Icc 0 T, |y s - y 0| ≤ B * s ^ β)
    (hd : ContDiffOn ℝ m y (Ioc 0 T))
    (hM : ∀ s ∈ Ioc 0 T, |iteratedDerivWithin m y (Ioc 0 T) s| ≤ M * s ^ (β - m)) :
    ∃ C ≥ 0, ∀ᶠ N : ℕ in atTop,
      let t := gradedMesh T r N
      let W := fun x s ↦ (x - s) ^ (-α) * K x s
      (∃! p : Fin N → ℝ[X], IsVolterraCollocation t c W g p) ∧
      ∀ p : Fin N → ℝ[X], IsVolterraCollocation t c W g p →
        ∀ i : Fin N, ∀ s ∈ Icc (t i.castSucc) (t i.succ),
          |y s - (p i).eval s| ≤ C * (T / N) ^ min (r * β) m := by
  obtain ⟨R, hR, hinterp⟩ := hd.exists_abs_sub_eval_le_gradedMesh hT hr hβ hβm hy₀ hM hc hc01
  obtain ⟨P, hP⟩ := (isCompact_volterraTriangle T).exists_bound_of_continuousOn hK
  let A := m * lebesgueConstant 0 1 univ c
  obtain ⟨δ, hδ, _, hsmall⟩ := Real.exists_pos_le_one_mul_rpow_le
    (A * P * exp 1 * Gamma (1 - α)) (sub_pos.mpr hα) one_half_pos
  let L := 1 / δ
  have hL : 0 < L := by unfold L; positivity
  refine ⟨2 * R * exp (L * T), by positivity, ?_⟩
  filter_upwards [eventually_gt_atTop 0,
    (tendsto_const_div_atTop_nhds_zero_nat (T * r)).eventually_le_const (one_div_pos.mpr hL),
    eventually_existsUnique_volterraCollocation_gradedMesh hm hT hr hα hc hc01 hK]
    with N hN hstep hsol
  refine ⟨hsol g, fun p hp i s hs ↦ ?_⟩
  have hlocal := fun j ↦ hinterp N j (p j) ((isVolterraCollocation_iff.mp hp).1 j)
  refine (hp.abs_sub_eval_le_of_nodal_bound (isVolterraMesh_gradedMesh hT hr hN)
    hc01 hα hK hy heq (B := P) ?_ hL hstep ?_ hlocal i hs).trans_eq (by ring)
  · simpa only [Function.uncurry_def, Real.norm_eq_abs] using hP
  · simpa only [L, one_div_one_div] using hsmall

/-- For a Lipschitz right-hand side, the equation supplies the required variation at zero.
If the solution is `Cᵐ` on `(0,T]` with `m`-th derivative bounded by `M t^(1-α-m)`,
grading by `μ / (1-α)` gives uniform error of order `min(μ,m)`. -/
theorem exists_graded_volterraCollocation_error_le_of_deriv_bound
    (hm : 0 < m) (hT : 0 < T) (hα : α ∈ Ico (0 : ℝ) 1) {μ : ℝ} (hμ : 1 - α ≤ μ)
    (hc : Function.Injective c) (hc01 : ∀ j, c j ∈ Icc (0 : ℝ) 1)
    (hK : ContinuousOn (Function.uncurry K) (volterraTriangle T))
    {G : NNReal} (hg : LipschitzOnWith G g (Icc 0 T)) (hy : ContinuousOn y (Icc 0 T))
    (heq : ∀ x ∈ Icc 0 T, y x = g x + ∫ s in (0 : ℝ)..x, (x - s) ^ (-α) * K x s * y s)
    (hd : ContDiffOn ℝ m y (Ioc 0 T)) {M : ℝ}
    (hM : ∀ s ∈ Ioc 0 T, |iteratedDerivWithin m y (Ioc 0 T) s| ≤ M * s ^ (1 - α - m)) :
    ∃ C ≥ 0, ∀ᶠ N : ℕ in atTop,
      let t := gradedMesh T (μ / (1 - α)) N
      let W := fun x s ↦ (x - s) ^ (-α) * K x s
      (∃! p : Fin N → ℝ[X], IsVolterraCollocation t c W g p) ∧
      ∀ p : Fin N → ℝ[X], IsVolterraCollocation t c W g p →
        ∀ i : Fin N, ∀ s ∈ Icc (t i.castSucc) (t i.succ),
          |y s - (p i).eval s| ≤ C * (T / N) ^ min μ m := by
  have hβ := sub_pos.mpr hα.2
  have hr := (one_le_div hβ).mpr hμ
  have hβm : 1 - α ≤ m := (sub_le_self _ hα.1).trans (by exact_mod_cast hm)
  have hxy : ContinuousOn (fun x : ℝ × ℝ ↦ y x.2) (volterraTriangle T) :=
    hy.comp continuous_snd.continuousOn fun x hx ↦ by
      obtain ⟨h₀, h₁, h₂⟩ := mem_volterraTriangle.mp hx
      exact ⟨h₀, h₁.trans h₂⟩
  obtain ⟨P, hP⟩ := (isCompact_volterraTriangle T).exists_bound_of_continuousOn (hK.mul hxy)
  have hvar (x : ℝ) (hx : x ∈ Icc 0 T) :
      |y x - y 0| ≤ (G * T ^ α + P / (1 - α)) * x ^ (1 - α) := by
    have h₀ : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
    have hzero : y 0 = g 0 := by simpa using heq 0 h₀
    rw [heq x hx, hzero, add_sub_right_comm, add_mul]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · have hdist := hg.dist_le_mul x hx 0 h₀
      rw [Real.dist_eq, Real.dist_eq, sub_zero, abs_of_nonneg hx.1] at hdist
      refine hdist.trans ?_
      calc
        _ = G * x ^ α * x ^ (1 - α) := by
          rw [mul_assoc, ← Real.rpow_add' hx.1 (by linarith : α + (1 - α) ≠ 0)]
          simp
        _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow hx.1 hx.2 hα.1) G.coe_nonneg) (Real.rpow_nonneg hx.1 _)
    · rw [← Real.norm_eq_abs]
      refine (TauCeti.intervalIntegral.norm_integral_le_of_norm_le_mul_sub_rpow_left
        (K := P) (u := -α) (by linarith [hα.2]) hx.1 ?_).trans_eq ?_
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
        rw [mul_assoc, norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hs.2) _),
          mul_comm P]
        exact mul_le_mul_of_nonneg_left (hP (x, s)
          (mem_volterraTriangle.mpr ⟨hs.1.le, hs.2, hx.2⟩))
          (Real.rpow_nonneg (sub_nonneg.mpr hs.2) _)
      · rw [sub_zero, neg_add_eq_sub]
        ring
  simpa only [div_mul_cancel₀ μ hβ.ne'] using
    exists_graded_volterraCollocation_error_le_of_rpow_bound hm hT hr hα.2 hc hc01 hK hy heq
      hβ.le hβm hvar hd hM

end TauCeti
