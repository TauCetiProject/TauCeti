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
import TauCeti.MeasureTheory.Integral.Kernel.Volterra.WeaklySingular.Regularity

/-!
# Error propagation for weakly singular Volterra collocation

At a collocation point the error is the integral of the earlier errors against a kernel
row. An integrable majorant permits a singularity at that point. Weighting by an exponential
as in `TauCeti.volterra_weaklySingular_existsUnique_solution_clm` makes this integral small
by `TauCeti.integral_sub_rpow_mul_exp_neg_le`. The weight varies by a bounded factor within
each sufficiently short cell, so the estimate controls both traces at every mesh point.

* `IsVolterraCollocation.abs_sub_eval_le_of_local_error_le` converts a local interpolation
  estimate into a global bound on any sufficiently fine mesh.
* `eventually_existsUnique_volterraCollocation_gradedMesh` gives unique solvability
  for all sufficiently large numbers of cells.
* `exists_graded_volterraCollocation_error_le_of_abs_iteratedDerivWithin_le` applies the local
  estimate to a power mesh, for a continuous solution whose `m`-th derivative is `O(t^(β-m))`.
* `exists_graded_volterraCollocation_error_le` assumes no derivative bounds on the supplied
  continuous solution. For a kernel factor and a right-hand side of class `Cᵐ`, `m > 0`, and
  `0 ≤ α < 1`, the grading `μ / (1 - α)` with `μ > 0` gives uniform error of order `min(μ, m)`.

For a continuous solution with a power bound on its highest derivative, this gives the graded mesh
rate of H. Brunner, *Collocation Methods for Volterra Integral and Related Functional Differential
Equations*, Cambridge University Press, 2004, Theorem 6.2.9, p. 377. The derivative estimate on the
solution is a hypothesis of
`exists_graded_volterraCollocation_error_le_of_abs_iteratedDerivWithin_le`; for data of class `Cᵐ`
it is `exists_norm_iteratedDerivWithin_le_of_volterra_weaklySingular`.
-/

public section

open Set Finset MeasureTheory Polynomial Filter Real

namespace TauCeti

variable {N m : ℕ} {T h α : ℝ} {t : Fin (N + 1) → ℝ} {c : Fin m → ℝ}
  {K : ℝ → ℝ → ℝ} {g y : ℝ → ℝ} {p : Fin N → ℝ[X]}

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
theorem IsVolterraCollocation.abs_sub_eval_le_of_local_error_le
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

/-- For a fixed grading exponent `r > 0`, sufficiently many cells ensure unique solvability of the
weakly singular collocation equations, uniformly in the right-hand side. -/
theorem eventually_existsUnique_volterraCollocation_gradedMesh {r : ℝ} (hm : 0 < m)
    (hT : 0 < T) (hr : 0 < r) (hα : α < 1)
    (hc : Function.Injective c) (hc01 : ∀ j, c j ∈ Icc (0 : ℝ) 1)
    (hK : ContinuousOn (Function.uncurry K) (volterraTriangle T)) :
    ∀ᶠ N : ℕ in atTop, ∀ g : ℝ → ℝ, ∃! p : Fin N → ℝ[X],
      IsVolterraCollocation (gradedMesh T r N) c (fun t s ↦ (t - s) ^ (-α) * K t s) g p := by
  obtain ⟨δ, hδ, hsol⟩ := existsUnique_volterraCollocation hm hα hc hc01 hK
  filter_upwards [eventually_gt_atTop 0,
    (tendsto_mul_max_div_rpow T hr).eventually_lt_const hδ] with N hN hstep g
  exact hsol g N _ _ (isVolterraMesh_gradedMesh hT hr hN) hstep

/-- Graded collocation for a solution with a power singularity. For grading `r > 0`, a continuous
solution with `m`-th derivative of size `O(t^(β-m))` on `(0,T]` has uniform collocation error of
order `min(rβ,m)`; for `β ≤ 0` this only says that the error is `O(N^(-rβ))`. In particular the
grading `r = μ / (1 - α)` gives order `min(μ,m)` when `β = 1 - α`. -/
theorem exists_graded_volterraCollocation_error_le_of_abs_iteratedDerivWithin_le
    (hm : 0 < m) (hT : 0 < T) {r : ℝ} (hr : 0 < r) (hα : α < 1)
    (hc : Function.Injective c) (hc01 : ∀ j, c j ∈ Icc (0 : ℝ) 1)
    (hK : ContinuousOn (Function.uncurry K) (volterraTriangle T))
    (hy : ContinuousOn y (Icc 0 T))
    (heq : ∀ x ∈ Icc 0 T, y x = g x + ∫ s in (0 : ℝ)..x, (x - s) ^ (-α) * K x s * y s)
    {β M : ℝ} (hd : ContDiffOn ℝ m y (Ioc 0 T))
    (hM : ∀ s ∈ Ioc 0 T, |iteratedDerivWithin m y (Ioc 0 T) s| ≤ M * s ^ (β - m)) :
    ∃ C ≥ 0, ∀ᶠ N : ℕ in atTop,
      let t := gradedMesh T r N
      let W := fun x s ↦ (x - s) ^ (-α) * K x s
      (∃! p : Fin N → ℝ[X], IsVolterraCollocation t c W g p) ∧
      ∀ p : Fin N → ℝ[X], IsVolterraCollocation t c W g p →
        ∀ i : Fin N, ∀ s ∈ Icc (t i.castSucc) (t i.succ),
          |y s - (p i).eval s| ≤ C * (T / N) ^ min (r * β) m := by
  obtain ⟨R, hR, hinterp⟩ := hd.exists_abs_sub_eval_le_gradedMesh hr.le hy hM hc hc01
  obtain ⟨P, hP⟩ := (isCompact_volterraTriangle T).exists_bound_of_continuousOn hK
  let A := m * lebesgueConstant 0 1 univ c
  obtain ⟨δ, hδ, _, hsmall⟩ := Real.exists_pos_le_one_mul_rpow_le
    (A * P * exp 1 * Gamma (1 - α)) (sub_pos.mpr hα) one_half_pos
  let L := 1 / δ
  have hL : 0 < L := by unfold L; positivity
  refine ⟨2 * R * exp (L * T), by positivity, ?_⟩
  filter_upwards [eventually_gt_atTop 0,
    (tendsto_mul_max_div_rpow T hr).eventually_le_const (one_div_pos.mpr hL),
    eventually_existsUnique_volterraCollocation_gradedMesh hm hT hr hα hc hc01 hK]
    with N hN hstep hsol
  refine ⟨hsol g, fun p hp i s hs ↦ ?_⟩
  have hlocal := fun j ↦ hinterp N j (p j) ((isVolterraCollocation_iff.mp hp).1 j)
  refine (hp.abs_sub_eval_le_of_local_error_le (isVolterraMesh_gradedMesh hT hr hN)
    hc01 hα hK hy heq (B := P) ?_ hL hstep ?_ hlocal i hs).trans_eq (by ring)
  · simpa only [Function.uncurry_def, Real.norm_eq_abs] using hP
  · simpa only [L, one_div_one_div] using hsmall

/-- **Graded meshes for weakly singular Volterra collocation.** Let `T > 0`, `m > 0`,
`0 ≤ α < 1` and `μ > 0`, let `K` be of class `Cᵐ` on the triangle `0 ≤ s ≤ t ≤ T` and `g` of class
`Cᵐ` on `[0, T]`, and let `y` be the continuous solution of the equation with the kernel
`(t - s)^(-α) K(t, s)`. For `m` distinct collocation parameters in `[0, 1]`, on the graded mesh with
exponent `μ / (1 - α)` and sufficiently many cells `N`, the collocation solution exists, is unique,
and has error at most `C (T / N)^min(μ, m)` on `[0, T]`, with `C` independent of `N`. For
`μ ≥ 1 - α` the exponent is at least `1`, and `μ = 1 - α` is the uniform mesh. -/
theorem exists_graded_volterraCollocation_error_le
    (hm : 0 < m) (hT : 0 < T) (hα : α ∈ Ico (0 : ℝ) 1) {μ : ℝ} (hμ : 0 < μ)
    (hc : Function.Injective c) (hc01 : ∀ j, c j ∈ Icc (0 : ℝ) 1)
    (hK : ContDiffOn ℝ m (Function.uncurry K) (volterraTriangle T))
    (hg : ContDiffOn ℝ m g (Icc 0 T)) (hy : ContinuousOn y (Icc 0 T))
    (heq : ∀ t ∈ Icc 0 T, y t = g t + ∫ s in (0 : ℝ)..t, (t - s) ^ (-α) * K t s * y s) :
    ∃ N₀ : ℕ, ∃ C : ℝ, ∀ N : ℕ, N₀ ≤ N →
      (∃! p : Fin N → ℝ[X], IsVolterraCollocation (gradedMesh T (μ / (1 - α)) N) c
        (fun t s ↦ (t - s) ^ (-α) * K t s) g p) ∧
      ∀ p : Fin N → ℝ[X], IsVolterraCollocation (gradedMesh T (μ / (1 - α)) N) c
          (fun t s ↦ (t - s) ^ (-α) * K t s) g p →
        ∀ i : Fin N, ∀ s ∈ Icc (gradedMesh T (μ / (1 - α)) N i.castSucc)
            (gradedMesh T (μ / (1 - α)) N i.succ),
          |y s - (p i).eval s| ≤ C * (T / N) ^ min μ m := by
  -- The regularity of the solution, with multiplication by `K` as an operator on `ℝ`.
  have hK' : ContDiffOn ℝ m (Function.uncurry fun t s ↦ K t s • ContinuousLinearMap.id ℝ ℝ)
      (volterraTriangle T) := ContDiffOn.smul (f := Function.uncurry K) hK contDiffOn_const
  have heq' : ∀ t ∈ Icc 0 T, y t = g t +
      ∫ s in (0 : ℝ)..t, (t - s) ^ (-α) • (K t s • ContinuousLinearMap.id ℝ ℝ) (y s) := by
    simpa only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, ← mul_assoc] using heq
  obtain ⟨M, -, hM⟩ := exists_norm_iteratedDerivWithin_le_of_volterra_weaklySingular hα
    (right_mem_Icc.2 hm) hK' hg hy heq'
  have hβ : 0 < 1 - α := sub_pos.2 hα.2
  obtain ⟨C, -, hC⟩ := exists_graded_volterraCollocation_error_le_of_abs_iteratedDerivWithin_le hm
    hT (div_pos hμ hβ) hα.2 hc hc01 hK.continuousOn hy heq
    (contDiffOn_Ioc_of_volterra_weaklySingular hα.2 (n := m) hK' hg hy heq') hM
  simp only [div_mul_cancel₀ μ hβ.ne'] at hC
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 hC
  exact ⟨N₀, C, hN₀⟩

end TauCeti
