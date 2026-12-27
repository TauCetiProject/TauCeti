/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Algebra.SmoothFunctions
public import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import TauCeti.Algebra.Order.Field.Basic
import TauCeti.Analysis.Calculus.IteratedFDeriv.Cutoff
import TauCeti.Geometry.Manifold.Algebra.SmoothFunctions
import TauCeti.Analysis.Normed.Module.Ball
import TauCeti.Analysis.Calculus.Hadamard.Basic
import TauCeti.Analysis.Calculus.IteratedFDeriv.Mul
public import TauCeti.Analysis.Calculus.Jet.Realization

/-!
# Peetre's theorem: local operators are differential operators of locally finite order

Let `E` be a finite-dimensional real normed space and `P` a linear map from the smooth functions
`E → F` to functions `E → G`. Suppose that on an open set `U` the operator `P` is *local*, that is
`(P u) x = 0` whenever `u` vanishes on a neighbourhood of `x ∈ U`, and that every `P u` is
continuous on `U`. No continuity of `P` itself is assumed. Peetre's theorem says that `P` then has
locally finite order: for every compact `K ⊆ U` there is `r` such that `(P u) x = (P v) x`
whenever `x ∈ K` and `u`, `v` have the same derivatives of order at most `r` at `x`
(`LinearMap.exists_apply_eq_apply_of_iteratedFDeriv_eq`). The order need not be bounded on all
of `U`: an operator `∑ₖ φₖ • u⁽ᵏ⁾` with smooth bumps `φₖ` supported near the integers `k` has
order `k` near `k`.

The proof has three steps.

* `LinearMap.exists_norm_apply_le_of_tsupport_subset`: near each `x₀ ∈ U` there are a radius `ρ`,
  an order `r` and a constant `C` with `‖(P φ) y‖ ≤ C * M` for every smooth `φ` supported in the
  punctured ball `ball x₀ ρ \ {x₀}` whose derivatives of order at most `r` are bounded by `M`.
  Otherwise there are functions `ψₖ` supported in disjoint annuli shrinking to `x₀`, with
  derivatives of order at most `k` bounded by `2⁻ᵏ` and `‖(P ψₖ) yₖ‖ > 2ᵏ`. Their sum `ψ` is smooth
  and agrees with `ψₖ` near `yₖ`, so locality gives `‖(P ψ) yₖ‖ > 2ᵏ` while `yₖ → x₀`, contradicting
  the continuity of `P ψ` at `x₀`.
* `LinearMap.exists_forall_mem_ball_apply_eq_zero`: if the derivatives of `u` of order at most `r`
  vanish at `y`, then `(P u) y` is unchanged by cutting `u` off to `closedBall y ε`, and these
  cut-offs are `O(ε)` in `C^r` (`TauCeti.exists_norm_iteratedFDeriv_smul_le_mul`). By the first
  step `(P u) y = 0` at every `y ≠ x₀` of the ball. At the centre `x₀` the same bound holds at
  nearby points `y ≠ x₀`, and continuity at `x₀` gives `(P u) x₀ = 0`.
* A finite cover of `K` by such balls gives the uniform order
  (`LinearMap.exists_apply_eq_zero_of_iteratedFDeriv_eq_zero`).

An operator of finite order is a differential operator with coefficients as regular as its values.
The coefficient of order `k` at `x`, `LinearMap.jetCoeff P k x`, sends a continuous `k`-multilinear
map `A` to `P` applied to the Taylor monomial `y ↦ A (y - x, …, y - x) / k!`
(`TauCeti.taylorMonomial`), evaluated at `x`. If
`(P u) x` only depends on the derivatives of `u` of order at most `r` at `x`, then Taylor's formula,
whose remainder vanishes to order `r + 1` at `x`, gives

`(P u) x = ∑_{k ≤ r} P.jetCoeff k x (D^k u(x))`

(`LinearMap.apply_eq_sum_jetCoeff`), and these are the only coefficients representing `P` at `x`
on symmetric multilinear maps (`LinearMap.jetCoeff_eq_of_forall_apply_eq_sum`). Expanding `y - x`
in a basis writes each Taylor monomial at `x` as a combination of fixed smooth functions with
coefficients polynomial in `x`, so `x ↦ P.jetCoeff k x A` is `C^n` wherever all values of `P` are
(`LinearMap.contDiffOn_jetCoeff_apply`). Together with the finite local order this is Peetre's
theorem in its classical form: a local operator is, on each compact subset of `U`, a differential
operator of finite order (`LinearMap.exists_forall_apply_eq_sum_jetCoeff`), whose coefficients are
`C^n` wherever all values of `P` are (`LinearMap.contDiffOn_jetCoeff_apply`).

For operators between sections of vector bundles the hypotheses and the conclusion are local, so
in charts and trivializations they reduce to this Euclidean form.

## Main declarations

* `LinearMap.exists_apply_eq_zero_of_iteratedFDeriv_eq_zero`,
  `LinearMap.exists_apply_eq_apply_of_iteratedFDeriv_eq`: **Peetre's theorem**.
* `LinearMap.exists_forall_mem_ball_apply_eq_zero`: its local form near a point.
* `LinearMap.exists_norm_apply_le_of_tsupport_subset`: the estimate on punctured balls.
* `LinearMap.jetCoeff`: the coefficient of order `k` of an operator at a point, characterized by
  `LinearMap.jetCoeff_apply`.
* `LinearMap.apply_eq_sum_jetCoeff`, `LinearMap.jetCoeff_eq_of_forall_apply_eq_sum`: an operator of
  finite order at a point is the sum of its coefficients on the derivatives there, and on symmetric
  multilinear maps these are the only coefficients that represent it.
* `LinearMap.contDiffOn_jetCoeff_apply`: the coefficients are as regular as the values of `P`.
* `LinearMap.exists_forall_apply_eq_sum_jetCoeff`: **Peetre's theorem**, coefficient form.

## References

* J. Peetre, *Réctification à l'article « Une caractérisation abstraite des opérateurs
  différentiels »*, Math. Scand. 8 (1960), 116–120.
* I. Kolář, P. W. Michor, J. Slovák, *Natural Operations in Differential Geometry*, Theorem 19.1.
* R. Narasimhan, *Analysis on Real and Complex Manifolds*, Theorem 3.3.3.
-/

public section

open Set Filter Metric Function
open scoped ContDiff Manifold Topology

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

namespace LinearMap

variable {U : Set E}

/-- A local operator gives the same value at `x ∈ U` to functions that agree near `x`. -/
private theorem apply_eq_apply_of_eventuallyEq (P : C^∞⟮𝓘(ℝ, E), E; 𝓘(ℝ, F), F⟯ →ₗ[ℝ] E → G)
    (hloc : ∀ u : C^∞⟮𝓘(ℝ, E), E; 𝓘(ℝ, F), F⟯, ∀ x ∈ U, (u : E → F) =ᶠ[𝓝 x] 0 → P u x = 0)
    {x : E} (hx : x ∈ U) {u v : C^∞⟮𝓘(ℝ, E), E; 𝓘(ℝ, F), F⟯} (h : (u : E → F) =ᶠ[𝓝 x] v) :
    P u x = P v x := by
  have h' := hloc (u - v) x hx (by
    filter_upwards [h] with z hz
    rw [ContMDiffMap.coe_sub, Pi.sub_apply, hz, sub_self, Pi.zero_apply])
  rwa [map_sub, Pi.sub_apply, sub_eq_zero] at h'

/-! ### The estimate on punctured balls -/

/-- If the estimate fails on `ball x₀ ρ \ {x₀}`, then for every `k` there is a smooth `ψ` of size
`2⁻ᵏ` in `C^k`, supported in an annulus `ball x₀ ρ \ closedBall x₀ ρ'`, with `‖(P ψ) y‖ > 2ᵏ` at a
point `y ∈ U` of that annulus. -/
private theorem exists_tsupport_subset_annulus (P : C^∞⟮𝓘(ℝ, E), E; 𝓘(ℝ, F), F⟯ →ₗ[ℝ] E → G)
    (hloc : ∀ u : C^∞⟮𝓘(ℝ, E), E; 𝓘(ℝ, F), F⟯, ∀ x ∈ U, (u : E → F) =ᶠ[𝓝 x] 0 → P u x = 0)
    {x₀ : E} {ρ : ℝ} (hρ : 0 < ρ)
    (H : ∀ (r : ℕ) (C : ℝ), ∃ φ : C^∞⟮𝓘(ℝ, E), E; 𝓘(ℝ, F), F⟯,
      tsupport (φ : E → F) ⊆ ball x₀ ρ \ {x₀} ∧ ∃ M : ℝ,
        (∀ i ≤ r, ∀ z, ‖iteratedFDeriv ℝ i φ z‖ ≤ M) ∧ ∃ y ∈ U, C * M < ‖P φ y‖)
    (k : ℕ) :
    ∃ ψ : C^∞⟮𝓘(ℝ, E), E; 𝓘(ℝ, F), F⟯, ∃ ρ' : ℝ, 0 < ρ' ∧ ρ' ≤ ρ / 2 ∧
      tsupport (ψ : E → F) ⊆ ball x₀ ρ \ closedBall x₀ ρ' ∧
      (∀ i ≤ k, ∀ z, ‖iteratedFDeriv ℝ i ψ z‖ ≤ 2⁻¹ ^ k) ∧
      ∃ y ∈ ball x₀ ρ \ closedBall x₀ ρ', y ∈ U ∧ 2 ^ k < ‖P ψ y‖ := by
  obtain ⟨φ, hφs, M, hM, y, hyU, hy⟩ := H k (4 ^ k)
  have hM0 : 0 < M := by
    have hM0 : 0 ≤ M := (norm_nonneg _).trans (by simpa using hM 0 (Nat.zero_le k) x₀)
    refine hM0.lt_of_ne fun hM0 ↦ ?_
    have hφ : φ = 0 := ContMDiffMap.ext fun z ↦ by
      simpa [← hM0] using hM 0 (Nat.zero_le k) z
    simp [hφ, ← hM0] at hy
  -- Rescale `φ` by `c = (2ᵏ M)⁻¹`.
  set c : ℝ := (2 ^ k * M)⁻¹
  have hc0 : 0 < c := by positivity
  set ψ := c • φ
  have hψs : tsupport (ψ : E → F) ⊆ tsupport (φ : E → F) := by
    rw [ContMDiffMap.coe_smul]
    exact tsupport_smul_subset_right (fun _ ↦ c) φ
  have hx₀ψ : x₀ ∉ tsupport (ψ : E → F) := fun h ↦ (hφs (hψs h)).2 rfl
  obtain ⟨ε, hε, hεψ⟩ :=
    Metric.mem_nhds_iff.mp ((isClosed_tsupport _).isOpen_compl.mem_nhds hx₀ψ)
  have hsub : tsupport (ψ : E → F) ⊆ ball x₀ ρ \ closedBall x₀ (min (ρ / 2) (ε / 2)) := by
    intro z hz
    refine ⟨(hφs (hψs hz)).1, fun hz' ↦ hεψ ?_ hz⟩
    exact closedBall_subset_ball (by linarith [min_le_right (ρ / 2) (ε / 2)]) hz'
  have hyψ : 2 ^ k < ‖P ψ y‖ := by
    rw [map_smul, Pi.smul_apply, norm_smul, Real.norm_of_nonneg hc0.le]
    have hcM : c * (2 ^ k * M) = 1 := inv_mul_cancel₀ (by positivity)
    calc (2 : ℝ) ^ k = c * (2 ^ k * M) * 2 ^ k := by rw [hcM, one_mul]
      _ = c * (4 ^ k * M) := by
          rw [show (4 : ℝ) ^ k = 2 ^ k * 2 ^ k by rw [← mul_pow]; norm_num]
          ring
      _ < c * ‖P φ y‖ := by gcongr
  refine ⟨ψ, min (ρ / 2) (ε / 2), by positivity, min_le_left _ _, hsub, fun i hi z ↦ ?_,
    y, hsub ?_, hyU, hyψ⟩
  · rw [ContMDiffMap.coe_smul, iteratedFDeriv_const_smul_apply
      (φ.contMDiff.contDiff.contDiffAt.of_le (by exact_mod_cast le_top)), norm_smul,
      Real.norm_of_nonneg hc0.le]
    calc c * ‖iteratedFDeriv ℝ i φ z‖ ≤ c * M := by gcongr; exact hM i hi z
      _ = 2⁻¹ ^ k := by
          rw [show c = (2 ^ k)⁻¹ * M⁻¹ from mul_inv _ _, mul_assoc, inv_mul_cancel₀ hM0.ne',
            mul_one, inv_pow]
  · -- `y` lies in the support of `ψ`, since otherwise locality would give `(P ψ) y = 0`.
    by_contra hyn
    rw [hloc ψ y hyU (notMem_tsupport_iff_eventuallyEq.mp hyn), norm_zero] at hyψ
    exact (pow_pos two_pos k).not_gt hyψ

/-- Smooth functions `Ψ k` supported in pairwise disjoint open sets `A k ⊆ U`, of size `2⁻ᵏ` in
`C^k`, cannot satisfy `‖(P (Ψ k)) (Y k)‖ > 2ᵏ` at points `Y k ∈ A k` converging to `x₀ ∈ U`:
their sum `Ψs` is smooth and agrees with `Ψ k` near `Y k`, so `P Ψs` would be unbounded near
`x₀`. -/
private theorem false_of_tendsto [CompleteSpace F]
    (P : C^∞⟮𝓘(ℝ, E), E; 𝓘(ℝ, F), F⟯ →ₗ[ℝ] E → G) (hU : IsOpen U)
    (hloc : ∀ u : C^∞⟮𝓘(ℝ, E), E; 𝓘(ℝ, F), F⟯, ∀ x ∈ U, (u : E → F) =ᶠ[𝓝 x] 0 → P u x = 0)
    (hcont : ∀ u, ContinuousOn (P u) U) {x₀ : E} (hx₀ : x₀ ∈ U) {A : ℕ → Set E}
    (hA : ∀ k, IsOpen (A k)) (hAU : ∀ k, A k ⊆ U) (hdisj : Pairwise (Disjoint on A))
    {Ψ : ℕ → C^∞⟮𝓘(ℝ, E), E; 𝓘(ℝ, F), F⟯} (hΨs : ∀ k, tsupport (Ψ k : E → F) ⊆ A k)
    (hΨb : ∀ k, ∀ i ≤ k, ∀ z, ‖iteratedFDeriv ℝ i (Ψ k) z‖ ≤ 2⁻¹ ^ k) {Y : ℕ → E}
    (hYA : ∀ k, Y k ∈ A k) (hY : Tendsto Y atTop (𝓝 x₀))
    (hPY : ∀ k, 2 ^ k < ‖P (Ψ k) (Y k)‖) : False := by
  have hsmooth : ContDiff ℝ ∞ fun z ↦ ∑' k, Ψ k z := by
    refine contDiff_tsum_of_eventually (N := ⊤) (v := fun _ k ↦ 2⁻¹ ^ k)
      (fun k ↦ (Ψ k).contMDiff.contDiff)
      (fun _ _ ↦ summable_geometric_of_lt_one (by norm_num) (by norm_num)) fun i _ ↦ ?_
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [eventually_ge_atTop i] with k hik
    exact hΨb k i hik
  let Ψs : C^∞⟮𝓘(ℝ, E), E; 𝓘(ℝ, F), F⟯ := ⟨fun z ↦ ∑' k, Ψ k z, hsmooth.contMDiff⟩
  -- Near `Y k` the sum agrees with `Ψ k`, so locality gives `‖(P Ψs) (Y k)‖ > 2ᵏ`.
  have hPY' : ∀ k, 2 ^ k < ‖P Ψs (Y k)‖ := by
    intro k
    rw [apply_eq_apply_of_eventuallyEq P hloc (hAU k (hYA k)) (v := Ψ k) ?_]
    · exact hPY k
    filter_upwards [(hA k).mem_nhds (hYA k)] with z hz
    exact tsum_eq_single k fun j hj ↦ image_eq_zero_of_notMem_tsupport fun hz' ↦
      Set.disjoint_left.1 (hdisj hj) (hΨs j hz') hz
  -- But `P Ψs` is continuous at `x₀`, so it is bounded near `x₀`.
  have hcontx : Tendsto (fun k ↦ ‖P Ψs (Y k)‖) atTop (𝓝 ‖P Ψs x₀‖) :=
    (((hcont Ψs).continuousAt (hU.mem_nhds hx₀)).tendsto.comp hY).norm
  obtain ⟨k, hk₁, hk₂⟩ :=
    ((hcontx.eventually (gt_mem_nhds (lt_add_one ‖P Ψs x₀‖))).and
      ((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).eventually_gt_atTop
        (‖P Ψs x₀‖ + 1))).exists
  linarith [hPY' k]

/-- **Peetre's estimate** on punctured balls. Let `P` be local on the open set `U` with `P u`
continuous on `U` for every `u`. Then near each `x₀ ∈ U` there are `ρ > 0`, an order `r` and a
constant `C` such that `‖(P φ) y‖ ≤ C * M` at every `y ∈ U`, for every smooth `φ` supported in
`ball x₀ ρ \ {x₀}` whose derivatives of order at most `r` are bounded by `M`. -/
theorem exists_norm_apply_le_of_tsupport_subset [CompleteSpace F]
    (P : C^∞⟮𝓘(ℝ, E), E; 𝓘(ℝ, F), F⟯ →ₗ[ℝ] E → G) (hU : IsOpen U)
    (hloc : ∀ u : C^∞⟮𝓘(ℝ, E), E; 𝓘(ℝ, F), F⟯, ∀ x ∈ U, (u : E → F) =ᶠ[𝓝 x] 0 → P u x = 0)
    (hcont : ∀ u, ContinuousOn (P u) U) {x₀ : E} (hx₀ : x₀ ∈ U) :
    ∃ ρ > 0, ball x₀ ρ ⊆ U ∧ ∃ (r : ℕ) (C : ℝ), ∀ φ : C^∞⟮𝓘(ℝ, E), E; 𝓘(ℝ, F), F⟯,
      tsupport (φ : E → F) ⊆ ball x₀ ρ \ {x₀} → ∀ M : ℝ,
        (∀ i ≤ r, ∀ z, ‖iteratedFDeriv ℝ i φ z‖ ≤ M) → ∀ y ∈ U, ‖P φ y‖ ≤ C * M := by
  obtain ⟨ρ₀, hρ₀, hρ₀U⟩ := Metric.isOpen_iff.mp hU x₀ hx₀
  by_contra! H
  choose! ψ ρ' hρ'0 hρ'le hψs hψb y hy _ hyP using fun ρ (hρ : 0 < ρ) (hρρ₀ : ρ ≤ ρ₀) ↦
    exists_tsupport_subset_annulus P hloc hρ (H ρ hρ ((ball_subset_ball hρρ₀).trans hρ₀U))
  -- The radii `s k ≤ ρ₀ / 2ᵏ` of nested annuli, with a counterexample `ψ (s k) k` in the `k`-th.
  let s : ℕ → ℝ := fun k ↦ Nat.rec ρ₀ (fun k ρ ↦ ρ' ρ k) k
  have hs_succ : ∀ k, s (k + 1) = ρ' (s k) k := fun k ↦ rfl
  have hs : ∀ k, 0 < s k ∧ s k ≤ ρ₀ / 2 ^ k := by
    intro k
    induction k with
    | zero => exact ⟨hρ₀, by simp [s]⟩
    | succ k ih =>
      have hle : s k ≤ ρ₀ := ih.2.trans (div_le_self hρ₀.le (one_le_pow₀ one_le_two))
      rw [hs_succ]
      refine ⟨hρ'0 _ ih.1 hle k, (hρ'le _ ih.1 hle k).trans ?_⟩
      rw [pow_succ, ← div_div]
      gcongr
      exact ih.2
  have hs0 : ∀ k, 0 < s k := fun k ↦ (hs k).1
  have hsρ₀ : ∀ k, s k ≤ ρ₀ := fun k ↦
    (hs k).2.trans (div_le_self hρ₀.le (one_le_pow₀ one_le_two))
  have hanti : Antitone s := antitone_nat_of_succ_le fun k ↦ by
    rw [hs_succ]
    linarith [hρ'le _ (hs0 k) (hsρ₀ k) k, hs0 k]
  -- The annuli are pairwise disjoint.
  have hdisj : Pairwise (Disjoint on fun k ↦ ball x₀ (s k) \ closedBall x₀ (s (k + 1))) := by
    have hlt : ∀ j k, j < k → Disjoint (ball x₀ (s j) \ closedBall x₀ (s (j + 1)))
        (ball x₀ (s k) \ closedBall x₀ (s (k + 1))) := fun j k hjk ↦
      Set.disjoint_left.2 fun z hzj hzk ↦ hzj.2 <|
        ball_subset_closedBall (ball_subset_ball (hanti (Nat.succ_le_of_lt hjk)) hzk.1)
    intro j k hjk
    rcases lt_or_gt_of_ne hjk with h | h
    exacts [hlt j k h, (hlt k j h).symm]
  -- The points `y (s k) k` converge to `x₀`.
  have hY : Tendsto (fun k ↦ y (s k) k) atTop (𝓝 x₀) := by
    rw [tendsto_iff_dist_tendsto_zero]
    have hlim : Tendsto (fun k : ℕ ↦ ρ₀ / 2 ^ k) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv, inv_pow] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 2⁻¹)
          (by norm_num)).const_mul ρ₀
    refine squeeze_zero (fun k ↦ dist_nonneg) (fun k ↦ ?_) hlim
    exact (mem_ball.mp (hy _ (hs0 k) (hsρ₀ k) k).1).le.trans (hs k).2
  exact false_of_tendsto P hU hloc hcont hx₀ (fun k ↦ isOpen_ball.sdiff isClosed_closedBall)
    (fun k ↦ sdiff_subset.trans ((ball_subset_ball (hsρ₀ k)).trans hρ₀U)) hdisj
    (fun k ↦ hψs _ (hs0 k) (hsρ₀ k) k) (fun k ↦ hψb _ (hs0 k) (hsρ₀ k) k)
    (fun k ↦ hy _ (hs0 k) (hsρ₀ k) k) hY (fun k ↦ hyP _ (hs0 k) (hsρ₀ k) k)

/-! ### Cut-offs and the local order -/

section Cutoff

variable [FiniteDimensional ℝ E]

/-- A smooth bump equal to `1` on the closed ball of radius `1 / 2` and supported in the closed unit
ball. -/
private noncomputable def unitBump : ContDiffBump (0 : E) := ⟨1 / 2, 1, by norm_num, by norm_num⟩

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
private theorem unitBump_rIn : (unitBump : ContDiffBump (0 : E)).rIn = 1 / 2 := rfl

/-- The smooth function `z ↦ χ (ε⁻¹ • (z - y)) • u z` localizing `u` to `closedBall y ε`, for the
bump `χ = unitBump`. -/
private noncomputable def cutoff (y : E) (ε : ℝ) (u : C^∞⟮𝓘(ℝ, E), E; 𝓘(ℝ, F), F⟯) :
    C^∞⟮𝓘(ℝ, E), E; 𝓘(ℝ, F), F⟯ :=
  ⟨fun z ↦ (unitBump : ContDiffBump (0 : E)) (ε⁻¹ • (z - y)) • u z,
    ((unitBump.contDiff.comp (by fun_prop)).smul u.contMDiff.contDiff).contMDiff⟩

private theorem coe_cutoff (y : E) (ε : ℝ) (u : C^∞⟮𝓘(ℝ, E), E; 𝓘(ℝ, F), F⟯) :
    (cutoff y ε u : E → F) = fun z ↦ (unitBump : ContDiffBump (0 : E)) (ε⁻¹ • (z - y)) • u z :=
  rfl

private theorem tsupport_cutoff_subset_closedBall {y : E} {ε : ℝ} (hε : 0 < ε)
    (u : C^∞⟮𝓘(ℝ, E), E; 𝓘(ℝ, F), F⟯) : tsupport (cutoff y ε u : E → F) ⊆ closedBall y ε := by
  rw [coe_cutoff]
  have h := TauCeti.tsupport_comp_inv_smul_sub_subset_closedBall (r := 1)
    (unitBump : ContDiffBump (0 : E)).tsupport_eq.subset hε y
  rw [mul_one] at h
  exact (tsupport_smul_subset_left _ _).trans h

private theorem tsupport_cutoff_subset (y : E) (ε : ℝ) (u : C^∞⟮𝓘(ℝ, E), E; 𝓘(ℝ, F), F⟯) :
    tsupport (cutoff y ε u : E → F) ⊆ tsupport (u : E → F) := by
  rw [coe_cutoff]
  exact tsupport_smul_subset_right _ _

private theorem cutoff_eventuallyEq {y : E} {ε : ℝ} (hε : 0 < ε)
    (u : C^∞⟮𝓘(ℝ, E), E; 𝓘(ℝ, F), F⟯) : (cutoff y ε u : E → F) =ᶠ[𝓝 y] u := by
  filter_upwards [ball_mem_nhds y (half_pos hε)] with z hz
  rw [coe_cutoff]
  dsimp only
  rw [unitBump.one_of_mem_closedBall, one_smul]
  rw [unitBump_rIn, TauCeti.inv_smul_sub_mem_closedBall_zero_iff hε]
  exact ball_subset_closedBall (by rwa [mul_one_div])

/-- The cut-offs of a function that is flat to order `r` at `y` are `O(ε)` in `C^r`. -/
private theorem exists_norm_iteratedFDeriv_cutoff_le {u : C^∞⟮𝓘(ℝ, E), E; 𝓘(ℝ, F), F⟯} {y : E}
    {r : ℕ} (hflat : ∀ i ≤ r, iteratedFDeriv ℝ i u y = 0) :
    ∃ K, ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ i ≤ r, ∀ z,
      ‖iteratedFDeriv ℝ i (cutoff y ε u) z‖ ≤ K * ε :=
  have hu : ContDiff ℝ (r + 1 : ℕ) u := u.contMDiff.contDiff.of_le (by exact_mod_cast le_top)
  let ⟨M, hM⟩ := (isCompact_closedBall y 1).exists_bound_of_continuousOn
    (hu.continuous_iteratedFDeriv le_rfl).continuousOn
  let ⟨C, hC, hCu⟩ := TauCeti.exists_norm_iteratedFDeriv_smul_le_mul (F := F) (r := r)
    unitBump.contDiff unitBump.tsupport_eq.subset
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM y (mem_closedBall_self zero_le_one))
  ⟨C * M, fun ε hε hε1 i hi z ↦ (hCu hu hflat hM ε hε hε1 i hi z).trans <|
    mul_le_mul_of_nonneg_left (pow_le_of_le_one hε.le hε1 (by omega)) (mul_nonneg hC hM0)⟩

/-- Localizing `u` at `y ∈ U` does not change `(P u) y`. -/
private theorem apply_cutoff (P : C^∞⟮𝓘(ℝ, E), E; 𝓘(ℝ, F), F⟯ →ₗ[ℝ] E → G)
    (hloc : ∀ u : C^∞⟮𝓘(ℝ, E), E; 𝓘(ℝ, F), F⟯, ∀ x ∈ U, (u : E → F) =ᶠ[𝓝 x] 0 → P u x = 0)
    {y : E} (hy : y ∈ U) {ε : ℝ} (hε : 0 < ε) (u : C^∞⟮𝓘(ℝ, E), E; 𝓘(ℝ, F), F⟯) :
    P (cutoff y ε u) y = P u y :=
  apply_eq_apply_of_eventuallyEq P hloc hy (cutoff_eventuallyEq hε u)

/-- Given the estimate of `LinearMap.exists_norm_apply_le_of_tsupport_subset` on
`ball x₀ ρ \ {x₀}`, it also holds at the points `y' ≠ x₀` of the ball for functions `w` supported in
`ball x₀ ρ` that are flat to order `r` at `x₀`: cutting `w` off near `x₀` costs arbitrarily little
in `C^r`. -/
private theorem norm_apply_le_of_iteratedFDeriv_eq_zero
    (P : C^∞⟮𝓘(ℝ, E), E; 𝓘(ℝ, F), F⟯ →ₗ[ℝ] E → G)
    (hloc : ∀ u : C^∞⟮𝓘(ℝ, E), E; 𝓘(ℝ, F), F⟯, ∀ x ∈ U, (u : E → F) =ᶠ[𝓝 x] 0 → P u x = 0)
    {x₀ : E} {ρ : ℝ} (hρU : ball x₀ ρ ⊆ U) {r : ℕ} {C : ℝ}
    (hC : ∀ φ : C^∞⟮𝓘(ℝ, E), E; 𝓘(ℝ, F), F⟯, tsupport (φ : E → F) ⊆ ball x₀ ρ \ {x₀} →
      ∀ M : ℝ, (∀ i ≤ r, ∀ z, ‖iteratedFDeriv ℝ i φ z‖ ≤ M) → ∀ y ∈ U, ‖P φ y‖ ≤ C * M)
    {w : C^∞⟮𝓘(ℝ, E), E; 𝓘(ℝ, F), F⟯} {M : ℝ} (hws : tsupport (w : E → F) ⊆ ball x₀ ρ)
    (hwflat : ∀ i ≤ r, iteratedFDeriv ℝ i w x₀ = 0)
    (hwM : ∀ i ≤ r, ∀ z, ‖iteratedFDeriv ℝ i w z‖ ≤ M) {y' : E} (hy' : y' ∈ ball x₀ ρ)
    (hne : y' ≠ x₀) : ‖P w y'‖ ≤ C * M := by
  obtain ⟨Kw, hKw⟩ := exists_norm_iteratedFDeriv_cutoff_le hwflat
  have hd : 0 < dist y' x₀ := dist_pos.mpr hne
  -- Let `δ → 0⁺` in `‖P w y'‖ ≤ C * M + δ * (C * Kw)`.
  refine TauCeti.le_of_forall_mem_Ioc_mul_le (C := C * Kw)
    (show (0 : ℝ) < min 1 (dist y' x₀ / 2) by positivity) fun δ ⟨hδ, hδle⟩ ↦ ?_
  have hδ1 : δ ≤ 1 := hδle.trans (min_le_left _ _)
  have hδd : δ < dist y' x₀ := by linarith [min_le_right 1 (dist y' x₀ / 2)]
  set v := w - cutoff x₀ δ w
  -- Removing the cut-off near `x₀` does not change the value at `y'`.
  have hPv : P v y' = P w y' := by
    refine apply_eq_apply_of_eventuallyEq P hloc (hρU hy') ?_
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp fun h ↦
      (mem_closedBall.mp (tsupport_cutoff_subset_closedBall hδ w h)).not_gt hδd] with z hz
    rw [ContMDiffMap.coe_sub, Pi.sub_apply, hz, Pi.zero_apply, sub_zero]
  have hvs : tsupport (v : E → F) ⊆ ball x₀ ρ \ {x₀} := by
    intro z hz
    refine ⟨?_, fun hzx ↦ ?_⟩
    · rw [ContMDiffMap.coe_sub] at hz
      rcases tsupport_sub _ _ hz with hz | hz
      exacts [hws hz, hws (tsupport_cutoff_subset x₀ δ w hz)]
    · rw [mem_singleton_iff] at hzx
      subst hzx
      refine notMem_tsupport_iff_eventuallyEq.mpr ?_ hz
      filter_upwards [cutoff_eventuallyEq hδ w] with z hz
      rw [ContMDiffMap.coe_sub, Pi.sub_apply, hz, sub_self, Pi.zero_apply]
  have hvM : ∀ i ≤ r, ∀ z, ‖iteratedFDeriv ℝ i v z‖ ≤ M + Kw * δ := by
    intro i hi z
    rw [ContMDiffMap.iteratedFDeriv_sub_apply _ _ (by exact_mod_cast le_top)]
    exact (norm_sub_le _ _).trans (add_le_add (hwM i hi z) (hKw δ hδ hδ1 i hi z))
  have := hC v hvs (M + Kw * δ) hvM y' (hρU hy')
  rw [hPv] at this
  exact this.trans_eq (by ring)

variable [CompleteSpace F]

/-- **Peetre's theorem**, local form. Let `P` be local on the open set `U` with `P u` continuous on
`U` for every `u`. Then each `x₀ ∈ U` has a ball `ball x₀ ρ ⊆ U` and an order `r` such that
`(P u) y = 0` for every `y` in the ball and every smooth `u` whose derivatives of order at most `r`
vanish at `y`. -/
theorem exists_forall_mem_ball_apply_eq_zero (P : C^∞⟮𝓘(ℝ, E), E; 𝓘(ℝ, F), F⟯ →ₗ[ℝ] E → G)
    (hU : IsOpen U)
    (hloc : ∀ u : C^∞⟮𝓘(ℝ, E), E; 𝓘(ℝ, F), F⟯, ∀ x ∈ U, (u : E → F) =ᶠ[𝓝 x] 0 → P u x = 0)
    (hcont : ∀ u, ContinuousOn (P u) U) {x₀ : E} (hx₀ : x₀ ∈ U) :
    ∃ ρ > 0, ball x₀ ρ ⊆ U ∧ ∃ r : ℕ, ∀ y ∈ ball x₀ ρ, ∀ u : C^∞⟮𝓘(ℝ, E), E; 𝓘(ℝ, F), F⟯,
      (∀ i ≤ r, iteratedFDeriv ℝ i u y = 0) → P u y = 0 := by
  obtain ⟨ρ, hρ, hρU, r, C, hC⟩ := exists_norm_apply_le_of_tsupport_subset P hU hloc hcont hx₀
  refine ⟨ρ, hρ, hρU, r, fun y hy u hflat ↦ ?_⟩
  obtain ⟨K, hK⟩ := exists_norm_iteratedFDeriv_cutoff_le hflat
  rcases eq_or_ne y x₀ with rfl | hne
  · -- At the centre, bound `P` of the cut-offs at nearby points and use continuity.
    -- A trivial `E` forces `u = 0`; otherwise `(𝓝[≠] y).NeBot`, needed for `le_of_tendsto` below.
    rcases subsingleton_or_nontrivial E with hE | hE
    · have h0 : u y = 0 := by
        simpa [norm_iteratedFDeriv_zero] using congrArg norm (hflat 0 (Nat.zero_le r))
      have hu : u = 0 := ContMDiffMap.ext fun z ↦ by simpa [Subsingleton.elim z y] using h0
      simp [hu]
    -- Let `ε → 0⁺` in `‖(P u) y‖ ≤ ε * (C * K)`.
    refine norm_le_zero_iff.mp (TauCeti.le_of_forall_mem_Ioc_mul_le (m := 0) (C := C * K)
      (show (0 : ℝ) < min 1 (ρ / 2) by positivity) fun ε ⟨hε, hεle⟩ ↦ ?_)
    have hε1 : ε ≤ 1 := hεle.trans (min_le_left _ _)
    have hερ : ε < ρ := by linarith [min_le_right 1 (ρ / 2)]
    have hws : tsupport (cutoff y ε u : E → F) ⊆ ball y ρ :=
      (tsupport_cutoff_subset_closedBall hε u).trans (closedBall_subset_ball hερ)
    have hwflat : ∀ i ≤ r, iteratedFDeriv ℝ i (cutoff y ε u) y = 0 := fun i hi ↦ by
      rw [((cutoff_eventuallyEq hε u).iteratedFDeriv ℝ i).eq_of_nhds, hflat i hi]
    rw [← apply_cutoff P hloc hx₀ hε u]
    have hcontw : Tendsto (fun y' ↦ ‖P (cutoff y ε u) y'‖) (𝓝[≠] y)
        (𝓝 ‖P (cutoff y ε u) y‖) :=
      (((hcont _).continuousAt (hU.mem_nhds hx₀)).tendsto.mono_left nhdsWithin_le_nhds).norm
    refine le_of_tendsto hcontw ?_
    filter_upwards [inter_mem_nhdsWithin _ (ball_mem_nhds y hρ), self_mem_nhdsWithin]
      with y' hy' hne'
    calc ‖P (cutoff y ε u) y'‖ ≤ C * (K * ε) :=
          norm_apply_le_of_iteratedFDeriv_eq_zero P hloc hρU hC hws hwflat (hK ε hε hε1)
            hy'.2 hne'
      _ = 0 + ε * (C * K) := by ring
  · -- Away from the centre, the cut-offs themselves are supported in the punctured ball.
    have hd : 0 < dist y x₀ := dist_pos.mpr hne
    have hd' : 0 < ρ - dist y x₀ := sub_pos.mpr (mem_ball.mp hy)
    -- Let `ε → 0⁺` in `‖(P u) y‖ ≤ ε * (C * K)`.
    refine norm_le_zero_iff.mp (TauCeti.le_of_forall_mem_Ioc_mul_le (m := 0) (C := C * K)
      (show (0 : ℝ) < min 1 (min (dist y x₀) (ρ - dist y x₀) / 2) by positivity)
      fun ε ⟨hε, hεle⟩ ↦ ?_)
    have hε1 : ε ≤ 1 := hεle.trans (min_le_left _ _)
    have hεd : ε < dist y x₀ := by
      linarith [min_le_right 1 (min (dist y x₀) (ρ - dist y x₀) / 2),
        min_le_left (dist y x₀) (ρ - dist y x₀)]
    have hερ : ε < ρ - dist y x₀ := by
      linarith [min_le_right 1 (min (dist y x₀) (ρ - dist y x₀) / 2),
        min_le_right (dist y x₀) (ρ - dist y x₀)]
    have hws : tsupport (cutoff y ε u : E → F) ⊆ ball x₀ ρ \ {x₀} := by
      intro z hz
      have hz' := mem_closedBall.mp (tsupport_cutoff_subset_closedBall hε u hz)
      refine ⟨mem_ball.mpr ?_, fun hzx ↦ ?_⟩
      · linarith [dist_triangle z y x₀]
      · rw [mem_singleton_iff] at hzx
        subst hzx
        rw [dist_comm] at hz'
        linarith
    rw [← apply_cutoff P hloc (hρU hy) hε u]
    calc ‖P (cutoff y ε u) y‖ ≤ C * (K * ε) := hC _ hws _ (hK ε hε hε1) y (hρU hy)
      _ = 0 + ε * (C * K) := by ring

/-- **Peetre's theorem.** Let `P` be a linear map from smooth functions `E → F` to functions
`E → G`, local on the open set `U` (`(P u) x = 0` whenever `u` vanishes near `x ∈ U`) and with
`P u` continuous on `U` for every `u`. Then `P` has locally finite order: for every compact
`K ⊆ U` there is `r` such that `(P u) x = 0` whenever `x ∈ K` and the derivatives of `u` of order at
most `r` vanish at `x`. No continuity of `P` is assumed. -/
theorem exists_apply_eq_zero_of_iteratedFDeriv_eq_zero
    (P : C^∞⟮𝓘(ℝ, E), E; 𝓘(ℝ, F), F⟯ →ₗ[ℝ] E → G) (hU : IsOpen U)
    (hloc : ∀ u : C^∞⟮𝓘(ℝ, E), E; 𝓘(ℝ, F), F⟯, ∀ x ∈ U, (u : E → F) =ᶠ[𝓝 x] 0 → P u x = 0)
    (hcont : ∀ u, ContinuousOn (P u) U) {K : Set E} (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ r : ℕ, ∀ x ∈ K, ∀ u : C^∞⟮𝓘(ℝ, E), E; 𝓘(ℝ, F), F⟯,
      (∀ i ≤ r, iteratedFDeriv ℝ i u x = 0) → P u x = 0 := by
  choose! ρ hρ _ r hr using fun x (hx : x ∈ U) ↦
    exists_forall_mem_ball_apply_eq_zero P hU hloc hcont hx
  obtain ⟨t, htK, hKt⟩ := hK.elim_nhds_subcover (fun x ↦ ball x (ρ x))
    fun x hx ↦ ball_mem_nhds x (hρ x (hKU hx))
  refine ⟨t.sup r, fun x hx u hu ↦ ?_⟩
  obtain ⟨c, hct, hxc⟩ := mem_iUnion₂.mp (hKt hx)
  exact hr c (hKU (htK c hct)) x hxc u fun i hi ↦ hu i (hi.trans (Finset.le_sup hct))

/-- **Peetre's theorem**, in jet form: for every compact `K ⊆ U` there is `r` such that
`(P u) x = (P v) x` whenever `x ∈ K` and `u`, `v` have the same derivatives of order at most `r`
at `x`. -/
theorem exists_apply_eq_apply_of_iteratedFDeriv_eq
    (P : C^∞⟮𝓘(ℝ, E), E; 𝓘(ℝ, F), F⟯ →ₗ[ℝ] E → G) (hU : IsOpen U)
    (hloc : ∀ u : C^∞⟮𝓘(ℝ, E), E; 𝓘(ℝ, F), F⟯, ∀ x ∈ U, (u : E → F) =ᶠ[𝓝 x] 0 → P u x = 0)
    (hcont : ∀ u, ContinuousOn (P u) U) {K : Set E} (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ r : ℕ, ∀ x ∈ K, ∀ u v : C^∞⟮𝓘(ℝ, E), E; 𝓘(ℝ, F), F⟯,
      (∀ i ≤ r, iteratedFDeriv ℝ i u x = iteratedFDeriv ℝ i v x) → P u x = P v x := by
  obtain ⟨r, hr⟩ := exists_apply_eq_zero_of_iteratedFDeriv_eq_zero P hU hloc hcont hK hKU
  refine ⟨r, fun x hx u v huv ↦ ?_⟩
  have h := hr x hx (u - v) fun i hi ↦ by
    rw [ContMDiffMap.iteratedFDeriv_sub_apply _ _ (by exact_mod_cast le_top), huv i hi, sub_self]
  rwa [map_sub, Pi.sub_apply, sub_eq_zero] at h

end Cutoff

/-! ### The coefficients of an operator of finite order -/

section Coefficients

open scoped Nat

/-- The Taylor monomial `TauCeti.taylorMonomial k A x` as a smooth map. -/
private noncomputable def smoothTaylorMonomial (x : E) (k : ℕ) (A : E [×k]→L[ℝ] F) :
    C^∞⟮𝓘(ℝ, E), E; 𝓘(ℝ, F), F⟯ :=
  ⟨TauCeti.taylorMonomial k A x, (TauCeti.contDiff_taylorMonomial k A x).contMDiff⟩

private theorem coe_smoothTaylorMonomial (x : E) (k : ℕ) (A : E [×k]→L[ℝ] F) :
    ⇑(smoothTaylorMonomial x k A) = TauCeti.taylorMonomial k A x :=
  rfl

/-- The smooth Taylor monomial is linear in the continuous `k`-multilinear map `A`. -/
private noncomputable def smoothTaylorMonomialₗ (x : E) (k : ℕ) :
    (E [×k]→L[ℝ] F) →ₗ[ℝ] C^∞⟮𝓘(ℝ, E), E; 𝓘(ℝ, F), F⟯ where
  toFun := smoothTaylorMonomial x k
  map_add' A B := ContMDiffMap.coe_injective <| by
    ext y
    simp only [ContMDiffMap.coe_add, Pi.add_apply, coe_smoothTaylorMonomial,
      TauCeti.taylorMonomial_apply, add_apply, smul_add]
  map_smul' c A := ContMDiffMap.coe_injective <| by
    ext y
    simp only [ContMDiffMap.coe_smul, Pi.smul_apply, coe_smoothTaylorMonomial,
      TauCeti.taylorMonomial_apply, smul_apply, RingHom.id_apply, smul_comm _ c]

/-- The **coefficient of order `k`** at the point `x` of a linear operator `P` on smooth functions.
It sends a continuous `k`-multilinear map `A` to the value at `x` of `P` applied to the normalized
Taylor monomial `TauCeti.taylorMonomial k A x`, that is `y ↦ A (y - x, …, y - x) / k!`
(`LinearMap.jetCoeff_apply`), whose derivative of order `k` at `x` is `A` when `A` is symmetric
(`TauCeti.iteratedFDeriv_taylorMonomial_self`). If `(P u) x` only depends on the derivatives of `u`
at `x` of order at most `r`, then `(P u) x` is the sum over `k ≤ r` of these coefficients evaluated
on the derivatives of `u` at `x` (`LinearMap.apply_eq_sum_jetCoeff`). -/
noncomputable def jetCoeff (P : C^∞⟮𝓘(ℝ, E), E; 𝓘(ℝ, F), F⟯ →ₗ[ℝ] E → G) (k : ℕ) (x : E) :
    (E [×k]→L[ℝ] F) →ₗ[ℝ] G :=
  LinearMap.proj x ∘ₗ P ∘ₗ smoothTaylorMonomialₗ x k

/-- The coefficient of order `k` at `x` evaluated on `A` is the value at `x` of `P` applied to the
normalized Taylor monomial `TauCeti.taylorMonomial k A x`, that is `y ↦ A (y - x, …, y - x) / k!`,
as a smooth map `u`. -/
theorem jetCoeff_apply (P : C^∞⟮𝓘(ℝ, E), E; 𝓘(ℝ, F), F⟯ →ₗ[ℝ] E → G) {k : ℕ} {x : E}
    (A : E [×k]→L[ℝ] F) {u : C^∞⟮𝓘(ℝ, E), E; 𝓘(ℝ, F), F⟯}
    (hu : ⇑u = TauCeti.taylorMonomial k A x) :
    P.jetCoeff k x A = P u x := by
  -- This is the definition of `jetCoeff`, once `u` is identified with the Taylor monomial.
  obtain rfl : u = smoothTaylorMonomial x k A := ContMDiffMap.coe_injective hu
  rfl

/-- **An operator of finite order at a point is a differential operator there.** If `(P v) x = 0`
for every smooth `v` whose derivatives of order at most `r` vanish at `x`, then

`(P u) x = ∑_{k ≤ r} c_k(x) (D^k u(x))`

for every smooth `u`, with the coefficients `c_k(x) = P.jetCoeff k x`. -/
theorem apply_eq_sum_jetCoeff [CompleteSpace F] (P : C^∞⟮𝓘(ℝ, E), E; 𝓘(ℝ, F), F⟯ →ₗ[ℝ] E → G)
    {x : E} {r : ℕ}
    (hr : ∀ v : C^∞⟮𝓘(ℝ, E), E; 𝓘(ℝ, F), F⟯, (∀ i ≤ r, iteratedFDeriv ℝ i v x = 0) → P v x = 0)
    (u : C^∞⟮𝓘(ℝ, E), E; 𝓘(ℝ, F), F⟯) :
    P u x = ∑ k ∈ Finset.range (r + 1), P.jetCoeff k x (iteratedFDeriv ℝ k u x) := by
  have hu : ContDiff ℝ ∞ u := u.contMDiff.contDiff
  -- The Taylor polynomial `T` of `u` of order `r` at `x`.
  set T : C^∞⟮𝓘(ℝ, E), E; 𝓘(ℝ, F), F⟯ :=
    ∑ k ∈ Finset.range (r + 1), smoothTaylorMonomial x k (iteratedFDeriv ℝ k u x)
  -- The remainder `u - T` is a smooth family of multilinear maps on `r + 1` copies of `y - x`,
  -- so its derivatives of order at most `r` vanish at `x`.
  have hrem : ⇑(u - T) = fun y ↦ TauCeti.taylorRemainderFactor r u x y fun _ ↦ y - x := by
    ext y
    rw [ContMDiffMap.coe_sub, Pi.sub_apply,
      (hu.of_le (by exact_mod_cast le_top)).eq_sum_add_taylorRemainderFactor_apply (n := r) x y]
    simp [T, ContMDiffMap.coe_sum, Finset.sum_apply, coe_smoothTaylorMonomial,
      TauCeti.taylorMonomial_apply]
  have hflat : ∀ i ≤ r, iteratedFDeriv ℝ i (u - T) x = 0 := fun i hi ↦ by
    rw [hrem]
    exact TauCeti.iteratedFDeriv_apply_sub_eq_zero_of_lt_add (m := 0)
      ((hu.of_le (by exact_mod_cast le_top)).contDiff_taylorRemainderFactor (k := ⊤) x).contDiffAt
      (fun _ h ↦ absurd h (Nat.not_lt_zero _)) (by omega) (by exact_mod_cast le_top)
  have h := hr (u - T) hflat
  rw [map_sub, Pi.sub_apply, sub_eq_zero] at h
  rw [h, map_sum, Finset.sum_apply]
  exact Finset.sum_congr rfl fun k _ ↦ (jetCoeff_apply P _ (coe_smoothTaylorMonomial ..)).symm

/-- **The coefficients are unique on symmetric multilinear maps.** If `(P u) x` is given by
`∑_{k ≤ r} c_k (D^k u(x))` for every smooth `u`, with any linear maps `c_k`, then for `k ≤ r` the
coefficient `P.jetCoeff k x` agrees with `c_k` on every symmetric continuous `k`-multilinear map. -/
theorem jetCoeff_eq_of_forall_apply_eq_sum (P : C^∞⟮𝓘(ℝ, E), E; 𝓘(ℝ, F), F⟯ →ₗ[ℝ] E → G)
    {x : E} {r : ℕ} (c : (k : ℕ) → (E [×k]→L[ℝ] F) →ₗ[ℝ] G)
    (hc : ∀ u : C^∞⟮𝓘(ℝ, E), E; 𝓘(ℝ, F), F⟯,
      P u x = ∑ k ∈ Finset.range (r + 1), c k (iteratedFDeriv ℝ k u x))
    {k : ℕ} (hk : k ≤ r) (A : E [×k]→L[ℝ] F)
    (hA : ∀ (v : Fin k → E) (σ : Equiv.Perm (Fin k)), A (v ∘ σ) = A v) :
    P.jetCoeff k x A = c k A := by
  -- Test `P` on the Taylor monomial, whose only nonzero derivative at `x` is `A`, in order `k`.
  rw [jetCoeff_apply P A (coe_smoothTaylorMonomial x k A), hc,
    Finset.sum_eq_single k (fun j _ hj ↦ by
      rw [coe_smoothTaylorMonomial, TauCeti.iteratedFDeriv_taylorMonomial_of_ne k A x hj,
        map_zero])
    (fun h ↦ absurd (Finset.mem_range.2 (Nat.lt_succ_of_le hk)) h),
    coe_smoothTaylorMonomial, TauCeti.iteratedFDeriv_taylorMonomial_self k A x hA]

variable [FiniteDimensional ℝ E]

/-- **The coefficients are as regular as the values.** If `P u` is `C^n` on a set `s` for every
smooth `u`, then so is each coefficient `x ↦ P.jetCoeff k x A`. -/
theorem contDiffOn_jetCoeff_apply {n : WithTop ℕ∞} {s : Set E}
    (P : C^∞⟮𝓘(ℝ, E), E; 𝓘(ℝ, F), F⟯ →ₗ[ℝ] E → G) (hP : ∀ u, ContDiffOn ℝ n (P u) s) (k : ℕ)
    (A : E [×k]→L[ℝ] F) :
    ContDiffOn ℝ n (fun x ↦ P.jetCoeff k x A) s := by
  classical
  -- Expanding `y - x` in a basis writes the Taylor monomial at `x` as a combination of fixed
  -- smooth functions `g w t` of `y`, with coefficients polynomial in the coordinates of `x`.
  let b := Module.finBasis ℝ E
  have hc (i) {m : WithTop ℕ∞} : ContDiff ℝ m fun x : E ↦ b.repr x i := by
    have h : (fun x : E ↦ b.repr x i) = fun x ↦ b.equivFunL x i := by ext; simp
    rw [h]
    exact contDiff_pi.1 b.equivFunL.contDiff i
  let g (w : Fin k → Fin (Module.finrank ℝ E)) (t : Finset (Fin k)) :
      C^∞⟮𝓘(ℝ, E), E; 𝓘(ℝ, F), F⟯ :=
    ⟨fun y ↦ (∏ j ∈ t, b.repr y (w j)) • ((k ! : ℝ)⁻¹ • A) fun j ↦ b (w j),
      ((contDiff_prod fun j _ ↦ hc (w j)).smul contDiff_const).contMDiff⟩
  have hg (w t) (y : E) :
      g w t y = (∏ j ∈ t, b.repr y (w j)) • ((k ! : ℝ)⁻¹ • A) fun j ↦ b (w j) :=
    rfl
  have hexp (x : E) : smoothTaylorMonomial x k A = ∑ w, ∑ t ∈ Finset.univ.powerset,
      (∏ j ∈ Finset.univ \ t, -b.repr x (w j)) • g w t := by
    ext y
    have hyx : (fun _ : Fin k ↦ y - x) = fun _ ↦ ∑ i, b.repr (y - x) i • b i :=
      funext fun _ ↦ (b.sum_repr (y - x)).symm
    simp only [coe_smoothTaylorMonomial, TauCeti.taylorMonomial_apply, ContMDiffMap.coe_sum,
      ContMDiffMap.coe_smul, Finset.sum_apply, Pi.smul_apply, hg]
    rw [← smul_apply, hyx, ContinuousMultilinearMap.map_sum]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [ContinuousMultilinearMap.map_smul_univ]
    simp_rw [map_sub, FunLike.coe_sub, Pi.sub_apply, sub_eq_add_neg, Finset.prod_add,
      Finset.sum_smul, smul_smul, mul_comm]
  have hjet (x : E) : P.jetCoeff k x A = ∑ w, ∑ t ∈ Finset.univ.powerset,
      (∏ j ∈ Finset.univ \ t, -b.repr x (w j)) • P (g w t) x := by
    rw [jetCoeff_apply P A (coe_smoothTaylorMonomial x k A), hexp]
    simp [map_sum, map_smul, Finset.sum_apply]
  simp_rw [hjet]
  exact ContDiffOn.sum fun w _ ↦ ContDiffOn.sum fun t _ ↦
    ((contDiff_prod fun j _ ↦ (hc (w j)).neg).contDiffOn).smul (hP (g w t))

end Coefficients

/-- **Peetre's theorem**, coefficient form. Let `P` be local on the open set `U` with `P u`
continuous on `U` for every `u`. Then on each compact `K ⊆ U` it is a differential operator of
finite order: there is `r` such that `(P u) x = ∑_{k ≤ r} c_k(x) (D^k u(x))` for every `x ∈ K` and
every smooth `u`, with the coefficients `c_k(x) = P.jetCoeff k x`. Their regularity is
`LinearMap.contDiffOn_jetCoeff_apply`. -/
theorem exists_forall_apply_eq_sum_jetCoeff [FiniteDimensional ℝ E] [CompleteSpace F]
    (P : C^∞⟮𝓘(ℝ, E), E; 𝓘(ℝ, F), F⟯ →ₗ[ℝ] E → G) (hU : IsOpen U)
    (hloc : ∀ u : C^∞⟮𝓘(ℝ, E), E; 𝓘(ℝ, F), F⟯, ∀ x ∈ U, (u : E → F) =ᶠ[𝓝 x] 0 → P u x = 0)
    (hcont : ∀ u, ContinuousOn (P u) U) {K : Set E} (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ r : ℕ, ∀ x ∈ K, ∀ u : C^∞⟮𝓘(ℝ, E), E; 𝓘(ℝ, F), F⟯,
      P u x = ∑ k ∈ Finset.range (r + 1), P.jetCoeff k x (iteratedFDeriv ℝ k u x) := by
  obtain ⟨r, hr⟩ := exists_apply_eq_zero_of_iteratedFDeriv_eq_zero P hU hloc hcont hK hKU
  exact ⟨r, fun x hx u ↦ apply_eq_sum_jetCoeff P (hr x hx) u⟩

end LinearMap
