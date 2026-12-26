/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import TauCeti.Analysis.Matrix.Resolvent.Secular
import Mathlib.Analysis.Calculus.Deriv.Slope
import TauCeti.Analysis.Matrix.Eigenvalues.Order
import TauCeti.Topology.MetricSpace.Pseudo.Basic
import TauCeti.Topology.Order.Lattice

/-!
# Limits of outliers of rank-one perturbations

Let `H k` be Hermitian matrices, of possibly varying sizes, whose largest eigenvalue tends to `b`
along a filter, and let `u k` be vectors whose isotropic resolvent `uᴴ (H k - x)⁻¹ u` tends to
`s x` at every real `x > b`. This file describes the top of the spectrum of the rank-one
perturbations `H k + θ u uᴴ` in the limit, in terms of the function `s` alone. This is the
deterministic part of the theorem of Benaych-Georges and Nadakuditi on the outliers of spiked random
matrices, for an arbitrary limiting transform `s`:

* for `θ ≥ 0`, the largest eigenvalue of `H k + θ u uᴴ` tends to the point `ρ ≥ b` at which the
  limiting secular function `1 + θ s(x)` changes sign from negative to positive, and to the edge `b`
  itself if `1 + θ s(x)` is positive above `b`;
* for `θ ≠ 0`, if eigenvalues of `H k + θ u uᴴ` tend to `ρ > b` and `s'` is continuous and nonzero
  at `ρ`, then the squared overlap of their unit eigenvectors with `u` tends to `(θ² s'(ρ))⁻¹`;
* for `θ ≠ 0`, if top eigenvalues of `H k + θ u uᴴ` tend to the edge `b` and `s'(x) → +∞` as `x`
  decreases to `b`, then the squared overlap of their unit eigenvectors with `u` tends to `0`.

For the overlaps the largest eigenvalue of `H k` need not converge: it suffices that, for every
`x > b`, eventually all eigenvalues of `H k` lie below `x`.

The function `s` is usually the real resolvent transform `∫ (t - x)⁻¹ dμ(t)` of a limiting spectral
law `μ`, and the isotropic law is usually proved off the real axis, where the resolvent is bounded.
`TauCeti.tendsto_star_dotProduct_inv_sub_smul_one_mulVec_of_le_nhds` transfers it to the real points
above the edge: near such a point the resolvents are eventually Lipschitz in the spectral parameter
with a common constant, since every eigenvalue eventually stays away from it.

The vectors `u k` need not be unit vectors, which matters for spiked sample covariance matrices,
where they are the random rows of the data matrix. An application consists of the convergence of the
largest eigenvalue of the unperturbed matrices, of the isotropic law, and of the calculus of `s`.
The secular-sum and overlap arguments are those of the semicircle case,
`TauCeti.Probability.Distributions.Semicircle.Spike`, for an arbitrary limiting transform `s`; the
Marchenko–Pastur case is `TauCeti.Probability.Distributions.MarchenkoPastur.Spike`.

## Main results

* `TauCeti.tendsto_star_dotProduct_inv_sub_smul_one_mulVec_of_le_nhds`: the isotropic law at a real
  point above the edge follows from the isotropic law at nearby spectral parameters.
* `TauCeti.tendsto_iSup_eigenvalues_add_smul_vecMulVec_of_tendsto_resolvent`: the limit of the
  largest eigenvalue.
* `TauCeti.tendsto_norm_star_dotProduct_sq_of_tendsto_resolvent`: for `θ ≠ 0`, the limit of the
  squared overlap for eigenvalues that converge to a point above the edge at which `s'` is
  continuous and nonzero.
* `TauCeti.tendsto_norm_star_dotProduct_sq_zero_of_tendsto_resolvent`: for `θ ≠ 0` and `s' → +∞` at
  the edge, the squared overlap vanishes in the limit for top eigenvalues that converge to the edge.

## References

* F. Benaych-Georges, R. R. Nadakuditi, *The eigenvalues and eigenvectors of finite, low rank
  perturbations of large random matrices*, Adv. Math. 227 (2011), 494–521, Theorems 2.1–2.3,
  §§4 and 5.
-/

public section

noncomputable section

open Filter Matrix Set
open scoped Topology

namespace TauCeti

variable {𝕜 : Type*} [RCLike 𝕜]

/-! ### The secular sum and its derivative at a fixed matrix -/

section Fixed

variable {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n 𝕜} (hA : A.IsHermitian)

/-- The secular sum `∑ j, ‖(Uᴴ u) j‖ ^ 2 / (λ j - y)` of a Hermitian matrix in the state `u`. -/
private def secSum (u : n → 𝕜) (y : ℝ) : ℝ :=
  ∑ j, ‖((hA.eigenvectorUnitary : Matrix n n 𝕜)ᴴ *ᵥ u) j‖ ^ 2 / (hA.eigenvalues j - y)

/-- The derivative `∑ j, ‖(Uᴴ u) j‖ ^ 2 / (λ j - y) ^ 2` of the secular sum. -/
private def secSum₂ (u : n → 𝕜) (y : ℝ) : ℝ :=
  ∑ j, ‖((hA.eigenvectorUnitary : Matrix n n 𝕜)ᴴ *ᵥ u) j‖ ^ 2 / (hA.eigenvalues j - y) ^ 2

include hA in
/-- Above the spectrum, the secular sum is the isotropic resolvent at a real point. -/
private theorem star_dotProduct_inv_sub_smul_one_mulVec_eq_secSum (u : n → 𝕜) {x : ℝ}
    (hx : ∀ j, hA.eigenvalues j < x) :
    star u ⬝ᵥ (A - (x : 𝕜) • 1)⁻¹ *ᵥ u = (secSum hA u x : 𝕜) := by
  have hx' : (x : 𝕜) ∉ spectrum 𝕜 A := by
    rw [← RCLike.algebraMap_eq_ofReal, spectrum.algebraMap_mem_iff]
    exact hA.notMem_spectrum_of_forall_eigenvalues_lt hx
  rw [hA.star_dotProduct_inv_sub_smul_one_mulVec hx', secSum]
  simp only [RCLike.ofReal_sum, RCLike.ofReal_div, RCLike.ofReal_sub]

include hA in
/-- Comparison of the derivative of the secular sum with a difference quotient, at distance at
least `δ` above the spectrum. -/
private theorem abs_div_sub_secSum₂_le (u : n → 𝕜) {x δ h : ℝ} (hδ : 0 < δ) (hh : 0 < h)
    (hx : ∀ j, hA.eigenvalues j ≤ x - δ) :
    |(secSum hA u (x + h) - secSum hA u x) / h - secSum₂ hA u x| ≤
      -secSum hA u x * (h / δ ^ 2) := by
  set w : n → ℝ := fun j ↦ ‖((hA.eigenvectorUnitary : Matrix n n 𝕜)ᴴ *ᵥ u) j‖ ^ 2
  -- Each term of the error is `-w j h / ((x + h - λ j) (x - λ j) ^ 2)`.
  have hterm (j : n) : (w j / (hA.eigenvalues j - (x + h)) - w j / (hA.eigenvalues j - x)) / h -
      w j / (hA.eigenvalues j - x) ^ 2 =
      -(w j / (x - hA.eigenvalues j) *
        (h / ((x + h - hA.eigenvalues j) * (x - hA.eigenvalues j)))) := by
    have h1 : x - hA.eigenvalues j ≠ 0 := by linarith [hx j]
    have h2 : x + h - hA.eigenvalues j ≠ 0 := by linarith [hx j]
    have h3 : hA.eigenvalues j - x ≠ 0 := by linarith [hx j]
    have h4 : hA.eigenvalues j - (x + h) ≠ 0 := by linarith [hx j]
    field_simp
    ring
  have hsum : (secSum hA u (x + h) - secSum hA u x) / h - secSum₂ hA u x =
      ∑ j, -(w j / (x - hA.eigenvalues j) *
        (h / ((x + h - hA.eigenvalues j) * (x - hA.eigenvalues j)))) := by
    rw [secSum, secSum, secSum₂, ← Finset.sum_sub_distrib, Finset.sum_div,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ hterm j
  have hneg : -secSum hA u x = ∑ j, w j / (x - hA.eigenvalues j) := by
    rw [secSum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [← div_neg, neg_sub]
  rw [hsum, hneg, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  have hd : δ ≤ x - hA.eigenvalues j := by linarith [hx j]
  have hw0 : 0 ≤ w j / (x - hA.eigenvalues j) := div_nonneg (by positivity) (hδ.le.trans hd)
  have hden : δ ^ 2 ≤ (x + h - hA.eigenvalues j) * (x - hA.eigenvalues j) := by
    rw [sq]
    exact mul_le_mul (by linarith) hd hδ.le (by linarith)
  rw [abs_neg, abs_of_nonneg (mul_nonneg hw0 (div_nonneg hh.le ((sq_nonneg δ).trans hden)))]
  gcongr

include hA in
/-- Above the spectrum, the derivative of the secular sum is antitone. -/
private theorem secSum₂_le_secSum₂ (u : n → 𝕜) {y y' : ℝ} (hy : ∀ j, hA.eigenvalues j < y)
    (hyy : y ≤ y') : secSum₂ hA u y' ≤ secSum₂ hA u y :=
  Finset.sum_le_sum fun j _ ↦ div_le_div_of_nonneg_left (by positivity)
    (by nlinarith [hy j]) (by nlinarith [hy j])

end Fixed

/-! ### Sequences of matrices with a limiting isotropic resolvent -/

variable {κ : Type*} {l : Filter κ} {ι : κ → Type*} [∀ k, Fintype (ι k)] [∀ k, DecidableEq (ι k)]
  {H : ∀ k, Matrix (ι k) (ι k) 𝕜} (hH : ∀ k, (H k).IsHermitian) {u : ∀ k, ι k → 𝕜}
  {b θ ρ x : ℝ} {s : ℝ → ℝ}

include hH

/-- **The isotropic law extends to the real axis above the edge.** Let the eigenvalues of the
Hermitian matrices `H k` eventually lie below every `y > b`, let `b < x`, and let the vectors `u k`
be bounded. If the isotropic resolvents `uᴴ (H k - z)⁻¹ u` tend to `m z` for the spectral parameters
`z` of some filter converging to `x`, and if `m` tends to `m₀` along that filter, then
`uᴴ (H k - x)⁻¹ u` tends to `m₀`. The typical filter is `𝓝[{z | 0 < z.im}] x`. -/
theorem tendsto_star_dotProduct_inv_sub_smul_one_mulVec_of_le_nhds {C : ℝ}
    (hu : ∀ᶠ k in l, ∑ i, ‖u k i‖ ^ 2 ≤ C)
    (hb : ∀ y, b < y → ∀ᶠ k in l, ∀ j, (hH k).eigenvalues j < y) (hx : b < x)
    {l' : Filter 𝕜} [l'.NeBot] (hl' : l' ≤ 𝓝 (x : 𝕜)) {m : 𝕜 → 𝕜} {m₀ : 𝕜}
    (hiso : ∀ᶠ z in l', Tendsto (fun k ↦ star (u k) ⬝ᵥ (H k - z • 1)⁻¹ *ᵥ u k) l (𝓝 (m z)))
    (hm : Tendsto m l' (𝓝 m₀)) :
    Tendsto (fun k ↦ star (u k) ⬝ᵥ (H k - (x : 𝕜) • 1)⁻¹ *ᵥ u k) l (𝓝 m₀) := by
  set δ := (x - b) / 4
  have hδ : 0 < δ := by simp only [δ]; linarith
  have hev := hb (x - 2 * δ) (by simp only [δ]; linarith)
  have hball : ∀ᶠ z in l', ‖(x : 𝕜) - z‖ < δ := by
    filter_upwards [hl' (Metric.ball_mem_nhds _ hδ)] with z hz
    rwa [← dist_eq_norm, dist_comm]
  refine tendsto_of_eventually_dist_le (F := fun z k ↦ star (u k) ⬝ᵥ (H k - z • 1)⁻¹ *ᵥ u k)
    hiso hm (u := fun z ↦ C * ‖(x : 𝕜) - z‖ / δ ^ 2) ?_ ?_
  · have h : Tendsto (fun z : 𝕜 ↦ C * ‖(x : 𝕜) - z‖ / δ ^ 2) (𝓝 (x : 𝕜)) (𝓝 0) := by
      have hc : Continuous fun z : 𝕜 ↦ C * ‖(x : 𝕜) - z‖ / δ ^ 2 := by fun_prop
      simpa using hc.tendsto (x : 𝕜)
    exact h.mono_left hl'
  · filter_upwards [hball.prod_mk (hu.and hev)] with ⟨z, k⟩ ⟨hz, huk, hk⟩
    -- Every eigenvalue is at distance at least `2 δ` from `x`, hence at least `δ` from `z`.
    have hxj (j : ι k) : 2 * δ ≤ ‖((hH k).eigenvalues j : 𝕜) - x‖ := by
      rw [← RCLike.ofReal_sub, RCLike.norm_ofReal, abs_sub_comm]
      exact (by linarith [hk j] : 2 * δ ≤ x - (hH k).eigenvalues j).trans (le_abs_self _)
    rw [dist_eq_norm]
    refine ((hH k).norm_star_dotProduct_inv_sub_smul_one_mulVec_sub_le_parameter hδ
      (fun j ↦ by linarith [hxj j]) (fun j ↦ ?_) (u k)).trans (by gcongr)
    linarith [hxj j, norm_sub_le_norm_sub_add_norm_sub ((hH k).eigenvalues j : 𝕜) z x,
      norm_sub_rev z (x : 𝕜)]

/-- The secular sum tends to the limiting transform at every real point above the edge. -/
private theorem tendsto_secSum (hb : ∀ y, b < y → ∀ᶠ k in l, ∀ j, (hH k).eigenvalues j < y)
    (hx : b < x) (hiso : Tendsto (fun k ↦ star (u k) ⬝ᵥ (H k - (x : 𝕜) • 1)⁻¹ *ᵥ u k) l
      (𝓝 (s x : 𝕜))) :
    Tendsto (fun k ↦ secSum (hH k) (u k) x) l (𝓝 (s x)) := by
  have h := (RCLike.continuous_re.tendsto _).comp hiso
  rw [RCLike.ofReal_re] at h
  refine h.congr' ?_
  filter_upwards [hb x hx] with k hk
  rw [Function.comp_apply, star_dotProduct_inv_sub_smul_one_mulVec_eq_secSum (hH k) (u k) hk,
    RCLike.ofReal_re]

/-- The derivative of the secular sum tends to the derivative of the limiting transform at every
real point above the edge. -/
private theorem tendsto_secSum₂ (hb : ∀ y, b < y → ∀ᶠ k in l, ∀ j, (hH k).eigenvalues j < y)
    (hiso : ∀ x : ℝ, b < x → Tendsto (fun k ↦ star (u k) ⬝ᵥ (H k - (x : 𝕜) • 1)⁻¹ *ᵥ u k) l
      (𝓝 (s x : 𝕜)))
    (hx : b < x) (hs : DifferentiableAt ℝ s x) :
    Tendsto (fun k ↦ secSum₂ (hH k) (u k) x) l (𝓝 (deriv s x)) := by
  set δ := (x - b) / 2
  have hδ : 0 < δ := by simp only [δ]; linarith
  have hev := hb (x - δ) (by simp only [δ]; linarith)
  have hsx := tendsto_secSum hH hb hx (hiso x hx)
  -- Compare with the difference quotients of the secular sum at the steps `h > 0`, `h → 0`.
  have hL : Tendsto (fun h ↦ (s (x + h) - s x) / h) (𝓝[>] 0) (𝓝 (deriv s x)) := by
    simpa [smul_eq_mul, div_eq_inv_mul] using hs.hasDerivAt.tendsto_slope_zero_right
  have hu0 : Tendsto (fun h : ℝ ↦ (-s x + 1) * (h / δ ^ 2)) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous fun h : ℝ ↦ (-s x + 1) * (h / δ ^ 2) := by fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  refine tendsto_of_eventually_dist_le
    (F := fun h k ↦ (secSum (hH k) (u k) (x + h) - secSum (hH k) (u k) x) / h) ?_ hL hu0 ?_
  · filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
    exact ((tendsto_secSum hH hb (by linarith) (hiso (x + h) (by linarith))).sub hsx).div_const _
  · have hpos : ∀ᶠ h : ℝ in 𝓝[>] 0, 0 < h := self_mem_nhdsWithin
    filter_upwards [hpos.prod_mk (hev.and (hsx.neg.eventually_le_const (lt_add_one _)))]
      with ⟨h, k⟩ ⟨hh, hk, hk'⟩
    rw [Real.dist_eq, abs_sub_comm]
    refine (abs_div_sub_secSum₂_le (hH k) (u k) hδ hh fun j ↦ (hk j).le).trans ?_
    gcongr

/-- **The largest eigenvalue of a rank-one perturbation in the limit** (Benaych-Georges–Nadakuditi,
Theorem 2.1). Let the largest eigenvalue of the Hermitian matrices `H k` tend to `b`, and let the
isotropic resolvents `uᴴ (H k - x)⁻¹ u` tend to `s x` at every real `x > b`. If `θ ≥ 0` and the
limiting secular function `1 + θ s(x)` is negative on `(b, ρ)` and positive on `(ρ, ∞)` for some
`ρ ≥ b`, then the largest eigenvalue of `H k + θ u uᴴ` tends to `ρ`. For `ρ = b` the first condition
is empty, and there is no outlier in the limit. -/
theorem tendsto_iSup_eigenvalues_add_smul_vecMulVec_of_tendsto_resolvent
    (hb : Tendsto (fun k ↦ ⨆ j, (hH k).eigenvalues j) l (𝓝 b))
    (hiso : ∀ x : ℝ, b < x → Tendsto (fun k ↦ star (u k) ⬝ᵥ (H k - (x : 𝕜) • 1)⁻¹ *ᵥ u k) l
      (𝓝 (s x : 𝕜)))
    (hθ : 0 ≤ θ) (hρ : b ≤ ρ) (hneg : ∀ x, b < x → x < ρ → 1 + θ * s x < 0)
    (hpos : ∀ x, ρ < x → 0 < 1 + θ * s x)
    (hB : ∀ k, (H k + (θ : 𝕜) • vecMulVec (u k) (star (u k))).IsHermitian) :
    Tendsto (fun k ↦ ⨆ j, (hB k).eigenvalues j) l (𝓝 ρ) := by
  have hb' (y : ℝ) (hy : b < y) : ∀ᶠ k in l, ∀ j, (hH k).eigenvalues j < y :=
    eventually_forall_lt_of_tendsto_ciSup hb hy
  have hsec {y : ℝ} (hy : b < y) :
      Tendsto (fun k ↦ 1 + θ * secSum (hH k) (u k) y) l (𝓝 (1 + θ * s y)) :=
    ((tendsto_secSum hH hb' hy (hiso y hy)).const_mul θ).const_add 1
  refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun a ha ↦ ?_⟩
  · rcases lt_or_ge a b with hab | hab
    · -- The perturbation does not decrease the largest eigenvalue, which tends to `b`.
      filter_upwards [hb.eventually (lt_mem_nhds hab)] with k hk
      exact hk.trans_le (ciSup_mono (Finite.bddAbove_range _) fun j ↦
        (hH k).eigenvalues_le_eigenvalues_add_smul_vecMulVec hθ (u k) (hB k) j)
    · -- Between `b` and `ρ` the secular function is negative, so an eigenvalue lies beyond.
      obtain ⟨y, hay, hyρ⟩ := exists_between ha
      have hby := hab.trans_lt hay
      filter_upwards [hb' y hby,
        (hsec hby).eventually (gt_mem_nhds (hneg y hby hyρ))] with k hk hk'
      obtain ⟨j, hj⟩ := (hH k).exists_lt_eigenvalues_add_smul_vecMulVec θ (u k) hk hk' (hB k)
      exact hay.trans (hj.trans_le (le_ciSup (Finite.bddAbove_range _) j))
  · -- Beyond a point where the secular function is positive, eventually no eigenvalue survives.
    have hba := hρ.trans_lt ha
    filter_upwards [hb.eventually (gt_mem_nhds hba),
      (hsec hba).eventually (lt_mem_nhds (hpos a ha))] with k hk hk'
    rcases isEmpty_or_nonempty (ι k) with hk0 | hk0
    · simpa only [Real.iSup_of_isEmpty] using hk
    · exact Finite.ciSup_lt_iff.2 fun j ↦ (hH k).eigenvalues_add_smul_vecMulVec_lt θ (u k)
        (Finite.ciSup_lt_iff.1 hk) hk' (hB k) j

/-- **The overlap of an outlier eigenvector in the limit** (Benaych-Georges–Nadakuditi,
Theorem 2.2). Let the eigenvalues of the Hermitian matrices `H k` eventually lie below every
`y > b`, and let the isotropic resolvents `uᴴ (H k - x)⁻¹ u` tend to `s x` at every real `x > b`. If
`e k` are unit eigenvectors of `H k + θ u uᴴ`, `θ ≠ 0`, for eigenvalues `μ k` that tend to a point
`ρ > b` at which `s'` is continuous and nonzero, then the squared overlap `‖uᴴ e k‖ ^ 2` tends to
`(θ ^ 2 * s'(ρ))⁻¹`. -/
theorem tendsto_norm_star_dotProduct_sq_of_tendsto_resolvent
    (hb : ∀ y, b < y → ∀ᶠ k in l, ∀ j, (hH k).eigenvalues j < y)
    (hiso : ∀ x : ℝ, b < x → Tendsto (fun k ↦ star (u k) ⬝ᵥ (H k - (x : 𝕜) • 1)⁻¹ *ᵥ u k) l
      (𝓝 (s x : 𝕜)))
    (hθ : θ ≠ 0) (hρ : b < ρ) (hs' : ContinuousAt (deriv s) ρ) (hs₀ : deriv s ρ ≠ 0)
    {μ : κ → ℝ} (hμ : Tendsto μ l (𝓝 ρ)) {e : ∀ k, ι k → 𝕜}
    (he : ∀ᶠ k in l,
      (H k + (θ : 𝕜) • vecMulVec (u k) (star (u k))) *ᵥ e k = (μ k : 𝕜) • e k)
    (he₁ : ∀ᶠ k in l, star (e k) ⬝ᵥ e k = 1) :
    Tendsto (fun k ↦ ‖star (u k) ⬝ᵥ e k‖ ^ 2) l (𝓝 (θ ^ 2 * deriv s ρ)⁻¹) := by
  have hs : ∀ᶠ x in 𝓝 ρ, DifferentiableAt ℝ s x :=
    (hs'.eventually_ne hs₀).mono fun _ hx ↦ differentiableAt_of_deriv_ne_zero hx
  -- Eventually the outlier lies above the spectrum of `H k`.
  have hsep : ∀ᶠ k in l, ∀ j, (hH k).eigenvalues j < μ k := by
    obtain ⟨y, hby, hyρ⟩ := exists_between hρ
    filter_upwards [hb y hby, hμ.eventually (lt_mem_nhds hyρ)] with k hk hk' j
    exact (hk j).trans hk'
  -- The derivative of the secular sum at the outlier tends to `s'(ρ)`, by monotonicity.
  have hQ : Tendsto (fun k ↦ secSum₂ (hH k) (u k) (μ k)) l (𝓝 (deriv s ρ)) := by
    refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun a ha ↦ ?_⟩
    · obtain ⟨y, ⟨hay, hys⟩, hy⟩ := ((((hs'.eventually (lt_mem_nhds ha)).and hs).filter_mono
        nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Ioi ρ))).exists
      filter_upwards [hsep, hμ.eventually (gt_mem_nhds (mem_Ioi.1 hy)),
        (tendsto_secSum₂ hH hb hiso (hρ.trans hy) hys).eventually (lt_mem_nhds hay)]
        with k hk hk' hk''
      exact hk''.trans_le (secSum₂_le_secSum₂ (hH k) (u k) hk hk'.le)
    · obtain ⟨y, ⟨hay, hys⟩, hy⟩ := ((((hs'.eventually (gt_mem_nhds ha)).and hs).filter_mono
        nhdsWithin_le_nhds).and (Ioo_mem_nhdsLT hρ)).exists
      filter_upwards [hb y hy.1,
        hμ.eventually (lt_mem_nhds hy.2),
        (tendsto_secSum₂ hH hb hiso hy.1 hys).eventually (gt_mem_nhds hay)] with k hk hk' hk''
      exact (secSum₂_le_secSum₂ (hH k) (u k) hk hk'.le).trans_lt hk''
  refine ((tendsto_const_nhds.mul hQ).inv₀ (mul_ne_zero (pow_ne_zero 2 hθ) hs₀)).congr' ?_
  filter_upwards [hsep, he, he₁] with k hk hek hek₁
  rw [(hH k).norm_star_dotProduct_sq_eq_inv θ ((hH k).notMem_spectrum_of_forall_eigenvalues_lt hk)
    hek hek₁, secSum₂]

/-- **The overlap of a top eigenvector at the edge in the limit** (Benaych-Georges–Nadakuditi,
Theorem 2.3). Let the isotropic resolvents `uᴴ (H k - x)⁻¹ u` of the Hermitian matrices `H k` tend
to `s x` at every real `x > b`, where `s'(x) → +∞` as `x` decreases to `b`. If `e k` are unit
eigenvectors of `H k + θ u uᴴ`, `θ ≠ 0`, for eigenvalues `μ k` that are at least every eigenvalue of
`H k` and tend to `b`, then the squared overlap `‖uᴴ e k‖ ^ 2` tends to `0`. -/
theorem tendsto_norm_star_dotProduct_sq_zero_of_tendsto_resolvent
    (hiso : ∀ x : ℝ, b < x → Tendsto (fun k ↦ star (u k) ⬝ᵥ (H k - (x : 𝕜) • 1)⁻¹ *ᵥ u k) l
      (𝓝 (s x : 𝕜)))
    (hθ : θ ≠ 0) (hs : Tendsto (deriv s) (𝓝[>] b) atTop)
    {μ : κ → ℝ} (hμ : Tendsto μ l (𝓝 b)) (hμH : ∀ᶠ k in l, ∀ j, (hH k).eigenvalues j ≤ μ k)
    {e : ∀ k, ι k → 𝕜}
    (he : ∀ᶠ k in l,
      (H k + (θ : 𝕜) • vecMulVec (u k) (star (u k))) *ᵥ e k = (μ k : 𝕜) • e k)
    (he₁ : ∀ᶠ k in l, star (e k) ⬝ᵥ e k = 1) :
    Tendsto (fun k ↦ ‖star (u k) ⬝ᵥ e k‖ ^ 2) l (𝓝 0) := by
  have hb (y : ℝ) (hy : b < y) : ∀ᶠ k in l, ∀ j, (hH k).eigenvalues j < y := by
    filter_upwards [hμH, hμ.eventually (gt_mem_nhds hy)] with k hk hk' j
    exact (hk j).trans_lt hk'
  refine tendsto_order.2 ⟨fun a ha ↦ Eventually.of_forall fun k ↦ ha.trans_le (by positivity),
    fun a ha ↦ ?_⟩
  -- Choose `y > b` with `s'(y) > (θ² a)⁻¹`, using `s' → +∞` at the edge.
  have hpos : 0 < θ ^ 2 * a := by positivity
  obtain ⟨y, hay, hy⟩ := ((hs.eventually (eventually_gt_atTop (θ ^ 2 * a)⁻¹)).and
    self_mem_nhdsWithin).exists
  have hsy : DifferentiableAt ℝ s y :=
    differentiableAt_of_deriv_ne_zero ((inv_pos.2 hpos).trans hay).ne'
  filter_upwards [hμ.eventually (gt_mem_nhds (mem_Ioi.1 hy)), hμH, he, he₁,
    (tendsto_secSum₂ hH hb hiso hy hsy).eventually (lt_mem_nhds hay)] with k hk hkH hek hek₁ hk'
  have hbound := (hH k).sq_mul_norm_star_dotProduct_sq_mul_sum_le_one θ hkH hk hek hek₁
  have h1 : 1 < θ ^ 2 * a * secSum₂ (hH k) (u k) y := by
    have := mul_lt_mul_of_pos_left hk' hpos
    rwa [mul_inv_cancel₀ hpos.ne'] at this
  rw [← secSum₂] at hbound
  by_contra! hle
  have hQ : 0 ≤ θ ^ 2 * secSum₂ (hH k) (u k) y := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_right hle hQ]

end TauCeti
