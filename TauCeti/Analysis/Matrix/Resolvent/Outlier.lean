/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import TauCeti.Analysis.Matrix.Resolvent.Secular
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.SpectralProjector
import TauCeti.Analysis.Matrix.Resolvent.FiniteRank.Eigenvalues
import TauCeti.Analysis.Matrix.Resolvent.FiniteRank.SpectralProjector
import TauCeti.Analysis.Matrix.Resolvent.Stability
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.LinearAlgebra.Eigenspace.Matrix
import TauCeti.LinearAlgebra.Matrix.DotProduct
import TauCeti.LinearAlgebra.Matrix.Hermitian.Basic
import TauCeti.LinearAlgebra.Matrix.RowCol
import TauCeti.Topology.Instances.Matrix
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
* if eigenvalues of `H k + θ u uᴴ` tend to `ρ > b` and `s` has a nonzero derivative `s'(ρ)` at `ρ`,
  then the squared overlap of their unit eigenvectors with `u` tends to `(θ² s'(ρ))⁻¹`;
* for `θ ≠ 0`, if top eigenvalues of `H k + θ u uᴴ` tend to the edge `b` and `s'(x) → +∞` as `x`
  decreases to `b`, then the squared overlap of their unit eigenvectors with `u` tends to `0`.

For the overlaps the largest eigenvalue of `H k` need not converge: it suffices that, for every
`x > b`, eventually all eigenvalues of `H k` lie below `x`.

The function `s` is usually the real resolvent transform `∫ (t - x)⁻¹ dμ(t)` of a limiting spectral
law `μ`, and the isotropic law is usually proved off the real axis, where the resolvent is bounded.
`TauCeti.tendsto_star_dotProduct_inv_sub_smul_one_mulVec_of_le_nhds` transfers it to the real points
above the edge: near such a point the resolvents are eventually Lipschitz in the spectral parameter
with a common constant, since every eigenvalue eventually stays away from it.

Two of the limits are cases of a single column in finite-rank theorems: that of the largest
eigenvalue in `TauCeti.tendsto_eigenvalues₀_of_tendsto_resolvent`, and that of the overlap above the
edge in `TauCeti.tendsto_conjTranspose_mul_cfc_indicator_mul_of_forall_eventually_abs_le`. For the
latter, the spectral projector of `H k + θ u uᴴ` on a window `[y, ∞)` around `ρ` is eventually
`e eᴴ` for the unit eigenvector `e`, since this window contains at most one eigenvalue.

The vectors `u k` need not be unit vectors, which matters for spiked sample covariance matrices,
where they are the random rows of the data matrix. An application consists of the convergence of the
largest eigenvalue of the unperturbed matrices, of the isotropic law, and of the calculus of `s`.
This is carried out for the semicircle law in `TauCeti.Probability.Distributions.Semicircle.Spike`
and for the Marchenko–Pastur law in `TauCeti.Probability.Distributions.MarchenkoPastur.Spike`.

## Main results

* `TauCeti.tendsto_star_dotProduct_inv_sub_smul_one_mulVec_of_le_nhds`: the isotropic law at a real
  point above the edge follows from the isotropic law at nearby spectral parameters.
* `TauCeti.tendsto_iSup_eigenvalues_add_smul_vecMulVec_of_tendsto_resolvent`: the limit of the
  largest eigenvalue.
* `TauCeti.tendsto_norm_star_dotProduct_sq_of_tendsto_resolvent`: the limit of the squared overlap
  for eigenvalues that converge to a point above the edge at which `s` has a nonzero derivative.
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

/-- The derivative `∑ j, ‖(Uᴴ u) j‖ ^ 2 / (λ j - y) ^ 2` of the secular sum
`∑ j, ‖(Uᴴ u) j‖ ^ 2 / (λ j - y)` of a Hermitian matrix in the state `u`. -/
private def secSum₂ (u : n → 𝕜) (y : ℝ) : ℝ :=
  ∑ j, ‖((hA.eigenvectorUnitary : Matrix n n 𝕜)ᴴ *ᵥ u) j‖ ^ 2 / (hA.eigenvalues j - y) ^ 2

/-- At a real point `y` that is no eigenvalue, the derivative of the secular sum is the quadratic
form of the square of the resolvent. -/
private theorem star_dotProduct_inv_mul_inv_mulVec_eq_secSum₂ {y : ℝ}
    (hy : (y : 𝕜) ∉ spectrum 𝕜 A) (u : n → 𝕜) :
    star u ⬝ᵥ ((A - (y : 𝕜) • 1)⁻¹ * (A - (y : 𝕜) • 1)⁻¹) *ᵥ u = (secSum₂ hA u y : 𝕜) := by
  have h := star_dotProduct_conjTranspose_mul_mulVec (A - (y : 𝕜) • 1)⁻¹ (A - (y : 𝕜) • 1)⁻¹ u u
  rw [hA.conjTranspose_inv_sub_smul_one, RCLike.conj_ofReal,
    hA.star_inv_sub_smul_one_mulVec_dotProduct hy] at h
  simp only [h, secSum₂, RCLike.ofReal_sum, ← RCLike.ofReal_sub, RCLike.norm_ofReal, sq_abs]

end Fixed

/-- A rank-one perturbation in the form of a finite-rank perturbation, with a single column. -/
private theorem add_smul_vecMulVec_eq {n : Type*} (A : Matrix n n 𝕜) (u : n → 𝕜) (θ : ℝ) :
    A + (θ : 𝕜) • vecMulVec u (star u) =
      A + replicateCol Unit u * diagonal (fun _ ↦ (θ : 𝕜)) * (replicateCol Unit u)ᴴ := by
  rw [← smul_one_eq_diagonal, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
    conjTranspose_replicateCol, ← vecMulVec_eq]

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
    have hxj (j : ι k) : 2 * δ ≤ ‖((hH k).eigenvalues j : 𝕜) - x‖ :=
      (hH k).le_norm_eigenvalues_sub_ofReal (fun j ↦ by linarith [hk j]) j
    have hzj := (hH k).sub_le_norm_eigenvalues_sub hxj ((norm_sub_rev z _).trans_le hz.le)
    rw [two_mul, add_sub_cancel_right] at hzj
    rw [dist_eq_norm]
    exact ((hH k).norm_star_dotProduct_inv_sub_smul_one_mulVec_sub_le_parameter hδ
      (fun j ↦ by linarith [hxj j]) hzj (u k)).trans (by gcongr)

/-- The derivative of the secular sum tends to the derivative of the limiting transform at every
real point above the edge. -/
private theorem tendsto_secSum₂ (hb : ∀ y, b < y → ∀ᶠ k in l, ∀ j, (hH k).eigenvalues j < y)
    (hiso : ∀ x : ℝ, b < x → Tendsto (fun k ↦ star (u k) ⬝ᵥ (H k - (x : 𝕜) • 1)⁻¹ *ᵥ u k) l
      (𝓝 (s x : 𝕜)))
    (hx : b < x) (hs : DifferentiableAt ℝ s x) :
    Tendsto (fun k ↦ secSum₂ (hH k) (u k) x) l (𝓝 (deriv s x)) := by
  obtain ⟨y, hby, hyx⟩ := exists_between hx
  -- The secular sum is the case of a single column of the compressed squares of the resolvents.
  have h := tendsto_conjTranspose_mul_inv_sub_smul_one_mul_self_mul_of_smul_one hH
    (U := fun k ↦ replicateCol Unit (u k)) (sub_pos.2 hyx)
    ((hb y hby).mono fun k hk ↦ (hH k).le_norm_eigenvalues_sub_ofReal fun j ↦ by linarith [hk j])
    ((eventually_gt_nhds hx).mono fun y hy ↦ by
      simpa only [conjTranspose_replicateCol_mul_mul_replicateCol] using (hiso y hy).smul_const _)
    hs.hasDerivAt
  simp only [conjTranspose_replicateCol_mul_mul_replicateCol] at h
  replace h := (RCLike.continuous_re.tendsto _).comp (tendsto_iff_tendsto_apply.1 h () ())
  refine (h.congr' ((hb x hx).mono fun k hk ↦ ?_)).trans_eq (by simp)
  rw [Function.comp_apply, star_dotProduct_inv_mul_inv_mulVec_eq_secSum₂ (hH k)
    ((hH k).ofReal_notMem_spectrum_of_forall_eigenvalues_lt hk)]
  simp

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
  have hU (k : κ) := add_smul_vecMulVec_eq (H k) (u k) θ
  have hB' (k : κ) := (hU k) ▸ hB k
  -- Along the nonempty matrices this is the eigenvalue with index `0`.
  have key : Tendsto (fun k ↦ ⨆ j, (hB k).eigenvalues j) (l ⊓ 𝓟 {k | Nonempty (ι k)}) (𝓝 ρ) := by
    refine tendsto_eigenvalues₀_of_tendsto_resolvent hH (θ := fun _ ↦ θ) (ρ := fun _ ↦ ρ) (r := 0)
      hB' (fun y hy ↦ (eventually_forall_lt_of_tendsto_ciSup hb hy).filter_mono inf_le_left)
      (fun x hx ↦ by simpa only [conjTranspose_replicateCol_mul_mul_replicateCol] using
        ((hiso x hx).smul_const _).mono_left inf_le_left)
      (fun _ ↦ hneg) (fun _ x _ ↦ hpos x) hρ (fun _ y hy ↦ ?_) (by simp) (by simp)
      (eventually_inf_principal.2 (.of_forall fun k (_ : Nonempty (ι k)) ↦
        ⟨Fintype.card_pos, ?_⟩))
    · refine eventually_inf_principal.2 ((hb.eventually (lt_mem_nhds hy)).mono
        fun k hk (_ : Nonempty (ι k)) ↦ ?_)
      rw [(hH k).iSup_eigenvalues_eq_eigenvalues₀] at hk
      simpa [hθ.not_gt] using
        Finset.card_pos.2 ⟨⟨0, Fintype.card_pos⟩, (Finset.mem_filter_univ (_ : Fin _)).2 hk⟩
    · rw [(hB k).iSup_eigenvalues_eq_eigenvalues₀, IsHermitian.eigenvalues₀_congr (hU k)]
  by_cases hne : ∀ᶠ k in l, Nonempty (ι k)
  · rwa [inf_eq_left.2 (le_principal_iff.2 hne)] at key
  -- If empty matrices occur frequently, then `b = 0`, and `s = 0` above `b`, so that `ρ = 0`.
  simp only [not_eventually, not_nonempty_iff] at hne
  have hb₀ : b = 0 := tendsto_nhds_unique_of_frequently_eq hb tendsto_const_nhds
    (hne.mono fun k hk ↦ Real.iSup_of_isEmpty _)
  have hρ₀ : ρ = 0 := by
    refine hb₀ ▸ (hρ.eq_or_lt.resolve_right fun hbρ ↦ ?_).symm
    obtain ⟨x, hbx, hxρ⟩ := exists_between hbρ
    have hs : (s x : 𝕜) = 0 := tendsto_nhds_unique_of_frequently_eq (hiso x hbx) tendsto_const_nhds
      (hne.mono fun k hk ↦ dotProduct_of_isEmpty _ _)
    have := hneg x hbx hxρ
    rw [RCLike.ofReal_eq_zero.1 hs] at this
    linarith
  refine (tendsto_inf_principal_nhds_iff_of_forall_eq fun k hk ↦ ?_).1 key
  have := not_nonempty_iff.1 hk
  rw [Real.iSup_of_isEmpty, hρ₀]

/-- Under the hypotheses of `TauCeti.tendsto_norm_star_dotProduct_sq_of_tendsto_resolvent`, written
for the single column `u k`, some window `[y, ∞)` around `ρ` eventually contains `μ k`, and at most
one eigenvalue. -/
private theorem exists_eventually_card_eigenvalues_mem_Ici_le_one
    (hB : ∀ k, (H k + replicateCol Unit (u k) * diagonal (fun _ ↦ (θ : 𝕜)) *
      (replicateCol Unit (u k))ᴴ).IsHermitian)
    (hb : ∀ y, b < y → ∀ᶠ k in l, ∀ j, (hH k).eigenvalues j < y) (hiso : ∀ᶠ x : ℝ in 𝓝 ρ,
      Tendsto (fun k ↦ (replicateCol Unit (u k))ᴴ * (H k - (x : 𝕜) • 1)⁻¹ * replicateCol Unit (u k))
        l (𝓝 ((s x : 𝕜) • 1)))
    (hρ : b < ρ) {μ : κ → ℝ} (hμ : Tendsto μ l (𝓝 ρ)) :
    ∃ y, b < y ∧ y < ρ ∧ ∀ᶠ k in l, y ≤ μ k ∧
      Finset.card {j | (hB k).eigenvalues j ∈ Ici y} ≤ 1 := by
  obtain ⟨y, hisoy, hby, hyρ⟩ :=
    ((hiso.filter_mono nhdsWithin_le_nhds).and (Ioo_mem_nhdsLT hρ)).exists
  refine ⟨y, hby, hyρ, ?_⟩
  filter_upwards [hμ.eventually_const_le hyρ,
    eventually_card_le_eigenvalues₀_le_of_tendsto_resolvent hH hB (hb y hby) hisoy] with k hk hk'
  rw [← Fintype.card_subtype, (hB k).card_eigenvalues_eq_card_eigenvalues₀ (· ∈ Ici y)]
  exact ⟨hk, hk'.trans (Finset.card_le_univ _)⟩

/-- **The overlap of an outlier eigenvector in the limit** (Benaych-Georges–Nadakuditi,
Theorem 2.2). Let the eigenvalues of the Hermitian matrices `H k` eventually lie below every
`y > b`, let the isotropic resolvents `uᴴ (H k - x)⁻¹ u` tend to `s x` at every real `x` in a
neighbourhood of `ρ > b`, and let `s` have derivative `s' ≠ 0` at `ρ`. If `e k` are unit
eigenvectors of `H k + θ u uᴴ` for eigenvalues `μ k` that tend to `ρ`, then the squared overlap
`‖uᴴ e k‖ ^ 2` tends to `(θ ^ 2 * s')⁻¹`. If the filter `l` is not trivial, these hypotheses imply
`1 + θ * s ρ = 0`, hence `θ ≠ 0`. -/
theorem tendsto_norm_star_dotProduct_sq_of_tendsto_resolvent
    (hb : ∀ y, b < y → ∀ᶠ k in l, ∀ j, (hH k).eigenvalues j < y) (hiso : ∀ᶠ x : ℝ in 𝓝 ρ,
      Tendsto (fun k ↦ star (u k) ⬝ᵥ (H k - (x : 𝕜) • 1)⁻¹ *ᵥ u k) l (𝓝 (s x : 𝕜)))
    (hρ : b < ρ) {s' : ℝ} (hs : HasDerivAt s s' ρ) (hs' : s' ≠ 0)
    {μ : κ → ℝ} (hμ : Tendsto μ l (𝓝 ρ)) {e : ∀ k, ι k → 𝕜}
    (he : ∀ᶠ k in l,
      (H k + (θ : 𝕜) • vecMulVec (u k) (star (u k))) *ᵥ e k = (μ k : 𝕜) • e k)
    (he₁ : ∀ᶠ k in l, star (e k) ⬝ᵥ e k = 1) :
    Tendsto (fun k ↦ ‖star (u k) ⬝ᵥ e k‖ ^ 2) l (𝓝 (θ ^ 2 * s')⁻¹) := by
  rcases l.eq_or_neBot with rfl | _
  · exact tendsto_bot
  -- The perturbation has the single column `u k`.
  have hB (k : κ) : (H k + replicateCol Unit (u k) * diagonal (fun _ ↦ (θ : 𝕜)) *
      (replicateCol Unit (u k))ᴴ).IsHermitian :=
    (hH k).add (isHermitian_mul_mul_conjTranspose _ (isHermitian_diagonal_ofReal _))
  replace hiso := hiso.mono fun x hx ↦ hx.smul_const (1 : Matrix Unit Unit 𝕜)
  simp_rw [← conjTranspose_replicateCol_mul_mul_replicateCol] at hiso
  simp_rw [add_smul_vecMulVec_eq] at he
  have hμB : ∀ᶠ k in l, ∃ j, (hB k).eigenvalues j = μ k := by
    filter_upwards [he, he₁] with k hk hk₁
    rw [← Set.mem_range, ← (hB k).spectrum_real_eq_range_eigenvalues,
      ← spectrum.algebraMap_mem_iff 𝕜, mem_spectrum_iff_exists_mulVec_eq_smul]
    exact ⟨e k, fun h ↦ by simp [h] at hk₁, hk⟩
  obtain ⟨y, hby, hyρ, hy⟩ :=
    exists_eventually_card_eigenvalues_mem_Ici_le_one hH hB hb hiso hρ hμ
  -- Since eigenvalues tend to `ρ`, it solves the secular equation.
  have hsec : 1 + θ * s ρ = 0 := by
    by_contra h
    obtain ⟨k, hk, j, hj⟩ := (((tendsto_id.prodMk hμ).eventually
      (eventually_forall_eigenvalues_ne_of_tendsto_resolvent hH hB hyρ (hb y hby) hiso
        hs.continuousAt fun _ ↦ h)).and hμB).exists
    exact hk j hj
  -- The spectral projector on `[y, ∞)` is eventually `e k (e k)ᴴ`.
  have key := (RCLike.continuous_re.tendsto _).comp (tendsto_iff_tendsto_apply.1
    (tendsto_conjTranspose_mul_cfc_indicator_mul_of_forall_eventually_abs_le hH hB (sub_pos.2 hyρ)
      ((hb y hby).mono fun k hk ↦ (hH k).le_norm_eigenvalues_sub_ofReal fun j ↦ by
        linarith [hk j]) hiso hs hs' (Ici_mem_nhds hyρ) (fun ε hε ↦ ?_) (f := 1)
          continuousAt_const) () ())
  · simp only [diagonal_apply_eq, hsec, ite_true, RCLike.ofReal_re, Pi.one_apply, one_div] at key
    refine key.congr' ?_
    filter_upwards [hy, he, he₁] with k ⟨hyk, hk⟩ hek hek₁
    have hP := (hB k).cfc_indicator_eq_vecMulVec_of_mulVec_eq_smul hek₁ hek hyk hk
    -- The quadratic form of `e eᴴ` at `u` is the squared overlap.
    have hq : star (u k) ⬝ᵥ vecMulVec (e k) (star (e k)) *ᵥ u k =
        ((‖star (u k) ⬝ᵥ e k‖ ^ 2 : ℝ) : 𝕜) := by
      simp [vecMulVec_mulVec, star_dotProduct (e k), RCLike.conj_mul]
    rw [Function.comp_apply, hP, conjTranspose_replicateCol_mul_mul_replicateCol, hq]
    simp
  · filter_upwards [hy, hμB, hμ.eventually (Metric.closedBall_mem_nhds ρ hε)]
      with k ⟨hyk, hk⟩ ⟨i, hi⟩ hμk j hj
    rwa [Finset.card_le_one.1 hk j ((Finset.mem_filter_univ j).2 hj) i
      ((Finset.mem_filter_univ i).2 (hi.symm ▸ hyk)), hi, ← Real.dist_eq]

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
