/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Matrix.Spectrum
import TauCeti.Analysis.InnerProductSpace.Euclidean.Space
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.SpectralProjector
import TauCeti.Analysis.Matrix.Resolvent.FiniteRank.Eigenvalues
import TauCeti.Analysis.Matrix.Resolvent.FiniteRank.SpectralProjector
import TauCeti.LinearAlgebra.Matrix.DotProduct
import TauCeti.LinearAlgebra.Matrix.Hermitian.Basic

/-!
# Eigenvectors of finite-rank perturbations at their simple outliers

Let `B k = H k + U k diag(θ) (U k)ᴴ` be perturbations of a fixed rank of Hermitian matrices whose
compressed resolvents `(U k)ᴴ (H k - x)⁻¹ U k` tend to `s x • 1` above the edge. At a simple outlier
the spectral projector has rank one, so its limit gives the limiting squared overlaps of the unit
eigenvectors with the columns of `U k`.

## Main results

* `TauCeti.tendsto_norm_star_col_dotProduct_sq_of_tendsto_resolvent`: the squared overlap with the
  column `i` tends to `1 / (θ i₀ ^ 2 * s' (ρ i₀))` if `i = i₀` is the index of the outlier, and to
  `0` otherwise.

## References

* F. Benaych-Georges, R. R. Nadakuditi, *The eigenvalues and eigenvectors of finite, low rank
  perturbations of large random matrices*, Adv. Math. 227 (2011), 494–521.
-/

public section

open Filter Finset Matrix Topology

namespace TauCeti

variable {𝕜 : Type*} [RCLike 𝕜] {κ : Type*} {l : Filter κ} {m : Type*} [Fintype m]
  [DecidableEq m] {ι : κ → Type*} [∀ k, Fintype (ι k)] [∀ k, DecidableEq (ι k)]
  {H : ∀ k, Matrix (ι k) (ι k) 𝕜} (hH : ∀ k, (H k).IsHermitian) {U : ∀ k, Matrix (ι k) m 𝕜}
  {θ ρ : m → ℝ} {b C s' : ℝ} {s : ℝ → ℝ} {i₀ : m}

omit [Fintype m] [DecidableEq m] in
/-- A point `ρ i₀ > b` different from the other values of `ρ` has distance more than some `δ > 0`
from them and from `b`. -/
private theorem exists_pos_forall_lt_abs_sub [Finite m] (hb₀ : b < ρ i₀)
    (hρ : ∀ i, ρ i = ρ i₀ → i = i₀) :
    ∃ δ > 0, b < ρ i₀ - δ ∧ ∀ i, i ≠ i₀ → δ < |ρ i - ρ i₀| := by
  have hF : IsClosed (ρ '' {i | i ≠ i₀} ∪ Set.Iic b) :=
    ((Set.toFinite {i | i ≠ i₀}).image ρ).isClosed.union isClosed_Iic
  have hnot : ρ i₀ ∉ ρ '' {i | i ≠ i₀} ∪ Set.Iic b := by
    rintro (⟨i, hi, h⟩ | h)
    · exact hi (hρ i h)
    · exact hb₀.not_ge h
  obtain ⟨δ, hδ, hδF⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hF.isOpen_compl.mem_nhds hnot)
  refine ⟨δ, hδ, not_le.1 fun h ↦ hδF ?_ (Or.inr h), fun i hi ↦ not_le.1 fun h ↦
    hδF (Metric.mem_closedBall.2 h) (Or.inl ⟨i, hi, rfl⟩)⟩
  rw [Metric.mem_closedBall, Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos hδ]

variable (hU : ∀ᶠ k in l, ∀ i, ∑ a, ‖U k a i‖ ^ 2 ≤ C)
  (hb : ∀ y, b < y → ∀ᶠ k in l, ∀ j, (hH k).eigenvalues j < y)
  (hiso : ∀ x : ℝ, b < x →
    Tendsto (fun k ↦ (U k)ᴴ * (H k - (x : 𝕜) • 1)⁻¹ * U k) l (𝓝 ((s x : 𝕜) • 1)))
  (hneg : ∀ i x, b < x → x < ρ i → 1 + θ i * s x < 0)
  (hpos : ∀ i x, b < x → ρ i < x → 0 < 1 + θ i * s x)

include hH hb hiso hneg hpos

/-- If `ρ i₀` is at distance more than `δ` from `b` and from the other outliers, then eventually at
most one eigenvalue lies within `δ / 2` of `ρ i₀`. -/
private theorem eventually_card_eigenvalues_mem_closedBall_le_one
    (hB : ∀ k, (H k + U k * diagonal (fun i ↦ (θ i : 𝕜)) * (U k)ᴴ).IsHermitian) {δ : ℝ}
    (hδ : 0 < δ) (hδb : b < ρ i₀ - δ) (hδρ : ∀ i, i ≠ i₀ → δ < |ρ i - ρ i₀|) :
    ∀ᶠ k in l, ∀ [DecidablePred (· ∈ Metric.closedBall (ρ i₀) (δ / 2))],
      #{j | (hB k).eigenvalues j ∈ Metric.closedBall (ρ i₀) (δ / 2)} ≤ 1 := by
  have hne (i : m) (x : ℝ) (hx : |x - ρ i₀| = δ) : ρ i ≠ x := by
    rintro rfl
    by_cases hi : i = i₀
    · rw [hi, sub_self, abs_zero] at hx
      exact hδ.ne hx
    · exact (hδρ i hi).ne' hx
  have h₁ := eventually_card_lt_eigenvalues₀_eq_of_tendsto_resolvent hH hB hb hiso hneg hpos hδb
    fun i ↦ hne i _ (by rw [sub_sub_cancel_left, abs_neg, abs_of_pos hδ])
  have h₂ := eventually_card_lt_eigenvalues₀_eq_of_tendsto_resolvent hH hB hb hiso hneg hpos
    (x := ρ i₀ + δ) (by linarith) fun i ↦ hne i _ (by rw [add_sub_cancel_left, abs_of_pos hδ])
  filter_upwards [h₁, h₂] with k hk₁ hk₂ hdec
  -- Only the outlier `ρ i₀` lies between `ρ i₀ - δ` and `ρ i₀ + δ`.
  have hρcard : #{i | ρ i₀ - δ < ρ i} ≤ #{i | ρ i₀ + δ < ρ i} + 1 := by
    refine (card_le_card fun i hi ↦ ?_).trans (card_insert_le i₀ _)
    rw [mem_filter_univ] at hi
    rw [mem_insert, mem_filter_univ, or_iff_not_imp_left]
    intro hi₀
    rcases lt_abs.1 (hδρ i hi₀) with h | h <;> linarith
  have hsub : #{j | (hB k).eigenvalues j ∈ Metric.closedBall (ρ i₀) (δ / 2)} +
      #{j | ρ i₀ + δ < (hB k).eigenvalues₀ j} ≤ #{j | ρ i₀ - δ < (hB k).eigenvalues₀ j} := by
    rw [← Fintype.card_subtype, (hB k).card_eigenvalues_eq_card_eigenvalues₀
      (· ∈ Metric.closedBall (ρ i₀) (δ / 2)), ← card_union_of_disjoint]
    · refine card_le_card fun j hj ↦ ?_
      rw [mem_union, mem_filter_univ, mem_filter_univ, Metric.mem_closedBall, Real.dist_eq,
        abs_le] at hj
      rw [mem_filter_univ]
      rcases hj with hj | hj <;> linarith
    · refine disjoint_filter.2 fun j _ hj h ↦ ?_
      rw [Metric.mem_closedBall, Real.dist_eq, abs_le] at hj
      linarith
  omega

include hU in
/-- **The overlaps of the eigenvectors at a simple outlier.** In the setting of
`TauCeti.tendsto_conjTranspose_mul_cfc_indicator_mul_of_tendsto_resolvent`, let `ρ i₀ > b` be an
outlier different from the outliers `ρ i`, `i ≠ i₀`, and let `s' = s'(ρ i₀)`. If `e k` are unit
eigenvectors of `B k = H k + U k * diagonal θ * (U k)ᴴ` whose eigenvalues tend to `ρ i₀`, then the
squared overlaps of `e k` with the columns of `U k` tend to `(θ i₀ ^ 2 * s')⁻¹` for the column `i₀`
and to `0` for the other columns. -/
theorem tendsto_norm_star_col_dotProduct_sq_of_tendsto_resolvent (hb₀ : b < ρ i₀)
    (hρ : ∀ i, ρ i = ρ i₀ → i = i₀) (hs : HasDerivAt s s' (ρ i₀)) {μ : κ → ℝ}
    (hμ : Tendsto μ l (𝓝 (ρ i₀))) {e : ∀ k, ι k → 𝕜}
    (he : ∀ᶠ k in l, (H k + U k * diagonal (fun i ↦ (θ i : 𝕜)) * (U k)ᴴ) *ᵥ e k = (μ k : 𝕜) • e k)
    (he₁ : ∀ᶠ k in l, star (e k) ⬝ᵥ e k = 1) (i : m) :
    Tendsto (fun k ↦ ‖star ((U k).col i) ⬝ᵥ e k‖ ^ 2) l
      (𝓝 (if i = i₀ then (θ i₀ ^ 2 * s')⁻¹ else 0)) := by
  classical
  have hB (k : κ) : (H k + U k * diagonal (fun i ↦ (θ i : 𝕜)) * (U k)ᴴ).IsHermitian :=
    (hH k).add (isHermitian_mul_mul_conjTranspose _ (isHermitian_diagonal_ofReal θ))
  obtain ⟨δ, hδ, hδb, hδρ⟩ := exists_pos_forall_lt_abs_sub hb₀ hρ
  set O := Metric.closedBall (ρ i₀) (δ / 2)
  have hO : O ∈ 𝓝 (ρ i₀) := Metric.closedBall_mem_nhds _ (half_pos hδ)
  have hOb (x : ℝ) (hx : x ∈ O) : b < x := by
    rw [Metric.mem_closedBall, Real.dist_eq, abs_le] at hx
    linarith
  have hOρ (i : m) (hi : ρ i ∈ O) : ρ i = ρ i₀ := by
    by_contra h
    rw [Metric.mem_closedBall, Real.dist_eq] at hi
    linarith [hδρ i fun h' ↦ h (h' ▸ rfl)]
  have h := tendsto_pi_nhds.1 (tendsto_pi_nhds.1
    (tendsto_conjTranspose_mul_cfc_indicator_mul_of_tendsto_resolvent hH hU hb hiso hneg hpos hs hO
      (isCompact_closedBall _ _) hOb hOρ (f := 1) continuousAt_const) i) i
  have hlim : (diagonal fun i ↦ if ρ i = ρ i₀ then
      (((1 : ℝ → ℝ) (ρ i₀) / (θ i ^ 2 * s') : ℝ) : 𝕜) else 0) i i =
        ((if i = i₀ then (θ i₀ ^ 2 * s')⁻¹ else 0 : ℝ) : 𝕜) := by
    rw [diagonal_apply_eq]
    by_cases hi : i = i₀
    · simp [hi]
    · simp [hi, mt (hρ i) hi]
  rw [hlim] at h
  refine (((RCLike.continuous_re.tendsto _).comp h).congr' ?_).trans_eq (by rw [RCLike.ofReal_re])
  filter_upwards [eventually_card_eigenvalues_mem_closedBall_le_one hH hb hiso hneg hpos hB hδ hδb
    hδρ, hμ.eventually hO, he, he₁] with k hcard hμk hek hek₁
  have hnorm : ‖WithLp.toLp 2 (e k)‖ = 1 := by
    have h1 := EuclideanSpace.star_dotProduct_self_eq_norm_sq (WithLp.toLp 2 (e k))
    rw [hek₁, eq_comm, ← RCLike.ofReal_one, RCLike.ofReal_inj] at h1
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h1
  have heig : (H k + U k * diagonal (fun i ↦ (θ i : 𝕜)) * (U k)ᴴ).toEuclideanLin
      (WithLp.toLp 2 (e k)) = (μ k : 𝕜) • WithLp.toLp 2 (e k) := by
    rw [toLpLin_apply, hek, WithLp.toLp_smul]
  rw [Function.comp_apply, (hB k).cfc_indicator_eq_vecMulVec hnorm heig hμk hcard,
    conjTranspose_mul_mul_apply, dotProduct_mulVec, vecMul_vecMulVec, smul_dotProduct, smul_eq_mul,
    star_dotProduct (e k), RCLike.star_def, RCLike.mul_conj, ← RCLike.ofReal_pow, RCLike.ofReal_re]

end TauCeti
