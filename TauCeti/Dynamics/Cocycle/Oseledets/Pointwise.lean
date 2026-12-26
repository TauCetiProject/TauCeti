/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.PosLog
public import TauCeti.Analysis.InnerProductSpace.SingularValues
public import TauCeti.Dynamics.Cocycle.SlowSubspace
import TauCeti.Analysis.Asymptotics.LogRate
import TauCeti.Analysis.InnerProductSpace.Projection.Gap.Basic
import TauCeti.Analysis.InnerProductSpace.Projection.Resolvent
import TauCeti.Analysis.InnerProductSpace.SingularValues.SpanProjection
import TauCeti.Analysis.InnerProductSpace.SingularValues.TemperedSequence
import TauCeti.Dynamics.Cocycle.SingularValues

/-!
# Oseledets' theorem at a point

Let `A_n(x) = A(T^(n-1) x) ⋯ A(x)` be a linear cocycle on a finite-dimensional inner product space
`E`, and let `x` be a point where all factors `A(T^n x)` are invertible, the singular values of
`A_n(x)` have exponential rates, `(1 / n) log σᵢ(A_n(x)) → rate i`, and the factors are tempered:
`(1 / n) log⁺ ‖A(T^n x)‖` and `(1 / n) log⁺ ‖A(T^n x)⁻¹‖` tend to `0`. No measure is involved. The
slow subspaces `V_t(x)` (`TauCeti.slowSubspace`) are then the limits of the spans of right singular
vectors, their dimensions count the rates, and every nonzero vector has an exact growth rate.

## Main results

* `TauCeti.norm_cocycle_apply_pos`: `‖A_n(x) v‖ > 0` for `v ≠ 0`.
* `TauCeti.eventually_lt_of_mem_slowSubspace`: the growth rate of a vector of `V_t(x)`.
* `TauCeti.mem_slowSubspace_iff_of_tendsto`: a vector with exact growth rate `l` lies in `V_t(x)`
  exactly when `l ≤ t`.
* `TauCeti.exists_norm_cocycle_comp_starProjection_slowSubspace_le`: a growth bound that is uniform
  on the unit ball of `V_t(x)`.
* `TauCeti.finrank_slowSubspace_eq_of_tendsto`: `dim V_t(x) = #{i < dim E | rate i ≤ t}`.
* `TauCeti.tendsto_starProjection_spanIndices_rightSingularBasis`: the projections onto the spans of
  the right singular vectors of `A_n(x)` with rate at most `t` converge to that onto `V_t(x)`.
* `TauCeti.exists_tendsto_log_norm_cocycle_apply`: every nonzero vector has an exact growth rate,
  which is one of the `rate i`.
* `TauCeti.tendsto_ringInverse_starProjection_slowSubspace`: the projection onto `V_t(x)` as a limit
  of continuous functions of the `A_n(x)`.

## References

* L. Barreira, *Lyapunov Exponents*, Birkhäuser, 2017, Theorem 7.1.2, p. 139.
* M. Viana, *Lectures on Lyapunov Exponents*, Cambridge Studies in Advanced Mathematics 145,
  Cambridge University Press, 2014, Theorem 4.1, pp. 38–39.
-/

public section

open Filter Module Topology ContinuousLinearMap
open scoped Ring InnerProductSpace

namespace TauCeti

section Rate

variable {Ω 𝕜 E : Type*} [NormedField 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  {A : Ω → E →L[𝕜] E} {T : Ω → Ω} {x : Ω} {v : E} {l t : ℝ}

/-- If `v ∈ V_t(x)` and `‖A_n(x) v‖` is positive for all `n`, then the growth rate of `v` is
eventually less than any `b > t`. -/
theorem eventually_lt_of_mem_slowSubspace (hv : ∀ n, 0 < ‖cocycle A T n x v‖)
    (h : v ∈ slowSubspace A T x t) {b : ℝ} (hb : t < b) :
    ∀ᶠ n : ℕ in atTop, (n : ℝ)⁻¹ * Real.log ‖cocycle A T n x v‖ < b := by
  obtain ⟨C, hC⟩ := mem_slowSubspace_iff.1 h ((b - t) / 2) (by linarith)
  exact eventually_inv_mul_log_lt_of_le_mul_exp (.of_forall hv) (.of_forall hC) (by linarith)

/-- If `‖A_n(x) v‖` is positive for all `n` and grows at the exact rate `l`, then `v` lies in the
slow subspace `V_t(x)` if and only if `l ≤ t`. -/
theorem mem_slowSubspace_iff_of_tendsto (hv : ∀ n, 0 < ‖cocycle A T n x v‖)
    (h : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log ‖cocycle A T n x v‖) atTop (𝓝 l)) :
    v ∈ slowSubspace A T x t ↔ l ≤ t := by
  refine ⟨fun hvt ↦ le_of_forall_pos_le_add fun ε hε ↦ le_of_tendsto h
    ((eventually_lt_of_mem_slowSubspace hv hvt (lt_add_of_pos_right t hε)).mono fun _ ↦ le_of_lt),
    fun hlt ↦ mem_slowSubspace_iff.2 fun ε hε ↦ ?_⟩
  obtain ⟨C, hC, h⟩ := (tendsto_inv_mul_log_iff hv).1 h ε hε
  exact ⟨C, fun n ↦ (h n).1.trans (by gcongr)⟩

end Rate

variable {Ω 𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [FiniteDimensional 𝕜 E] {A : Ω → E →L[𝕜] E} {T : Ω → Ω} {x : Ω} {rate : ℕ → ℝ}

/-- Along an orbit of invertible factors, `‖A_n(x) v‖` is positive for `v ≠ 0`. -/
theorem norm_cocycle_apply_pos {Ω 𝕜 E : Type*} [NormedField 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] {A : Ω → E →L[𝕜] E} {T : Ω → Ω} {x : Ω} (hx : ∀ n, IsUnit (A (T^[n] x)))
    {v : E} (hv : v ≠ 0) (n : ℕ) : 0 < ‖cocycle A T n x v‖ :=
  norm_pos_iff.2 <| (map_ne_zero_iff _
    (isHomeomorph_of_isUnit (isUnit_cocycle fun j _ ↦ hx j)).injective).2 hv

omit [FiniteDimensional 𝕜 E] in
/-- The growth bound that is uniform on the unit ball of `V_t(x)`, in terms of the orthogonal
projection onto `V_t(x)`: for every `ε > 0` there is `C` with `‖A_n(x) P‖ ≤ C e^(n (t + ε))`. -/
theorem exists_norm_cocycle_comp_starProjection_slowSubspace_le {t : ℝ}
    [FiniteDimensional 𝕜 (slowSubspace A T x t)] {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, ‖cocycle A T n x ∘L (slowSubspace A T x t).starProjection‖ ≤
      C * Real.exp (n * (t + ε)) := by
  have := FiniteDimensional.completeSpace 𝕜 (slowSubspace A T x t)
  obtain ⟨C, hC, h⟩ := exists_norm_comp_subtypeL_slowSubspace_le (A := A) (T := T) (x := x)
    (t := t) hε
  refine ⟨C, hC, fun n ↦ opNorm_le_bound _ (by positivity) fun v ↦ ?_⟩
  refine (le_of_opNorm_le _ (h n) ((slowSubspace A T x t).orthogonalProjectionOnto v)).trans ?_
  gcongr
  exact Submodule.norm_starProjection_apply_le _ v

/-- Counting the indices below `d` with a property in `Fin d` or in `ℕ` gives the same number. -/
private theorem card_filter_fin_eq (p : ℕ → Prop) [DecidablePred p] (d : ℕ) :
    (Finset.univ.filter fun i : Fin d ↦ p i).card = ((Finset.range d).filter p).card := by
  rw [Finset.card_filter, Finset.card_filter, Finset.sum_range]

/-- Above the finitely many rates that are at most `t` there is a gap. -/
private theorem exists_gt_forall_le (rate : ℕ → ℝ) (d : ℕ) (t : ℝ) :
    ∃ s > t, ∀ i < d, t < rate i → s ≤ rate i := by
  have h : ∀ᶠ s in 𝓝[>] t, ∀ i ∈ Finset.range d, t < rate i → s ≤ rate i := by
    rw [Filter.eventually_all_finset]
    intro i _
    by_cases hi : t < rate i
    · filter_upwards [Ioo_mem_nhdsGT hi] with s hs _ using hs.2.le
    · exact .of_forall fun _ h ↦ absurd h hi
  obtain ⟨s, hs, hst⟩ := (h.and self_mem_nhdsWithin).exists
  exact ⟨s, hst, fun i hi ↦ hs i (Finset.mem_range.2 hi)⟩

/-! The results below share the following hypotheses on the orbit of `x`. -/

variable (hx : ∀ n, IsUnit (A (T^[n] x)))
  (hlim : ∀ i < finrank 𝕜 E, Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ *
    Real.log ((cocycle A T n x).toLinearMap.singularValues i)) atTop (𝓝 (rate i)))
  (h₁ : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.posLog ‖A (T^[n] x)‖) atTop (𝓝 0))
  (h₂ : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.posLog ‖(A (T^[n] x))⁻¹ʳ‖) atTop (𝓝 0))
include hx

section Tempered

include h₁ h₂

omit [FiniteDimensional 𝕜 E] in
/-- If the factors are invertible with `(1 / n) log⁺ ‖A(T^n x)‖` and `(1 / n) log⁺ ‖A(T^n x)⁻¹‖`
tending to `0`, then `‖A_{n+1}(x) v‖` and `‖A_n(x) v‖` agree up to subexponential factors. -/
private theorem exists_norm_cocycle_succ_le {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, ∀ (n : ℕ) (v : E),
      ‖cocycle A T (n + 1) x v‖ ≤ C * Real.exp (n * ε) * ‖cocycle A T n x v‖ ∧
      ‖cocycle A T n x v‖ ≤ C * Real.exp (n * ε) * ‖cocycle A T (n + 1) x v‖ := by
  have hbound {a : ℕ → ℝ} (h : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.posLog (a n)) atTop (𝓝 0)) :
      ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, a n ≤ C * Real.exp (n * ε) := by
    refine exists_le_mul_exp_of_eventually_log_le ?_
    filter_upwards [h.eventually_le_const hε] with n hn
    exact (mul_le_mul_of_nonneg_left (le_max_right _ _) (inv_nonneg.2 n.cast_nonneg)).trans hn
  obtain ⟨C₁, -, h₁⟩ := hbound h₁
  obtain ⟨C₂, -, h₂⟩ := hbound h₂
  refine ⟨max C₁ C₂, fun n v ↦ ⟨?_, ?_⟩⟩
  · rw [cocycle_succ, mul_apply_eq_comp]
    refine (le_of_opNorm_le _ (h₁ n) _).trans ?_
    gcongr
    exact le_max_left _ _
  · have hinv : cocycle A T n x v = (A (T^[n] x))⁻¹ʳ (cocycle A T (n + 1) x v) := by
      rw [cocycle_succ, ← mul_apply_eq_comp, ← mul_assoc, Ring.inverse_mul_cancel _ (hx n), one_mul]
    calc ‖cocycle A T n x v‖ = ‖(A (T^[n] x))⁻¹ʳ (cocycle A T (n + 1) x v)‖ := by rw [← hinv]
      _ ≤ C₂ * Real.exp (n * ε) * ‖cocycle A T (n + 1) x v‖ := le_of_opNorm_le _ (h₂ n) _
      _ ≤ _ := by
        gcongr
        exact le_max_right _ _

end Tempered

include hlim

/-- The component of a vector orthogonal to the right singular vectors of rate at most `t` is
stretched at least at the least rate `s` above `t`. -/
private theorem exists_norm_starProjection_orthogonal_le
    {s t : ℝ} (hs : ∀ i < finrank 𝕜 E, t < rate i → s ≤ rate i) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (v : E), Real.exp (n * (s - ε)) *
      ‖((cocycle A T n x).toLinearMap.rightSingularBasis.spanIndices
        {i | rate i ≤ t})ᗮ.starProjection v‖ ≤ C * ‖cocycle A T n x v‖ := by
  have hpos (n : ℕ) (i : Fin (finrank 𝕜 E)) : 0 < (cocycle A T n x).toLinearMap.singularValues i :=
    (cocycle A T n x).toLinearMap.injective_iff_forall_lt_finrank_singularValues_pos.mp
      (isHomeomorph_of_isUnit (isUnit_cocycle fun j _ ↦ hx j)).injective i i.isLt
  obtain ⟨C, hC, h⟩ := exists_forall_le_mul_exp_of_tendsto
    (a := fun (i : Fin (finrank 𝕜 E)) n ↦ (cocycle A T n x).toLinearMap.singularValues i)
    (fun i n ↦ hpos n i) (fun i ↦ hlim i i.isLt) hε
  refine ⟨C, hC, fun n v ↦ ?_⟩
  simp only [OrthonormalBasis.orthogonal_spanIndices]
  rw [← div_le_iff₀' hC, mul_div_right_comm]
  refine (cocycle A T n x).toLinearMap.mul_norm_starProjection_spanIndices_le_norm_apply
    (by positivity) (fun i hi ↦ ?_) v
  rw [div_le_iff₀' hC]
  refine le_trans ?_ (h i n).2
  gcongr
  exact hs i i.isLt (not_le.1 hi)

include h₁ h₂

/-- **The dimension of the slow subspaces.** Suppose that all factors `A(T^n x)` are invertible,
that the singular values of `A_n(x)` have exponential rates `rate i` for `i < dim E`, and that
`(1 / n) log⁺ ‖A(T^n x)‖` and `(1 / n) log⁺ ‖A(T^n x)⁻¹‖` tend to `0`. Then the dimension of the
slow subspace `V_t(x)` is the number of indices `i < dim E` with `rate i ≤ t`. -/
theorem finrank_slowSubspace_eq_of_tendsto (t : ℝ) :
    finrank 𝕜 (slowSubspace A T x t) =
      ((Finset.range (finrank 𝕜 E)).filter fun i ↦ rate i ≤ t).card := by
  have hunit (n : ℕ) : IsUnit (cocycle A T n x) := isUnit_cocycle fun j _ ↦ hx j
  refine le_antisymm
    (finrank_slowSubspace_le_of_tendsto_log_singularValues hunit hlim t) ?_
  obtain ⟨w, hw, hbound⟩ := exists_orthonormal_forall_norm_apply_le
    (B := fun n ↦ (cocycle A T n x).toLinearMap) (rate := fun i ↦ rate i)
    (fun n ↦ (isHomeomorph_of_isUnit (hunit n)).injective) (fun i ↦ hlim i i.isLt)
    (fun ε hε ↦ exists_norm_cocycle_succ_le hx h₁ h₂ hε) t
  have hmem (i) : w i ∈ slowSubspace A T x t := mem_slowSubspace_iff.2 (hbound i)
  have hli : LinearIndependent 𝕜 fun i ↦ (⟨w i, hmem i⟩ : slowSubspace A T x t) :=
    .of_comp (slowSubspace A T x t).subtype hw.linearIndependent
  refine le_of_eq_of_le ?_ hli.fintype_card_le_finrank
  rw [Fintype.card_subtype, card_filter_fin_eq (rate · ≤ t)]

/-- **Convergence of the singular subspaces.** Under the hypotheses of
`TauCeti.finrank_slowSubspace_eq_of_tendsto`, the orthogonal projections onto the spans of the right
singular vectors of `A_n(x)` with rate at most `t` converge in norm to the orthogonal projection
onto the slow subspace `V_t(x)`. -/
theorem tendsto_starProjection_spanIndices_rightSingularBasis (t : ℝ) :
    Tendsto (fun n : ℕ ↦ ((cocycle A T n x).toLinearMap.rightSingularBasis.spanIndices
      {i | rate i ≤ t}).starProjection) atTop (𝓝 (slowSubspace A T x t).starProjection) := by
  set V := slowSubspace A T x t
  set S : ℕ → Submodule 𝕜 E := fun n ↦
    (cocycle A T n x).toLinearMap.rightSingularBasis.spanIndices {i | rate i ≤ t}
  obtain ⟨s, hst, hs⟩ := exists_gt_forall_le rate (finrank 𝕜 E) t
  have hε : 0 < (s - t) / 4 := by linarith
  obtain ⟨C, hC, hlow⟩ := exists_norm_starProjection_orthogonal_le hx hlim hs hε
  obtain ⟨D, hD, hup⟩ := exists_norm_comp_subtypeL_slowSubspace_le (A := A) (T := T) (x := x)
    (t := t) hε
  have hdim (n : ℕ) : finrank 𝕜 V = finrank 𝕜 (S n) := by
    rw [finrank_slowSubspace_eq_of_tendsto hx hlim h₁ h₂, OrthonormalBasis.finrank_spanIndices_set,
      ← card_filter_fin_eq (rate · ≤ t), ← Set.ncard_coe_finset, Finset.coe_filter_univ]
  have hgap (n : ℕ) : ‖(S n).starProjection - V.starProjection‖ ≤
      C * D * Real.exp (-(n * ((s - t) / 2))) := by
    rw [← Submodule.projectionGap_def, Submodule.projectionGap_comm,
      Submodule.projectionGap_eq_directedProjectionGap_of_finrank_eq _ _ (hdim n),
      Submodule.directedProjectionGap_le_iff _ _ (by positivity)]
    intro v hv
    have h1 := hlow n v
    have h2 : ‖cocycle A T n x v‖ ≤ D * Real.exp (n * (t + (s - t) / 4)) * ‖v‖ :=
      le_of_opNorm_le _ (hup n) ⟨v, hv⟩
    have h3 : Real.exp (n * (t + (s - t) / 4)) =
        Real.exp (n * (s - (s - t) / 4)) * Real.exp (-(n * ((s - t) / 2))) := by
      rw [← Real.exp_add]
      ring_nf
    refine le_of_mul_le_mul_left (h1.trans ?_) (Real.exp_pos (n * (s - (s - t) / 4)))
    calc C * ‖cocycle A T n x v‖ ≤ C * (D * Real.exp (n * (t + (s - t) / 4)) * ‖v‖) := by gcongr
      _ = _ := by rw [h3]; ring
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero (fun _ ↦ norm_nonneg _) hgap
    (tendsto_const_mul_exp_neg_atTop_nhds_zero _ (half_pos (sub_pos.2 hst)))

/-- A nonzero vector of a slow subspace `V_t(x)` lies in a slow subspace `V_{rate i}(x)` with
`rate i ≤ t`. -/
private theorem exists_mem_slowSubspace_rate {t : ℝ} {v : E} (hv : v ∈ slowSubspace A T x t)
    (hv0 : v ≠ 0) : ∃ i < finrank 𝕜 E, rate i ≤ t ∧ v ∈ slowSubspace A T x (rate i) := by
  set I := (Finset.range (finrank 𝕜 E)).filter fun i ↦ rate i ≤ t
  have hne : I.Nonempty := by
    rw [← Finset.card_pos, ← finrank_slowSubspace_eq_of_tendsto hx hlim h₁ h₂ t]
    exact Submodule.one_le_finrank_iff.2 (Submodule.ne_bot_iff _ |>.2 ⟨v, hv, hv0⟩)
  obtain ⟨i, hi, hmax⟩ := I.exists_max_image rate hne
  obtain ⟨hid, hit⟩ := Finset.mem_filter.1 hi
  refine ⟨i, Finset.mem_range.1 hid, hit, ?_⟩
  rwa [Submodule.eq_of_le_of_finrank_eq (slowSubspace_mono A T x hit) ?_]
  rw [finrank_slowSubspace_eq_of_tendsto hx hlim h₁ h₂,
    finrank_slowSubspace_eq_of_tendsto hx hlim h₁ h₂]
  congr 1
  refine Finset.filter_congr fun j hj ↦ ⟨fun h ↦ h.trans hit, fun h ↦ ?_⟩
  exact hmax j (Finset.mem_filter.2 ⟨hj, h⟩)

/-- A vector outside `V_t(x)` grows at a rate greater than `t`. -/
private theorem eventually_gt_of_notMem_slowSubspace {t : ℝ} {v : E}
    (hv : v ∉ slowSubspace A T x t) :
    ∀ᶠ n : ℕ in atTop, t < (n : ℝ)⁻¹ * Real.log ‖cocycle A T n x v‖ := by
  have hv0 : v ≠ 0 := fun h ↦ hv (h ▸ Submodule.zero_mem _)
  obtain ⟨s, hst, hs⟩ := exists_gt_forall_le rate (finrank 𝕜 E) t
  obtain ⟨C, _, hlow⟩ := exists_norm_starProjection_orthogonal_le hx hlim hs
    (half_pos (sub_pos.2 hst))
  -- The component orthogonal to the slow right singular vectors is bounded below.
  set P := (slowSubspace A T x t)ᗮ.starProjection v
  have hP : 0 < ‖P‖ := by
    rwa [norm_pos_iff, Ne, Submodule.starProjection_apply_eq_zero_iff,
      Submodule.orthogonal_orthogonal]
  have hPlim : Tendsto (fun n : ℕ ↦ ‖((cocycle A T n x).toLinearMap.rightSingularBasis.spanIndices
      {i | rate i ≤ t})ᗮ.starProjection v‖) atTop (𝓝 ‖P‖) := by
    have h := ((ContinuousLinearMap.apply 𝕜 E v).continuous.tendsto _).comp
      (tendsto_starProjection_spanIndices_rightSingularBasis hx hlim h₁ h₂ t)
    simpa [P, Submodule.starProjection_orthogonal'] using (h.const_sub v).norm
  have hinv : ∀ᶠ n : ℕ in atTop, ‖cocycle A T n x v‖⁻¹ ≤
      C / (‖P‖ / 2) * Real.exp (n * -(s - (s - t) / 2)) := by
    filter_upwards [hPlim.eventually_const_le (half_lt_self hP)] with n hn
    have hle := (mul_le_mul_of_nonneg_left hn (Real.exp_pos _).le).trans (hlow n v)
    rw [mul_neg, Real.exp_neg, ← div_eq_mul_inv, div_div, le_div_iff₀ (by positivity),
      inv_mul_le_iff₀ (norm_cocycle_apply_pos hx hv0 n)]
    linarith
  filter_upwards [eventually_inv_mul_log_lt_of_le_mul_exp (b := -t) (.of_forall fun n ↦
    inv_pos.2 (norm_cocycle_apply_pos hx hv0 n)) hinv (by linarith)] with n hn
  rwa [Real.log_inv, mul_neg, neg_lt_neg_iff] at hn

/-- **Exact growth rates.** Under the hypotheses of `TauCeti.finrank_slowSubspace_eq_of_tendsto`,
every nonzero vector `v` has an exact exponential growth rate along the orbit of `x`, and this rate
is one of the `rate i` with `i < dim E`. -/
theorem exists_tendsto_log_norm_cocycle_apply {v : E} (hv : v ≠ 0) :
    ∃ i < finrank 𝕜 E,
      Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log ‖cocycle A T n x v‖) atTop (𝓝 (rate i)) := by
  classical
  -- Among the indices `i` with `v ∈ V_{rate i}(x)` choose one with the least rate.
  set I := (Finset.range (finrank 𝕜 E)).filter fun i ↦ v ∈ slowSubspace A T x (rate i)
  have hI {t : ℝ} (hvt : v ∈ slowSubspace A T x t) : ∃ i ∈ I, rate i ≤ t := by
    obtain ⟨i, hi, hit, hvi⟩ := exists_mem_slowSubspace_rate hx hlim h₁ h₂ hvt hv
    exact ⟨i, Finset.mem_filter.2 ⟨Finset.mem_range.2 hi, hvi⟩, hit⟩
  obtain ⟨M, hM⟩ := Finite.exists_le fun i : Fin (finrank 𝕜 E) ↦ rate i
  have htop : slowSubspace A T x M = ⊤ := by
    refine Submodule.eq_top_of_finrank_eq ?_
    rw [finrank_slowSubspace_eq_of_tendsto hx hlim h₁ h₂, Finset.filter_true_of_mem fun i hi ↦
      hM ⟨i, Finset.mem_range.1 hi⟩, Finset.card_range]
  obtain ⟨j, hj, -⟩ := hI (htop ▸ Submodule.mem_top : v ∈ slowSubspace A T x M)
  obtain ⟨i, hi, hmin⟩ := I.exists_min_image rate ⟨j, hj⟩
  obtain ⟨hid, hvi⟩ := Finset.mem_filter.1 hi
  refine ⟨i, Finset.mem_range.1 hid, tendsto_order.2 ⟨fun b hb ↦
    eventually_gt_of_notMem_slowSubspace hx hlim h₁ h₂ fun hvb ↦ ?_, fun b hb ↦
    eventually_lt_of_mem_slowSubspace (norm_cocycle_apply_pos hx hv) hvi hb⟩⟩
  obtain ⟨k, hk, hkb⟩ := hI hvb
  exact ((hmin k hk).trans hkb).not_gt hb

/-- **Resolvents and slow subspaces.** Under the hypotheses of
`TauCeti.finrank_slowSubspace_eq_of_tendsto`, let `τ` lie strictly between `t` and the rates above
`t`. Then with `C_n = e^(-nτ) A_n(x)` the operators `(1 + C_n* C_n)⁻¹` converge in norm to the
orthogonal projection onto the slow subspace `V_t(x)`. -/
theorem tendsto_ringInverse_starProjection_slowSubspace {t τ : ℝ} (htτ : t < τ)
    (hτ : ∀ i < finrank 𝕜 E, t < rate i → τ < rate i) :
    letI := FiniteDimensional.completeSpace 𝕜 E
    Tendsto (fun n : ℕ ↦ (1 + adjoint ((Real.exp (-(n * τ)) : 𝕜) • cocycle A T n x) ∘L
      ((Real.exp (-(n * τ)) : 𝕜) • cocycle A T n x))⁻¹ʳ)
      atTop (𝓝 (slowSubspace A T x t).starProjection) := by
  let := FiniteDimensional.completeSpace 𝕜 E
  obtain ⟨s, hs, hsr⟩ := exists_gt_forall_le rate (finrank 𝕜 E) τ
  obtain ⟨C, hC, hlow⟩ := exists_norm_starProjection_orthogonal_le hx hlim
    (fun i hi hti ↦ hsr i hi (hτ i hi hti)) (half_pos (sub_pos.2 hs))
  obtain ⟨D, _, hup⟩ := exists_norm_cocycle_comp_starProjection_slowSubspace_le (A := A) (T := T)
    (x := x) (t := t) (half_pos (sub_pos.2 htτ))
  have hnorm (n : ℕ) : ‖(Real.exp (-(n * τ)) : 𝕜)‖ = Real.exp (-(n * τ)) := by
    rw [RCLike.norm_ofReal, abs_of_pos (Real.exp_pos _)]
  have hproj := tendsto_iff_norm_sub_tendsto_zero.1
    (tendsto_starProjection_spanIndices_rightSingularBasis hx hlim h₁ h₂ t)
  have hsum := ((tendsto_const_mul_exp_neg_atTop_nhds_zero D (half_pos (sub_pos.2 htτ))).add
    hproj).add (tendsto_const_mul_exp_neg_atTop_nhds_zero C (half_pos (sub_pos.2 hs)))
  rw [add_zero, add_zero] at hsum
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦
    norm_ringInverse_one_add_adjoint_comp_self_sub_starProjection_le _ ?_ le_rfl (by positivity) ?_)
    hsum)
  · rw [smul_comp, norm_smul, hnorm]
    refine (mul_le_mul_of_nonneg_left (hup n) (Real.exp_pos _).le).trans_eq ?_
    rw [mul_left_comm, ← Real.exp_add]
    ring_nf
  · intro v
    have hv (S : Submodule 𝕜 E) : v - S.starProjection v = Sᗮ.starProjection v := by
      simp [Submodule.starProjection_orthogonal']
    rw [smul_apply, norm_smul, hnorm, hv]
    refine le_of_mul_le_mul_left ((hlow n v).trans_eq ?_) (Real.exp_pos _)
    have hexp : Real.exp (n * (s - (s - τ) / 2)) * (Real.exp (-(n * ((s - τ) / 2))) *
        Real.exp (-(n * τ))) = 1 := by
      rw [← Real.exp_add, ← Real.exp_add, Real.exp_eq_one_iff]
      ring
    linear_combination (-(C * ‖cocycle A T n x v‖)) * hexp

end TauCeti
