/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.PosLog
public import TauCeti.Analysis.InnerProductSpace.SingularValues
public import TauCeti.Dynamics.Cocycle.SlowSubspace
import TauCeti.Algebra.BigOperators.Fin
import TauCeti.Analysis.Asymptotics.LogRate
import TauCeti.Analysis.InnerProductSpace.Projection.Gap.Basic
import TauCeti.Analysis.InnerProductSpace.Projection.Resolvent
import TauCeti.Analysis.InnerProductSpace.SingularValues.SpanProjection
import TauCeti.Analysis.InnerProductSpace.SingularValues.TemperedSequence
import TauCeti.Data.Finset.Jumps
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

variable {Ω 𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [FiniteDimensional 𝕜 E] {A : Ω → E →L[𝕜] E} {T : Ω → Ω} {x : Ω} {rate : ℕ → ℝ}

/-- Along an orbit of invertible factors, `‖A_n(x) v‖` is positive for `v ≠ 0`. -/
theorem norm_cocycle_apply_pos {Ω 𝕜 E : Type*} [NormedField 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] {A : Ω → E →L[𝕜] E} {T : Ω → Ω} {x : Ω} (hx : ∀ n, IsUnit (A (T^[n] x)))
    {v : E} (hv : v ≠ 0) (n : ℕ) : 0 < ‖cocycle A T n x v‖ :=
  norm_pos_iff.2 ((map_ne_zero_iff _ (injective_cocycle fun j _ ↦ hx j)).2 hv)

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
    refine (congrArg norm hinv).trans_le ((le_of_opNorm_le _ (h₂ n) _).trans ?_)
    gcongr
    exact le_max_right _ _

end Tempered

include hlim

/-- The component of a vector orthogonal to the right singular vectors of rate at most `t` is
stretched at least at the least rate `s` above `t`. -/
private theorem exists_norm_starProjection_orthogonal_le
    {s t : ℝ} (hs : ∀ r ∈ (Finset.range (finrank 𝕜 E)).image rate, t < r → s < r) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (v : E), Real.exp (n * (s - ε)) *
      ‖((cocycle A T n x).toLinearMap.rightSingularBasis.spanIndices
        {i | rate i ≤ t})ᗮ.starProjection v‖ ≤ C * ‖cocycle A T n x v‖ := by
  obtain ⟨C, hC, h⟩ := exists_forall_le_mul_exp_of_tendsto
    (a := fun (i : Fin (finrank 𝕜 E)) n ↦ (cocycle A T n x).toLinearMap.singularValues i)
    (fun i n ↦ (LinearMap.injective_iff_forall_lt_finrank_singularValues_pos _).mp
      (injective_cocycle fun j _ ↦ hx j) i i.isLt) (fun i ↦ hlim i i.isLt) hε
  refine ⟨C, hC, fun n v ↦ ?_⟩
  simp only [OrthonormalBasis.orthogonal_spanIndices]
  rw [← div_le_iff₀' hC, mul_div_right_comm]
  refine (cocycle A T n x).toLinearMap.mul_norm_starProjection_spanIndices_le_norm_apply
    (by positivity) (fun i hi ↦ ?_) v
  rw [div_le_iff₀' hC]
  refine le_trans ?_ (h i n).2
  gcongr
  exact (hs _ (Finset.mem_image_of_mem _ (Finset.mem_range.2 i.isLt)) (not_le.1 hi)).le

include h₁ h₂

/-- **The dimension of the slow subspaces.** Suppose that all factors `A(T^n x)` are invertible,
that the singular values of `A_n(x)` have exponential rates `rate i` for `i < dim E`, and that
`(1 / n) log⁺ ‖A(T^n x)‖` and `(1 / n) log⁺ ‖A(T^n x)⁻¹‖` tend to `0`. Then the dimension of the
slow subspace `V_t(x)` is the number of indices `i < dim E` with `rate i ≤ t`. -/
theorem finrank_slowSubspace_eq_of_tendsto (t : ℝ) :
    finrank 𝕜 (slowSubspace A T x t) =
      ((Finset.range (finrank 𝕜 E)).filter fun i ↦ rate i ≤ t).card := by
  refine le_antisymm (finrank_slowSubspace_le_of_tendsto_log_singularValues
    (fun _ ↦ isUnit_cocycle fun j _ ↦ hx j) hlim t) ?_
  obtain ⟨w, hw, hbound⟩ := exists_orthonormal_forall_norm_apply_le
    (B := fun n ↦ (cocycle A T n x).toLinearMap) (rate := fun i ↦ rate i)
    (fun n ↦ injective_cocycle fun j _ ↦ hx j) (fun i ↦ hlim i i.isLt)
    (fun ε hε ↦ exists_norm_cocycle_succ_le hx h₁ h₂ hε) t
  have hmem (i) : w i ∈ slowSubspace A T x t := mem_slowSubspace_iff.2 (hbound i)
  have hli : LinearIndependent 𝕜 fun i ↦ (⟨w i, hmem i⟩ : slowSubspace A T x t) :=
    .of_comp (slowSubspace A T x t).subtype hw.linearIndependent
  refine le_of_eq_of_le ?_ hli.fintype_card_le_finrank
  rw [Fintype.card_subtype, Fin.card_filter_univ_eq_card_filter_range (rate · ≤ t)]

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
  obtain ⟨s, hst, -, hs⟩ :=
    ((Finset.range (finrank 𝕜 E)).image rate).exists_right_gap (lt_add_one t)
  have hε : 0 < (s - t) / 4 := by linarith
  obtain ⟨C, hC, hlow⟩ := exists_norm_starProjection_orthogonal_le hx hlim hs hε
  obtain ⟨D, hD, hup⟩ := exists_norm_comp_subtypeL_slowSubspace_le (A := A) (T := T) (x := x)
    (t := t) hε
  have hdim (n : ℕ) : finrank 𝕜 V = finrank 𝕜 (S n) := by
    rw [finrank_slowSubspace_eq_of_tendsto hx hlim h₁ h₂, OrthonormalBasis.finrank_spanIndices_set,
      ← Fin.card_filter_univ_eq_card_filter_range (rate · ≤ t), ← Set.ncard_coe_finset,
      Finset.coe_filter_univ]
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
  obtain ⟨s, hst, -, hs⟩ :=
    ((Finset.range (finrank 𝕜 E)).image rate).exists_right_gap (lt_add_one t)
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
  refine eventually_lt_inv_mul_log_of_exp_le_mul (C := C / (‖P‖ / 2)) (s := s - (s - t) / 2)
    (.of_forall (norm_cocycle_apply_pos hx hv0)) ?_ (by linarith)
  filter_upwards [hPlim.eventually_const_le (half_lt_self hP)] with n hn
  rw [div_mul_eq_mul_div, le_div_iff₀ (half_pos hP)]
  exact (mul_le_mul_of_nonneg_left hn (Real.exp_pos _).le).trans (hlow n v)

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
    eventually_log_norm_cocycle_apply_lt_of_mem_slowSubspace (norm_cocycle_apply_pos hx hv) hvi hb⟩⟩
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
  obtain ⟨s, hs, -, hsr⟩ :=
    ((Finset.range (finrank 𝕜 E)).image rate).exists_right_gap (lt_add_one τ)
  obtain ⟨C, hC, hlow⟩ := exists_norm_starProjection_orthogonal_le hx hlim
    (Finset.forall_mem_image.2 fun i hi hti ↦ hsr _ (Finset.mem_image_of_mem _ hi)
      (hτ i (Finset.mem_range.1 hi) hti)) (half_pos (sub_pos.2 hs))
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
