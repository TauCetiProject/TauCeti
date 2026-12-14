/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.MetricSpace.Contracting
public import TauCeti.Analysis.Sobolev.Wkp.Basic
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import TauCeti.Analysis.Normed.Operator.MethodOfContinuity

/-!
# Fixed points of contractions of Sobolev spaces at two exponents

Regularity arguments for strong solutions often produce a solution as the fixed point of a
contraction of `W^{k,p}(Ω)`, and the same construction run in `W^{k,r}(Ω)` produces a fixed point
there. This file proves that the two fixed points are the same function when the two contractions
are compatible: if `Φₚ` and `Φᵣ` send elements with almost everywhere equal values to elements
with almost everywhere equal values, then their fixed points have almost everywhere equal values
(`TauCeti.Wkp.value_ae_eq_of_contractingWith`). Both fixed points are limits of the iterates of
`0`, which have equal values by induction, and limits in `Lᵖ` and in `L^r` are both limits in
measure.

This is how a solution in `W^{k,p}(Ω)` is shown to lie in `W^{k,r}(Ω)`: if it is the fixed point of
`Φₚ`, it agrees with the fixed point of `Φᵣ`.

Combined with the method of continuity, this carries agreement of solutions along a segment of
operators `Lₜ = (1 - t) T₀ + t T₁` (`TauCeti.Wkp.value_ae_eq_of_lineMap_ae_eq`): if solutions at
`t` agree and `s` is close to `t`, a solution at `s` is the fixed point of a contraction built from
the solution operator at `t`, and the contractions in `W^{k,p}` and in `W^{k,r}` are compatible.
Solutions in a closed subspace, such as the functions with zero boundary values, are allowed.

## References

* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Theorem 5.2 (the method of continuity) and Lemma 9.16 (agreement of solutions across exponents
  by the same iterates).
-/

public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace Topology
open scoped ENNReal NNReal

namespace TauCeti

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure] {Omega : Opens E}
  {p r : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ r)]

namespace Wkp

/-- **Fixed points of compatible contractions agree across exponents.** Let `Φₚ` and `Φᵣ` be
contractions of `W^{k,p}(Ω)` and `W^{k,r}(Ω)` such that whenever `z₁` and `z₂` have almost
everywhere equal values, so do `Φₚ z₁` and `Φᵣ z₂`. Then fixed points `u` of `Φₚ` and `v` of `Φᵣ`
have almost everywhere equal values on `Ω`. -/
theorem value_ae_eq_of_contractingWith {k : ℕ} {Φp : Wkp mu Omega p k → Wkp mu Omega p k}
    {Φr : Wkp mu Omega r k → Wkp mu Omega r k} {Kp Kr : ℝ≥0} (hΦp : ContractingWith Kp Φp)
    (hΦr : ContractingWith Kr Φr)
    (hΦ : ∀ z₁ z₂, (value k z₁ : E → ℝ) =ᵐ[mu.restrict Omega] value k z₂ →
      (value k (Φp z₁) : E → ℝ) =ᵐ[mu.restrict Omega] value k (Φr z₂))
    {u : Wkp mu Omega p k} {v : Wkp mu Omega r k} (hu : Function.IsFixedPt Φp u)
    (hv : Function.IsFixedPt Φr v) :
    (value k u : E → ℝ) =ᵐ[mu.restrict Omega] value k v := by
  -- The iterates from `0` have almost everywhere equal values.
  have hiter : ∀ n, (value k (Φp^[n] 0) : E → ℝ) =ᵐ[mu.restrict Omega] value k (Φr^[n] 0) := by
    intro n
    induction n with
    | zero =>
      simp only [Function.iterate_zero, id_eq, value_zero']
      exact (Lp.coeFn_zero ℝ p _).trans (Lp.coeFn_zero ℝ r _).symm
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact hΦ _ _ ih
  have hp := hΦp.tendsto_iterate_fixedPoint 0
  have hr := hΦr.tendsto_iterate_fixedPoint 0
  rw [← hΦp.fixedPoint_unique hu] at hp
  rw [← hΦr.fixedPoint_unique hv] at hr
  exact tendstoInMeasure_ae_unique
    ((tendstoInMeasure_of_tendsto_Lp (tendsto_value hp)).congr_left hiter)
    (tendstoInMeasure_of_tendsto_Lp (tendsto_value hr))

/-! ### Agreement along a segment of operators -/

section Segment

variable {k : ℕ} {α : Type*} [MeasurableSpace α] {ν : Measure α} {q q' : ℝ≥0∞} [Fact (1 ≤ q)]
  [Fact (1 ≤ q')] {M : Submodule ℝ (Wkp mu Omega p k)} {M' : Submodule ℝ (Wkp mu Omega r k)}
  {T₀ T₁ : Wkp mu Omega p k →L[ℝ] Lp ℝ q ν} {T₀' T₁' : Wkp mu Omega r k →L[ℝ] Lp ℝ q' ν}

/-- **The iteration along the segment.** Let `Lₜ = lineMap T₀ T₁ t` map `M` onto `L^q` and be
bounded below there by `C⁻¹`, let `‖T₁ z - T₀ z‖ ≤ K ‖z‖`, and let `C K |t - s| ≤ 1 / 2`. For
`v ∈ M`, the map `Φ` sending `z` to a solution in `M` of `Lₜ (Φ z) = Lₛ v + Lₜ z - Lₛ z` is a
contraction with fixed point `v`. -/
private theorem exists_contractingWith_lineMap {K C t s : ℝ} (hC : 0 ≤ C)
    (hTK : ∀ z, ‖T₁ z - T₀ z‖ ≤ K * ‖z‖)
    (hnorm : ∀ u ∈ M, ‖u‖ ≤ C * ‖AffineMap.lineMap T₀ T₁ t u‖)
    (hsurj : ∀ g, ∃ u ∈ M, AffineMap.lineMap T₀ T₁ t u = g) (hst : C * (K * |t - s|) ≤ 1 / 2)
    {v : Wkp mu Omega p k} (hv : v ∈ M) :
    ∃ Φ : Wkp mu Omega p k → Wkp mu Omega p k,
      ContractingWith (1 / 2) Φ ∧ Function.IsFixedPt Φ v ∧
      ∀ z, Φ z ∈ M ∧ AffineMap.lineMap T₀ T₁ t (Φ z) = AffineMap.lineMap T₀ T₁ s v +
        (AffineMap.lineMap T₀ T₁ t z - AffineMap.lineMap T₀ T₁ s z) := by
  choose S hSM hS using hsurj
  -- The right-hand side `Lₛ v + Lₜ z - Lₛ z` of the equation for `Φ z`.
  let g := fun z : Wkp mu Omega p k => AffineMap.lineMap T₀ T₁ s v +
    (AffineMap.lineMap T₀ T₁ t z - AffineMap.lineMap T₀ T₁ s z)
  refine ⟨fun z => S (g z), ⟨by norm_num, LipschitzWith.of_dist_le_mul fun z z' => ?_⟩, ?_,
    fun z => ⟨hSM (g z), hS (g z)⟩⟩
  · rw [dist_eq_norm, dist_eq_norm]
    refine (hnorm _ (M.sub_mem (hSM (g z)) (hSM (g z')))).trans ?_
    rw [map_sub, hS, hS]
    have hdiff : g z - g z' = (t - s) • (T₁ (z - z') - T₀ (z - z')) := by
      rw [← ContinuousLinearMap.lineMap_apply_sub_lineMap_apply]
      simp only [g, map_sub]
      abel
    rw [hdiff, norm_smul, Real.norm_eq_abs]
    calc C * (|t - s| * ‖T₁ (z - z') - T₀ (z - z')‖)
        ≤ C * (|t - s| * (K * ‖z - z'‖)) := by gcongr; exact hTK _
      _ = C * (K * |t - s|) * ‖z - z'‖ := by ring
      _ ≤ 1 / 2 * ‖z - z'‖ := mul_le_mul_of_nonneg_right hst (norm_nonneg _)
      _ = ((1 / 2 : ℝ≥0) : ℝ) * ‖z - z'‖ := by norm_num
  · -- `v` is a fixed point, since `Lₜ` is injective on `M`.
    have hLv : AffineMap.lineMap T₀ T₁ t (S (g v)) = AffineMap.lineMap T₀ T₁ t v := by
      rw [hS]
      simp only [g]
      abel
    have h := hnorm _ (M.sub_mem (hSM (g v)) hv)
    rw [map_sub, hLv, sub_self, norm_zero, mul_zero] at h
    exact sub_eq_zero.1 (norm_le_zero_iff.1 h)

/-- **Every point of the segment is onto.** If `‖u‖ ≤ C ‖lineMap T₀ T₁ t u‖` on `M` for every
`t ∈ [0, 1]` and `T₀` maps `M` onto `L^q`, then so does every `lineMap T₀ T₁ t`, `t ∈ [0, 1]`, by
the method of continuity on the segment from `T₀` to `lineMap T₀ T₁ t`. -/
private theorem exists_mem_lineMap_apply_eq [CompleteSpace M] {C t : ℝ}
    (hnorm : ∀ t ∈ Icc (0 : ℝ) 1, ∀ u ∈ M, ‖u‖ ≤ C * ‖AffineMap.lineMap T₀ T₁ t u‖)
    (hsurj : ∀ g, ∃ u ∈ M, T₀ u = g) (ht : t ∈ Icc (0 : ℝ) 1) (g : Lp ℝ q ν) :
    ∃ u ∈ M, AffineMap.lineMap T₀ T₁ t u = g :=
  (ContinuousLinearMap.existsUnique_mem_apply_eq_of_forall_norm_le_lineMap M
    (fun τ hτ => ⟨C, fun u hu => by
      rw [AffineMap.lineMap_lineMap_right]
      exact hnorm _ ⟨mul_nonneg hτ.1 ht.1, (mul_le_of_le_one_left ht.1 hτ.2).trans ht.2⟩ u
        hu⟩) hsurj g).exists

/-- **One step along the segment.** Let `Lₜ = lineMap T₀ T₁ t` and `L'ₜ = lineMap T₀' T₁' t` map
`M` and `M'` onto `L^q` and `L^{q'}`, be bounded below there by `C⁻¹`, and have agreeing
solutions, and let `C K |t - s| ≤ 1 / 2`. If the segments agree on functions with equal values,
then solutions in `M` and `M'` of `Lₛ v = L'ₛ w` agree too. -/
private theorem value_ae_eq_of_lineMap_ae_eq_of_le {K C t s : ℝ} (hC : 0 ≤ C)
    (hTT' : ∀ (τ : ℝ) z₁ z₂, (value k z₁ : E → ℝ) =ᵐ[mu.restrict Omega] value k z₂ →
      ⇑(AffineMap.lineMap T₀ T₁ τ z₁) =ᵐ[ν] ⇑(AffineMap.lineMap T₀' T₁' τ z₂))
    (hTK : ∀ z, ‖T₁ z - T₀ z‖ ≤ K * ‖z‖) (hT'K : ∀ z, ‖T₁' z - T₀' z‖ ≤ K * ‖z‖)
    (hnorm : ∀ u ∈ M, ‖u‖ ≤ C * ‖AffineMap.lineMap T₀ T₁ t u‖)
    (hnorm' : ∀ u ∈ M', ‖u‖ ≤ C * ‖AffineMap.lineMap T₀' T₁' t u‖)
    (hsurj : ∀ g, ∃ u ∈ M, AffineMap.lineMap T₀ T₁ t u = g)
    (hsurj' : ∀ g, ∃ u ∈ M', AffineMap.lineMap T₀' T₁' t u = g) (hst : C * (K * |t - s|) ≤ 1 / 2)
    (hU : ∀ v ∈ M, ∀ w ∈ M',
      ⇑(AffineMap.lineMap T₀ T₁ t v) =ᵐ[ν] ⇑(AffineMap.lineMap T₀' T₁' t w) →
        (value k v : E → ℝ) =ᵐ[mu.restrict Omega] value k w)
    {v : Wkp mu Omega p k} {w : Wkp mu Omega r k} (hv : v ∈ M) (hw : w ∈ M')
    (h : ⇑(AffineMap.lineMap T₀ T₁ s v) =ᵐ[ν] ⇑(AffineMap.lineMap T₀' T₁' s w)) :
    (value k v : E → ℝ) =ᵐ[mu.restrict Omega] value k w := by
  obtain ⟨Φ, hΦ, hvΦ, hΦeq⟩ := exists_contractingWith_lineMap hC hTK hnorm hsurj hst hv
  obtain ⟨Φ', hΦ', hwΦ', hΦ'eq⟩ := exists_contractingWith_lineMap hC hT'K hnorm' hsurj' hst hw
  refine value_ae_eq_of_contractingWith hΦ hΦ' (fun z₁ z₂ hz => ?_) hvΦ hwΦ'
  -- The two iterations preserve agreement, since solutions at `t` agree.
  refine hU _ (hΦeq z₁).1 _ (hΦ'eq z₂).1 ?_
  rw [(hΦeq z₁).2, (hΦ'eq z₂).2]
  filter_upwards [Lp.coeFn_add (AffineMap.lineMap T₀ T₁ s v)
      (AffineMap.lineMap T₀ T₁ t z₁ - AffineMap.lineMap T₀ T₁ s z₁),
    Lp.coeFn_sub (AffineMap.lineMap T₀ T₁ t z₁) (AffineMap.lineMap T₀ T₁ s z₁),
    Lp.coeFn_add (AffineMap.lineMap T₀' T₁' s w)
      (AffineMap.lineMap T₀' T₁' t z₂ - AffineMap.lineMap T₀' T₁' s z₂),
    Lp.coeFn_sub (AffineMap.lineMap T₀' T₁' t z₂) (AffineMap.lineMap T₀' T₁' s z₂), h,
    hTT' t z₁ z₂ hz, hTT' s z₁ z₂ hz] with x h₁ h₂ h₃ h₄ h₅ h₆ h₇
  rw [h₁, Pi.add_apply, h₂, Pi.sub_apply, h₃, Pi.add_apply, h₄, Pi.sub_apply, h₅, h₆, h₇]

/-- **Agreement across exponents along a segment of operators.** Let `T₀, T₁` be operators from
`W^{k,p}(Ω)` to `L^q`, and `T₀', T₁'` from `W^{k,r}(Ω)` to `L^{q'}` of the same measure, let `M`
and `M'` be complete subspaces (for instance of functions with zero boundary values), and write
`Lₜ = lineMap T₀ T₁ t` and `L'ₜ = lineMap T₀' T₁' t`. Suppose that

* `Lₜ z₁` and `L'ₜ z₂` agree almost everywhere whenever `z₁` and `z₂` do;
* `‖u‖ ≤ C ‖Lₜ u‖` on `M` and `‖u‖ ≤ C ‖L'ₜ u‖` on `M'` for every `t ∈ [0, 1]`;
* `T₀` maps `M` onto `L^q`, `T₀'` maps `M'` onto `L^{q'}`, and solutions in `M` and `M'` of
  `T₀ v = T₀' w` agree almost everywhere.

Then solutions `v ∈ M` and `w ∈ M'` of `T₁ v = T₁' w` agree almost everywhere. Every `Lₜ` is onto
by the method of continuity, and agreement passes from `t` to every `s` with
`C K |t - s| ≤ 1 / 2`, where `K = max ‖T₁ - T₀‖ ‖T₁' - T₀'‖`, so it holds along the connected
segment `[0, 1]`. -/
theorem value_ae_eq_of_lineMap_ae_eq [CompleteSpace M] [CompleteSpace M'] {C : ℝ}
    (hC : 0 ≤ C)
    (hTT' : ∀ (τ : ℝ) z₁ z₂, (value k z₁ : E → ℝ) =ᵐ[mu.restrict Omega] value k z₂ →
      ⇑(AffineMap.lineMap T₀ T₁ τ z₁) =ᵐ[ν] ⇑(AffineMap.lineMap T₀' T₁' τ z₂))
    (hnorm : ∀ t ∈ Icc (0 : ℝ) 1, ∀ u ∈ M, ‖u‖ ≤ C * ‖AffineMap.lineMap T₀ T₁ t u‖)
    (hnorm' : ∀ t ∈ Icc (0 : ℝ) 1, ∀ u ∈ M', ‖u‖ ≤ C * ‖AffineMap.lineMap T₀' T₁' t u‖)
    (hsurj : ∀ g, ∃ u ∈ M, T₀ u = g) (hsurj' : ∀ g, ∃ u ∈ M', T₀' u = g)
    (hU₀ : ∀ v ∈ M, ∀ w ∈ M', ⇑(T₀ v) =ᵐ[ν] ⇑(T₀' w) →
      (value k v : E → ℝ) =ᵐ[mu.restrict Omega] value k w)
    {v : Wkp mu Omega p k} {w : Wkp mu Omega r k} (hv : v ∈ M) (hw : w ∈ M')
    (h : ⇑(T₁ v) =ᵐ[ν] ⇑(T₁' w)) :
    (value k v : E → ℝ) =ᵐ[mu.restrict Omega] value k w := by
  -- The ends of both segments differ by at most `K = max ‖T₁ - T₀‖ ‖T₁' - T₀'‖` in operator norm.
  set K := max ‖T₁ - T₀‖ ‖T₁' - T₀'‖
  have hTK : ∀ z, ‖T₁ z - T₀ z‖ ≤ K * ‖z‖ := fun z => by
    simpa only [sub_apply] using (T₁ - T₀).le_of_opNorm_le (le_max_left _ _) z
  have hT'K : ∀ z, ‖T₁' z - T₀' z‖ ≤ K * ‖z‖ := fun z => by
    simpa only [sub_apply] using (T₁' - T₀').le_of_opNorm_le (le_max_right _ _) z
  -- `P t`: solutions in `M` and `M'` of `Lₜ v = L'ₜ w` agree. It passes from `t` to nearby `s`.
  let P : ℝ → Prop := fun t => ∀ v ∈ M, ∀ w ∈ M',
    ⇑(AffineMap.lineMap T₀ T₁ t v) =ᵐ[ν] ⇑(AffineMap.lineMap T₀' T₁' t w) →
      (value k v : E → ℝ) =ᵐ[mu.restrict Omega] value k w
  have hstep : ∀ t ∈ Icc (0 : ℝ) 1, ∀ s, C * (K * |t - s|) ≤ 1 / 2 → P t → P s :=
    fun t ht s hst hP _ hv _ hw h => value_ae_eq_of_lineMap_ae_eq_of_le hC hTT' hTK hT'K
      (hnorm t ht) (hnorm' t ht) (exists_mem_lineMap_apply_eq hnorm hsurj ht)
      (exists_mem_lineMap_apply_eq hnorm' hsurj' ht) hst hP hv hw h
  have hP : P 0 ↔ P 1 := isPreconnected_Icc.induction₂ (fun s t => P s ↔ P t)
    (fun t ht => by
      have hlim : Tendsto (fun s => C * (K * |t - s|)) (𝓝[Icc 0 1] t) (𝓝 0) := by
        have hc : Continuous fun s : ℝ => C * (K * |t - s|) := by fun_prop
        simpa using (hc.tendsto t).mono_left nhdsWithin_le_nhds
      filter_upwards [hlim.eventually (ge_mem_nhds one_half_pos), self_mem_nhdsWithin]
        with s hs hsI
      exact ⟨hstep t ht s hs, hstep s hsI t (by rwa [abs_sub_comm])⟩)
    (fun _ _ _ _ _ _ h₁ h₂ => h₁.trans h₂) (fun _ _ _ _ h => h.symm)
    (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)
  refine hP.1 (fun v hv w hw h => hU₀ v hv w hw ?_) v hv w hw ?_
  · simpa only [AffineMap.lineMap_apply_zero] using h
  · simpa only [AffineMap.lineMap_apply_one] using h

end Segment

end Wkp

end TauCeti
