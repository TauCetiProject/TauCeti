/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.IteratedGradient.Multilinear
public import TauCeti.Analysis.Sobolev.GraphStep.Iterated
public import TauCeti.Analysis.Sobolev.Wkp.Basic
public import TauCeti.MeasureTheory.Function.Lp.ContinuousLinearEquiv
import TauCeti.Analysis.Normed.Operator.Banach

/-!
# The real-valued iterated weak-derivative graph is `W^{k,p}(Ω)`

On an open set `Ω` of a finite-dimensional real inner product space `E`, with an additive Haar
measure and `1 ≤ p ≤ ∞`, the library has two constructions of the real-valued Sobolev space
`W^{k,p}(Ω)`:

* the scalar space `TauCeti.Wkp μ Ω p k`, which is `Lᵖ(Ω)` at order zero and `TauCeti.W1p` (a value
  and its weak gradient in `E`) at order one, and records each higher weak derivative as an
  iterated gradient in `TauCeti.IteratedGradient E j`;
* the Banach-valued graph `TauCeti.sobolevGraph μ Ω p X k` at `X = ℝ`, which is `Lᵖ(Ω)` at order
  zero and records the weak derivative of order `n` as a field of continuous `n`-linear maps
  `E [×n]→L[ℝ] ℝ`.

This file identifies them, so that results proved for either construction transfer to the other.

* Functions: `TauCeti.memWkp_iff_exists_wkp_value_ae_eq` states that a real function `f` satisfies
  `TauCeti.MemWkp k p Ω f μ`, that is, has `Lᵖ` iterated weak derivatives along all directions of
  every order at most `k`, exactly when it agrees almost everywhere on `Ω` with the value of an
  element of `TauCeti.Wkp μ Ω p k`.
* Elements and norms: `TauCeti.sobolevGraphEquivWkp μ Ω p k` is a continuous linear equivalence
  between the carrier of the real-valued graph and `TauCeti.Wkp μ Ω p k`, so the two norms are
  equivalent. It preserves values (`TauCeti.Wkp.value_sobolevGraphEquivWkp`), is the only map that
  does (`TauCeti.sobolevGraphEquivWkp_unique`), and commutes with lowering the order
  (`TauCeti.Wkp.lowerOrder_sobolevGraphEquivWkp`).
* Highest derivatives: the highest recorded derivatives correspond through the linear isometry
  `TauCeti.IteratedGradient.toContinuousMultilinearMapₗᵢ E n` between `IteratedGradient E n` and
  `E [×(n + 1)]→L[ℝ] ℝ`, whose order `n + 1` puts the new direction first
  (`TauCeti.Wkp.iteratedGradient_sobolevGraphEquivWkp`,
  `TauCeti.SobolevGraphStage.highest_sobolevGraphEquivWkp_symm`).

## Main declarations

* `TauCeti.memWkp_iff_exists_wkp_value_ae_eq`, `TauCeti.memWkp_iff_exists_wkp_value_eq`:
  `TauCeti.MemWkp` describes the values of `TauCeti.Wkp`.
* `TauCeti.sobolevGraphEquivWkp`: the continuous linear equivalence between the carrier of
  `TauCeti.sobolevGraph μ Ω p ℝ k` and `TauCeti.Wkp μ Ω p k`.
* `TauCeti.Wkp.value_sobolevGraphEquivWkp`, `TauCeti.Wkp.iteratedGradient_sobolevGraphEquivWkp`:
  the equivalence preserves values and matches the highest recorded derivatives.

## Implementation notes

The two value maps are injective with the same range, so the closed graph theorem
(`ContinuousLinearMap.exists_continuousLinearEquiv_comp_eq_of_range_eq`) provides the equivalence.
The common range is established stage by stage: at first order a weak derivative in `E →L[ℝ] ℝ` is
the inner product with a weak gradient, and at each later order the isometry of order `n + 1` is
the left uncurrying of the isometry of order `n`
(`TauCeti.IteratedGradient.toContinuousMultilinearMapₗᵢ_succ_eq_curryLeft_symm`).

## References

* L. C. Evans, *Partial Differential Equations*, Chapter 5, §5.2.
* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces, Volume I*,
  Section 2.5 (weak derivatives of Bochner functions).
-/

public section

noncomputable section

namespace TauCeti

open MeasureTheory TopologicalSpace IteratedGradient
open scoped ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Opens E}
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-! ### Transporting the adjoined derivative -/

omit [FiniteDimensional ℝ E] in
/-- If the highest field of `u : S.next.Carrier` is the image `ι ∘ G` of an `Lᵖ` field `G`, where
`ι` is the left uncurrying of `c`, then the adjoined weak derivative of `u` is `c ∘ G` almost
everywhere. -/
private theorem weakFDeriv_ae_eq_of_compLpL_eq_highest {n : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (S : SobolevGraphStage μ Ω p ℝ n) (u : S.next.Carrier)
    (ι : F ≃L[ℝ] E [×(n + 1)]→L[ℝ] ℝ) (c : F → E →L[ℝ] E [×n]→L[ℝ] ℝ)
    (hc : ∀ g, ι g =
      (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n + 1) => E) ℝ).symm (c g))
    {G : Lp F p (μ.restrict Ω)} (hG : ι.compLpL p (μ.restrict Ω) G = S.next.highest u) :
    WeakDerivStep.weakFDeriv S.highest u =ᵐ[μ.restrict Ω] fun x => c (G x) := by
  filter_upwards [ContinuousLinearEquiv.coeFn_compLpL (e := ι) G,
    SobolevGraphStage.next_highest_ae_eq S u] with x hG' hB
  rw [hG, hB, hc] at hG'
  exact (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n + 1) => E) ℝ).symm.injective hG'

omit [FiniteDimensional ℝ E] in
/-- An `Lᵖ` field `T` of `(n + 1)`-linear maps whose left currying is a weak derivative of the
highest field of `u₀ : S.Carrier` is the highest field of an element of `S.next` above `u₀`. -/
private theorem exists_next_highest_eq {n : ℕ} (S : SobolevGraphStage μ Ω p ℝ n)
    (u₀ : S.Carrier) (T : Lp (E [×(n + 1)]→L[ℝ] ℝ) p (μ.restrict Ω))
    (hT : HasWeakFDerivOn μ Ω (S.highest u₀) fun x =>
      continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n + 1) => E) ℝ (T x)) :
    ∃ u : S.next.Carrier, S.next.value u = S.value u₀ ∧ S.next.highest u = T := by
  set κ := LinearIsometryEquiv.toContinuousLinearEquiv
    (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n + 1) => E) ℝ).symm
  -- The source type is given explicitly, so that its normed instances are synthesized before
  -- they are unified with those of the space of continuous linear maps.
  set K := ContinuousLinearEquiv.compLpL (𝕜 := ℝ) (E := E →L[ℝ] E [×n]→L[ℝ] ℝ)
    (F := E [×(n + 1)]→L[ℝ] ℝ) κ p (μ.restrict Ω)
  have hD := K.apply_symm_apply T
  have hwD : HasWeakFDerivOn μ Ω (S.highest u₀) (K.symm T) := by
    refine hT.congr_ae_deriv ?_
    filter_upwards [ContinuousLinearEquiv.coeFn_compLpL (𝕜 := ℝ)
        (E := E →L[ℝ] E [×n]→L[ℝ] ℝ) (F := E [×(n + 1)]→L[ℝ] ℝ) (e := κ) (K.symm T)] with x hx
    rw [hD] at hx
    rw [hx, LinearIsometryEquiv.coe_toContinuousLinearEquiv, LinearIsometryEquiv.apply_symm_apply]
  refine ⟨WeakDerivStep.mk S.highest u₀ (K.symm T) hwD, ?_, ?_⟩
  · rw [SobolevGraphStage.next_value_apply, WeakDerivStep.prev_mk]
  · rw [SobolevGraphStage.next_highest_apply, WeakDerivStep.weakFDeriv_mk,
      ← ContinuousLinearEquiv.compLpL_apply]
    exact hD

/-! ### Comparing the stages -/

/-- The base case of `exists_wkp_of_sobolevGraph`: an element of the graph of order one is an
element of `W^{1,p}(Ω)`, with the weak gradient read off from its highest field. -/
private theorem exists_wkp_of_sobolevGraph_zero (u : (sobolevGraph μ Ω p ℝ (0 + 1)).Carrier) :
    ∃ w : Wkp μ Ω p (0 + 1),
      Wkp.value (0 + 1) w = (sobolevGraph μ Ω p ℝ (0 + 1)).value u ∧
      (sobolevGraph μ Ω p ℝ (0 + 1)).highest u =
        (toContinuousMultilinearMapₗᵢ E 0).toContinuousLinearEquiv.compLpL p (μ.restrict Ω)
          (Wkp.iteratedGradient 0 w) := by
  revert u
  rw [sobolevGraph_succ, sobolevGraph_zero]
  intro u
  set ι := (toContinuousMultilinearMapₗᵢ E 0).toContinuousLinearEquiv
  -- The weak gradient `g` is read off from the highest field of `u` through `ι`.
  obtain ⟨g, hg⟩ : ∃ g, ι.compLpL p (μ.restrict Ω) g =
      (SobolevGraphStage.base : SobolevGraphStage μ Ω p ℝ 0).next.highest u :=
    ⟨_, ContinuousLinearEquiv.apply_symm_apply _ _⟩
  set f := WeakDerivStep.prev _ u
  have hw : HasWeakFDerivOn μ Ω f fun x => innerSL ℝ (g x) := by
    refine ((WeakDerivStep.hasWeakFDerivOn_base_prev _ u).clm_comp
      ((continuousMultilinearCurryFin0 ℝ E ℝ).toContinuousLinearEquiv :
        (E [×0]→L[ℝ] ℝ) →L[ℝ] ℝ)).congr_ae ?_ |>.congr_ae_deriv ?_
    · filter_upwards [SobolevGraphStage.base_highest_apply_ae f 0] with x hx
      rw [ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
        continuousMultilinearCurryFin0_apply]
      exact hx
    · filter_upwards [weakFDeriv_ae_eq_of_compLpL_eq_highest _ u ι _
        toContinuousMultilinearMapₗᵢ_zero_eq_curryLeft_symm hg] with x hx
      rw [hx]
      ext v
      simp
  -- `Wkp … 1` is `W1p` only up to unfolding `sobolevStage`, so the first-order lemmas are
  -- applied to `W1p.mk f g hw` explicitly.
  refine ⟨W1p.mk f g hw, (Wkp.value_one (W1p.mk f g hw)).trans ?_,
    Eq.trans ?_ (congrArg _ (Wkp.iteratedGradient_zero (W1p.mk f g hw))).symm⟩
  · rw [W1p.value_mk, SobolevGraphStage.next_value_apply, SobolevGraphStage.base_value_apply]
  · rw [W1p.gradient_mk, hg]

/-- The inductive step of `exists_wkp_of_sobolevGraph`: if every element of a stage `S` of order
`n + 1` corresponds to an element of `W^{n+1,p}(Ω)`, then every element of `S.next` corresponds to
an element of `W^{n+2,p}(Ω)`, with the adjoined iterated gradient read off from its highest
field. -/
private theorem exists_wkp_of_sobolevGraph_succ {n : ℕ} (S : SobolevGraphStage μ Ω p ℝ (n + 1))
    (ih : ∀ u : S.Carrier, ∃ w : Wkp μ Ω p (n + 1), Wkp.value (n + 1) w = S.value u ∧
      S.highest u = (toContinuousMultilinearMapₗᵢ E n).toContinuousLinearEquiv.compLpL p
        (μ.restrict Ω) (Wkp.iteratedGradient n w))
    (u : S.next.Carrier) :
    ∃ w : Wkp μ Ω p (n + 1 + 1), Wkp.value (n + 1 + 1) w = S.next.value u ∧
      S.next.highest u = (toContinuousMultilinearMapₗᵢ E (n + 1)).toContinuousLinearEquiv.compLpL
        p (μ.restrict Ω) (Wkp.iteratedGradient (n + 1) w) := by
  obtain ⟨w₀, hv, hh⟩ := ih (WeakDerivStep.prev S.highest u)
  set ι := (toContinuousMultilinearMapₗᵢ E n).toContinuousLinearEquiv
  set ι' := (toContinuousMultilinearMapₗᵢ E (n + 1)).toContinuousLinearEquiv
  -- The adjoined iterated gradient `G` is read off from the highest field of `u` through `ι'`.
  obtain ⟨G, hG⟩ : ∃ G, ι'.compLpL p (μ.restrict Ω) G = S.next.highest u :=
    ⟨_, ContinuousLinearEquiv.apply_symm_apply _ _⟩
  have hGw : HasWeakFDerivOn μ Ω (Wkp.iteratedGradient n w₀) G := by
    refine ((WeakDerivStep.hasWeakFDerivOn_base_prev S.highest u).clm_comp
      (ι.symm : _ →L[ℝ] IteratedGradient E n)).congr_ae ?_ |>.congr_ae_deriv ?_
    · rw [hh]
      filter_upwards [ContinuousLinearEquiv.coeFn_compLpL (e := ι) (Wkp.iteratedGradient n w₀)]
        with x hx
      rw [hx]
      exact ι.symm_apply_apply _
    · filter_upwards [weakFDeriv_ae_eq_of_compLpL_eq_highest S u ι' _
        (toContinuousMultilinearMapₗᵢ_succ_eq_curryLeft_symm n) hG] with x hx
      rw [hx]
      ext v
      exact ι.symm_apply_apply _
  exact ⟨Wkp.mk n w₀ G hGw, by rw [Wkp.value_mk, hv, SobolevGraphStage.next_value_apply],
    by rw [Wkp.iteratedGradient_mk, hG]⟩

/-- **From the graph to `Wkp`.** The value of an element `u` of the real-valued graph of order
`n + 1` is the value of an element `w` of `W^{n+1,p}(Ω)`, and the highest field of `u` is the
multilinear form of the highest iterated gradient of `w`. -/
private theorem exists_wkp_of_sobolevGraph (n : ℕ) :
    ∀ u : (sobolevGraph μ Ω p ℝ (n + 1)).Carrier, ∃ w : Wkp μ Ω p (n + 1),
      Wkp.value (n + 1) w = (sobolevGraph μ Ω p ℝ (n + 1)).value u ∧
      (sobolevGraph μ Ω p ℝ (n + 1)).highest u =
        (toContinuousMultilinearMapₗᵢ E n).toContinuousLinearEquiv.compLpL p (μ.restrict Ω)
          (Wkp.iteratedGradient n w) := by
  induction n with
  | zero => exact exists_wkp_of_sobolevGraph_zero
  | succ n ih =>
    rw [sobolevGraph_succ (n + 1)]
    exact exists_wkp_of_sobolevGraph_succ _ ih

/-- The base case of `exists_sobolevGraph_of_wkp`: an element of `W^{1,p}(Ω)` is an element of the
graph of order one, whose adjoined derivative is the field `v ↦ ⟪g, v⟫` for its weak gradient
`g`. -/
private theorem exists_sobolevGraph_of_wkp_zero (w : Wkp μ Ω p (0 + 1)) :
    ∃ u : (sobolevGraph μ Ω p ℝ (0 + 1)).Carrier,
      (sobolevGraph μ Ω p ℝ (0 + 1)).value u = Wkp.value (0 + 1) w ∧
      (sobolevGraph μ Ω p ℝ (0 + 1)).highest u =
        (toContinuousMultilinearMapₗᵢ E 0).toContinuousLinearEquiv.compLpL p (μ.restrict Ω)
          (Wkp.iteratedGradient 0 w) := by
  rw [sobolevGraph_succ, sobolevGraph_zero]
  set ι := (toContinuousMultilinearMapₗᵢ E 0).toContinuousLinearEquiv
  obtain ⟨u, hv, hh⟩ := exists_next_highest_eq SobolevGraphStage.base (Wkp.value (0 + 1) w)
    (ι.compLpL p (μ.restrict Ω) (Wkp.iteratedGradient 0 w)) <| by
      refine ((Wkp.hasWeakFDerivOn_value w).clm_comp
        ((continuousMultilinearCurryFin0 ℝ E ℝ).symm.toContinuousLinearEquiv :
          ℝ →L[ℝ] E [×0]→L[ℝ] ℝ)).congr_ae ?_ |>.congr_ae_deriv ?_
      · exact (ContinuousLinearMap.coeFn_compLpL _ _).symm
      · filter_upwards [ContinuousLinearEquiv.coeFn_compLpL (e := ι) (Wkp.iteratedGradient 0 w)]
          with x hx
        rw [hx, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
          toContinuousMultilinearMapₗᵢ_zero_eq_curryLeft_symm, LinearIsometryEquiv.apply_symm_apply]
  exact ⟨u, hv.trans (SobolevGraphStage.base_value_apply _), hh⟩

/-- The inductive step of `exists_sobolevGraph_of_wkp`: if every element of `W^{n+1,p}(Ω)`
corresponds to an element of a stage `S` of order `n + 1`, then every element of `W^{n+2,p}(Ω)`
corresponds to an element of `S.next`, whose adjoined derivative is read off from the highest
iterated gradient. -/
private theorem exists_sobolevGraph_of_wkp_succ {n : ℕ} (S : SobolevGraphStage μ Ω p ℝ (n + 1))
    (ih : ∀ w : Wkp μ Ω p (n + 1), ∃ u : S.Carrier, S.value u = Wkp.value (n + 1) w ∧
      S.highest u = (toContinuousMultilinearMapₗᵢ E n).toContinuousLinearEquiv.compLpL p
        (μ.restrict Ω) (Wkp.iteratedGradient n w))
    (w : Wkp μ Ω p (n + 1 + 1)) :
    ∃ u : S.next.Carrier, S.next.value u = Wkp.value (n + 1 + 1) w ∧
      S.next.highest u = (toContinuousMultilinearMapₗᵢ E (n + 1)).toContinuousLinearEquiv.compLpL
        p (μ.restrict Ω) (Wkp.iteratedGradient (n + 1) w) := by
  obtain ⟨u₀, hv, hh⟩ := ih (Wkp.lowerOrder (n + 1) w)
  set ι := (toContinuousMultilinearMapₗᵢ E n).toContinuousLinearEquiv
  set ι' := (toContinuousMultilinearMapₗᵢ E (n + 1)).toContinuousLinearEquiv
  obtain ⟨u, hu, hu'⟩ := exists_next_highest_eq S u₀
    (ι'.compLpL p (μ.restrict Ω) (Wkp.iteratedGradient (n + 1) w)) <| by
      refine ((Wkp.hasWeakFDerivOn_iteratedGradient n w).clm_comp
        (ι : IteratedGradient E n →L[ℝ] _)).congr_ae ?_ |>.congr_ae_deriv ?_
      · rw [hh]
        exact (ContinuousLinearEquiv.coeFn_compLpL _).symm
      · filter_upwards [ContinuousLinearEquiv.coeFn_compLpL (e := ι')
          (Wkp.iteratedGradient (n + 1) w)] with x hx
        rw [hx, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
          toContinuousMultilinearMapₗᵢ_succ_eq_curryLeft_symm, LinearIsometryEquiv.apply_symm_apply]
  exact ⟨u, by rw [hu, hv, Wkp.value_succ (n + 1) w], hu'⟩

/-- **From `Wkp` to the graph.** For an element `w` of `W^{n+1,p}(Ω)` there is an element `u` of
the real-valued graph of order `n + 1` with the same value, whose highest field is the multilinear
form of the highest iterated gradient of `w`. -/
private theorem exists_sobolevGraph_of_wkp (n : ℕ) :
    ∀ w : Wkp μ Ω p (n + 1), ∃ u : (sobolevGraph μ Ω p ℝ (n + 1)).Carrier,
      (sobolevGraph μ Ω p ℝ (n + 1)).value u = Wkp.value (n + 1) w ∧
      (sobolevGraph μ Ω p ℝ (n + 1)).highest u =
        (toContinuousMultilinearMapₗᵢ E n).toContinuousLinearEquiv.compLpL p (μ.restrict Ω)
          (Wkp.iteratedGradient n w) := by
  induction n with
  | zero => exact exists_sobolevGraph_of_wkp_zero
  | succ n ih =>
    rw [sobolevGraph_succ (n + 1)]
    exact exists_sobolevGraph_of_wkp_succ _ ih

/-- The real-valued graph of order `k` and `W^{k,p}(Ω)` realize the same functions. -/
private theorem exists_sobolevGraph_value_eq_iff (k : ℕ) (f : Lp ℝ p (μ.restrict Ω)) :
    (∃ u, (sobolevGraph μ Ω p ℝ k).value u = f) ↔ ∃ w : Wkp μ Ω p k, Wkp.value k w = f := by
  cases k with
  | zero =>
    rw [sobolevGraph_zero]
    simp only [ContinuousLinearMap.id_apply, Wkp.value_zero, exists_eq]
  | succ n =>
    refine ⟨fun ⟨u, hu⟩ => ?_, fun ⟨w, hw⟩ => ?_⟩
    · obtain ⟨w, hw, -⟩ := exists_wkp_of_sobolevGraph n u
      exact ⟨w, hw.trans hu⟩
    · obtain ⟨u, hu, -⟩ := exists_sobolevGraph_of_wkp n w
      exact ⟨u, hu.trans hw⟩

/-! ### The identification -/

/-- **`TauCeti.MemWkp` describes `W^{k,p}(Ω)`.** For `1 ≤ p ≤ ∞`, a real function `f` has `Lᵖ`
iterated weak derivatives along all directions of every order at most `k` on `Ω` exactly when it
agrees almost everywhere on `Ω` with the value of an element of `TauCeti.Wkp μ Ω p k`. -/
theorem memWkp_iff_exists_wkp_value_ae_eq {k : ℕ} {f : E → ℝ} :
    MemWkp k p Ω f μ ↔ ∃ w : Wkp μ Ω p k, (Wkp.value k w : E → ℝ) =ᵐ[μ.restrict Ω] f := by
  constructor
  · intro hf
    obtain ⟨u, hu, -⟩ := (memWkp_iff_existsUnique_sobolevGraph_value_eq _).1
      (hf.congr_ae hf.memLp.coeFn_toLp.symm)
    obtain ⟨w, hw⟩ := (exists_sobolevGraph_value_eq_iff k _).1 ⟨u, hu⟩
    exact ⟨w, hw ▸ hf.memLp.coeFn_toLp⟩
  · rintro ⟨w, hw⟩
    obtain ⟨u, hu⟩ := (exists_sobolevGraph_value_eq_iff k _).2 ⟨w, rfl⟩
    exact (hu ▸ memWkp_sobolevGraph_value u).congr_ae hw

/-- The bundled form of `TauCeti.memWkp_iff_exists_wkp_value_ae_eq`: for `1 ≤ p ≤ ∞`, a function
`f ∈ Lᵖ(Ω)` satisfies `TauCeti.MemWkp k p Ω f μ` exactly when it is the value of an element of
`TauCeti.Wkp μ Ω p k`. -/
theorem memWkp_iff_exists_wkp_value_eq {k : ℕ} (f : Lp ℝ p (μ.restrict Ω)) :
    MemWkp k p Ω f μ ↔ ∃ w : Wkp μ Ω p k, Wkp.value k w = f := by
  simp only [memWkp_iff_exists_wkp_value_ae_eq, ← Lp.ext_iff]

/-- There is a continuous linear equivalence between the carrier of the real-valued graph of order
`k` and `W^{k,p}(Ω)` that preserves values. -/
private theorem exists_continuousLinearEquiv_value_eq (k : ℕ) :
    ∃ e : (sobolevGraph μ Ω p ℝ k).Carrier ≃L[ℝ] Wkp μ Ω p k,
      (Wkp.valueL k).comp (e : (sobolevGraph μ Ω p ℝ k).Carrier →L[ℝ] Wkp μ Ω p k) =
        (sobolevGraph μ Ω p ℝ k).value :=
  -- Both value maps are injective with the same range, so the closed graph theorem applies.
  ContinuousLinearMap.exists_continuousLinearEquiv_comp_eq_of_range_eq _ _
    (sobolevGraph_value_injective k) (Wkp.valueL_injective k) <| by
      ext f
      simpa only [LinearMap.mem_range, ContinuousLinearMap.coe_coe, Wkp.valueL_apply] using
        exists_sobolevGraph_value_eq_iff k f

variable (μ Ω p) in
/-- **The real-valued graph is `W^{k,p}(Ω)`.** For `1 ≤ p ≤ ∞`, the carrier of the real-valued
iterated weak-derivative graph `TauCeti.sobolevGraph μ Ω p ℝ k` and the scalar Sobolev space
`TauCeti.Wkp μ Ω p k` are isomorphic as Banach spaces, through the continuous linear equivalence
preserving values (`TauCeti.Wkp.value_sobolevGraphEquivWkp`). It is the only such equivalence
(`TauCeti.sobolevGraphEquivWkp_unique`), and its continuity in both directions makes the two norms
equivalent. -/
def sobolevGraphEquivWkp (k : ℕ) : (sobolevGraph μ Ω p ℝ k).Carrier ≃L[ℝ] Wkp μ Ω p k :=
  Classical.choose (exists_continuousLinearEquiv_value_eq k)

-- The simp lemmas below do not index the image under the equivalence: the simp index unfolds
-- `Wkp μ Ω p (n + 1)` in the type of the equivalence to the recursion `sobolevStage`, so an indexed
-- left-hand side would never match at positive orders.
/-- The equivalence `TauCeti.sobolevGraphEquivWkp` preserves values. -/
@[simp]
theorem Wkp.value_sobolevGraphEquivWkp {k : ℕ} (u : (sobolevGraph μ Ω p ℝ k).Carrier) :
    Wkp.value k (no_index (sobolevGraphEquivWkp μ Ω p k u)) = (sobolevGraph μ Ω p ℝ k).value u :=
  (Wkp.valueL_apply k _).symm.trans
    (DFunLike.congr_fun (Classical.choose_spec (exists_continuousLinearEquiv_value_eq k)) u)

/-- The inverse of the equivalence `TauCeti.sobolevGraphEquivWkp` preserves values. -/
@[simp]
theorem SobolevGraphStage.value_sobolevGraphEquivWkp_symm {k : ℕ} (w : Wkp μ Ω p k) :
    (sobolevGraph μ Ω p ℝ k).value (no_index ((sobolevGraphEquivWkp μ Ω p k).symm w)) =
      Wkp.value k w := by
  rw [← Wkp.value_sobolevGraphEquivWkp, ContinuousLinearEquiv.apply_symm_apply]

/-- `TauCeti.sobolevGraphEquivWkp` is the only map from the real-valued graph to `W^{k,p}(Ω)` that
preserves values. -/
theorem sobolevGraphEquivWkp_unique {k : ℕ}
    (e : (sobolevGraph μ Ω p ℝ k).Carrier → Wkp μ Ω p k)
    (he : ∀ u, Wkp.value k (e u) = (sobolevGraph μ Ω p ℝ k).value u) :
    e = sobolevGraphEquivWkp μ Ω p k :=
  funext fun u => Wkp.ext k ((he u).trans (Wkp.value_sobolevGraphEquivWkp u).symm)

/-- The equivalence `TauCeti.sobolevGraphEquivWkp` commutes with lowering the order: if `u'` in the
graph of order `k` has the same value as `u` in the graph of order `k + 1`, then `u'` corresponds
to the lower-order part of the image of `u`. Through `TauCeti.sobolevGraph_succ` and
`TauCeti.SobolevGraphStage.next_value_apply`, the preceding component of `u` is such a `u'`. -/
theorem Wkp.lowerOrder_sobolevGraphEquivWkp {k : ℕ} (u : (sobolevGraph μ Ω p ℝ (k + 1)).Carrier)
    {u' : (sobolevGraph μ Ω p ℝ k).Carrier}
    (h : (sobolevGraph μ Ω p ℝ k).value u' = (sobolevGraph μ Ω p ℝ (k + 1)).value u) :
    Wkp.lowerOrder k (sobolevGraphEquivWkp μ Ω p (k + 1) u) = sobolevGraphEquivWkp μ Ω p k u' :=
  Wkp.ext k <| by
    rw [← Wkp.value_succ, Wkp.value_sobolevGraphEquivWkp, Wkp.value_sobolevGraphEquivWkp, h]

/-- Under the equivalence `TauCeti.sobolevGraphEquivWkp`, the highest recorded iterated gradient
of `W^{n+1,p}(Ω)` is the highest field of the graph, a field of `(n + 1)`-linear maps, transported
back through the linear isometry `TauCeti.IteratedGradient.toContinuousMultilinearMapₗᵢ E n`. -/
@[simp]
theorem Wkp.iteratedGradient_sobolevGraphEquivWkp {n : ℕ}
    (u : (sobolevGraph μ Ω p ℝ (n + 1)).Carrier) :
    Wkp.iteratedGradient n (no_index (sobolevGraphEquivWkp μ Ω p (n + 1) u)) =
      ((toContinuousMultilinearMapₗᵢ E n).symm.toContinuousLinearEquiv :
        (E [×(n + 1)]→L[ℝ] ℝ) →L[ℝ] IteratedGradient E n).compLp
        ((sobolevGraph μ Ω p ℝ (n + 1)).highest u) := by
  obtain ⟨w, hv, hh⟩ := exists_wkp_of_sobolevGraph n u
  obtain rfl : w = sobolevGraphEquivWkp μ Ω p (n + 1) u :=
    Wkp.ext (n + 1) (hv.trans (Wkp.value_sobolevGraphEquivWkp u).symm)
  rw [hh, ← ContinuousLinearMap.compLpL_apply, ← ContinuousLinearEquiv.compLpL_apply,
    LinearIsometryEquiv.toContinuousLinearEquiv_symm, ← ContinuousLinearEquiv.symm_compLpL,
    ContinuousLinearEquiv.symm_apply_apply]

/-- Under the inverse of the equivalence `TauCeti.sobolevGraphEquivWkp`, the highest field of the
graph is the multilinear form of the highest recorded iterated gradient of `W^{n+1,p}(Ω)`. -/
@[simp]
theorem SobolevGraphStage.highest_sobolevGraphEquivWkp_symm {n : ℕ} (w : Wkp μ Ω p (n + 1)) :
    (sobolevGraph μ Ω p ℝ (n + 1)).highest
        (no_index ((sobolevGraphEquivWkp μ Ω p (n + 1)).symm w)) =
      ((toContinuousMultilinearMapₗᵢ E n).toContinuousLinearEquiv :
        IteratedGradient E n →L[ℝ] E [×(n + 1)]→L[ℝ] ℝ).compLp (Wkp.iteratedGradient n w) := by
  obtain ⟨u, hv, hh⟩ := exists_sobolevGraph_of_wkp n w
  obtain rfl : u = (sobolevGraphEquivWkp μ Ω p (n + 1)).symm w :=
    sobolevGraph_value_injective (n + 1)
      (hv.trans (SobolevGraphStage.value_sobolevGraphEquivWkp_symm w).symm)
  rw [hh, ContinuousLinearEquiv.compLpL_apply, ContinuousLinearMap.compLpL_apply]

end TauCeti
