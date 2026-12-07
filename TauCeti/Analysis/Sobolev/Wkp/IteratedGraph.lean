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
measure, the library has two constructions of the real-valued Sobolev space `W^{k,p}(Ω)`:

* the scalar space `TauCeti.Wkp μ Ω p k`, which starts from `TauCeti.W1p` (a value and its weak
  gradient in `E`) and records each higher weak derivative as an iterated gradient in
  `TauCeti.IteratedGradient E j`;
* the Banach-valued graph `TauCeti.sobolevGraph μ Ω p X k` at `X = ℝ`, which starts from
  `Lᵖ(Ω)` and records the weak derivative of order `n` as a field of continuous `n`-linear maps
  `E [×n]→L[ℝ] ℝ`.

This file identifies them. The two constructions realize the same functions:
`TauCeti.memWkp_iff_exists_wkp_value_eq` states that `f ∈ Lᵖ(Ω)` satisfies
`TauCeti.MemWkp k p Ω f μ`, that is, has `Lᵖ` iterated weak derivatives along all directions of
every order at most `k`, exactly when it is the value of an element of `TauCeti.Wkp μ Ω p k`.
Both value maps are injective, so the closed graph theorem, in the form
`ContinuousLinearMap.exists_continuousLinearEquiv_comp_eq_of_range_eq`, turns the common range
into a continuous linear equivalence `TauCeti.sobolevGraphEquivWkp μ Ω p k`, compatible with the
values (`TauCeti.Wkp.value_sobolevGraphEquivWkp`). In particular the graph norm of the Banach-valued
construction at `X = ℝ` and the norm of `TauCeti.Wkp` are equivalent. At order zero both spaces
are `Lᵖ(Ω)` and both value maps are the identity. Under the equivalence the highest recorded
derivatives correspond through the linear isometry
`TauCeti.IteratedGradient.toContinuousMultilinearMapₗᵢ E n` between `IteratedGradient E n` and
`E [×(n + 1)]→L[ℝ] ℝ` (`TauCeti.Wkp.iteratedGradient_sobolevGraphEquivWkp`).

The comparison goes stage by stage. At first order, a weak derivative of `f ∈ Lᵖ(Ω)` in
`E →L[ℝ] ℝ` is represented by the inner product with a weak gradient. At each later order, both
constructions adjoin a weak Fréchet derivative of the highest field, and the isometry of order
`n + 1` is the left uncurrying of the isometry of order `n` applied to the outer direction
(`TauCeti.IteratedGradient.toContinuousMultilinearMapₗᵢ_contractL_one`).

## Main declarations

* `TauCeti.memWkp_iff_exists_wkp_value_eq`: `TauCeti.MemWkp` describes the values of
  `TauCeti.Wkp`.
* `TauCeti.sobolevGraphEquivWkp`: the continuous linear equivalence between the carrier of
  `TauCeti.sobolevGraph μ Ω p ℝ k` and `TauCeti.Wkp μ Ω p k`.
* `TauCeti.Wkp.value_sobolevGraphEquivWkp`, `TauCeti.Wkp.iteratedGradient_sobolevGraphEquivWkp`:
  the equivalence preserves values and matches the highest recorded derivatives.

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

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! ### Uncurrying the multilinear forms of iterated gradients -/

/-- The multilinear form of `G : IteratedGradient E (n + 1)` is the left uncurrying of the field
`v ↦ toContinuousMultilinearMapₗᵢ E n (G v)`. This is the uncurried form of
`TauCeti.IteratedGradient.toContinuousMultilinearMapₗᵢ_contractL_one`, in the shape in which the
graph `TauCeti.SobolevGraphStage.next` records its highest field. -/
private theorem toContinuousMultilinearMapₗᵢ_succ [CompleteSpace E] (n : ℕ)
    (G : IteratedGradient E (n + 1)) :
    toContinuousMultilinearMapₗᵢ E (n + 1) G =
      (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n + 1 + 1) => E) ℝ).symm
        ((toContinuousMultilinearMapₗᵢ E n).toContinuousLinearEquiv.toContinuousLinearMap.comp
          G) := by
  rw [LinearIsometryEquiv.eq_symm_apply]
  ext h v
  rw [continuousMultilinearCurryLeftEquiv_apply, ← ContinuousMultilinearMap.curryLeft_apply,
    ← toContinuousMultilinearMapₗᵢ_contractL_one, contractL_one, ContinuousLinearMap.apply_apply]
  simp

/-- The multilinear form of a gradient `g` is the left uncurrying of the field `v ↦ ⟪g, v⟫` of
multilinear maps of order zero, in the shape in which the graph `TauCeti.SobolevGraphStage.next`
records the highest field of its first stage. -/
private theorem toContinuousMultilinearMapₗᵢ_zero [CompleteSpace E] (g : E) :
    toContinuousMultilinearMapₗᵢ E 0 g =
      (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (0 + 1) => E) ℝ).symm
        (((continuousMultilinearCurryFin0 ℝ E ℝ).symm.toContinuousLinearEquiv :
          ℝ →L[ℝ] E [×0]→L[ℝ] ℝ).comp (innerSL ℝ g)) := by
  ext m
  rw [coe_toContinuousMultilinearMapₗᵢ, toContinuousMultilinearMap_zero,
    continuousMultilinearCurryLeftEquiv_symm_apply, ContinuousLinearMap.comp_apply]
  simp

/-! ### Comparing the stages -/

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
  [μ.IsAddHaarMeasure] {Ω : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)]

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
      exact hx
    · filter_upwards [ContinuousLinearEquiv.coeFn_compLpL (e := ι) g,
        SobolevGraphStage.next_highest_ae_eq _ u] with x hg' hB
      rw [hg, hB] at hg'
      rw [(continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (0 + 1) => E) ℝ).symm.injective
        (hg'.trans (toContinuousMultilinearMapₗᵢ_zero (g x)))]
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
    · filter_upwards [ContinuousLinearEquiv.coeFn_compLpL (e := ι') G,
        SobolevGraphStage.next_highest_ae_eq S u] with x hG' hB
      rw [hG, hB] at hG'
      rw [(continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n + 1 + 1) => E) ℝ).symm.injective
        (hG'.trans (toContinuousMultilinearMapₗᵢ_succ n (G x)))]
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
  -- The adjoined derivative is the left currying of the multilinear form of the gradient.
  set κ := LinearIsometryEquiv.toContinuousLinearEquiv
    (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (0 + 1) => E) ℝ).symm
  -- The source type is given explicitly, so that its normed instances are synthesized before
  -- they are unified with those of the space of continuous linear maps.
  set K := ContinuousLinearEquiv.compLpL (𝕜 := ℝ) (E := E →L[ℝ] E [×0]→L[ℝ] ℝ)
    (F := E [×(0 + 1)]→L[ℝ] ℝ) κ p (μ.restrict Ω)
  have hD := K.apply_symm_apply (ι.compLpL p (μ.restrict Ω) (Wkp.iteratedGradient 0 w))
  set D := K.symm (ι.compLpL p (μ.restrict Ω) (Wkp.iteratedGradient 0 w))
  have hwD : HasWeakFDerivOn μ Ω ((SobolevGraphStage.base : SobolevGraphStage μ Ω p ℝ 0).highest
      (Wkp.value (0 + 1) w)) D := by
    refine ((Wkp.hasWeakFDerivOn_value w).clm_comp
      ((continuousMultilinearCurryFin0 ℝ E ℝ).symm.toContinuousLinearEquiv :
        ℝ →L[ℝ] E [×0]→L[ℝ] ℝ)).congr_ae ?_ |>.congr_ae_deriv ?_
    · filter_upwards [SobolevGraphStage.base_highest_apply_ae (Wkp.value (0 + 1) w) 0]
        with x hx
      ext v
      rw [Subsingleton.elim v 0, hx]
      rfl
    · filter_upwards [ContinuousLinearEquiv.coeFn_compLpL (𝕜 := ℝ)
          (E := E →L[ℝ] E [×0]→L[ℝ] ℝ) (F := E [×(0 + 1)]→L[ℝ] ℝ) (e := κ) D,
        ContinuousLinearEquiv.coeFn_compLpL (e := ι) (Wkp.iteratedGradient 0 w)] with x hD' hι
      rw [hD, hι] at hD'
      exact κ.injective ((toContinuousMultilinearMapₗᵢ_zero _).symm.trans hD')
  refine ⟨WeakDerivStep.mk _ (Wkp.value (0 + 1) w) D hwD, ?_, ?_⟩
  · rw [SobolevGraphStage.next_value_apply, WeakDerivStep.prev_mk,
      SobolevGraphStage.base_value_apply]
  · rw [SobolevGraphStage.next_highest_apply, WeakDerivStep.weakFDeriv_mk,
      ← ContinuousLinearEquiv.compLpL_apply]
    exact hD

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
  -- The adjoined derivative is the left currying of the multilinear form of the highest
  -- iterated gradient.
  set κ := LinearIsometryEquiv.toContinuousLinearEquiv
    (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n + 1 + 1) => E) ℝ).symm
  -- The source type is given explicitly, so that its normed instances are synthesized before
  -- they are unified with those of the space of continuous linear maps.
  set K := ContinuousLinearEquiv.compLpL (𝕜 := ℝ) (E := E →L[ℝ] E [×n + 1]→L[ℝ] ℝ)
    (F := E [×(n + 1 + 1)]→L[ℝ] ℝ) κ p (μ.restrict Ω)
  have hD := K.apply_symm_apply (ι'.compLpL p (μ.restrict Ω) (Wkp.iteratedGradient (n + 1) w))
  set D := K.symm (ι'.compLpL p (μ.restrict Ω) (Wkp.iteratedGradient (n + 1) w))
  have hwD : HasWeakFDerivOn μ Ω (S.highest u₀) D := by
    refine ((Wkp.hasWeakFDerivOn_iteratedGradient n w).clm_comp
      (ι : IteratedGradient E n →L[ℝ] _)).congr_ae ?_ |>.congr_ae_deriv ?_
    · rw [hh]
      exact (ContinuousLinearEquiv.coeFn_compLpL _).symm
    · filter_upwards [ContinuousLinearEquiv.coeFn_compLpL (𝕜 := ℝ)
          (E := E →L[ℝ] E [×(n + 1)]→L[ℝ] ℝ) (F := E [×(n + 1 + 1)]→L[ℝ] ℝ) (e := κ) D,
        ContinuousLinearEquiv.coeFn_compLpL (e := ι') (Wkp.iteratedGradient (n + 1) w)]
        with x hD' hι
      rw [hD, hι] at hD'
      exact κ.injective ((toContinuousMultilinearMapₗᵢ_succ n _).symm.trans hD')
  refine ⟨WeakDerivStep.mk S.highest u₀ D hwD, ?_, ?_⟩
  · rw [SobolevGraphStage.next_value_apply, WeakDerivStep.prev_mk, hv,
      Wkp.value_succ (n + 1) w]
  · rw [SobolevGraphStage.next_highest_apply, WeakDerivStep.weakFDeriv_mk,
      ← ContinuousLinearEquiv.compLpL_apply]
    exact hD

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

/-- **`TauCeti.MemWkp` describes `W^{k,p}(Ω)`.** A real function `f ∈ Lᵖ(Ω)` has `Lᵖ` iterated weak
derivatives along all directions of every order at most `k` exactly when it is the value of an
element of `TauCeti.Wkp μ Ω p k`. -/
theorem memWkp_iff_exists_wkp_value_eq {k : ℕ} (f : Lp ℝ p (μ.restrict Ω)) :
    MemWkp k p Ω f μ ↔ ∃ w : Wkp μ Ω p k, Wkp.value k w = f := by
  rw [memWkp_iff_existsUnique_sobolevGraph_value_eq, ← exists_sobolevGraph_value_eq_iff]
  exact ⟨ExistsUnique.exists, fun ⟨u, hu⟩ =>
    ⟨u, hu, fun v hv => sobolevGraph_value_injective k (hv.trans hu.symm)⟩⟩

/-- The two injective value maps have the same range, so the closed graph theorem gives a
continuous linear equivalence between the two Banach spaces compatible with the values. -/
private theorem exists_continuousLinearEquiv_value_eq (k : ℕ) :
    ∃ e : (sobolevGraph μ Ω p ℝ k).Carrier ≃L[ℝ] Wkp μ Ω p k,
      (Wkp.valueL k).comp (e : (sobolevGraph μ Ω p ℝ k).Carrier →L[ℝ] Wkp μ Ω p k) =
        (sobolevGraph μ Ω p ℝ k).value :=
  ContinuousLinearMap.exists_continuousLinearEquiv_comp_eq_of_range_eq _ _
    (sobolevGraph_value_injective k) (Wkp.valueL_injective k) <| by
      ext f
      simpa only [LinearMap.mem_range, ContinuousLinearMap.coe_coe, Wkp.valueL_apply] using
        exists_sobolevGraph_value_eq_iff k f

variable (μ Ω p) in
/-- **The real-valued graph is `W^{k,p}(Ω)`.** The carrier of the real-valued iterated
weak-derivative graph `TauCeti.sobolevGraph μ Ω p ℝ k` and the scalar Sobolev space
`TauCeti.Wkp μ Ω p k` are isomorphic as Banach spaces, through the continuous linear equivalence
preserving values (`TauCeti.Wkp.value_sobolevGraphEquivWkp`). It is unique, since both value maps
are injective, and its continuity in both directions makes the two norms equivalent. -/
def sobolevGraphEquivWkp (k : ℕ) : (sobolevGraph μ Ω p ℝ k).Carrier ≃L[ℝ] Wkp μ Ω p k :=
  Classical.choose (exists_continuousLinearEquiv_value_eq k)

/-- The equivalence `TauCeti.sobolevGraphEquivWkp` preserves values. -/
@[simp]
theorem Wkp.value_sobolevGraphEquivWkp {k : ℕ} (u : (sobolevGraph μ Ω p ℝ k).Carrier) :
    Wkp.value k (sobolevGraphEquivWkp μ Ω p k u) = (sobolevGraph μ Ω p ℝ k).value u :=
  (Wkp.valueL_apply k _).symm.trans
    (DFunLike.congr_fun (Classical.choose_spec (exists_continuousLinearEquiv_value_eq k)) u)

/-- The inverse of the equivalence `TauCeti.sobolevGraphEquivWkp` preserves values. -/
@[simp]
theorem SobolevGraphStage.value_sobolevGraphEquivWkp_symm {k : ℕ} (w : Wkp μ Ω p k) :
    (sobolevGraph μ Ω p ℝ k).value ((sobolevGraphEquivWkp μ Ω p k).symm w) = Wkp.value k w := by
  rw [← Wkp.value_sobolevGraphEquivWkp, ContinuousLinearEquiv.apply_symm_apply]

/-- Under the equivalence `TauCeti.sobolevGraphEquivWkp`, the highest recorded iterated gradient
of `W^{n+1,p}(Ω)` corresponds to the highest field of the graph, a field of `(n + 1)`-linear maps,
through the linear isometry `TauCeti.IteratedGradient.toContinuousMultilinearMapₗᵢ E n`. -/
theorem Wkp.iteratedGradient_sobolevGraphEquivWkp {n : ℕ}
    (u : (sobolevGraph μ Ω p ℝ (n + 1)).Carrier) :
    Wkp.iteratedGradient n (sobolevGraphEquivWkp μ Ω p (n + 1) u) =
      ((toContinuousMultilinearMapₗᵢ E n).toContinuousLinearEquiv.compLpL p (μ.restrict Ω)).symm
        ((sobolevGraph μ Ω p ℝ (n + 1)).highest u) := by
  obtain ⟨w, hv, hh⟩ := exists_wkp_of_sobolevGraph n u
  obtain rfl : w = sobolevGraphEquivWkp μ Ω p (n + 1) u :=
    Wkp.ext (n + 1) (hv.trans (Wkp.value_sobolevGraphEquivWkp u).symm)
  rw [ContinuousLinearEquiv.eq_symm_apply]
  exact hh.symm

/-- Under the inverse of the equivalence `TauCeti.sobolevGraphEquivWkp`, the highest field of the
graph is the multilinear form of the highest recorded iterated gradient of `W^{n+1,p}(Ω)`. -/
theorem SobolevGraphStage.highest_sobolevGraphEquivWkp_symm {n : ℕ} (w : Wkp μ Ω p (n + 1)) :
    (sobolevGraph μ Ω p ℝ (n + 1)).highest ((sobolevGraphEquivWkp μ Ω p (n + 1)).symm w) =
      (toContinuousMultilinearMapₗᵢ E n).toContinuousLinearEquiv.compLpL p (μ.restrict Ω)
        (Wkp.iteratedGradient n w) := by
  rw [← ContinuousLinearEquiv.symm_apply_eq, ← Wkp.iteratedGradient_sobolevGraphEquivWkp,
    ContinuousLinearEquiv.apply_symm_apply]

end TauCeti
