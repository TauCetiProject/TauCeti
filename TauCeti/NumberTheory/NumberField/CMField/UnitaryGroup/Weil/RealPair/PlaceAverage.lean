/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.HeisenbergModel.Fock.Tensor.Integral
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Weil.RealPair

/-!
# Averages of the real Weil action of a pair over products of local functions

Let `Φ` be a CM type of `E` and `ω_∞ = realPairWeil Φ s s′ γ γ′` the real Weil action of
`G_∞(s) × G_∞(s′)` on the Fock space of the real coordinates of `Hom(S, T)`, the components being
read through `Φ`. On an external product `⊗_w v_w` of Fock vectors at the infinite places, the
element `(x, 1)` acts at each place `w` by the determinant-twisted Weil action
`ω_w = Fock.pairWeil` of the component `x_w` of `x` (`TauCeti.realPairWeil_mk_one_piTensor`), and
likewise `(1, y)`.

So averages of `ω_∞` over functions `x ↦ ∏_w k_w(x_w)` of the components, such as the kernels of
discrete series at the infinite places, are computed place by place: for a measure `ν` on `G_∞(s)`
carried by `Φ.placeEquiv s` to a product measure `∏_w μ_w`,
`∫ (∏_w k_w(x_w)) ω_∞(x, 1)(⊗_w v_w) dν(x) = ⊗_w ∫ k_w(g) ω_w(g, 1) v_w dμ_w(g)`,
and the same for the second group.

## Main results

* `TauCeti.realPairWeil_mk_one_piTensor`, `TauCeti.realPairWeil_one_mk_piTensor`: the action of
  each group on external products.
* `TauCeti.integrable_and_integral_prod_smul_realPairWeil_mk_one_piTensor`: averages over the first
  group.
* `TauCeti.integrable_and_integral_prod_smul_realPairWeil_one_mk_piTensor`: averages over the
  second group.

## Attribution

Adapted from `New.integral_piTensor_eq_integratedRep` and `New.integral_typeKernel_smul_piTensor`
in `src/Lib/Weil/Lift.lean` of the community Riemann Hypothesis repository
(https://github.com/leanprover-community/riemann-hypothesis, commit `bc0e48a9c6`, Apache 2.0; it
descends from https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC). There the
functions `k_w` are discrete series kernels and the local actions are abstract oscillator pairs;
here the functions are any continuous functions with integrable local averages and the actions are
those of the real Weil action of a pair.
-/

public section

noncomputable section

open MeasureTheory NumberField Matrix

namespace TauCeti

open Fock

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] [DecidableEq (InfinitePlace E)]
  {n n' : Type*} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
  (Φ : CMType E) {s : n → ℤˣ} {s' : n' → ℤˣ} (γ γ' : InfinitePlace E → ℤ)

omit [DecidableEq (InfinitePlace E)] in
/-- The Fock unitary component at `w` is the component read through `Φ_w`, moved to `U(s)`. -/
theorem fockUnitaryAt_eq_signMatrixEquiv (w : InfinitePlace E)
    (x : infiniteAdelicUnitaryGroup E s) :
    fockUnitaryAt Φ w s x = signMatrixEquiv s (Φ.unitaryAt w s x) :=
  Subtype.ext (by rw [coe_fockUnitaryAt, coe_signMatrixEquiv])

/-- The real Weil action of `(x, 1)` on an external product acts at each place `w` through the
component of `x` read through `Φ_w`. -/
theorem realPairWeil_mk_one_piTensor (x : infiniteAdelicUnitaryGroup E s)
    (v : InfinitePlace E → FockSpace (pairSigns s' s)) :
    realPairWeil Φ s s' γ γ' (x, 1) (piTensor _ _ v) =
      piTensor _ _ fun w ↦
        pairWeil s' s (γ w) (-γ' w) (1, signMatrixEquiv s (Φ.unitaryAt w s x)) (v w) := by
  rw [realPairWeil_apply, piPairWeil_piTensor]
  simp [fockUnitaryAt_eq_signMatrixEquiv]

/-- The real Weil action of `(1, y)` on an external product acts at each place `w` through the
component of `y` read through `Φ_w`. -/
theorem realPairWeil_one_mk_piTensor (y : infiniteAdelicUnitaryGroup E s')
    (v : InfinitePlace E → FockSpace (pairSigns s' s)) :
    realPairWeil Φ s s' γ γ' (1, y) (piTensor _ _ v) =
      piTensor _ _ fun w ↦
        pairWeil s' s (γ w) (-γ' w) (signMatrixEquiv s' (Φ.unitaryAt w s' y), 1) (v w) := by
  rw [realPairWeil_apply, piPairWeil_piTensor]
  simp [fockUnitaryAt_eq_signMatrixEquiv]

section First

variable [MeasurableSpace (infiniteAdelicUnitaryGroup E s)]
  [BorelSpace (infiniteAdelicUnitaryGroup E s)]
  [MeasurableSpace (unitaryGroupOf (diagonal fun i ↦ ((s i : ℤ) : ℂ)))]
  [BorelSpace (unitaryGroupOf (diagonal fun i ↦ ((s i : ℤ) : ℂ)))]
  {μ : InfinitePlace E → Measure (unitaryGroupOf (diagonal fun i ↦ ((s i : ℤ) : ℂ)))}
  [∀ w, SigmaFinite (μ w)] {ν : Measure (infiniteAdelicUnitaryGroup E s)}

variable {Φ γ γ'} in
/-- **Averaging the real action of the first group over a place kernel**: let `ν` be carried to the
product measure `∏_w μ_w` by `Φ.placeEquiv s`, and `k_w` continuous functions with
`g ↦ k_w(g) ω_w(g, 1) v_w` integrable for `μ_w`. Then
`∫ (∏_w k_w(x_w)) ω_∞(x, 1)(⊗_w v_w) dν(x) = ⊗_w ∫ k_w(g) ω_w(g, 1) v_w dμ_w(g)`, where `x_w` is the
component of `x` read through `Φ_w` and `ω_w` the determinant-twisted Weil action at `w`. -/
theorem integrable_and_integral_prod_smul_realPairWeil_mk_one_piTensor
    (hν : MeasurePreserving (Φ.placeEquiv s) ν (Measure.pi μ))
    {k : InfinitePlace E → unitaryGroupOf (diagonal fun i ↦ ((s i : ℤ) : ℂ)) → ℂ}
    (hk : ∀ w, Continuous (k w)) {v : InfinitePlace E → FockSpace (pairSigns s' s)}
    (hint : ∀ w, Integrable
      (fun g ↦ k w g • pairWeil s' s (γ w) (-γ' w) (1, signMatrixEquiv s g) (v w)) (μ w)) :
    Integrable (fun x ↦ (∏ w, k w (Φ.unitaryAt w s x)) •
        realPairWeil Φ s s' γ γ' (x, 1) (piTensor _ _ v)) ν ∧
      ∫ x, (∏ w, k w (Φ.unitaryAt w s x)) • realPairWeil Φ s s' γ γ' (x, 1) (piTensor _ _ v) ∂ν =
        piTensor _ _ fun w ↦
          ∫ g, k w g • pairWeil s' s (γ w) (-γ' w) (1, signMatrixEquiv s g) (v w) ∂μ w := by
  set F : ∀ _, unitaryGroupOf (diagonal fun i ↦ ((s i : ℤ) : ℂ)) → FockSpace (pairSigns s' s) :=
    fun w g ↦ k w g • pairWeil s' s (γ w) (-γ' w) (1, signMatrixEquiv s g) (v w)
  have hc (w : InfinitePlace E) : Continuous (F w) :=
    (hk w).smul ((continuous_pairWeil s' s (γ w) (-γ' w)).comp
      (((continuous_const.prodMk (signMatrixEquiv s).continuous)).prodMk continuous_const))
  have heq : (fun x ↦ (∏ w, k w (Φ.unitaryAt w s x)) •
      realPairWeil Φ s s' γ γ' (x, 1) (piTensor _ _ v)) =
      (fun p ↦ piTensor _ _ fun w ↦ F w (p w)) ∘ Φ.placeEquiv s := by
    funext x
    simp only [Function.comp_apply, CMType.placeEquiv_apply, F, realPairWeil_mk_one_piTensor,
      ContinuousMultilinearMap.map_smul_univ]
  have hme := (Φ.placeEquiv s).toHomeomorph.measurableEmbedding
  rw [heq]
  refine ⟨(hν.integrable_comp_emb hme).2 (integrable_piTensor hc hint), ?_⟩
  exact (hν.integral_comp hme _).trans (integral_piTensor hc hint)

end First

section Second

variable [MeasurableSpace (infiniteAdelicUnitaryGroup E s')]
  [BorelSpace (infiniteAdelicUnitaryGroup E s')]
  [MeasurableSpace (unitaryGroupOf (diagonal fun i ↦ ((s' i : ℤ) : ℂ)))]
  [BorelSpace (unitaryGroupOf (diagonal fun i ↦ ((s' i : ℤ) : ℂ)))]
  {μ' : InfinitePlace E → Measure (unitaryGroupOf (diagonal fun i ↦ ((s' i : ℤ) : ℂ)))}
  [∀ w, SigmaFinite (μ' w)] {ν' : Measure (infiniteAdelicUnitaryGroup E s')}

variable {Φ γ γ'} in
/-- **Averaging the real action of the second group over a place kernel**: let `ν′` be carried to
the product measure `∏_w μ′_w` by `Φ.placeEquiv s′`, and `k_w` continuous functions with
`g ↦ k_w(g) ω_w(1, g) v_w` integrable for `μ′_w`. Then
`∫ (∏_w k_w(y_w)) ω_∞(1, y)(⊗_w v_w) dν′(y) = ⊗_w ∫ k_w(g) ω_w(1, g) v_w dμ′_w(g)`. -/
theorem integrable_and_integral_prod_smul_realPairWeil_one_mk_piTensor
    (hν : MeasurePreserving (Φ.placeEquiv s') ν' (Measure.pi μ'))
    {k : InfinitePlace E → unitaryGroupOf (diagonal fun i ↦ ((s' i : ℤ) : ℂ)) → ℂ}
    (hk : ∀ w, Continuous (k w)) {v : InfinitePlace E → FockSpace (pairSigns s' s)}
    (hint : ∀ w, Integrable
      (fun g ↦ k w g • pairWeil s' s (γ w) (-γ' w) (signMatrixEquiv s' g, 1) (v w)) (μ' w)) :
    Integrable (fun y ↦ (∏ w, k w (Φ.unitaryAt w s' y)) •
        realPairWeil Φ s s' γ γ' (1, y) (piTensor _ _ v)) ν' ∧
      ∫ y, (∏ w, k w (Φ.unitaryAt w s' y)) • realPairWeil Φ s s' γ γ' (1, y) (piTensor _ _ v) ∂ν' =
        piTensor _ _ fun w ↦
          ∫ g, k w g • pairWeil s' s (γ w) (-γ' w) (signMatrixEquiv s' g, 1) (v w) ∂μ' w := by
  set F : ∀ _, unitaryGroupOf (diagonal fun i ↦ ((s' i : ℤ) : ℂ)) → FockSpace (pairSigns s' s) :=
    fun w g ↦ k w g • pairWeil s' s (γ w) (-γ' w) (signMatrixEquiv s' g, 1) (v w)
  have hc (w : InfinitePlace E) : Continuous (F w) :=
    (hk w).smul ((continuous_pairWeil s' s (γ w) (-γ' w)).comp
      (((signMatrixEquiv s').continuous.prodMk continuous_const).prodMk continuous_const))
  have heq : (fun y ↦ (∏ w, k w (Φ.unitaryAt w s' y)) •
      realPairWeil Φ s s' γ γ' (1, y) (piTensor _ _ v)) =
      (fun p ↦ piTensor _ _ fun w ↦ F w (p w)) ∘ Φ.placeEquiv s' := by
    funext y
    simp only [Function.comp_apply, CMType.placeEquiv_apply, F, realPairWeil_one_mk_piTensor,
      ContinuousMultilinearMap.map_smul_univ]
  have hme := (Φ.placeEquiv s').toHomeomorph.measurableEmbedding
  rw [heq]
  refine ⟨(hν.integrable_comp_emb hme).2 (integrable_piTensor hc hint), ?_⟩
  exact (hν.integral_comp hme _).trans (integral_piTensor hc hint)

end Second

end TauCeti
