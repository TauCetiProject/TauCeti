/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.HeisenbergModel.Fock.Tensor
public import TauCeti.MeasureTheory.Integral.Bochner.Multilinear
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Weil.RealPair

/-!
# Averages of the real Weil action of a pair over products of local functions

Let `Φ` be a CM type of `E` and `ω_∞ = realPairWeil Φ s s′ γ γ′` the real Weil action of
`G_∞(s) × G_∞(s′)` on the Fock space of the real coordinates of `Hom(S, T)`, the components being
read through `Φ`. On an external product `⊗_w v_w` of Fock vectors at the infinite places, the
element `(x, 1)` acts at each place `w` by the determinant-twisted Weil action
`ω_w = Fock.pairWeil` of the component `x_w` of `x` (`TauCeti.realPairWeil_piTensor`), and
likewise `(1, y)`.

So averages of `ω_∞` over functions `x ↦ ∏_w k_w(x_w)` of the components, such as the kernels of
discrete series at the infinite places, are computed place by place: for a measure `ν` on `G_∞(s)`
carried by `Φ.placeEquiv s` to a product measure `∏_w μ_w`,
`∫ (∏_w k_w(x_w)) ω_∞(x, 1)(⊗_w v_w) dν(x) = ⊗_w ∫ k_w(g) ω_w(g, 1) v_w dμ_w(g)`,
and the same for the second group.

## Main results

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
here the functions are any functions with integrable local averages and the actions are those of
the real Weil action of a pair.
-/

public section

noncomputable section

open MeasureTheory NumberField Matrix

namespace TauCeti

open Fock

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] [DecidableEq (InfinitePlace E)]
  {n n' : Type*} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
  (Φ : CMType E) {s : n → ℤˣ} {s' : n' → ℤˣ} (γ γ' : InfinitePlace E → ℤ)

/-- **Averages of external products over the components**: if `ν` is carried to the product
measure `∏_w μ_w` by `Φ.placeEquiv t` and each `F_w` is integrable for `μ_w`, then
`x ↦ ⊗_w F_w(x_w)` is integrable for `ν`, with integral `⊗_w ∫ F_w dμ_w`. -/
private theorem integrable_and_integral_piTensor_unitaryAt {ι : Type*} [Fintype ι]
    [DecidableEq ι] {t : ι → ℤˣ} [MeasurableSpace (infiniteAdelicUnitaryGroup E t)]
    [BorelSpace (infiniteAdelicUnitaryGroup E t)]
    [MeasurableSpace (unitaryGroupOf (diagonal fun i ↦ ((t i : ℤ) : ℂ)))]
    [BorelSpace (unitaryGroupOf (diagonal fun i ↦ ((t i : ℤ) : ℂ)))]
    {μ : InfinitePlace E → Measure (unitaryGroupOf (diagonal fun i ↦ ((t i : ℤ) : ℂ)))}
    [∀ w, SigmaFinite (μ w)] {ν : Measure (infiniteAdelicUnitaryGroup E t)}
    (hν : MeasurePreserving (Φ.placeEquiv t) ν (Measure.pi μ))
    {F : InfinitePlace E → unitaryGroupOf (diagonal fun i ↦ ((t i : ℤ) : ℂ)) →
      FockSpace (pairSigns s' s)}
    (hF : ∀ w, Integrable (F w) (μ w)) :
    Integrable (fun x ↦ piTensor _ _ fun w ↦ F w (Φ.unitaryAt w t x)) ν ∧
      ∫ x, piTensor _ _ (fun w ↦ F w (Φ.unitaryAt w t x)) ∂ν =
        piTensor _ _ fun w ↦ ∫ g, F w g ∂μ w := by
  have hme := (Φ.placeEquiv t).toHomeomorph.measurableEmbedding
  have heq : (fun x ↦ piTensor _ _ fun w ↦ F w (Φ.unitaryAt w t x)) =
      (fun p ↦ piTensor _ _ fun w ↦ F w (p w)) ∘ Φ.placeEquiv t := by
    funext x
    simp only [Function.comp_apply, CMType.placeEquiv_apply]
  rw [heq]
  exact ⟨(hν.integrable_comp_emb hme).2 ((piTensor _ _).integrable_pi hF),
    (hν.integral_comp hme _).trans ((piTensor _ _).integral_pi hF)⟩

section First

variable [MeasurableSpace (infiniteAdelicUnitaryGroup E s)]
  [BorelSpace (infiniteAdelicUnitaryGroup E s)]
  [MeasurableSpace (unitaryGroupOf (diagonal fun i ↦ ((s i : ℤ) : ℂ)))]
  [BorelSpace (unitaryGroupOf (diagonal fun i ↦ ((s i : ℤ) : ℂ)))]
  {μ : InfinitePlace E → Measure (unitaryGroupOf (diagonal fun i ↦ ((s i : ℤ) : ℂ)))}
  [∀ w, SigmaFinite (μ w)] {ν : Measure (infiniteAdelicUnitaryGroup E s)}

variable {Φ γ γ'} in
/-- **Averaging the real action of the first group over a place kernel**: let `ν` be carried to the
product measure `∏_w μ_w` by `Φ.placeEquiv s`, and `k_w` functions with
`g ↦ k_w(g) ω_w(g, 1) v_w` integrable for `μ_w`. Then
`∫ (∏_w k_w(x_w)) ω_∞(x, 1)(⊗_w v_w) dν(x) = ⊗_w ∫ k_w(g) ω_w(g, 1) v_w dμ_w(g)`, where `x_w` is the
component of `x` read through `Φ_w` and `ω_w` the determinant-twisted Weil action at `w`. -/
theorem integrable_and_integral_prod_smul_realPairWeil_mk_one_piTensor
    (hν : MeasurePreserving (Φ.placeEquiv s) ν (Measure.pi μ))
    {k : InfinitePlace E → unitaryGroupOf (diagonal fun i ↦ ((s i : ℤ) : ℂ)) → ℂ}
    {v : InfinitePlace E → FockSpace (pairSigns s' s)}
    (hint : ∀ w, Integrable
      (fun g ↦ k w g • pairWeil s' s (γ w) (-γ' w) (1, signMatrixEquiv s g) (v w)) (μ w)) :
    Integrable (fun x ↦ (∏ w, k w (Φ.unitaryAt w s x)) •
        realPairWeil Φ s s' γ γ' (x, 1) (piTensor _ _ v)) ν ∧
      ∫ x, (∏ w, k w (Φ.unitaryAt w s x)) • realPairWeil Φ s s' γ γ' (x, 1) (piTensor _ _ v) ∂ν =
        piTensor _ _ fun w ↦
          ∫ g, k w g • pairWeil s' s (γ w) (-γ' w) (1, signMatrixEquiv s g) (v w) ∂μ w := by
  have heq : (fun x ↦ (∏ w, k w (Φ.unitaryAt w s x)) •
      realPairWeil Φ s s' γ γ' (x, 1) (piTensor _ _ v)) = fun x ↦ piTensor _ _ fun w ↦
        k w (Φ.unitaryAt w s x) • pairWeil s' s (γ w) (-γ' w)
          (1, signMatrixEquiv s (Φ.unitaryAt w s x)) (v w) := by
    funext x
    simp [fockUnitaryAt_eq_signMatrixEquiv, ContinuousMultilinearMap.map_smul_univ]
  rw [heq]
  exact integrable_and_integral_piTensor_unitaryAt Φ hν (F := fun w g ↦
    k w g • pairWeil s' s (γ w) (-γ' w) (1, signMatrixEquiv s g) (v w)) hint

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
the product measure `∏_w μ′_w` by `Φ.placeEquiv s′`, and `k_w` functions with
`g ↦ k_w(g) ω_w(1, g) v_w` integrable for `μ′_w`. Then
`∫ (∏_w k_w(y_w)) ω_∞(1, y)(⊗_w v_w) dν′(y) = ⊗_w ∫ k_w(g) ω_w(1, g) v_w dμ′_w(g)`. -/
theorem integrable_and_integral_prod_smul_realPairWeil_one_mk_piTensor
    (hν : MeasurePreserving (Φ.placeEquiv s') ν' (Measure.pi μ'))
    {k : InfinitePlace E → unitaryGroupOf (diagonal fun i ↦ ((s' i : ℤ) : ℂ)) → ℂ}
    {v : InfinitePlace E → FockSpace (pairSigns s' s)}
    (hint : ∀ w, Integrable
      (fun g ↦ k w g • pairWeil s' s (γ w) (-γ' w) (signMatrixEquiv s' g, 1) (v w)) (μ' w)) :
    Integrable (fun y ↦ (∏ w, k w (Φ.unitaryAt w s' y)) •
        realPairWeil Φ s s' γ γ' (1, y) (piTensor _ _ v)) ν' ∧
      ∫ y, (∏ w, k w (Φ.unitaryAt w s' y)) • realPairWeil Φ s s' γ γ' (1, y) (piTensor _ _ v) ∂ν' =
        piTensor _ _ fun w ↦
          ∫ g, k w g • pairWeil s' s (γ w) (-γ' w) (signMatrixEquiv s' g, 1) (v w) ∂μ' w := by
  have heq : (fun y ↦ (∏ w, k w (Φ.unitaryAt w s' y)) •
      realPairWeil Φ s s' γ γ' (1, y) (piTensor _ _ v)) = fun y ↦ piTensor _ _ fun w ↦
        k w (Φ.unitaryAt w s' y) • pairWeil s' s (γ w) (-γ' w)
          (signMatrixEquiv s' (Φ.unitaryAt w s' y), 1) (v w) := by
    funext y
    simp [fockUnitaryAt_eq_signMatrixEquiv, ContinuousMultilinearMap.map_smul_univ]
  rw [heq]
  exact integrable_and_integral_piTensor_unitaryAt Φ hν (F := fun w g ↦
    k w g • pairWeil s' s (γ w) (-γ' w) (signMatrixEquiv s' g, 1) (v w)) hint

end Second

end TauCeti
