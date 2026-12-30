/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.L2Space
public import TauCeti.Analysis.InnerProductSpace.LinearIsometry.SpectralMeasure
public import TauCeti.Dynamics.Ergodic.Action.Mixing
public import TauCeti.Dynamics.Ergodic.ConullFlow.Basic
public import TauCeti.Dynamics.Ergodic.MeasureEntropy.Basic
public import TauCeti.Dynamics.Ergodic.MixingOfOrder
import TauCeti.Dynamics.Ergodic.Action.ZeroMeasure
import TauCeti.Dynamics.Ergodic.Factor.Mixing
import TauCeti.Dynamics.Ergodic.Factor.WeakMixing
import TauCeti.Dynamics.Ergodic.MeasureEntropy.Factor
import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreserving.Equiv

/-!
# Independence of the conull carrier

The ergodic theory of a flow defined almost everywhere does not depend on the conull set on which it
is defined, nor on changes on null sets. Two instances of this are proved here.

* The time-`t` map of a conull flow `Φ` with nonempty carrier, extended by the identity, is
  isomorphic mod 0 to the time-`t` map on the carrier
  (`TauCeti.ConullFlow.isIsomorphicModNull_vadd_timeMap`). The carrier is nonempty whenever `μ ≠ 0`.
  For every `μ`, the two maps are ergodic together, are mixing together and have the same entropy;
  for s-finite `μ` they are also weakly mixing together.
* Let `Φ` and `Ψ` be conull flows on `(X, μ)` whose time-`t` maps agree almost everywhere; the
  exceptional set may depend on `t`. For instance `Ψ` may be the restriction of `Φ` to an invariant
  conull set (`TauCeti.ConullFlow.timeMap_restrict_ae_eq`). Then the time-`t` maps of `Φ` and `Ψ`
  are ergodic together, are mixing together, and have the same entropy, eigenfunctions, Koopman
  operators and spectral measures; for s-finite `μ` they are also weakly mixing together. If the
  maps agree almost everywhere for every `t`, then the flows on the two carriers are ergodic
  together (`TauCeti.ConullFlow.ergodicVAdd_carrier_iff_of_forall_ae_eq`), and they are isomorphic
  mod 0 if both carriers are nonempty
  (`TauCeti.ConullFlow.isIsomorphicModNullVAdd_carrier_of_forall_ae_eq`).

## Main results

* `TauCeti.ConullFlow.isIsomorphicModNull_vadd_timeMap`,
  `TauCeti.ConullFlow.ergodic_vadd_iff_ergodic_timeMap`,
  `TauCeti.ConullFlow.isMixingOfOrder_vadd_iff_isMixingOfOrder_timeMap`,
  `TauCeti.ConullFlow.weakMixingSMul_vadd_iff_weakMixingSMul_timeMap`,
  `TauCeti.ConullFlow.measureEntropy_vadd_eq_measureEntropy_timeMap`: comparison of a time-`t` map
  on the carrier with its extension.
* `TauCeti.ConullFlow.ergodic_timeMap_congr`, `TauCeti.ConullFlow.isMixingOfOrder_timeMap_congr`,
  `TauCeti.ConullFlow.weakMixingSMul_timeMap_congr`,
  `TauCeti.ConullFlow.measureEntropy_timeMap_congr`, `TauCeti.ConullFlow.comp_timeMap_ae_eq_congr`,
  `TauCeti.ConullFlow.compMeasurePreservingₗᵢ_timeMap_congr`,
  `TauCeti.ConullFlow.spectralMeasure_timeMap_congr`: comparison of two conull flows.
-/

public section

open MeasureTheory Set Function
open scoped ENNReal

namespace TauCeti

namespace ConullFlow

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} (Φ Ψ : ConullFlow μ) {t : ℝ}

/-! ### The carrier and the extension -/

/-- The time-`t` map on a nonempty carrier of a conull flow is isomorphic mod 0 to its extension by
the identity. -/
theorem isIsomorphicModNull_vadd_timeMap [Nonempty Φ.carrier] (t : ℝ) :
    IsIsomorphicModNull (t +ᵥ · : Φ.carrier → Φ.carrier) (μ.comap (↑)) (Φ.timeMap t) μ := by
  let := Φ.toAddAction
  have h := Φ.isIsomorphicModNullVAdd_toAddAction.toIsIsomorphicModNull t
    (.inl (measurePreserving_vadd t _).quasiMeasurePreserving)
  simpa only [toAddAction_vadd] using h

/-- The time-`t` map on the carrier of a conull flow is ergodic exactly when its extension by the
identity is. -/
theorem ergodic_vadd_iff_ergodic_timeMap (t : ℝ) :
    Ergodic (t +ᵥ · : Φ.carrier → Φ.carrier) (μ.comap (↑)) ↔ Ergodic (Φ.timeMap t) μ := by
  have hmem (x : X) : Φ.timeEquiv t x ∈ Φ.carrier ↔ x ∈ Φ.carrier := by
    rw [coe_timeEquiv, timeMap_mem_carrier_iff]
  have hE : ⇑((Φ.timeEquiv t).subtypePerm hmem) = (t +ᵥ · : Φ.carrier → Φ.carrier) := by
    ext x
    rw [MeasurableEquiv.coe_subtypePerm_apply, coe_timeEquiv, timeMap_coe]
  rw [← hE, ← coe_timeEquiv]
  exact (Φ.timeEquiv t).ergodic_subtypePerm_iff Φ.measurableSet_carrier Φ.ae_mem_carrier hmem

/-- The time-`t` map on the carrier of a conull flow is mixing of order `k` exactly when its
extension by the identity is. -/
theorem isMixingOfOrder_vadd_iff_isMixingOfOrder_timeMap (t : ℝ) {k : ℕ} :
    IsMixingOfOrder (t +ᵥ · : Φ.carrier → Φ.carrier) (μ.comap (↑)) k ↔
      IsMixingOfOrder (Φ.timeMap t) μ k := by
  rcases eq_zero_or_neZero μ with rfl | _
  · rw [Measure.comap_zero]
    exact iff_of_true (.zero_measure (measurable_const_vadd t) k)
      (.zero_measure (Φ.measurable_timeMap t) k)
  · exact (Φ.isIsomorphicModNull_vadd_timeMap t).isMixingOfOrder_iff (measurable_const_vadd t)
      (Φ.measurable_timeMap t)

/-- For s-finite `μ`, the time-`t` map on the carrier of a conull flow is weakly mixing exactly when
its extension by the identity is. -/
theorem weakMixingSMul_vadd_iff_weakMixingSMul_timeMap [SFinite μ] (t : ℝ) :
    WeakMixingSMul (IterateMulAct (t +ᵥ · : Φ.carrier → Φ.carrier)) Φ.carrier (μ.comap (↑)) ↔
      WeakMixingSMul (IterateMulAct (Φ.timeMap t)) X μ := by
  rcases eq_zero_or_neZero μ with rfl | _
  · rw [Measure.comap_zero, weakMixingSMul_iff, weakMixingSMul_iff, Measure.prod_zero,
      Measure.prod_zero]
    exact iff_of_true (.zero_measure _ _) (.zero_measure _ _)
  · exact (Φ.isIsomorphicModNull_vadd_timeMap t).weakMixingSMul_iterateMulAct_iff
      (measurable_const_vadd t) (Φ.measurable_timeMap t)

/-- The time-`t` map on the carrier of a conull flow has the same entropy as its extension by the
identity. -/
theorem measureEntropy_vadd_eq_measureEntropy_timeMap (t : ℝ) :
    measureEntropy (μ.comap ((↑) : Φ.carrier → X)) (t +ᵥ ·) = measureEntropy μ (Φ.timeMap t) := by
  rcases eq_zero_or_neZero μ with rfl | _
  · rw [Measure.comap_zero, measureEntropy_zero_measure, measureEntropy_zero_measure]
  · exact (Φ.isIsomorphicModNull_vadd_timeMap t).measureEntropy_eq (measurePreserving_vadd t _)
      (Φ.measurable_timeMap t)

/-- An equation `f ∘ Φ_t = g` almost everywhere, for instance the eigenfunction equation
`f ∘ Φ_t = exp (2πiαt) • f`, holds on the carrier exactly when it holds for the extended map. -/
theorem comp_vadd_ae_eq_iff {E : Type*} {f g : X → E} (t : ℝ) :
    (fun x : Φ.carrier ↦ f (t +ᵥ x : Φ.carrier)) =ᵐ[μ.comap (↑)] (fun x ↦ g x) ↔
      f ∘ Φ.timeMap t =ᵐ[μ] g := by
  have h := ae_restrict_iff_subtype (μ := μ) Φ.measurableSet_carrier
    (p := fun x ↦ f (Φ.timeMap t x) = g x)
  rw [Measure.restrict_eq_self_of_ae_mem Φ.ae_mem_carrier] at h
  simp only [timeMap_coe] at h
  exact h.symm

/-! ### Two conull flows that agree almost everywhere -/

variable {Φ Ψ} (h : Φ.timeMap t =ᵐ[μ] Ψ.timeMap t)

include h

/-- If the time-`t` maps of two conull flows agree almost everywhere, then they are isomorphic
mod 0. -/
theorem isIsomorphicModNull_timeMap_of_ae_eq :
    IsIsomorphicModNull (Φ.timeMap t) μ (Ψ.timeMap t) μ :=
  .of_ae_eq (Φ.measurePreserving_timeMap t).quasiMeasurePreserving h

/-- Ergodicity of the time-`t` map does not depend on the carrier or on changes on null sets. -/
theorem ergodic_timeMap_congr : Ergodic (Φ.timeMap t) μ ↔ Ergodic (Ψ.timeMap t) μ :=
  (isIsomorphicModNull_timeMap_of_ae_eq h).ergodic_iff (Φ.measurable_timeMap t)
    (Ψ.measurable_timeMap t)

/-- Mixing of order `k` of the time-`t` map does not depend on the carrier or on changes on null
sets. -/
theorem isMixingOfOrder_timeMap_congr {k : ℕ} :
    IsMixingOfOrder (Φ.timeMap t) μ k ↔ IsMixingOfOrder (Ψ.timeMap t) μ k :=
  (isIsomorphicModNull_timeMap_of_ae_eq h).isMixingOfOrder_iff (Φ.measurable_timeMap t)
    (Ψ.measurable_timeMap t)

/-- For s-finite `μ`, weak mixing of the time-`t` map does not depend on the carrier or on changes
on null sets. -/
theorem weakMixingSMul_timeMap_congr [SFinite μ] :
    WeakMixingSMul (IterateMulAct (Φ.timeMap t)) X μ ↔
      WeakMixingSMul (IterateMulAct (Ψ.timeMap t)) X μ :=
  (isIsomorphicModNull_timeMap_of_ae_eq h).weakMixingSMul_iterateMulAct_iff (Φ.measurable_timeMap t)
    (Ψ.measurable_timeMap t)

/-- The entropy of the time-`t` map does not depend on the carrier or on changes on null sets. -/
theorem measureEntropy_timeMap_congr :
    measureEntropy μ (Φ.timeMap t) = measureEntropy μ (Ψ.timeMap t) :=
  (isIsomorphicModNull_timeMap_of_ae_eq h).measureEntropy_eq (Φ.measurePreserving_timeMap t)
    (Ψ.measurable_timeMap t)

/-- An equation `f ∘ Φ_t = g` almost everywhere, for instance the eigenfunction equation
`f ∘ Φ_t = exp (2πiαt) • f`, does not depend on the carrier or on changes of the flow and of the
functions on null sets. -/
theorem comp_timeMap_ae_eq_congr {E : Type*} {f f' g g' : X → E} (hf : f =ᵐ[μ] f')
    (hg : g =ᵐ[μ] g') : f ∘ Φ.timeMap t =ᵐ[μ] g ↔ f' ∘ Ψ.timeMap t =ᵐ[μ] g' := by
  have hf' : f ∘ Φ.timeMap t =ᵐ[μ] f' ∘ Ψ.timeMap t :=
    ((Φ.measurePreserving_timeMap t).quasiMeasurePreserving.ae_eq_comp hf).trans (h.fun_comp f')
  exact hf'.congr_left.trans hg.congr_right

/-- The Koopman operator `f ↦ f ∘ Φ_t` on `Lᵖ(μ)` does not depend on the carrier or on changes on
null sets. -/
theorem compMeasurePreservingₗᵢ_timeMap_congr (𝕜 : Type*) {E : Type*} [NormedAddCommGroup E]
    [NormedRing 𝕜] [Module 𝕜 E] [IsBoundedSMul 𝕜 E] {p : ℝ≥0∞} [Fact (1 ≤ p)] :
    (Lp.compMeasurePreservingₗᵢ 𝕜 (Φ.timeMap t) (Φ.measurePreserving_timeMap t) :
        Lp E p μ →ₗᵢ[𝕜] Lp E p μ) =
      Lp.compMeasurePreservingₗᵢ 𝕜 (Ψ.timeMap t) (Ψ.measurePreserving_timeMap t) :=
  Lp.compMeasurePreservingₗᵢ_congr 𝕜 _ _ h

/-- The spectral measure of `f ∈ L²(μ)` for the Koopman operator of the time-`t` map does not
depend on the carrier or on changes on null sets. -/
theorem spectralMeasure_timeMap_congr (f : Lp ℂ 2 μ) :
    (Lp.compMeasurePreservingₗᵢ ℂ (Φ.timeMap t) (Φ.measurePreserving_timeMap t)).spectralMeasure f =
      (Lp.compMeasurePreservingₗᵢ ℂ (Ψ.timeMap t)
        (Ψ.measurePreserving_timeMap t)).spectralMeasure f := by
  rw [compMeasurePreservingₗᵢ_timeMap_congr h ℂ]

omit h

/-- If the time-`t` maps of two conull flows agree almost everywhere for every `t`, the exceptional
set depending on `t`, and both carriers are nonempty, then the flows on the two carriers are
isomorphic mod 0. -/
theorem isIsomorphicModNullVAdd_carrier_of_forall_ae_eq [Nonempty Φ.carrier]
    [Nonempty Ψ.carrier] (h : ∀ t, Φ.timeMap t =ᵐ[μ] Ψ.timeMap t) :
    IsIsomorphicModNullVAdd ℝ (μ.comap ((↑) : Φ.carrier → X))
      (μ.comap ((↑) : Ψ.carrier → X)) := by
  -- The inclusion of the carrier of `Φ` is also an isomorphism mod 0 to the extension of `Ψ`.
  obtain ⟨⟨hf, hft⟩, ⟨hg, hgt⟩, hl, hr⟩ := Φ.isIsomorphismModNullVAdd_subtypeVal
  simp only [toAddAction_vadd] at hft hgt
  let := Ψ.toAddAction
  have hΨ (t : ℝ) : Φ.timeMap t =ᵐ[μ] (t +ᵥ ·) := by
    simpa only [toAddAction_vadd] using h t
  have hΦΨ : IsIsomorphismModNullVAdd ℝ ((↑) : Φ.carrier → X)
      (MeasurableEmbedding.subtypeVal Φ.measurableSet_carrier).invFun (μ.comap (↑)) μ :=
    ⟨⟨hf, fun t ↦ (hft t).trans (hf.quasiMeasurePreserving.ae_eq_comp (hΨ t))⟩,
      ⟨hg, fun t ↦ ((hΨ t).symm.fun_comp _).trans (hgt t)⟩, hl, hr⟩
  exact hΦΨ.isIsomorphicModNullVAdd.trans Ψ.isIsomorphicModNullVAdd_toAddAction.symm

/-- Ergodicity of a flow defined almost everywhere does not depend on the carrier or on changes on
null sets. -/
theorem ergodicVAdd_carrier_iff_of_forall_ae_eq
    (h : ∀ t, Φ.timeMap t =ᵐ[μ] Ψ.timeMap t) :
    ErgodicVAdd ℝ Φ.carrier (μ.comap (↑)) ↔ ErgodicVAdd ℝ Ψ.carrier (μ.comap (↑)) := by
  rcases eq_zero_or_neZero μ with rfl | _
  · rw [Measure.comap_zero, Measure.comap_zero]
    exact iff_of_true (.zero_measure _ _) (.zero_measure _ _)
  · exact (isIsomorphicModNullVAdd_carrier_of_forall_ae_eq h).ergodicVAdd_iff

end ConullFlow

end TauCeti
