/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Ergodic.IsomorphicModNull
public import TauCeti.Dynamics.Ergodic.MixingOfOrder

/-!
# Mixing passes to factors

Let `π` be a factor map from `T` on `(X, μ)` to `S` on `(Y, ν)`. If `T` is quasi-measure-preserving
and `S` is measurable, then `π` pulls back the correlations of `S` to correlations of `T`:
`ν.real (⋂ i, S^[n_i] ⁻¹' A_i) = μ.real (⋂ i, T^[n_i] ⁻¹' π ⁻¹' A_i)`
for countably many measurable sets `A_i`
(`TauCeti.IsFactorMap.measureReal_iInter_preimage_iterate`). So mixing of every order passes to
factors whose transformation `S` is measurable (`TauCeti.IsFactorMap.isMixingOfOrder`), in
particular strong mixing (`TauCeti.IsFactorMap.mixingAlong_iterateMulAct`), and mixing of every
order is invariant under isomorphism mod 0 of measurable transformations
(`TauCeti.IsIsomorphicModNull.isMixingOfOrder_iff`).
-/

public section

open MeasureTheory Filter Set

namespace TauCeti

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y}
  {π : X → Y} {T : X → X} {S : Y → Y}

namespace IsFactorMap

/-- **Correlations pull back along factor maps.** For a factor map from a quasi-measure-preserving
`T` to a measurable `S` and countably many measurable sets `A i`, the real-valued measure
`ν.real` of `⋂ i, S^[n i] ⁻¹' A i` is the real-valued measure `μ.real` of
`⋂ i, T^[n i] ⁻¹' π ⁻¹' A i`. -/
theorem measureReal_iInter_preimage_iterate (h : IsFactorMap π T S μ ν)
    (hT : QuasiMeasurePreserving T μ μ) (hS : Measurable S) {ι : Type*} [Countable ι]
    (n : ι → ℕ) {A : ι → Set Y} (hA : ∀ i, MeasurableSet (A i)) :
    ν.real (⋂ i, S^[n i] ⁻¹' A i) = μ.real (⋂ i, T^[n i] ⁻¹' (π ⁻¹' A i)) := by
  rw [← h.measurePreserving.measureReal_preimage
    (MeasurableSet.iInter fun i ↦ hS.iterate _ (hA i)).nullMeasurableSet]
  refine measureReal_congr ?_
  filter_upwards [ae_all_iff.2 fun i ↦ h.comp_iterate_ae_eq hT (n i)] with x hx
  simp only [preimage_iInter, mem_iInter, mem_preimage]
  refine forall_congr' fun i ↦ ?_
  have hxi := hx i
  simp only [Function.comp_apply] at hxi
  rw [hxi]

/-- **Mixing of every order passes to factors.** A factor `S` of a system mixing of order `k` is
mixing of order `k`, provided `S` is measurable. -/
theorem isMixingOfOrder (h : IsFactorMap π T S μ ν) {k : ℕ} (hT : IsMixingOfOrder T μ k)
    (hS : Measurable S) : IsMixingOfOrder S ν k := by
  refine ⟨h.measurePreserving_target hT.toMeasurePreserving hS, fun A hA ↦ ?_⟩
  have hπ := h.measurePreserving
  have hprod : ∏ i, ν.real (A i) = ∏ i, μ.real (π ⁻¹' A i) :=
    Finset.prod_congr rfl fun i _ ↦ (hπ.measureReal_preimage (hA i).nullMeasurableSet).symm
  rw [hprod]
  refine (hT.tendsto_measureReal_iInter fun i ↦ hπ.measurable (hA i)).congr fun g ↦ ?_
  exact (h.measureReal_iInter_preimage_iterate hT.toMeasurePreserving.quasiMeasurePreserving hS
    (fun i ↦ Fin.partialSum g i) hA).symm

/-- **Strong mixing passes to factors.** A factor `S` of a strongly mixing measure-preserving
map is strongly mixing, provided `S` is measurable. -/
theorem mixingAlong_iterateMulAct (h : IsFactorMap π T S μ ν) (hT : MeasurePreserving T μ μ)
    (hS : Measurable S) (hmix : MixingAlong (IterateMulAct T) X μ (map IterateMulAct.mk atTop)) :
    MixingAlong (IterateMulAct S) Y ν (map IterateMulAct.mk atTop) :=
  (isMixingOfOrder_one_iff.1 (h.isMixingOfOrder (isMixingOfOrder_one_iff.2 ⟨hT, hmix⟩) hS)).2

end IsFactorMap

/-- **Mixing of every order is invariant under isomorphism mod 0** of measurable systems. -/
theorem IsIsomorphicModNull.isMixingOfOrder_iff (h : IsIsomorphicModNull T μ S ν)
    (hTm : Measurable T) (hSm : Measurable S) {k : ℕ} :
    IsMixingOfOrder T μ k ↔ IsMixingOfOrder S ν k := by
  obtain ⟨e⟩ := isIsomorphicModNull_iff_nonempty.1 h
  exact ⟨fun hT ↦ e.isFactorMap.isMixingOfOrder hT hSm,
    fun hS ↦ e.isFactorMap_invFun.isMixingOfOrder hS hTm⟩

end TauCeti
