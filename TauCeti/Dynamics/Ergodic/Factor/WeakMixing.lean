/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Ergodic.IsomorphicModNull
public import TauCeti.Dynamics.Ergodic.Action.Mixing

/-!
# Weak mixing of maps passes to factors

A map `T` is weakly mixing when the action of its iterates `IterateMulAct T` is weakly mixing,
that is, when the diagonal action on `(X × X, μ × μ)` is ergodic. For measurable `T` this is
ergodicity of the single map `Prod.map T T` (`TauCeti.weakMixingSMul_iterateMulAct_iff`). A
factor map `π` from `T` to `S` gives the factor map `Prod.map π π` from `Prod.map T T` to
`Prod.map S S`, so weak mixing passes to factors whose map is measurable
(`TauCeti.IsFactorMap.weakMixingSMul_iterateMulAct`) and is invariant under isomorphism mod 0
(`TauCeti.IsIsomorphicModNull.weakMixingSMul_iterateMulAct_iff`).
-/

public section

open MeasureTheory Filter Set

namespace TauCeti

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y}
  {π : X → Y} {T : X → X} {S : Y → Y}

/-- The diagonal action of the iterates of `T` on `X × X` is ergodic exactly when the action of
the iterates of `Prod.map T T` is: both act by the maps `Prod.map T^[n] T^[n]`. -/
private theorem ergodicSMul_iterateMulAct_prod_iff {ρ : Measure (X × X)} :
    ErgodicSMul (IterateMulAct T) (X × X) ρ ↔
      ErgodicSMul (IterateMulAct (Prod.map T T)) (X × X) ρ := by
  have h (n : ℕ) : ((IterateMulAct.mk n : IterateMulAct T) • · : X × X → X × X) =
      ((IterateMulAct.mk n : IterateMulAct (Prod.map T T)) • ·) := by
    funext p
    ext <;> simp [Prod.map_iterate, Prod.smul_fst, Prod.smul_snd]
  constructor
  · intro hE
    have : SMulInvariantMeasure (IterateMulAct (Prod.map T T)) (X × X) ρ :=
      ⟨fun c s hs ↦ by cases c with | mk n => rw [← h n]; exact hE.measure_preimage_smul _ hs⟩
    exact ⟨fun {s} hs hinv ↦ hE.aeconst_of_forall_preimage_smul_ae_eq hs fun c ↦ by
      cases c with | mk n => rw [h n]; exact hinv _⟩
  · intro hE
    have : SMulInvariantMeasure (IterateMulAct T) (X × X) ρ :=
      ⟨fun c s hs ↦ by cases c with | mk n => rw [h n]; exact hE.measure_preimage_smul _ hs⟩
    exact ⟨fun {s} hs hinv ↦ hE.aeconst_of_forall_preimage_smul_ae_eq hs fun c ↦ by
      cases c with | mk n => rw [← h n]; exact hinv _⟩

/-- **Weak mixing of a map.** A measurable map is weakly mixing, in the sense that the action of
its iterates is weakly mixing, exactly when `Prod.map T T` is ergodic for `μ × μ`. -/
theorem weakMixingSMul_iterateMulAct_iff (hT : Measurable T) :
    WeakMixingSMul (IterateMulAct T) X μ ↔ Ergodic (Prod.map T T) (μ.prod μ) := by
  rw [weakMixingSMul_iff, ergodicSMul_iterateMulAct_prod_iff,
    ergodicSMul_iterateMulAct (hT.prodMap hT)]

namespace IsFactorMap

/-- A factor map from `T` to `S` gives a factor map `Prod.map π π` from `Prod.map T T` on
`μ × μ` to `Prod.map S S` on `ν × ν`. -/
theorem prodMap [SFinite μ] (h : IsFactorMap π T S μ ν) :
    IsFactorMap (Prod.map π π) (Prod.map T T) (Prod.map S S) (μ.prod μ) (ν.prod ν) := by
  refine ⟨h.measurePreserving.prod h.measurePreserving, ?_⟩
  filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := μ) (ν := μ)).ae h.comp_ae_eq,
    (Measure.quasiMeasurePreserving_snd (μ := μ) (ν := μ)).ae h.comp_ae_eq] with p h₁ h₂
  simp only [Function.comp_apply] at h₁ h₂ ⊢
  exact Prod.ext h₁ h₂

/-- **Weak mixing passes to factors.** A factor of a weakly mixing measurable map, whose map is
measurable, is weakly mixing. -/
theorem weakMixingSMul_iterateMulAct [SFinite μ] (h : IsFactorMap π T S μ ν)
    (hT : Measurable T) (hS : Measurable S) (hw : WeakMixingSMul (IterateMulAct T) X μ) :
    WeakMixingSMul (IterateMulAct S) Y ν := by
  rw [weakMixingSMul_iterateMulAct_iff hT] at hw
  rw [weakMixingSMul_iterateMulAct_iff hS]
  exact h.prodMap.ergodic hw (hS.prodMap hS)

end IsFactorMap

/-- **Weak mixing is invariant under isomorphism mod 0** of measurable systems. -/
theorem IsIsomorphicModNull.weakMixingSMul_iterateMulAct_iff [SFinite μ] [SFinite ν]
    (h : IsIsomorphicModNull T μ S ν) (hTm : Measurable T) (hSm : Measurable S) :
    WeakMixingSMul (IterateMulAct T) X μ ↔ WeakMixingSMul (IterateMulAct S) Y ν := by
  obtain ⟨e⟩ := isIsomorphicModNull_iff_nonempty.1 h
  exact ⟨e.isFactorMap.weakMixingSMul_iterateMulAct hTm hSm,
    e.isFactorMap_invFun.weakMixingSMul_iterateMulAct hSm hTm⟩

end TauCeti
