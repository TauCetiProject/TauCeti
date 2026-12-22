/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.Topology.Spectral.WLocal.Localization
import TauCeti.Topology.Spectral.SpectralMap
import TauCeti.RingTheory.Jacobson.DimensionLEOne
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Data.Set.Card
import Mathlib.RingTheory.KrullDimension.Basic
import Mathlib.RingTheory.Spectrum.Prime.Jacobson
import Mathlib.RingTheory.Spectrum.Prime.Noetherian
import Mathlib.Topology.NoetherianSpace
import Mathlib.Topology.Order.UpperLowerSetTopology
import Mathlib.Topology.WithTopology

/-!
# Examples of w-localization

The Sierpiński space distinguishes the two endpoints of a specialization pair. The spectrum
of the integers shows why the surjective spectral counit cannot replace an open cover.
-/

open Set Topology TopologicalSpace

namespace TauCeti.Examples.WLocal

open WLocalization

/-- The two-point chain has three specialization pairs, but only two components. -/
example : Nat.card (WLocalization Prop) = 3 ∧
    Nat.card (ConnectedComponents (WLocalization Prop)) = 2 := by
  have := spectralSpace_prop
  have hc : Nat.card Prop = 2 := by rw [Nat.card_eq_fintype_card, Fintype.card_prop]
  have he := WithTopology.equiv Prop (constructibleTopology Prop)
  constructor
  · have hs : {p : WithConstructibleTopology Prop × Prop | p.2 ⤳ p.1.ofTopology} =
        {(WithTopology.toTopology _ True, False)}ᶜ := by
      ext ⟨x, y⟩
      simp only [mem_ofPred_eq, IsUpperSet.specializes_iff_le, le_Prop_eq, mem_compl_iff,
        mem_singleton_iff, Prod.mk.injEq, ← (WithTopology.ofTopology_injective _).eq_iff]
      simp
    rw [WLocalization, Nat.card_coe_set_eq, hs, ncard_compl, ncard_singleton, Nat.card_prod,
      Nat.card_congr he, hc]
  · exact (Nat.card_congr (pi0.toEquiv.trans he)).trans hc

/-- The pair `(False, True)` has the same label as the closed diagonal point but maps to the
same base point as the generic diagonal point. -/
example : ∃ p : WLocalization Prop, p.componentLabel.ofTopology = False ∧ p.toBase = True ∧
    p ∉ closedPoints (WLocalization Prop) := by
  have := spectralSpace_prop
  have h : True ⤳ False := IsUpperSet.specializes_iff_le.mpr bot_le
  refine ⟨⟨(WithTopology.toTopology _ False, True), h⟩, ?_⟩
  simp only [WLocalization.mem_closedPoints_iff, componentLabel_mk, toBase_mk,
    WithTopology.ofTopology_toTopology]
  simp

/-- The component labelled by `(2)` is open but its image under the counit is not:
the generic point is a strict generalization of `(2)` in the Jacobson space `Spec ℤ`. -/
example : ¬ IsOpenMap (toBase (X := PrimeSpectrum ℤ)) := by
  have hm := Prime.isMaximal_span_singleton Int.prime_two
  let x : PrimeSpectrum ℤ := ⟨_, hm.isPrime⟩
  refine not_isOpenMap_toBase ((PrimeSpectrum.isClosed_singleton_iff_isMaximal x).mpr hm)
    (NoetherianSpace.isCompact _) ((PrimeSpectrum.le_iff_specializes ⊥ x).mp bot_le) ?_
  intro h
  have he : (⊥ : Ideal ℤ) = Ideal.span {(2 : ℤ)} := congrArg PrimeSpectrum.asIdeal h
  exact Int.prime_two.ne_zero (Ideal.span_singleton_eq_bot.mp he.symm)

end TauCeti.Examples.WLocal
