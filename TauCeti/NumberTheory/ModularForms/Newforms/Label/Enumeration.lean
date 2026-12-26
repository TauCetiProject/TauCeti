/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.Newforms.Label.Orbit
import Mathlib.Order.Fin.Basic
import Mathlib.Order.Preorder.Finite

/-!
# Certifying a sorted enumeration of newform orbits

For a fixed label prefix (level, weight and character orbit), the dimension of the newspace
and a list of representatives in strictly increasing trace-vector order suffice to verify the
orbit part of each label. The list length need not be known to equal the orbit count.
-/

public section

namespace TauCeti.NewformLabelPrefix

open HeckeRing.GL2 Module

variable {N : ℕ} [NeZero N] {k : ℤ} {p : NewformLabelPrefix}

/-- If trace vectors increase strictly and the degrees sum to the dimension, the list
has exactly one entry per orbit and its zero-based positions are the orbit indices. -/
theorem eq_card_traceVectors_and_orbitIndex_eq_of_strictMono_traceVector
    {m : ℕ} (f : Fin m → p.newforms N k)
    (hs : StrictMono fun i ↦ (f i : Newform N k).traceVector)
    (hd : ∑ i, finrank ℚ (CoefficientField (f i : Newform N k)) = finrank ℂ (p.newspace N k)) :
    m = (p.traceVectors N k).card ∧ ∀ i, (f i : Newform N k).orbitIndex = i.val := by
  let q : Fin m → MulAction.orbitRel.Quotient (ℂ ≃ₐ[ℚ] ℂ) (p.newforms N k) :=
    fun i ↦ ⟦f i⟧
  let v := p.orbitIndexEquiv N k ∘ q
  have hv (i) : (v i).val = (f i : Newform N k).orbitIndex := orbitIndexEquiv_mk (f i)
  have hmono : StrictMono v := by
    intro i j hij
    rw [← Fin.val_fin_lt, hv, hv]
    exact (Newform.orbitIndex_lt_orbitIndex_iff
      ((mem_newforms.mp (f i).property).trans (mem_newforms.mp (f j).property).symm)).mpr (hs hij)
  have hq : Function.Injective q := hmono.injective.of_comp
  have hb : Function.Bijective v :=
    (p.orbitIndexEquiv N k).bijective.comp ((bijective_mk_iff_sum_finrank_eq f hq).mpr hd)
  have hm : m = (p.traceVectors N k).card := by
    simpa using Fintype.card_of_bijective hb
  refine ⟨hm, fun i ↦ ?_⟩
  rw [← hv]
  have hfix : Fin.cast hm.symm (v i) = i := ((Fin.cast_strictMono hm.symm).comp hmono).apply_eq
  exact congrArg Fin.val hfix

end TauCeti.NewformLabelPrefix
