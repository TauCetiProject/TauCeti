/-
Copyright (c) 2026 Xiangmiao Yin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiangmiao Yin
-/
module

public import TauCeti.NumberTheory.NumberField.Global.Orders.AwayConductor.Basic
import Mathlib.RingTheory.Coprime.Lemmas

/-!
# Ideals above rational integers coprime to the index of an order

Bézout's identity makes an ideal containing `m` coprime to the conductor whenever `m` is
nonzero and coprime to the index. The ideal and the integer may both be composite.
-/

public section

open NumberField Ideal
open scoped NumberField

namespace TauCeti.GlobalNumberFields.NumberFieldOrder

/-- An ideal containing a nonzero rational integer coprime to the index of an order is nonzero
and coprime to the conductor. -/
theorem mem_integralIdealsPrimeTo_conductorModulus_of_natCast_mem
    {K : Type*} [Field K] [NumberField K] (O : NumberFieldOrder K) {m : ℕ}
    (hm : m ≠ 0) (hc : m.Coprime O.index) {q : Ideal (𝓞 K)} (hmq : (m : 𝓞 K) ∈ q) :
    q ∈ integralIdealsPrimeTo O.conductorModulus := by
  obtain ⟨a, b, hab⟩ := hc.cast (R := 𝓞 K)
  refine O.mem_integralIdealsPrimeTo_conductorModulus_iff.mpr ⟨?_, (eq_top_iff_one _).mpr ?_⟩
  · intro hq
    exact Nat.cast_ne_zero.mpr hm (by simpa [hq] using hmq : (m : 𝓞 K) = 0)
  · rw [← hab]
    exact Submodule.mem_sup.mpr ⟨_, q.mul_mem_left a hmq, _,
      O.conductor.mul_mem_left b O.natCast_index_mem_conductor, rfl⟩

end TauCeti.GlobalNumberFields.NumberFieldOrder
