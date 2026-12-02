/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.AddCharacter.FiniteField
import TauCeti.GroupTheory.Coset.Fiber
import TauCeti.RingTheory.Finite.ArtinSchreier

/-!
# Artin–Schreier fibers and the binary additive character

Over a finite field of characteristic two, the fibers of the map `t ↦ t² + t` have size two or
zero according to the absolute trace. The canonical additive character records these sizes as
`1 + ψ(s)`.
-/

public section

namespace TauCeti.FiniteField

variable {F : Type*} [Field F] [Finite F] [CharP F 2]

/-- An Artin–Schreier fiber over a binary field has size one plus the canonical character. -/
theorem natCard_sq_add_self_eq_one_add_stdAddChar (s : F) :
    (Nat.card {t : F // t ^ 2 + t = s} : ℂ) = 1 + stdAddChar F s := by
  classical
  let := ZMod.algebra F 2
  let T : F →+ F := (frobenius F 2).toAddMonoidHom + AddMonoidHom.id F
  have hT (t : F) : T t = t ^ 2 + t := by simp [T, frobenius_def]
  have hk : Nat.card T.ker = 2 := by
    rw [← AddSubgroup.index_range]
    exact index_range_frobenius_two_add_id F
  have hm : s ∈ Set.range T ↔ stdAddChar F s = 1 := by
    rw [stdAddChar_apply_eq_one_iff (p := 2)]
    exact exists_sq_add_self_eq_iff_trace_eq_zero
  simp_rw [← hT]
  rw [T.natCard_fiber_eq_ite, hk]
  by_cases h : s ∈ Set.range T
  · norm_num [h, hm.mp h]
  · have hψ : stdAddChar F s ^ 2 = 1 := by
      rw [pow_two, ← AddChar.map_add_eq_mul, CharTwo.add_self_eq_zero, AddChar.map_zero_eq_one]
    have hn := (sq_eq_one_iff.mp hψ).resolve_left (fun hs ↦ h (hm.mpr hs))
    simp [h, hn]

end TauCeti.FiniteField
