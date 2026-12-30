/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.SetTheory.ZFC.VonNeumann
public import TauCeti.ModelTheory.SetTheory.ZFSet
import TauCeti.ModelTheory.SetTheory.Class.Axioms
import TauCeti.SetTheory.ZFC.VonNeumann

/-!
# Levels of the cumulative hierarchy as models of set-theoretic axioms

If a level `V_ β` of the cumulative hierarchy satisfies the Axiom of Infinity, then it contains `ω`,
so `ω < β`. If a nonzero level `V_ β` satisfies the Axiom of Pairing, then it is closed under
singletons, so `β` is a limit ordinal.

## Main declarations

* `ZFSet.omega0_lt_of_vonNeumann_realize_infinity`: if `V_ β ⊨ set.infinity`, then `ω < β`.
* `ZFSet.isSuccLimit_of_vonNeumann_realize_pairing`: if `β ≠ 0` and `V_ β ⊨ set.pairing`, then
  `β` is a limit ordinal.
-/

public section

universe u

open Order Ordinal FirstOrder Language

namespace ZFSet

/-- If a level `V_ β` satisfies the Axiom of Infinity, then `ω < β`. -/
theorem omega0_lt_of_vonNeumann_realize_infinity {β : Ordinal.{u}} (h : (V_ β) ⊨ set.infinity) :
    ω < β :=
  omega_mem_vonNeumann_iff.1 <| SetLike.mem_coe.1 <|
    (ZFClass.isTransitive_coe.2 (isTransitive_vonNeumann β)).omega_mem_of_infinity
      (fun _ ↦ ZFClass.realize_separation_of_forall_subset_mem fun _ hx _ hy ↦
        SetLike.mem_coe.2 (mem_vonNeumann_of_subset hy (SetLike.mem_coe.1 hx)))
      (((V_ β).realize_sentence_coe_iff set.infinity).2 h)

/-- If a nonzero level `V_ β` satisfies the Axiom of Pairing, then `β` is a limit ordinal. -/
theorem isSuccLimit_of_vonNeumann_realize_pairing {β : Ordinal.{u}} (hβ : β ≠ 0)
    (h : (V_ β) ⊨ set.pairing) : IsSuccLimit β := by
  refine Ordinal.isSuccLimit_iff.2 ⟨hβ,
    isSuccPrelimit_iff_forall_singleton_mem_vonNeumann.2 fun x hx ↦ ?_⟩
  obtain ⟨z, hz, hxz, -⟩ :=
    ZFClass.realize_pairing_iff.1 (((V_ β).realize_sentence_coe_iff set.pairing).2 h)
      x (SetLike.mem_coe.2 hx) x (SetLike.mem_coe.2 hx)
  exact mem_vonNeumann_of_subset (fun t ht ↦ (mem_singleton.1 ht) ▸ hxz) (SetLike.mem_coe.1 hz)

end ZFSet
