/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.SetTheory.ZFC.VonNeumann
public import TauCeti.ModelTheory.SetTheory.ZFSet
import TauCeti.ModelTheory.SetTheory.Rank
import TauCeti.SetTheory.ZFC.VonNeumann

/-!
# Levels of the cumulative hierarchy as models of ZF

If a level `V_ β` of the cumulative hierarchy is a model of ZF, then it contains `ω` and is closed
under singletons, so `β` is a limit ordinal above `ω`.

## Main declarations

* `ZFSet.omega0_lt_of_vonNeumann_model_zf`: if `V_ β ⊨ Theory.zf`, then `ω < β`.
* `ZFSet.isSuccLimit_of_vonNeumann_model_zf`: if `V_ β ⊨ Theory.zf`, then `β` is a limit ordinal.
-/

public section

universe u

open Order Ordinal FirstOrder Language

namespace ZFSet

/-- If a level `V_ β` is a model of ZF, then `ω < β`. -/
theorem omega0_lt_of_vonNeumann_model_zf {β : Ordinal.{u}} [(V_ β) ⊨ Theory.zf] : ω < β :=
  omega_mem_vonNeumann_iff.1 (isTransitive_vonNeumann β).omega_mem

/-- If a level `V_ β` is a model of ZF, then `β` is a limit ordinal. -/
theorem isSuccLimit_of_vonNeumann_model_zf {β : Ordinal.{u}} [(V_ β) ⊨ Theory.zf] :
    IsSuccLimit β :=
  ⟨not_isMin_iff.2 ⟨0, Ordinal.omega0_pos.trans omega0_lt_of_vonNeumann_model_zf⟩,
    isSuccPrelimit_iff_forall_singleton_mem_vonNeumann.2 fun _ hx ↦
      (isTransitive_vonNeumann β).singleton_mem hx⟩

end ZFSet
