/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassGroup.Primary
public import TauCeti.NumberTheory.NumberField.Cyclotomic.ClassGroupAction

/-!
# Cyclotomic action on the primary class module

The action on the p-primary subgroup is the restriction of the covariant action on ideal
classes. The comparison with the tensor action makes the same character computations
available in both models, including when p divides the conductor.

See R. Sharifi, *Iwasawa Theory*, §§1.3 and 2.8.
-/

public noncomputable section

open NumberField
open scoped TensorProduct

namespace TauCeti

open TauCeti.AddCommGroup

variable (p : ℕ) [Fact p.Prime] (m : ℕ) [NeZero m] (K : Type*) [Field K] [NumberField K]
  [IsCyclotomicExtension {m} ℚ K]

/-- The linear action of unit residues on the p-primary class module at conductor `m`. -/
def cyclotomicPrimaryClassAction : (ZMod m)ˣ →* Module.End ℤ_[p] (primaryClassModule p K) where
  toFun a :=
    (cyclotomicClassGroupAction m K a).toAdditive.toAddMonoidHom.primaryComponentLinearMap p
  map_one' := by
    ext x
    simp
  map_mul' a b := by
    ext x
    simp

variable {p m K}

/-- The underlying class transforms by the covariant Galois action. -/
@[simp]
theorem coe_cyclotomicPrimaryClassAction (a : (ZMod m)ˣ) (x : primaryClassModule p K) :
    (cyclotomicPrimaryClassAction p m K a x : Additive (ClassGroup (𝓞 K))) =
      (cyclotomicClassGroupAction m K a).toAdditive x := by
  simp [cyclotomicPrimaryClassAction]

/-- The class tensor equivalence intertwines the two actions at every residue. -/
theorem padicIntTensorEquivPrimaryComponent_cyclotomicClassAction (a : (ZMod m)ˣ)
    (t : ℤ_[p] ⊗[ℤ] Additive (ClassGroup (𝓞 K))) :
    padicIntTensorEquivPrimaryComponent p _ (cyclotomicClassAction ℤ_[p] m K a t) =
      cyclotomicPrimaryClassAction p m K a (padicIntTensorEquivPrimaryComponent p _ t) := by
  rw [cyclotomicClassAction_apply, AddMonoidHom.padicIntTensorEquivPrimaryComponent_baseChange]
  simp [cyclotomicPrimaryClassAction]

end TauCeti
