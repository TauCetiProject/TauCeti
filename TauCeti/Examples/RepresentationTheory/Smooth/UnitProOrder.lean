/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.FGContinuous
public import TauCeti.RepresentationTheory.Smooth.UnitProOrder
public import Mathlib.Algebra.DualNumber
public import Mathlib.NumberTheory.Padics.ProperSpace
import TauCeti.NumberTheory.Padics.PadicInt.Basic
import TauCeti.Topology.Algebra.Ring.Compact

/-!
# FG-continuous homomorphisms and invertible pro-order

If the pro-order of a group `P` is a unit of `ℤ_p`, every FG-continuous homomorphism from `P`
to a `ℤ_p`-algebra has open kernel. The hypothesis on the pro-order cannot be omitted: the
homomorphism `x ↦ 1 + x ε` from the additive group `ℤ_p` to the dual numbers `ℤ_p[ε]` is
FG-continuous and injective, and the trivial subgroup of `ℤ_p` is not open.
-/

public section

namespace TauCeti

variable (p : ℕ) [Fact p.Prime]

example {P A : Type*} [Group P] [TopologicalSpace P] [Ring A] [Algebra ℤ_[p] A]
    (hP : HasUnitProOrder ℤ_[p] P) {φ : P →* A} (hφ : FGContinuous ℤ_[p] φ) :
    IsOpen (φ.ker : Set P) :=
  φ.isOpen_ker_of_fgContinuous (IsLocalRing.isAdic_maximalIdeal ℤ_[p])
    (IsLocalRing.ringJacobson_eq_maximalIdeal _).ge hP hφ

example : ∃ φ : Multiplicative ℤ_[p] →* DualNumber ℤ_[p],
    FGContinuous ℤ_[p] φ ∧ ¬ IsOpen (φ.ker : Set (Multiplicative ℤ_[p])) := by
  let φ : Multiplicative ℤ_[p] →* DualNumber ℤ_[p] :=
    { toFun := fun x ↦ 1 + TrivSqZeroExt.inr x.toAdd
      map_one' := by simp
      map_mul' := fun x y ↦ by ext <;> simp [add_comm] }
  have hφ (x : Multiplicative ℤ_[p]) : φ x = 1 + TrivSqZeroExt.inrHom ℤ_[p] ℤ_[p] x.toAdd := rfl
  refine ⟨φ, ?_, fun h ↦ PadicInt.not_isOpen_singleton_zero (p := p) ?_⟩
  · simp only [funext hφ]
    exact (FGContinuous.const 1).add (.of_continuous continuous_toAdd _)
  · convert h.preimage continuous_ofAdd using 1
    ext x
    simp [MonoidHom.mem_ker, hφ, TrivSqZeroExt.ext_iff]

end TauCeti
