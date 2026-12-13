/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Padics.RingHoms
public import TauCeti.RepresentationTheory.ContractionTransfer

/-!
# Checks: the transfer of an operator along a contraction

* For the trivial group the transfer of `A` is `A` itself.
* For `U = ℤ_p`, written multiplicatively, the contraction `c(z) = p z` has image of index `p`.
  On the trivial representation `𝔽_p`, the transfer of the identity is `p • id = 0`, although the
  raw operator is the identity: the transfer, not the raw operator, decides ordinarity.
* An intertwining map that does not intertwine the raw operators need not intertwine the
  transfers: for the trivial group acting on `ℚ`, the identity map is equivariant but carries the
  transfer `2 • id` of `2 • id` to `2 • id`, not to the transfer `3 • id` of `3 • id`.
-/

public section

namespace TauCeti.Examples.ContractionTransfer

open Representation

/-! ### The trivial group -/

/-- For the trivial group, the transfer of any operator along any contraction is the operator
itself. -/
example {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V] (ρ : Representation R Unit V)
    (c : Unit →* Unit) [Fintype (Unit ⧸ c.range)] (A : V →ₗ[R] V)
    (hA : ∀ u x, A (ρ u x) = ρ (c u) (A x)) (v : ρ.invariants) :
    (contractionTransfer ρ c A hA v : V) = A v :=
  coe_contractionTransfer_apply_of_surjective ρ hA (fun _ ↦ ⟨(), rfl⟩) v

/-! ### Multiplication by `p` on `ℤ_p` -/

variable (p : ℕ) [Fact p.Prime]

/-- Multiplication by `p` on `ℤ_p`, written multiplicatively. -/
noncomputable def mulP : Multiplicative ℤ_[p] →* Multiplicative ℤ_[p] :=
  AddMonoidHom.toMultiplicative (AddMonoidHom.mulLeft (p : ℤ_[p]))

/-- The additive subgroup `p ℤ_p` has index `p` in `ℤ_p`: it is the kernel of the surjective
reduction `ℤ_p → 𝔽_p`. -/
theorem index_range_mulLeft : (AddMonoidHom.mulLeft (p : ℤ_[p])).range.index = p := by
  have h :
      (AddMonoidHom.mulLeft (p : ℤ_[p])).range = (PadicInt.toZMod (p := p)).toAddMonoidHom.ker := by
    ext x
    simp [← RingHom.mem_ker, PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p,
      Ideal.mem_span_singleton', mul_comm]
  rw [h, AddSubgroup.index_ker, AddMonoidHom.range_eq_top.2 (ZMod.ringHom_surjective _)]
  simp

/-- The image `p ℤ_p` of multiplication by `p` has index `p` in `ℤ_p`. -/
theorem index_range_mulP : (mulP p).range.index = p := by
  simp [mulP, index_range_mulLeft]

/-- On the trivial representation `𝔽_p` of `ℤ_p`, the transfer of the identity along
multiplication by `p` is zero. -/
example [Fintype (Multiplicative ℤ_[p] ⧸ (mulP p).range)]
    (v : (trivial (ZMod p) (Multiplicative ℤ_[p]) (ZMod p)).invariants) :
    contractionTransfer _ (mulP p) LinearMap.id (by simp) v = 0 := by
  ext
  refine (coe_contractionTransfer_apply_of_forall_apply_eq _ _ fun _ ↦ trivial_apply _ _ _).trans ?_
  simp [index_range_mulP]

/-! ### The raw operators must be intertwined -/

/-- For the trivial group acting trivially on `ℚ`, the identity is an intertwining map, but the
transfers of `2 • id` and `3 • id` at `1` differ: the hypothesis that the map intertwines the raw
operators cannot be dropped, since otherwise an intertwining map need not intertwine the
transfers. -/
example (c : Unit →* Unit) [Fintype (Unit ⧸ c.range)] :
    (contractionTransfer (trivial ℚ Unit ℚ) c (2 • LinearMap.id) (by simp)
        ⟨1, by simp [mem_invariants]⟩ : ℚ) ≠
      contractionTransfer (trivial ℚ Unit ℚ) c (3 • LinearMap.id) (by simp)
        ⟨1, by simp [mem_invariants]⟩ := by
  rw [coe_contractionTransfer_apply_of_surjective _ _ (fun _ ↦ ⟨(), rfl⟩),
    coe_contractionTransfer_apply_of_surjective _ _ (fun _ ↦ ⟨(), rfl⟩)]
  norm_num

end TauCeti.Examples.ContractionTransfer
