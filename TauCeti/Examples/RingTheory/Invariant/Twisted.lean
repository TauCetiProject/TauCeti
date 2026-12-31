/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Ring.Aut
public import Mathlib.Data.Rat.Cast.CharZero
public import TauCeti.RingTheory.Invariant.Twisted

/-!
# Tests for twisted invariants

* A function that is not a cocycle can have zero twisted invariants: `c 1 = -1` on `ℚ` forces
  `f = -f`.
* For the coboundary `c g = g • u / u` of `u = (1, 2)` on `ℚ × ℚ`, under all ring automorphisms
  (among them the swap of the factors), the twisted invariants are the invariant multiples of
  `u⁻¹ = (1, 1/2)`; the diagonal element `(1, 1)` is not one of them, since the swap fixes it,
  while twisted invariance would require it to be multiplied by `u / σ u = (1/2, 2)`.
* The change-of-level comparison with the trivial twist sends `(1, 1/2)` to `(1, 1)`: it is
  multiplication by `u`, not division.
-/

public section

namespace TauCeti.Examples.Twisted

open TauCeti

/-- For the non-cocycle `c 1 = -1` on `ℚ` the twisted invariants are zero. -/
example : twistedInvariants (fun _ : RingAut ℚ ↦ (-1 : ℚˣ)) = ⊥ := by
  ext f
  simp only [mem_twistedInvariants, Submodule.mem_bot]
  refine ⟨fun h ↦ ?_, fun h g ↦ by simp [h]⟩
  simpa [self_eq_neg] using h 1

/-- The unit `(1, 2)` of `ℚ × ℚ`. -/
def u : (ℚ × ℚ)ˣ := ⟨(1, 2), (1, 1 / 2), by norm_num, by norm_num⟩

/-- The coboundary `g ↦ g • u / u` under the ring automorphisms of `ℚ × ℚ`. -/
def c (g : RingAut (ℚ × ℚ)) : (ℚ × ℚ)ˣ := Units.map (g : ℚ × ℚ →* ℚ × ℚ) u * u⁻¹

/-- The inverse of `u` transforms by the inverse coboundary. -/
theorem smul_inv_u (g : RingAut (ℚ × ℚ)) :
    g • ((u⁻¹ : (ℚ × ℚ)ˣ) : ℚ × ℚ) = ((c g)⁻¹ : (ℚ × ℚ)ˣ) * (u⁻¹ : (ℚ × ℚ)ˣ) := by
  have h : (c g)⁻¹ * u⁻¹ = (Units.map (g : ℚ × ℚ →* ℚ × ℚ) u)⁻¹ := by
    rw [c, mul_inv_rev, inv_inv, mul_right_comm, mul_inv_cancel, one_mul]
  rw [← Units.val_mul, h, Units.coe_map_inv, RingAut.smul_def, MonoidHom.coe_ofClass]

/-- The inverse `u⁻¹ = (1, 1/2)` is a twisted invariant of the coboundary of `u`. -/
theorem mem_twistedInvariants_c : ((1 : ℚ), (1 / 2 : ℚ)) ∈ twistedInvariants c := by
  rw [twistedInvariants_eq_span_singleton smul_inv_u]
  exact Submodule.subset_span rfl

/-- The swap moves the diagonal element `(1, 1)` to itself, not to `(1/2, 2)`, so `(1, 1)` is not
twisted invariant. -/
example : ((1 : ℚ), (1 : ℚ)) ∉ twistedInvariants c := by
  intro h
  rw [mem_twistedInvariants] at h
  have := congrArg Prod.fst (h (RingEquiv.prodComm (R := ℚ) (S := ℚ)))
  norm_num [RingAut.smul_def, c, u] at this

/-- The change-of-level comparison from the coboundary of `u` to the trivial twist, with the
identity as change of level, is multiplication by `u`: it sends `(1, 1/2)` to `(1, 1)`. -/
example :
    ((twistedInvariantsChangeOfLevelEquiv ℤ (q := MonoidHom.id (RingAut (ℚ × ℚ)))
      (i := AlgHom.id ℤ (ℚ × ℚ)) (c₀ := 1) (u := u) Function.surjective_id Function.injective_id
      (fun _ _ ↦ rfl) (fun z _ ↦ ⟨z, rfl⟩)
      (fun g ↦ by simp [c, RingAut.smul_def]) ⟨_, mem_twistedInvariants_c⟩ :
        ℚ × ℚ)) = (1, 1) := by
  have h := apply_twistedInvariantsChangeOfLevelEquiv_apply (A := ℤ)
    (q := MonoidHom.id (RingAut (ℚ × ℚ))) (i := AlgHom.id ℤ (ℚ × ℚ)) (c₀ := 1) (u := u)
    Function.surjective_id Function.injective_id (fun _ _ ↦ rfl) (fun z _ ↦ ⟨z, rfl⟩)
    (fun g ↦ by simp [c, RingAut.smul_def]) ⟨_, mem_twistedInvariants_c⟩
  rw [AlgHom.id_apply] at h
  rw [h]
  norm_num [u]

end TauCeti.Examples.Twisted
