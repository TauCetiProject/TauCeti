/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.ExteriorPower.WedgePairing

/-!
# Odd squares in exterior algebras

A homogeneous element of odd degree in an exterior algebra has square zero over any
commutative ring, including rings of characteristic two.
-/

public section

namespace exteriorPower

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {n : ℕ}

/-- The two wedge products of odd forms of the same degree cancel. -/
theorem wedge_add_swap_eq_zero_of_odd (hn : Odd n) (y z : ⋀[R]^n M) :
    wedge R M n n z y + wedge R M n n y z = 0 := by
  have hy : y ∈ Submodule.span R (Set.range (ιMulti R n : (Fin n → M) → ⋀[R]^n M)) := by
    rw [ιMulti_span]
    trivial
  have hz : z ∈ Submodule.span R (Set.range (ιMulti R n : (Fin n → M) → ⋀[R]^n M)) := by
    rw [ιMulti_span]
    trivial
  induction hy, hz using Submodule.span_induction₂ with
  | mem_mem y z hy hz =>
    obtain ⟨v, rfl⟩ := hy
    obtain ⟨u, rfl⟩ := hz
    apply Subtype.ext
    have hp := ExteriorAlgebra.ιMulti_mul_ιMulti_anticomm R u v
    rw [(hn.mul hn).neg_one_pow, Units.neg_smul, one_smul] at hp
    simp only [AddMemClass.coe_add, ZeroMemClass.coe_zero, coe_wedge, ιMulti_apply_coe,
      hp, neg_add_cancel]
  | zero_left => simp only [map_zero, LinearMap.zero_apply, add_zero]
  | zero_right => simp only [map_zero, LinearMap.zero_apply, add_zero]
  | add_left a b c _ _ _ ha hb =>
    simp only [map_add, LinearMap.add_apply]
    rw [add_add_add_comm, ha, hb, zero_add]
  | add_right a b c _ _ _ hb hc =>
    simp only [map_add, LinearMap.add_apply]
    rw [add_add_add_comm, hb, hc, zero_add]
  | smul_left a b c _ _ hb =>
    simp only [map_smul, LinearMap.smul_apply, ← smul_add, hb, smul_zero]
  | smul_right a b c _ _ hc =>
    simp only [map_smul, LinearMap.smul_apply, ← smul_add, hc, smul_zero]

/-- The product of an odd-degree exterior power with itself is alternating. -/
theorem wedge_self_eq_zero_of_odd (hn : Odd n) (x : ⋀[R]^n M) : wedge R M n n x x = 0 := by
  have hx : x ∈ Submodule.span R (Set.range (ιMulti R n : (Fin n → M) → ⋀[R]^n M)) := by
    rw [ιMulti_span]
    trivial
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨v, rfl⟩ := hy
    rw [wedge_ιMulti]
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by have := hn.pos; omega⟩
    exact (ιMulti R ((k + 1) + (k + 1))).map_eq_zero_of_not_injective _ (fun h ↦ by
      have he := h (show Fin.append v v (Fin.castAdd (k + 1) 0) =
          Fin.append v v (Fin.natAdd (k + 1) 0) by rw [Fin.append_left, Fin.append_right])
      have hval := congrArg Fin.val he
      simp only [Fin.val_castAdd, Fin.val_zero, Fin.val_natAdd, add_zero] at hval
      omega)
  | zero => simp
  | add y z _ _ hy hz =>
    simp only [map_add, LinearMap.add_apply, hy, hz, zero_add, add_zero]
    exact wedge_add_swap_eq_zero_of_odd hn y z
  | smul a y _ hy =>
    simp only [map_smul, LinearMap.smul_apply, hy, smul_zero]

end exteriorPower
