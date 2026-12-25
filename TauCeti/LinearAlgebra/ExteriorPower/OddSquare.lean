/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.ExteriorPower.WedgePairing
import TauCeti.LinearAlgebra.ExteriorPower.Basic

/-!
# Odd squares in exterior algebras

A homogeneous element of odd degree in an exterior algebra has square zero over any
commutative ring, including rings of characteristic two.
-/

public section

namespace exteriorPower

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {n : ℕ}

/-- The product of an odd-degree exterior power with itself is alternating. -/
theorem wedge_self_eq_zero_of_odd (hn : Odd n) (x : ⋀[R]^n M) : wedge R M n n x x = 0 := by
  have hx : x ∈ Submodule.span R (Set.range (ιMulti R n : (Fin n → M) → ⋀[R]^n M)) :=
    ιMulti_span R n M ▸ Submodule.mem_top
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
    apply Subtype.ext
    rw [AddMemClass.coe_add, ZeroMemClass.coe_zero, coe_wedge, coe_wedge,
      TauCeti.ExteriorAlgebra.mul_eq_neg_one_pow_smul_mul_of_mem z.property y.property,
      (hn.mul hn).neg_one_pow, neg_one_smul, neg_add_cancel]
  | smul a y _ hy =>
    simp only [map_smul, LinearMap.smul_apply, hy, smul_zero]

end exteriorPower
