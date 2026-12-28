/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.Primitive.Basic
import TauCeti.LinearAlgebra.Quotient.Basic

/-!
# The quotient of a lattice by a primitive vector

The quotient of a torsion-free integer module by the span of a primitive vector is torsion-free.
For the lattice `σ →₀ ℤ` and a vector `γ` of natural numbers, primitivity can be checked on natural
numbers: it says that `γ` is not a proper multiple `m • γ'` of a vector of natural numbers.

## Main results

* `TauCeti.IsPrimitive.isTorsionFree_quotient_span_singleton`: the quotient of a torsion-free
  integer module by the span of a primitive vector is torsion-free.
* `TauCeti.isPrimitive_mapRange_natCast_iff`: a finitely supported vector of natural numbers is
  primitive in the integer lattice exactly when it is not a proper multiple of such a vector.
-/

public section

namespace TauCeti

/-- The quotient of a torsion-free integer module by the span of a primitive vector is
torsion-free. The `ℤ`-module structure may be any one: all of them agree with the canonical
structure, through which primitivity is defined. -/
theorem IsPrimitive.isTorsionFree_quotient_span_singleton {M : Type*} [AddCommGroup M] [Module ℤ M]
    [Module.IsTorsionFree ℤ M] {v : M} (hv : IsPrimitive v) :
    Module.IsTorsionFree ℤ (M ⧸ ℤ ∙ v) := by
  obtain rfl : ‹Module ℤ M› = AddCommGroup.toIntModule M := Subsingleton.elim _ _
  exact Submodule.isTorsionFree_quotient_iff.2 fun _ _ hk => hv.mem_span_singleton_of_zsmul_mem
    hk.ne_zero

/-- A finitely supported vector `γ` of natural numbers is primitive in the integer lattice exactly
when it is not a proper multiple: `γ = m • γ'` for a vector `γ'` of natural numbers only if
`m = 1`. -/
theorem isPrimitive_mapRange_natCast_iff {σ : Type*} {γ : σ →₀ ℕ} :
    IsPrimitive (γ.mapRange (Nat.cast : ℕ → ℤ) Nat.cast_zero) ↔
      ∀ (m : ℕ) (γ' : σ →₀ ℕ), γ = m • γ' → m = 1 := by
  refine ⟨fun h m γ' hγ => h.eq_one_of_eq_nsmul (w := γ'.mapRange Nat.cast Nat.cast_zero) ?_,
    fun h => ?_⟩
  · ext i
    simp [hγ]
  have h0 : γ.mapRange (Nat.cast : ℕ → ℤ) Nat.cast_zero ≠ 0 := fun h0 =>
    zero_ne_one (h 0 0 (Finsupp.ext fun i => by simpa using DFunLike.congr_fun h0 i))
  obtain ⟨d, w, hd, hw, hγ⟩ := exists_eq_nsmul_isPrimitive h0
  have hγ' (i : σ) : (γ i : ℤ) = d * w i := by simpa using DFunLike.congr_fun hγ i
  -- The coordinates of `w` are nonnegative, so `γ` is also `d` times a vector of natural numbers.
  have hw0 (i : σ) : 0 ≤ w i :=
    nonneg_of_mul_nonneg_right (hγ' i ▸ Int.natCast_nonneg _) (Int.natCast_pos.2 hd)
  obtain rfl : d = 1 := h d (w.mapRange Int.toNat Int.toNat_zero) <| Finsupp.ext fun i => by
    have := hγ' i
    rw [← Int.toNat_of_nonneg (hw0 i)] at this
    simpa using mod_cast this
  rwa [hγ, one_smul]

end TauCeti
