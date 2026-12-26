/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Exact.Basic
public import Mathlib.Algebra.Group.Pi.Basic
public import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Data.ZMod.Basic
import TauCeti.GroupTheory.FiniteAbelian.InvariantFactors

/-!
# Square presentations of finite abelian groups

A finite abelian group `G` is the product `∏ᵢ ZMod dᵢ` of the cyclic groups of its invariant
factors (`TauCeti.AddCommGroup.nonempty_addEquiv_invariantFactors`). It is therefore the cokernel of
the diagonal map `ℤʳ → ℤʳ`, `x ↦ (dᵢ xᵢ)ᵢ`, which is injective because every `dᵢ` is nonzero: the
sequence `0 → ℤʳ → ℤʳ → G → 0` is exact. This free resolution of length one is how extensions of
`G` can be counted without computing `Ext`: homomorphisms out of `ℤʳ` lift through every
surjection.

## Main results

* `TauCeti.AddCommGroup.exists_pi_int_presentation`: every finite abelian group has a
  presentation `0 → ℤʳ → ℤʳ → G → 0`.
-/

public section

open Function

namespace TauCeti.AddCommGroup

/-- **Square presentations.** Every finite abelian group `G` has a presentation
`0 → ℤʳ → ℤʳ → G → 0`: there are a surjection `π : ℤʳ →+ G` and an injection
`D : ℤʳ →+ ℤʳ` whose range is the kernel of `π`. -/
theorem exists_pi_int_presentation (G : Type*) [AddCommGroup G] [Finite G] :
    ∃ (r : ℕ) (π : (Fin r → ℤ) →+ G) (D : (Fin r → ℤ) →+ (Fin r → ℤ)),
      Surjective π ∧ Injective D ∧ Exact D π := by
  obtain ⟨e⟩ := nonempty_addEquiv_invariantFactors G
  -- `G` is `∏ᵢ ZMod dᵢ` over its invariant factors `dᵢ`, all of them nonzero.
  have hd (i : Fin (invariantFactors G).length) : NeZero (invariantFactors G)[i] :=
    ⟨(one_lt_of_mem_invariantFactors (List.getElem_mem _)).ne_bot⟩
  refine ⟨_, e.symm.toAddMonoidHom.comp
      (AddMonoidHom.piMap fun i ↦ Int.castAddHom (ZMod (invariantFactors G)[i])),
    AddMonoidHom.piMap fun i ↦ AddMonoidHom.mulLeft ((invariantFactors G)[i] : ℤ), ?_, ?_,
    fun x ↦ ?_⟩
  · refine e.symm.surjective.comp fun y ↦ ⟨fun i ↦ ((y i).cast : ℤ), funext fun i ↦ ?_⟩
    simp
  · intro x y h
    funext i
    have := congrFun h i
    simp only [AddMonoidHom.piMap_apply, AddMonoidHom.coe_mulLeft] at this
    exact mul_left_cancel₀ (Nat.cast_ne_zero.2 (hd i).ne) this
  · simp only [AddMonoidHom.coe_comp, AddEquiv.coe_toAddMonoidHom, comp_apply,
      AddEquiv.map_eq_zero_iff, Set.mem_range, funext_iff, AddMonoidHom.piMap_apply,
      Int.coe_castAddHom, AddMonoidHom.coe_mulLeft, Pi.zero_apply,
      ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact ⟨fun h ↦ ⟨fun i ↦ (h i).choose, fun i ↦ (h i).choose_spec.symm⟩,
      fun ⟨y, hy⟩ i ↦ ⟨y i, (hy i).symm⟩⟩

end TauCeti.AddCommGroup
