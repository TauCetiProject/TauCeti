/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.CharacterModule
public import Mathlib.RingTheory.Length
import Mathlib.Order.KrullDimension
import TauCeti.Algebra.Module.CharacterModule

/-!
# Lengths of character modules

For a module `M` over a commutative ring `A`, sending a submodule `N` to the characters of `M`
that vanish on `N` reverses inclusions strictly, since a character of `M ⧸ N'` that does not
vanish at the class of `m ∉ N'` separates `N'` from `m`. So `M` is no longer than its character
module `CharacterModule M = Hom_ℤ(M, ℚ/ℤ)` (`TauCeti.length_le_length_characterModule`). When `M`
is finite, evaluation identifies `M` with its double character module
(`TauCeti.CharacterModule.evalLinearEquiv`), so `M` and `CharacterModule M` have the same length
(`TauCeti.length_characterModule`).

## Main results

* `TauCeti.CharacterModule.evalLinearEquiv`: for finite `M`, evaluation `M ≃ₗ[A] (M^*)^*`.
* `TauCeti.length_le_length_characterModule`: `length M ≤ length (CharacterModule M)`.
* `TauCeti.length_characterModule`: equality for finite `M`.

## Provenance

Adapted from leanprover-community/riemann-hypothesis at bc0e48a9c6 (Apache 2.0; descends from
lsernau/grh-lean, Copyright 2026 Anthropic, PBC),
`src/New/Congruences/Selmer/SelmerData.lean`: `New.Selmer.length_torsionBy_characterModule_eq`,
which compares the `ε`-torsion of a finite module and of its character module over a ring of
`ℓ`-adic integers by counting elements. Here the comparison is of the whole modules, over any
commutative ring, through the lattices of submodules.
-/

public section

namespace TauCeti

variable (A M : Type*) [CommRing A] [AddCommGroup M] [Module A M]

/-- Evaluation `m ↦ (y ↦ y m)` from a finite module to its double character module, as an
isomorphism of `A`-modules. -/
noncomputable def CharacterModule.evalLinearEquiv [Finite M] :
    M ≃ₗ[A] CharacterModule (CharacterModule M) :=
  LinearEquiv.ofBijective
    ({ toFun m := (AddMonoidHom.eval m : CharacterModule (CharacterModule M))
       map_add' := map_add _
       map_smul' _ _ := rfl } : M →ₗ[A] CharacterModule (CharacterModule M))
    (CharacterModule.eval_bijective M)

/-- `CharacterModule.evalLinearEquiv` evaluates characters. -/
@[simp]
theorem CharacterModule.evalLinearEquiv_apply_apply [Finite M] (m : M) (y : CharacterModule M) :
    CharacterModule.evalLinearEquiv A M m y = y m :=
  (rfl)

/-- **A module is no longer than its character module.** The characters vanishing on a
submodule reverse strict inclusions of submodules. -/
theorem length_le_length_characterModule :
    Module.length A M ≤ Module.length A (CharacterModule M) := by
  have hmem (N : Submodule A M) (y : CharacterModule M) :
      y ∈ LinearMap.ker (CharacterModule.dual N.subtype) ↔ ∀ x ∈ N, y x = 0 := by
    rw [LinearMap.mem_ker]
    exact ⟨fun h x hx ↦ DFunLike.congr_fun h ⟨x, hx⟩,
      fun h ↦ DFunLike.ext (F := CharacterModule N) _ _ fun x ↦ h x x.property⟩
  -- A character of `M ⧸ N'` separates `N'` from any `m ∉ N'`.
  have key {N N' : Submodule A M} (h : LinearMap.ker (CharacterModule.dual N.subtype) =
      LinearMap.ker (CharacterModule.dual N'.subtype)) : N ≤ N' := by
    intro m hm
    by_contra hm'
    have hne : N'.mkQ m ≠ 0 := by rwa [Submodule.mkQ_apply, Ne, Submodule.Quotient.mk_eq_zero]
    obtain ⟨z, hz⟩ := CharacterModule.exists_character_apply_ne_zero_of_ne_zero hne
    have hy : CharacterModule.dual N'.mkQ z ∈ LinearMap.ker (CharacterModule.dual N'.subtype) :=
      (hmem N' _).2 fun x hx ↦
        (congrArg z ((Submodule.Quotient.mk_eq_zero N').2 hx)).trans (map_zero z)
    rw [← h, hmem] at hy
    exact hz (hy m hm)
  let φ : Submodule A M → (Submodule A (CharacterModule M))ᵒᵈ :=
    fun N ↦ OrderDual.toDual (LinearMap.ker (CharacterModule.dual N.subtype))
  have hφ : StrictMono φ := by
    refine Monotone.strictMono_of_injective (fun N N' hNN' ↦ ?_)
      fun N N' h ↦ le_antisymm (key h) (key h.symm)
    refine OrderDual.toDual_le_toDual.2 fun y hy ↦ ?_
    exact (hmem N y).2 fun x hx ↦ (hmem N' y).1 hy x (hNN' hx)
  have hφ_top : φ ⊤ = OrderDual.toDual ⊥ := by
    refine congrArg OrderDual.toDual ((Submodule.eq_bot_iff _).2 fun y hy ↦ ?_)
    exact DFunLike.ext _ _ fun x ↦ (hmem ⊤ y).1 hy x Submodule.mem_top
  rw [Module.length_eq_height, Module.length_eq_coheight, ← Order.height_toDual, ← hφ_top]
  exact Order.height_le_height_apply_of_strictMono φ hφ ⊤

/-- **Lengths of character modules.** A finite module and its character module have the same
length. -/
theorem length_characterModule [Finite M] :
    Module.length A (CharacterModule M) = Module.length A M := by
  refine le_antisymm ?_ (length_le_length_characterModule A M)
  rw [(CharacterModule.evalLinearEquiv A M).length_eq]
  exact length_le_length_characterModule A (CharacterModule M)

end TauCeti
