/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.Ideal
public import Mathlib.Algebra.Lie.Semisimple.Defs

/-!
# Lie ideals that are simple Lie algebras

For an ideal `I` of a Lie algebra `M` that is itself a simple Lie algebra, this file records how a
morphism `f : M → L` behaves on `I`.

## Main results

* `LieIdeal.eq_zero_of_not_le_ker`: if `I` does not lie in `ker f`, then `f` is injective on `I`.
* `LieIdeal.nonempty_equiv_of_surjective`: if moreover `f` is surjective and `L` is simple, then
  `f` restricts to an isomorphism `I ≃ L`.
-/

public section

namespace LieIdeal

variable {R M L : Type*} [CommRing R] [LieRing M] [LieAlgebra R M] [LieRing L] [LieAlgebra R L]

/-- An ideal `I` of `M` that is a simple Lie algebra and does not lie in `ker f` meets it in
zero. -/
theorem eq_zero_of_not_le_ker {I : LieIdeal R M} [LieAlgebra.IsSimple R I]
    {f : M →ₗ⁅R⁆ L} (hf : ¬ I ≤ f.ker) {x : M} (hx : x ∈ I) (hfx : f x = 0) : x = 0 := by
  have h : f.ker.comap I.incl = ⊥ :=
    (LieAlgebra.IsSimple.eq_bot_or_eq_top _).resolve_right fun h ↦ hf fun y hy ↦
      LieIdeal.mem_comap.mp (h ▸ LieSubmodule.mem_top (⟨y, hy⟩ : I))
  have hx' : (⟨x, hx⟩ : I) ∈ f.ker.comap I.incl :=
    LieIdeal.mem_comap.mpr (LieHom.mem_ker.mpr hfx)
  rw [h, LieSubmodule.mem_bot] at hx'
  exact congrArg Subtype.val hx'

/-- A surjection onto a simple Lie algebra that is injective on an ideal which is a simple Lie
algebra restricts to an isomorphism on that ideal. -/
theorem nonempty_equiv_of_surjective [LieAlgebra.IsSimple R L] {I : LieIdeal R M}
    [LieAlgebra.IsSimple R I] {f : M →ₗ⁅R⁆ L} (hf : Function.Surjective f)
    (hinj : ∀ x ∈ I, f x = 0 → x = 0) : Nonempty (I ≃ₗ⁅R⁆ L) := by
  have htop : I.map f = ⊤ :=
    (LieAlgebra.IsSimple.eq_bot_or_eq_top _).resolve_left fun h ↦
      LieAlgebra.IsSimple.non_abelian R (L := I) ⟨fun a b ↦ Subtype.ext <|
        hinj _ ⁅a, b⁆.property <|
          (LieSubmodule.mem_bot _).mp (h ▸ LieIdeal.mem_map ⁅a, b⁆.property)⟩
  exact ⟨LieEquiv.ofBijective (f.comp I.incl)
    ⟨(injective_iff_map_eq_zero _).mpr fun x hx ↦ Subtype.ext (hinj x x.property hx),
      fun y ↦ LieIdeal.mem_map_of_surjective hf (htop ▸ LieSubmodule.mem_top y)⟩⟩

end LieIdeal
