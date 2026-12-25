/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.SetTheory.Cardinal.NatCard
import TauCeti.Algebra.Group.Subgroup.Ker

/-!
# Counting injective group homomorphisms

An injective homomorphism `A →* X` is a subgroup of `X`, its image, together with an isomorphism
from `A` onto that subgroup, and these isomorphisms are a torsor under the automorphisms of `A`.
So `TauCeti.natCard_monoidHom_injective_eq_mul` expresses the number of injective homomorphisms
through the number of subgroups of `X` isomorphic to `A` and the order of the automorphism group
of `A`. Dividing by the latter counts the subgroups of a given isomorphism type.

The dual statement, for surjections and quotients of modules, is
`TauCeti.natCard_linearMap_surjective_eq_mul`.
-/

public section

namespace TauCeti

open Function

/-- **Injections, subgroups and automorphisms.** The number of injective homomorphisms `A →* X` is
the number of subgroups of `X` isomorphic to `A` times the number of automorphisms of `A`. -/
@[to_additive natCard_addMonoidHom_injective_eq_mul
/-- **Injections, subgroups and automorphisms.** The number of injective homomorphisms `A →+ X` is
the number of subgroups of `X` isomorphic to `A` times the number of automorphisms of `A`. -/]
theorem natCard_monoidHom_injective_eq_mul (A X : Type*) [Group A] [Group X] :
    Nat.card {f : A →* X // Injective f} =
      Nat.card {H : Subgroup X // Nonempty (H ≃* A)} * Nat.card (A ≃* A) := by
  rw [← Nat.card_prod]
  -- Fix an isomorphism `H ≃* A` for each `H`, and send `(H, e)` to `A ≃ A ≃ H ↪ X`.
  refine (Nat.card_eq_of_bijective (fun q : {H : Subgroup X // Nonempty (H ≃* A)} × (A ≃* A) ↦
    (⟨q.fst.val.subtype.comp (q.snd.trans q.fst.property.some.symm).toMonoidHom,
      q.fst.val.subtype_injective.comp (q.snd.trans q.fst.property.some.symm).injective⟩ :
        {f : A →* X // Injective f})) ⟨?_, ?_⟩).symm
  · rintro ⟨H, e⟩ ⟨H', e'⟩ h
    have h' := congrArg Subtype.val h
    dsimp only at h'
    have hrange (K : {H : Subgroup X // Nonempty (H ≃* A)}) (g : A ≃* K.val) :
        (K.val.subtype.comp g.toMonoidHom).range = K.val := by
      rw [MonoidHom.range_comp_of_surjective _ _ g.surjective, Subgroup.range_subtype]
    have hH : H = H' := Subtype.ext <| by
      rw [← hrange H (e.trans H.property.some.symm), h', hrange]
    subst hH
    refine Prod.ext rfl (MulEquiv.ext fun a ↦ H.property.some.symm.injective ?_)
    exact H.val.subtype_injective (DFunLike.congr_fun h' a)
  · rintro ⟨f, hf⟩
    let e : A ≃* f.range := f.ofInjective hf
    refine ⟨(⟨f.range, ⟨e.symm⟩⟩, e.trans (Nonempty.some ⟨e.symm⟩)), Subtype.ext ?_⟩
    ext a
    simp [e, MonoidHom.ofInjective_apply]

end TauCeti
