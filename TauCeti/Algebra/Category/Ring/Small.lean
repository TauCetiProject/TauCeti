/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Ring.Small

import Mathlib.CategoryTheory.ConcreteCategory.EpiMono

/-!
# Essentially small classes of commutative rings

Mathlib shows that the rings of finite type over the members of an essentially small class of
commutative rings form an essentially small class
(`CommRingCat.essentiallySmall_of_finiteType`). Here we prove the same for the rings that embed
into a member of such a class. By faithfully flat descent of elements, this applies to the rings
with a faithfully flat algebra in the class.

## Main results

* `CommRingCat.essentiallySmall_of_injective`: the rings with an injective homomorphism to a member
  of an essentially small class form an essentially small class.
-/

public section

universe u

open CategoryTheory

namespace CommRingCat

variable {P Q : ObjectProperty CommRingCat.{u}}

/-- If every ring in `P` has an injective homomorphism to a ring in the essentially small class
`Q`, then `P` is essentially small. -/
theorem essentiallySmall_of_injective [ObjectProperty.EssentiallySmall.{u} Q]
    (hPQ : ∀ R, P R → ∃ S, Q S ∧ ∃ f : R ⟶ S, Function.Injective f) :
    ObjectProperty.EssentiallySmall.{u} P := by
  obtain ⟨Q', _, -, hQQ'⟩ := ObjectProperty.EssentiallySmall.exists_small_le Q
  let g (T : Σ S : Subtype Q', Subring S.val) : CommRingCat := .of T.2
  refine ⟨.ofObj g, inferInstance, fun R hR ↦ ?_⟩
  obtain ⟨S, hS, f, hf⟩ := hPQ R hR
  obtain ⟨S', hS', ⟨e⟩⟩ := hQQ' _ hS
  have h : Function.Injective (f ≫ e.hom) :=
    ((ConcreteCategory.bijective_of_isIso e.hom).injective.comp hf :)
  exact ⟨_, ⟨⟨⟨S', hS'⟩, (f ≫ e.hom).hom.range⟩⟩,
    ⟨(RingEquiv.ofBijective _ ⟨RingHom.injective_codRestrict.2 h,
      (f ≫ e.hom).hom.rangeRestrict_surjective⟩).toCommRingCatIso⟩⟩

end CommRingCat
