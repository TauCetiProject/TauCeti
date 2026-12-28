/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Abelian.Basic
public import Mathlib.CategoryTheory.Retract
public import Mathlib.CategoryTheory.Subobject.Lattice
public import Mathlib.CategoryTheory.Subobject.Limits
public import TauCeti.Order.ModularLattice.CountablyGenerated

import TauCeti.CategoryTheory.Abelian.Subobject.Modular
import TauCeti.CategoryTheory.Subobject.Retract
import TauCeti.Order.SupIndep

/-!
# Kaplansky's theorem in abelian categories

Let `X` be an object of an abelian category whose subobjects form a complete, compactly generated
lattice. Suppose that `⊤ : Subobject X` is the supremum of an independent family of countably
generated subobjects, in the sense of `TauCeti.IsCountablyGeneratedElement`. Then every retract
`P` of `X` has the same property
(`CategoryTheory.Retract.exists_sSupIndep_isCountablyGeneratedElement`).

The hypothesis is a lattice-theoretic form of `X` being an internal direct sum of countably
generated subobjects. When filtered colimits are exact, as for modules, it means that the induced
map `∐ M k ⟶ X` is an isomorphism, but in a general abelian category it is weaker. For instance,
the coproduct inclusions of a coproduct of objects with compact top subobject form such a family
(`CategoryTheory.Subobject.iSupIndep_mk_sigma_ι` and
`CategoryTheory.Subobject.isLUB_range_mk_sigma_ι`).

This is **Kaplansky's theorem** that a direct summand of a direct sum of countably generated
modules is a direct sum of countably generated modules. The retract `P` is identified with the
subobject `Subobject.mk h.i` of `X`, which has the complement `kernelSubobject h.r`
(`CategoryTheory.Retract.isCompl_mk_kernelSubobject`), so the lattice form of the theorem,
`iSupIndep.exists_sSupIndep_Iic_of_isCompl`, applies to the interval below it.

## References

* R. Wisbauer, *Foundations of Module and Ring Theory*, Gordon and Breach, 1991, 8.10, pp. 61–62.
* I. Kaplansky, *Projective modules*, Ann. of Math. 68 (1958), 372–377, Theorem 1.
-/

public section

open CategoryTheory Limits

universe w v u

namespace TauCeti

variable {D : Type u} [Category.{v} D] [Abelian D] [LocallySmall.{w} D] [WellPowered.{w} D]
  [HasWidePullbacks.{w} D] [HasCoproducts.{w} D]

/-- **Kaplansky's theorem** in abelian categories. Let `X` be an object whose subobjects form a
compactly generated lattice, and suppose that `⊤ : Subobject X` is the supremum of an independent
family of countably generated subobjects. Then every retract `P` of `X` has the same property:
`⊤ : Subobject P` is the supremum of an independent set of countably generated subobjects.
For modules, a direct summand of a direct sum of countably generated modules is a direct sum of
countably generated modules (Wisbauer, 8.10). -/
theorem _root_.CategoryTheory.Retract.exists_sSupIndep_isCountablyGeneratedElement {X P : D}
    (h : Retract P X) [IsCompactlyGenerated (Subobject X)] {κ : Type*} {M : κ → Subobject X}
    (hM : iSupIndep M) (htop : ⨆ k, M k = ⊤) (hcg : ∀ k, IsCountablyGeneratedElement (M k)) :
    ∃ t : Set (Subobject P), sSupIndep t ∧ sSup t = ⊤ ∧
      ∀ S ∈ t, IsCountablyGeneratedElement S := by
  obtain ⟨t, hind, hsup, hcg'⟩ :=
    hM.exists_sSupIndep_Iic_of_isCompl htop hcg h.isCompl_mk_kernelSubobject
  -- `Subobject P` is the interval below `Subobject.mk h.i` in `Subobject X`.
  let e : Subobject P ≃o Set.Iic (Subobject.mk h.i) :=
    (Subobject.mapIsoToOrderIso (Subobject.underlyingIso h.i).symm).trans
      (Subobject.subobjectOrderIso _)
  refine ⟨e.symm '' t, hind.image_orderIso e.symm, ?_, ?_⟩
  · rw [sSup_image, ← e.symm.map_sSup, hsup, map_top]
  · rintro _ ⟨x, hx, rfl⟩
    exact e.symm.isCountablyGeneratedElement (hcg' x hx)

end TauCeti
