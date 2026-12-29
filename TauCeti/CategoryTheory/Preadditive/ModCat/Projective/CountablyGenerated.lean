/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Abelian.Subobject.CountablyGenerated
public import TauCeti.CategoryTheory.Preadditive.ModCat.Basic
public import TauCeti.CategoryTheory.Preadditive.ModCat.Grothendieck

import TauCeti.CategoryTheory.Preadditive.ModCat.CompactSubobjects
import TauCeti.CategoryTheory.Subobject.IndependentCoproduct
import TauCeti.CategoryTheory.Subobject.Limits

/-!
# Projective modules over a preadditive category are sums of countably generated modules

Over an essentially small preadditive category `C`, every projective module `P` in `ModCat C` is
an internal direct sum of countably generated submodules: `⊤ : Subobject P` is the supremum of an
independent set of countably generated subobjects
(`TauCeti.ModCat.exists_sSupIndep_isCountablyGeneratedElement_of_projective`). A subobject is
countably generated when it is the supremum of countably many finitely generated subobjects
(`TauCeti.IsCountablyGeneratedElement`, together with
`Subobject.isCompactElement_iff_isFinitelyGeneratedFunctor`).

This is Kaplansky's theorem for `Mod C`. The module `P` is a retract of a coproduct of
representable modules (`TauCeti.ModCat.exists_retract_coproduct_yoneda`). The representables are
finitely generated, so Kaplansky's theorem for retracts in abelian categories
(`CategoryTheory.Retract.exists_sSupIndep_isCountablyGeneratedElement`) applies. The ring version,
for projective modules over a ring, is
`Module.Projective.exists_iSupIndep_span_countable`.

## References

* I. Kaplansky, *Projective modules*, Ann. of Math. 68 (1958), 372–377, Theorem 1.
* R. Wisbauer, *Foundations of Module and Ring Theory*, Gordon and Breach, 1991, 8.10, pp. 61–62.
-/

public section

universe v u

open CategoryTheory Limits

namespace TauCeti.ModCat

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- **Kaplansky's theorem** for modules over a preadditive category. Over an essentially small
preadditive category, every projective module is an internal direct sum of countably generated
submodules: `⊤ : Subobject P` is the supremum of an independent set of countably generated
subobjects. -/
theorem exists_sSupIndep_isCountablyGeneratedElement_of_projective [EssentiallySmall.{v} C]
    (P : ModCat.{v} C) [Projective P] :
    ∃ t : Set (Subobject P), sSupIndep t ∧ sSup t = ⊤ ∧
      ∀ S ∈ t, IsCountablyGeneratedElement S := by
  obtain ⟨ι, X, ⟨h⟩⟩ := exists_retract_coproduct_yoneda P
  refine h.exists_sSupIndep_isCountablyGeneratedElement (Subobject.iSupIndep_mk_sigma_ι _)
    (Subobject.isLUB_range_mk_sigma_ι _).iSup_eq
    fun j ↦ IsCompactElement.isCountablyGeneratedElement ?_
  rw [Subobject.isCompactElement_iff_isFinitelyGeneratedFunctor]
  exact (isFinitelyGeneratedFunctor_preadditiveYoneda_obj (X j)).of_epi
    (Subobject.underlyingIso (Sigma.ι (fun i ↦ (yoneda C).obj (X i)) j)).inv.hom

end TauCeti.ModCat
