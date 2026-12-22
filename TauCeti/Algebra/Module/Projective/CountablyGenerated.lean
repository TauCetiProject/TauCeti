/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Projective
public import TauCeti.Order.ModularLattice.CountablyGenerated

import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Ring.Shrink
import Mathlib.Algebra.Category.ModuleCat.Subobject
import TauCeti.CategoryTheory.Preadditive.ModCat.Projective.CountablyGenerated
import TauCeti.CategoryTheory.Preadditive.ModCat.SingleObj.Basic
import TauCeti.CategoryTheory.Subobject.Equivalence
import TauCeti.Order.SupIndep

/-!
# Kaplansky's theorem: projective modules are sums of countably generated modules

Every projective module over a ring is a direct sum of countably generated submodules
(`Module.Projective.exists_iSupIndep_span_countable`). This is Kaplansky's theorem. It is the
case of the one-object category `SingleObj Aᵐᵒᵖ` of
`TauCeti.ModCat.exists_sSupIndep_isCountablyGeneratedElement_of_projective`, transported along the
equivalence `TauCeti.moduleCatEquivModCat` and the identification of subobjects of a module with
its submodules.

In the lattice of submodules, the countably generated elements in the sense of
`TauCeti.IsCountablyGeneratedElement` are exactly the submodules spanned by countable sets
(`Submodule.isCountablyGeneratedElement_iff`).

## References

* I. Kaplansky, *Projective modules*, Ann. of Math. 68 (1958), 372–377, Theorem 1.
* R. Wisbauer, *Foundations of Module and Ring Theory*, Gordon and Breach, 1991, 8.10, pp. 61–62.
-/

public section

universe v u

open CategoryTheory

namespace TauCeti

/-- A submodule is a countably generated element of the lattice of submodules exactly when it is
spanned by a countable set. -/
theorem _root_.Submodule.isCountablyGeneratedElement_iff {R M : Type*} [Semiring R]
    [AddCommMonoid M] [Module R M] (N : Submodule R M) :
    IsCountablyGeneratedElement N ↔ ∃ s : Set M, s.Countable ∧ Submodule.span R s = N := by
  rw [TauCeti.isCountablyGeneratedElement_iff]
  constructor
  · rintro ⟨s, hs, hc, rfl⟩
    have := hs.to_subtype
    choose F hF using fun c : s ↦ (Submodule.fg_iff_compact c.val).2 (hc c.val c.property)
    refine ⟨⋃ c, (F c : Set M), Set.countable_iUnion fun c ↦ (F c).countable_toSet, ?_⟩
    rw [Submodule.span_iUnion, sSup_eq_iSup']
    exact iSup_congr hF
  · rintro ⟨s, hs, rfl⟩
    rw [Submodule.span_eq_iSup_of_singleton_spans, ← TauCeti.isCountablyGeneratedElement_iff]
    exact isCountablyGeneratedElement_biSup hs fun x _ ↦
      (Submodule.singleton_span_isCompactElement x).isCountablyGeneratedElement

/-- **Kaplansky's theorem**: every projective module is a direct sum of countably generated
submodules. The family `N` is independent with supremum `⊤`, which over a ring means that `P` is
the internal direct sum of the `N i`
(`DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top`). -/
theorem _root_.Module.Projective.exists_iSupIndep_span_countable (A : Type u) [Ring A]
    [Small.{v} A] (P : Type v) [AddCommGroup P] [Module A P] [Module.Projective A P] :
    ∃ (ι : Type v) (N : ι → Submodule A P), iSupIndep N ∧ ⨆ i, N i = ⊤ ∧
      ∀ i, ∃ s : Set P, s.Countable ∧ Submodule.span A s = N i := by
  -- Pass to modules over `SingleObj Sᵐᵒᵖ`, where `S` is a copy of `A` in the universe `v`.
  let E : ModuleCat.{v} A ≌ ModCat.{v} (SingleObj (Shrink.{v} A)ᵐᵒᵖ) :=
    (ModuleCat.restrictScalarsEquivalenceOfRingEquiv (Shrink.ringEquiv.{v} A).symm).symm.trans
      (moduleCatEquivModCat.{v} (Shrink.{v} A))
  let M := ModuleCat.of A P
  have : Projective (E.functor.obj M) :=
    (E.map_projective_iff M).2 ((IsProjective.iff_projective P).1 inferInstance)
  obtain ⟨t, hind, hsup, hcg⟩ :=
    ModCat.exists_sSupIndep_isCountablyGeneratedElement_of_projective (E.functor.obj M)
  let φ : Subobject (E.functor.obj M) ≃o Submodule A P :=
    (E.subobjectOrderIso M).symm.trans (ModuleCat.subobjectModule M)
  refine ⟨φ '' t, Subtype.val, (sSupIndep_iff _).1 (hind.image_orderIso φ), ?_, ?_⟩
  · rw [← sSup_eq_iSup', sSup_image, ← φ.map_sSup, hsup, map_top]
  · rintro ⟨_, S, hS, rfl⟩
    exact (Submodule.isCountablyGeneratedElement_iff _).1 (φ.isCountablyGeneratedElement (hcg S hS))

end TauCeti
