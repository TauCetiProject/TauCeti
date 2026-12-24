/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Projective
public import Mathlib.Data.Set.Countable
public import Mathlib.LinearAlgebra.Span.Defs

import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Ring.Shrink
import Mathlib.Algebra.Category.ModuleCat.Subobject
import TauCeti.Algebra.Module.Submodule.CountablyGenerated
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
its submodules. The module is first lifted with `ULift` to a universe containing a copy of the
ring, so the ring need not be small relative to the module.

## References

* I. Kaplansky, *Projective modules*, Ann. of Math. 68 (1958), 372–377, Theorem 1.
* R. Wisbauer, *Foundations of Module and Ring Theory*, Gordon and Breach, 1991, 8.10, pp. 61–62.
-/

public section

universe v u

open CategoryTheory

namespace TauCeti

/-- **Kaplansky's theorem**: every projective module is a direct sum of countably generated
submodules. The family `N` is independent with supremum `⊤`, which over a ring means that `P` is
the internal direct sum of the `N i`
(`DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top`). -/
theorem _root_.Module.Projective.exists_iSupIndep_span_countable (A : Type u) [Ring A]
    (P : Type v) [AddCommGroup P] [Module A P] [Module.Projective A P] :
    ∃ (ι : Type v) (N : ι → Submodule A P), iSupIndep N ∧ ⨆ i, N i = ⊤ ∧
      ∀ i, ∃ s : Set P, s.Countable ∧ Submodule.span A s = N i := by
  -- Lift `P` to the universe `max v u`, which contains a copy `S` of `A`, and pass to modules
  -- over `SingleObj Sᵐᵒᵖ`.
  have : Small.{max v u} A := small_max.{v} A
  let E : ModuleCat.{max v u} A ≌ ModCat.{max v u} (SingleObj (Shrink.{max v u} A)ᵐᵒᵖ) :=
    (ModuleCat.restrictScalarsEquivalenceOfRingEquiv (Shrink.ringEquiv.{max v u} A).symm).symm.trans
      (moduleCatEquivModCat.{max v u} (Shrink.{max v u} A))
  let M := ModuleCat.of A (ULift.{u} P)
  have : Projective (E.functor.obj M) :=
    (E.map_projective_iff M).2 ((IsProjective.iff_projective (ULift.{u} P)).1 inferInstance)
  obtain ⟨t, hind, hsup, hcg⟩ :=
    ModCat.exists_sSupIndep_isCountablyGeneratedElement_of_projective (E.functor.obj M)
  let φ : Subobject (E.functor.obj M) ≃o Submodule A P :=
    ((E.subobjectOrderIso M).symm.trans (ModuleCat.subobjectModule M)).trans
      (Submodule.orderIsoMapComap ULift.moduleEquiv)
  refine ⟨φ '' t, Subtype.val, (sSupIndep_iff _).1 (hind.image_orderIso φ), ?_, ?_⟩
  · rw [← sSup_eq_iSup', sSup_image, ← φ.map_sSup, hsup, map_top]
  · rintro ⟨_, S, hS, rfl⟩
    exact (Submodule.isCountablyGeneratedElement_iff _).1 (φ.isCountablyGeneratedElement (hcg S hS))

end TauCeti
