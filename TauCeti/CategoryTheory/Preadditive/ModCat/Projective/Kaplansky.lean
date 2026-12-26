/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Retract
public import TauCeti.CategoryTheory.Preadditive.ModCat.Submodule

import Mathlib.CategoryTheory.Subobject.Lattice
import TauCeti.CategoryTheory.Preadditive.ModCat.CompactSubobjects
import Mathlib.Order.CompactlyGenerated.Intervals
import TauCeti.Order.CompactlyGenerated
import TauCeti.Order.ModularLattice.Kaplansky

/-!
# Kaplansky's theorem for modules over a preadditive category

Kaplansky proved that a direct summand of a direct sum of countably generated modules is again a
direct sum of countably generated modules, so that every projective module is a direct sum of
countably generated projective modules. This file proves both statements for modules over a
preadditive category `C`, internally in the submodule lattice: a module is the internal direct
sum of a set of submodules when the set is independent with supremum `⊤`, and a submodule is
countably generated when it is the supremum of countably many compact, that is finitely generated,
submodules.

Both results are read off from the lattice-theoretic form of Kaplansky's theorem,
`iSupIndep.exists_sSupIndep_of_isCompl`. A retract `P` of `F` is complemented in `F`, by the
range of the section and the kernel of the retraction, and the submodule lattice of `P` is
isomorphic to the interval below that range. A projective module over an essentially small
category is a retract of a coproduct of representables, whose summands are cyclic.

## Main results

* `TauCeti.ModCat.exists_sSupIndep_of_retract`: a retract of an internal direct sum of countably
  generated submodules is an internal direct sum of countably generated submodules.
* `TauCeti.ModCat.exists_sSupIndep_of_projective`: over an essentially small category, every
  projective module is an internal direct sum of countably generated submodules.

## References

* I. Kaplansky, *Projective modules*, Ann. of Math. 68 (1958), 372–377, Theorem 1.
-/

public section

universe w v u

open CategoryTheory Limits

namespace TauCeti.ModCat

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- The submodules of a retract `P` of `F` correspond to the submodules of `F` below the range of
the section. -/
private noncomputable def submoduleOrderIsoIic {F P : ModCat.{w} C} (h : Retract P F) :
    Submodule P ≃o Set.Iic ((Submodule.orderIsoSubobject F).symm (Subobject.mk h.i)) :=
  ((Submodule.orderIsoSubobject P).trans
      (Subobject.mapIsoToOrderIso (Subobject.underlyingIso h.i).symm)).trans
    ((Subobject.subobjectOrderIso _).trans ((Submodule.orderIsoSubobject F).symm.Iic _))

/-- **Kaplansky's theorem.** Let `F` be the internal direct sum of an independent family `M` of
countably generated submodules, each the supremum of countably many finitely generated
submodules. Then every retract `P` of `F` is the internal direct sum of a set of countably
generated submodules. -/
theorem exists_sSupIndep_of_retract {F P : ModCat.{w} C} (h : Retract P F) {ι : Type*}
    {M : ι → Submodule F} (hM : iSupIndep M) (htop : ⨆ i, M i = ⊤)
    (hMc : ∀ i, ∃ t : Set (Submodule F), t.Countable ∧ (∀ c ∈ t, IsCompactElement c) ∧
      sSup t = M i) :
    ∃ s : Set (Submodule P), sSupIndep s ∧ sSup s = ⊤ ∧
      ∀ d ∈ s, ∃ t : Set (Submodule P), t.Countable ∧ (∀ c ∈ t, IsCompactElement c) ∧
        sSup t = d := by
  set N := (Submodule.orderIsoSubobject F).symm (Subobject.mk h.i)
  have hN : N = Submodule.range h.i := by
    rw [OrderIso.symm_apply_eq, Submodule.orderIsoSubobject_range, imageSubobject_mono]
  obtain ⟨s, hs, hsN, hsc⟩ := hM.exists_sSupIndep_of_isCompl htop hMc
    (hN ▸ Submodule.isCompl_range_ker_of_comp_eq_id h.retract)
  let e := (submoduleOrderIsoIic h).symm
  -- Transport the decomposition of `N` to `P` through the interval below `N`.
  have hle {d} (hd : d ∈ s) : d ≤ N := hsN ▸ le_sSup hd
  let g (d : s) : Set.Iic N := ⟨d, hle d.property⟩
  refine ⟨Set.range (e ∘ g), ?_, ?_, ?_⟩
  · refine iSupIndep.sSupIndep_range ((iSupIndep_map_orderIso_iff e).2 ?_)
    exact iSupIndep.of_coe_Iic_comp ((sSupIndep_iff s).1 hs)
  · rw [sSup_range, Function.comp_def, ← map_iSup, ← e.map_top]
    congr 1
    exact Subtype.ext (by rw [Set.Iic.coe_iSup, Set.Iic.coe_top, ← sSup_eq_iSup', hsN])
  · rintro _ ⟨d, rfl⟩
    obtain ⟨t, htc, htk, hts⟩ := hsc d d.property
    have hlt {c} (hc : c ∈ t) : c ≤ N := (hts ▸ le_sSup hc).trans (hle d.property)
    have := htc.to_subtype
    refine ⟨Set.range fun c : t ↦ e ⟨c, hlt c.property⟩, Set.countable_range _, ?_, ?_⟩
    · rintro _ ⟨c, rfl⟩
      exact e.isCompactElement (Set.Iic.isCompactElement (htk c c.property))
    · rw [sSup_range, ← map_iSup]
      congr 1
      exact Subtype.ext (by rw [Set.Iic.coe_iSup, ← sSup_eq_iSup', hts])

/-- **Kaplansky's theorem for projective modules.** Over an essentially small preadditive
category, every projective module is the internal direct sum of a set of countably generated
submodules. -/
theorem exists_sSupIndep_of_projective [EssentiallySmall.{v} C] (P : ModCat.{v} C)
    [Projective P] :
    ∃ s : Set (Submodule P), sSupIndep s ∧ sSup s = ⊤ ∧
      ∀ d ∈ s, ∃ t : Set (Submodule P), t.Countable ∧ (∀ c ∈ t, IsCompactElement c) ∧
        sSup t = d := by
  obtain ⟨ι, X, ⟨h⟩⟩ := exists_retract_coproduct_yoneda P
  refine exists_sSupIndep_of_retract h (Submodule.iSupIndep_range_sigma_ι _)
    (Submodule.iSup_range_sigma_ι_eq_top _) fun i ↦ ⟨{Submodule.range (Sigma.ι _ i)},
      Set.countable_singleton _, ?_, sSup_singleton⟩
  rintro _ rfl
  rw [Submodule.range_yoneda]
  exact Submodule.isCompactElement_spanSingleton _

end TauCeti.ModCat
