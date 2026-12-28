/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Hodge.Excision
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Hodge.Raised

/-!
# Mayer–Vietoris for the supports of Hodge classes

Let `U` and `V` be subfunctors of a functor `Y` on commutative `k`-algebras that cover `Y`
Zariski-locally. A Hodge class of `Y` relative to `U ∩ V` is one supported on the union of the
complements of `U` and `V`, which are disjoint. This file shows that it is the sum of a class
supported on each of the two
(`TauCeti.CommAlgCat.HodgePair.exists_eq_add_of_isZariskiLocallyTop`). It is used to decompose a
class supported at finitely many rational points into classes supported at one point.
-/

public section

open CategoryTheory Limits CategoryTheory.NatTrans

universe t u

namespace TauCeti.CommAlgCat.HodgePair

variable {k : Type u} [CommRing k] [HasExt.{t} (HodgePair.{u} k ⥤ AddCommGrpCat.{u + 1})]
  {Y : _root_.CommAlgCat.{u} k ⥤ Type u}

/-- **Mayer–Vietoris for supports.** Let `U` and `V` be subfunctors of `Y` that cover `Y`
Zariski-locally, and `W = U ∩ V`. Every Hodge class of `Y` relative to `W` is the sum of a class
relative to `U` and a class relative to `V`. -/
theorem exists_eq_add_of_isZariskiLocallyTop {U V W : Subfunctor Y} (hW : W = U ⊓ V)
    (hUV : (U ⊔ V).IsZariskiLocallyTop (forget₂ (_root_.CommAlgCat.{u} k) CommRingCat.{u})) {q : ℕ}
    (x : (cokernel (Functor.whiskerRight W.ι AddCommGrpCat.free)).RaisedHodgeCohomology.{t} q) :
    ∃ a b, x = raisedHodgeCohomologyPullback.{t} (W.relativeFreeMap U (𝟙 Y)
        ((hW.trans_le inf_le_left).trans U.preimage_id.ge)) q a +
      raisedHodgeCohomologyPullback.{t} (W.relativeFreeMap V (𝟙 Y)
        ((hW.trans_le inf_le_right).trans V.preimage_id.ge)) q b := by
  subst hW
  -- restriction to `V` is excision for `U`, as `V` and `U` cover `Y`
  have hex := raisedHodgeCohomologyPullback_bijective.{t} (q := q)
    (isExtEquivFor_uliftCoeff_whiskerLeft_relativeFreeMap.{t} V.ι U
      (by rwa [Subfunctor.range_ι, sup_comm]))
  have hV : (U ⊓ V).preimage V.ι = U.preimage V.ι := by
    ext A y
    exact and_iff_left y.property
  obtain ⟨a, ha⟩ :=
    ((raisedHodgeCohomologyPullback_relativeFreeMap_id_bijective.{t} hV q).comp hex).2
      (raisedHodgeCohomologyPullback.{t} (((U ⊓ V).preimage V.ι).relativeFreeMap _ V.ι le_rfl) q x)
  -- the difference vanishes on `V`, so it is supported off `V`
  have h0 : raisedHodgeCohomologyPullback.{t}
      (((U ⊓ V).preimage V.ι).relativeFreeMap _ V.ι le_rfl) q (x - raisedHodgeCohomologyPullback.{t}
        ((U ⊓ V).relativeFreeMap U (𝟙 Y) (inf_le_left.trans U.preimage_id.ge)) q a) = 0 := by
    rw [map_sub, ← ha, Function.comp_apply, ← raisedHodgeCohomologyPullback_comp_apply,
      ← raisedHodgeCohomologyPullback_comp_apply, Subfunctor.relativeFreeMap_comp,
      Subfunctor.relativeFreeMap_comp]
    simp only [Category.id_comp, Category.comp_id, sub_self]
  obtain ⟨b, hb⟩ := (exact_raisedHodgeCohomologyPullback.{t}
    ((U ⊓ V).shortExact_relativeFreeMap V.ι fun c ↦ (injective_of_mono (V.ι.app c)).injOn) q _).1 h0
  have hr : V = Subfunctor.range V.ι ⊔ U ⊓ V := by simp
  obtain ⟨b, rfl⟩ := (raisedHodgeCohomologyPullback_relativeFreeMap_id_bijective.{t} hr.symm q).2 b
  refine ⟨a, b, ?_⟩
  rw [← sub_eq_iff_eq_add', ← hb]
  dsimp only
  rw [← raisedHodgeCohomologyPullback_comp_apply, Subfunctor.relativeFreeMap_comp]
  simp only [Category.comp_id]

end TauCeti.CommAlgCat.HodgePair
