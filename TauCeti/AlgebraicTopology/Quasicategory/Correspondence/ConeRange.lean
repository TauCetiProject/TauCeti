/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Correspondence.NerveCone
import TauCeti.AlgebraicTopology.SimplicialSet.Join.Pushout

/-!
# Images of subcomplexes under coning

Coning a nonempty finite union of subcomplexes gives the union of their
cones. To factor a diagram through a subcone, it suffices to check its
restriction away from the least element.
-/

public section

universe u v

open CategoryTheory Simplicial

namespace SSet.nerveCone

variable {P : Type u} [PartialOrder P] {b : P} {hb : IsBot b}

/-- Restriction of the cone isomorphism to a subcomplex of the base. -/
noncomputable def subcone (hb : IsBot b) (V : (base hb : SSet).Subcomplex) :
    join Δ[0] (V : SSet) ⟶ nerve P :=
  join.map (𝟙 Δ[0]) V.ι ≫ (iso hb).hom

lemma subcone_eq (V : (base hb : SSet).Subcomplex) :
    subcone hb V = extend (V.ι ≫ (base hb).ι) hb :=
  map_iso_hom hb _

@[reassoc (attr := simp)]
lemma map_subcone {V W : (base hb : SSet).Subcomplex} (h : V ≤ W) :
    join.map (𝟙 Δ[0]) (Subcomplex.homOfLE h) ≫ subcone hb W = subcone hb V := by
  rw [subcone_eq, subcone_eq, map_extend, Subcomplex.homOfLE_ι_assoc]

lemma range_subcone_mono (hb : IsBot b) :
    Monotone (fun V ↦ Subcomplex.range (subcone hb V)) := by
  intro V W h
  dsimp only
  rw [← map_subcone h]
  exact Subfunctor.range_comp_le _ _

/-- The coning operation respects the union of two subcomplexes. -/
lemma range_subcone_sup_le (V W : (base hb : SSet).Subcomplex)
    {A : (nerve P).Subcomplex} (hv : Subcomplex.range (subcone hb V) ≤ A)
    (hw : Subcomplex.range (subcone hb W) ≤ A) :
    Subcomplex.range (subcone hb (V ⊔ W)) ≤ A := by
  have sq : Subcomplex.BicartSq (V ⊓ W) V W (V ⊔ W) := ⟨rfl, rfl⟩
  have H := join.isPushout_map_id_left Δ[0] sq.isPushout
  let r := Subcomplex.lift (subcone hb V) hv
  let s := Subcomplex.lift (subcone hb W) hw
  have e : join.map (𝟙 Δ[0]) (Subcomplex.homOfLE (inf_le_left : V ⊓ W ≤ V)) ≫ r =
      join.map (𝟙 Δ[0]) (Subcomplex.homOfLE (inf_le_right : V ⊓ W ≤ W)) ≫ s := by
    apply (cancel_mono A.ι).mp
    simp [r, s]
  have h : H.desc r s e ≫ A.ι = subcone hb (V ⊔ W) := by
    apply H.hom_ext
    · rw [H.inl_desc_assoc, Subcomplex.lift_ι, map_subcone]
    · rw [H.inr_desc_assoc, Subcomplex.lift_ι, map_subcone]
  rw [← h]
  exact (Subfunctor.range_comp_le _ _).trans_eq (Subfunctor.range_ι _)

/-- Coning a finite nonempty union creates no new mixed simplices. -/
lemma range_subcone_iSup_le {ι : Type v} [Finite ι] [Nonempty ι]
    (V : ι → (base hb : SSet).Subcomplex)
    {A : (nerve P).Subcomplex} (h : ∀ i, Subcomplex.range (subcone hb (V i)) ≤ A) :
    Subcomplex.range (subcone hb (⨆ i, V i)) ≤ A := by
  classical
  let _ := Fintype.ofFinite ι
  suffices ∀ S : Finset ι, S.Nonempty → Subcomplex.range (subcone hb (S.sup V)) ≤ A by
    have he : Finset.univ.sup V = ⨆ i, V i := by
      rw [Finset.sup_eq_iSup]
      simp
    rw [← he]
    exact this _ Finset.univ_nonempty
  intro S hs
  induction hs using Finset.Nonempty.cons_induction with
  | singleton i => rw [Finset.sup_singleton]; exact h i
  | cons i S _ _ ih =>
    rw [Finset.sup_cons]
    exact range_subcone_sup_le _ _ (h i) ih

/-- A map into the nerve factors through a subcone if its part over the
base does. -/
lemma range_le_subcone {X : SSet.{u}} (f : X ⟶ nerve P) (V : (base hb : SSet).Subcomplex)
    (h : ∀ (Y : SSet.{u}) (j : Y ⟶ X) (g : Y ⟶ (base hb : SSet)),
      j ≫ f = g ≫ (base hb).ι → Subcomplex.range g ≤ V) :
    Subcomplex.range f ≤ Subcomplex.range (subcone hb V) := by
  let F := f ≫ (iso hb).inv
  let q := F ≫ join.π _ _
  let B := joinFiber q 1
  obtain ⟨g, hg⟩ := join.exists_comp_inr_eq_iff.mpr
    (show (B.ι ≫ F) ≫ join.π _ _ = _ by rw [Category.assoc]; exact joinFiber_ι_comp q 1)
  have hr : Subcomplex.range g ≤ V := by
    apply h _ B.ι
    rw [← inr_iso_hom, ← Category.assoc, hg, Category.assoc]
    simp [F]
  let d : JoinData X Δ[0] (V : SSet) :=
    ⟨q, stdSimplex.isTerminalObj₀.from _, Subcomplex.lift g hr⟩
  have he : F = join.homEquiv.symm d ≫ join.map (𝟙 Δ[0]) V.ι := by
    apply join.hom_ext_joinFiber_one
    · rw [Category.assoc (join.homEquiv.symm d), join.map_π,
        ← join.homEquiv_p (join.homEquiv.symm d),
        Equiv.apply_symm_apply]
    · change B.ι ≫ F = (joinFiber d.p 1).ι ≫ _
      rw [← Category.assoc (joinFiber d.p 1).ι (join.homEquiv.symm d),
        join.joinFiber_one_ι_comp_homEquiv_symm,
        Category.assoc, join.inr_map]
      exact hg.symm.trans (Subcomplex.lift_ι_assoc g hr _).symm
  have hh : join.homEquiv.symm d ≫ subcone hb V = f := by
    rw [subcone, ← Category.assoc, ← he]
    simp [F]
  have H := Subfunctor.range_comp_le (join.homEquiv.symm d) (subcone hb V)
  rw [hh] at H
  exact H

end SSet.nerveCone
