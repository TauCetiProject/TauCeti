/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Correspondence.ConeDescent
public import TauCeti.AlgebraicTopology.Quasicategory.Correspondence.NerveCone

/-!
# Completing diagrams by adjoining a least element

Restrict a diagram on a poset to the complement of its least element. A
partial choice of the cone at the missing object, prescribed on a union of
subcomplexes, extends strictly if a limit over the complement remains a limit
on all nonempty intersections. This is useful when extending interval diagrams
with prescribed values on the faces of an inner horn.
-/

@[expose] public section

universe u v

open CategoryTheory Simplicial

namespace SSet.nerveCone

variable {P : Type u} [PartialOrder P] {b : P} {C : SSet.{u}} {L : SSet.{u}}

/-- Regard a diagram as a cone with apex its value at the least element. -/
noncomputable def cone (hb : IsBot b) (g : nerve P ⟶ C) :
    (slice ((base hb).ι ≫ g)) _⦋0⦌ :=
  slice.objEquiv.symm ⟨(iso hb).hom ≫ g, by rw [inr_iso_hom_assoc]⟩

lemma cone_val (hb : IsBot b) (g : nerve P ⟶ C) :
    (slice.objEquiv (cone hb g)).val = (iso hb).hom ≫ g := by
  rw [cone, Equiv.apply_symm_apply]

/-- Complete a prescribed partial diagram from any extension of its cone.
The apex is not changed even up to a choice of equivalence. -/
theorem exists_completion (hb : IsBot b) (p : (base hb : SSet) ⟶ C)
    (i : L ⟶ (base hb : SSet)) (s : join Δ[0] L ⟶ C)
    (c : (slice p) _⦋0⦌) (hc : slice.IsLimit p c)
    (he : join.map (𝟙 Δ[0]) i ≫ (slice.objEquiv c).val = s) :
    ∃ g : nerve P ⟶ C, (base hb).ι ≫ g = p ∧
      extend (i ≫ (base hb).ι) hb ≫ g = s ∧
      slice.IsLimit _ (cone hb g) := by
  let g := (iso hb).inv ≫ (slice.objEquiv c).val
  have hg : (iso hb).hom ≫ g = (slice.objEquiv c).val := Iso.hom_inv_id_assoc _ _
  have hp : (base hb).ι ≫ g = p := by
    rw [← inr_iso_hom, Category.assoc, hg, (slice.objEquiv c).property]
  refine ⟨g, hp, ?_, ?_⟩
  · rw [← map_iso_hom, Category.assoc, hg, he]
  · rw [slice.isLimit_iff_rlp_map_inr] at hc ⊢
    exact (slice.rlp_map_iff_of_eq _ _ ((cone_val hb g).trans hg) _ _).mpr hc

variable [Quasicategory C] {ι : Type v} [Finite ι] [Nonempty ι]

/-- Cone completion over a finite cover of the prescribed part. The
compatibility condition only involves the diagram of proper objects. -/
theorem exists_completion_iSup (hb : IsBot b) (p : (base hb : SSet) ⟶ C)
    (V : ι → (base hb : SSet).Subcomplex)
    (c : (slice p) _⦋0⦌) (hc : slice.IsLimit p c)
    (h : ∀ S : Finset ι, S.Nonempty → slice.IsLimit ((S.inf V).ι ≫ p)
      ((slice.map (S.inf V).ι (𝟙 C) (by simp)).app _ c))
    (d : (slice ((⨆ j, V j).ι ≫ p)) _⦋0⦌) (j : ι)
    (hd : slice.IsLimit ((V j).ι ≫ p)
      ((slice.map (Subcomplex.homOfLE (le_iSup V j)) (𝟙 C) (by simp)).app _ d)) :
    ∃ g : nerve P ⟶ C, (base hb).ι ≫ g = p ∧
      extend ((⨆ j, V j).ι ≫ (base hb).ι) hb ≫ g = (slice.objEquiv d).val ∧
      slice.IsLimit _ (cone hb g) := by
  obtain ⟨e, hlim, he⟩ := hc.exists_extension_iSup V h d j hd
  apply exists_completion hb p _ _ e hlim
  rw [← he, slice.objEquiv_map_app_coe, Category.comp_id]

omit [Quasicategory C] in
/-- An extension of the base and the partial cone is an extension of the
original map on their union. -/
theorem eq_of_base_and_cone (hb : IsBot b) (i : L ⟶ (base hb : SSet))
    {A : SSet.{u}} (u : A ⟶ nerve P) [Mono u] (a : (base hb : SSet) ⟶ A)
    (d : join Δ[0] L ⟶ A) (ha : a ≫ u = (base hb).ι)
    (hd : d ≫ u = extend (i ≫ (base hb).ι) hb)
    (hu : Subcomplex.range u ≤ base hb ⊔ Subcomplex.range (extend (i ≫ (base hb).ι) hb))
    {f : A ⟶ C} {g : nerve P ⟶ C} (h : (base hb).ι ≫ g = a ≫ f)
    (k : extend (i ≫ (base hb).ι) hb ≫ g = d ≫ f) : u ≫ g = f := by
  rw [← ha, Category.assoc] at h
  rw [← hd, Category.assoc] at k
  ext n x
  have hx := hu n (show u.app n x ∈ (Subcomplex.range u).obj n from ⟨x, rfl⟩)
  rcases hx with hx | ⟨y, hy⟩
  · let y : (base hb : SSet).obj n := ⟨u.app n x, hx⟩
    have he : a.app n y = x := by
      apply (mono_iff_injective (u.app n)).mp inferInstance
      rw [← types_comp_apply, ← NatTrans.comp_app, ha]
      rfl
    rw [← he]
    exact congrArg (fun t ↦ t.app n y) h
  · have he : d.app n y = x := by
      apply (mono_iff_injective (u.app n)).mp inferInstance
      rw [← types_comp_apply, ← NatTrans.comp_app, hd]
      exact hy
    rw [← he]
    exact congrArg (fun t ↦ t.app n y) k

/-- Extend a map on the union of the base and a partial cone. This formulation
does not require the source itself to be presented as a subcomplex. -/
theorem exists_extension_iSup (hb : IsBot b) (V : ι → (base hb : SSet).Subcomplex)
    {A : SSet.{u}} (u : A ⟶ nerve P) [Mono u] (a : (base hb : SSet) ⟶ A)
    (d : join Δ[0] (⨆ i, V i).toSSet ⟶ A) (ha : a ≫ u = (base hb).ι)
    (hd : d ≫ u = extend ((⨆ i, V i).ι ≫ (base hb).ι) hb)
    (hu : Subcomplex.range u ≤ base hb ⊔
      Subcomplex.range (extend ((⨆ i, V i).ι ≫ (base hb).ι) hb))
    (f : A ⟶ C) (c : (slice (a ≫ f)) _⦋0⦌) (hc : slice.IsLimit _ c)
    (h : ∀ S : Finset ι, S.Nonempty → slice.IsLimit ((S.inf V).ι ≫ a ≫ f)
      ((slice.map (S.inf V).ι (𝟙 C) (by simp)).app _ c))
    (j : ι) (e : (slice ((V j).ι ≫ a ≫ f)) _⦋0⦌) (he : slice.IsLimit _ e)
    (hv : join.map (𝟙 Δ[0]) (Subcomplex.homOfLE (le_iSup V j)) ≫ d ≫ f =
      (slice.objEquiv e).val) :
    ∃ g : nerve P ⟶ C, u ≫ g = f ∧ slice.IsLimit _ (cone hb g) := by
  have hw : join.inr Δ[0] _ ≫ d = (⨆ i, V i).ι ≫ a := by
    apply (cancel_mono u).mp
    rw [Category.assoc, hd, inr_extend, Category.assoc, ha]
  let z : (slice ((⨆ i, V i).ι ≫ a ≫ f)) _⦋0⦌ :=
    slice.objEquiv.symm ⟨d ≫ f, by rw [← Category.assoc, hw, Category.assoc]⟩
  have hz : (slice.objEquiv z).val = d ≫ f :=
    congrArg Subtype.val (Equiv.apply_symm_apply _ _)
  have hj : (slice.map (Subcomplex.homOfLE (le_iSup V j)) (𝟙 C)
      (q := (V j).ι ≫ a ≫ f) (by simp)).app _ z = e := by
    refine slice.objEquiv.injective (Subtype.ext ?_)
    rw [slice.objEquiv_map_app_coe, hz, Category.comp_id, hv]
  obtain ⟨g, hg, hg', hl⟩ := exists_completion_iSup hb _ V c hc h z j (by rwa [hj])
  exact ⟨g, eq_of_base_and_cone hb _ u a d ha hd hu hg (hg'.trans hz), hl⟩

end SSet.nerveCone
