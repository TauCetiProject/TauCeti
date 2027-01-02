/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Correspondence.Admissibility

/-!
# Filling inner horns of interval diagrams

An inner horn prescribes the diagram on proper intervals and part of a cone
over this diagram. A limit cone exists by the corner calculation and remains
limiting on every intersection of the prescribed interior faces by pasting.
The prescribed cone therefore extends without changing the given diagram.
-/

public section

universe u

open CategoryTheory Simplicial MonoidalCategory

namespace SSet.properIntervals

variable {α : Type} [LinearOrder α] [BoundedOrder α] [Finite α] {k : α}
  {C A : SSet.{u}} [Quasicategory C] {E : Set (C _⦋1⦌)}
  {u : A ⟶ nerve (Poset α)} {f : A ⟶ C}

/-- A limiting completion of the punctured part exists and is simultaneously
limiting on all faces that retain the three distinguished endpoints. -/
theorem Valid.exists_compatible_limit (H : Valid E u f) (hE : IsGeometricSetup C E)
    (hk₀ : k ≠ ⊥) (hk₁ : k ≠ ⊤) (a : (base α : SSet) ⟶ A)
    (ha : a ≫ u = (base α).ι) :
    ∃ c : (slice (a ≫ f)) _⦋0⦌, slice.IsLimit _ c ∧
      ∀ S : Finset (Interior k), S.Nonempty →
        slice.IsLimit ((S.inf fun j ↦ face {j.val}ᶜ).ι ≫ a ≫ f)
          ((slice.map (S.inf fun j ↦ face {j.val}ᶜ).ι (𝟙 C) (by simp)).app _ c) := by
  obtain ⟨x, y, B⟩ := Bounds.exists_of_mem (Set.mem_univ _) (Set.mem_univ _)
    (Set.mem_univ k) hk₀ hk₁
  have he : yonedaEquiv (horn₂₂.ι₁₂ ≫ (B.test ≫ (face Set.univ).ι) ≫ a ≫ f) ∈ E := by
    rw [← Category.assoc (B.test ≫ _), ← Category.assoc]
    apply H.mem (bot_le : ⊥ ≤ x) B.le
    rw [Category.assoc, Category.assoc, ha, Category.assoc, B.test_ι]
    exact Bounds.horizontal _ _ _
  obtain ⟨c, hc⟩ := B.exists_isLimit (a ≫ f) hE he
  obtain ⟨g, hg, -, hl⟩ := nerveCone.exists_completion (least α) (a ≫ f) (𝟙 _) _ c hc rfl
  have hcart := ((H.cartesianAway a ha hg).cartesian_iff_isLimit B).mpr hl
  let R (p : (base α : SSet) ⟶ C) := ∃ c : (slice p) _⦋0⦌, slice.IsLimit _ c ∧
    ∀ S : Finset (Interior k), S.Nonempty →
      slice.IsLimit ((S.inf fun j ↦ face {j.val}ᶜ).ι ≫ p)
        ((slice.map (S.inf fun j ↦ face {j.val}ᶜ).ι (𝟙 C) (by simp)).app _ c)
  change R (a ≫ f)
  rw [← hg]
  refine ⟨_, hl, fun S _ ↦ ?_⟩
  let T : Set α := S.inf fun j ↦ {j.val}ᶜ
  have ht : ⊥ ∈ T ∧ ⊤ ∈ T ∧ k ∈ T := by
    have hh : {⊥, ⊤, k} ⊆ T := by
      refine Finset.le_inf fun j _ ↦ ?_
      rintro i (rfl | rfl | rfl)
      · exact Ne.symm j.property.1
      · exact Ne.symm j.property.2.1
      · exact Ne.symm j.property.2.2
    exact ⟨hh (by simp), hh (by simp), hh (by simp)⟩
  obtain ⟨v, w, D⟩ := Bounds.exists_of_mem ht.1 ht.2.1 ht.2.2 hk₀ hk₁
  let L (U : (base α : SSet.{u}).Subcomplex) := slice.IsLimit (U.ι ≫ (base α).ι ≫ g)
    ((slice.map U.ι (𝟙 C) (by simp)).app _ (nerveCone.cone (least α) g))
  change L _
  rw [← face_inf]
  exact (D.isLimit_restrict_iff g).mpr (hcart bot_le D.le le_top)

/-- The prescribed part is already a limit over each of the interior faces. -/
theorem Valid.isLimit_face [Mono u] (H : Valid E u f) (hk₀ : k ≠ ⊥) (hk₁ : k ≠ ⊤)
    (a : (base α : SSet) ⟶ A) (ha : a ≫ u = (base α).ι)
    (d : join Δ[0] (partialBase k : SSet) ⟶ A)
    (hd : d ≫ u = nerveCone.extend ((partialBase k).ι ≫ (base α).ι) (least α))
    (r : Interior k) :
    ∃ e : (slice ((face {r.val}ᶜ).ι ≫ a ≫ f)) _⦋0⦌, slice.IsLimit _ e ∧
      join.map (𝟙 Δ[0]) (Subcomplex.homOfLE
        (le_iSup (fun j : Interior k ↦ face {j.val}ᶜ) r)) ≫ d ≫ f = (slice.objEquiv e).val := by
  obtain ⟨x, y, B⟩ := Bounds.exists_of_mem (S := {r.val}ᶜ) (Ne.symm r.property.1)
    (Ne.symm r.property.2.1) (Ne.symm r.property.2.2) hk₀ hk₁
  let i := Subcomplex.homOfLE (le_iSup (fun j : Interior k ↦ face.{u} {j.val}ᶜ) r)
  let t := join.map (𝟙 Δ[0]) i ≫ d
  have ht : t ≫ u = nerveCone.extend ((face {r.val}ᶜ).ι ≫ (base α).ι) (least α) := by
    unfold t
    erw [Category.assoc, hd, nerveCone.map_extend]
    congr 1
  have ht' : join.inr Δ[0] _ ≫ t = (face {r.val}ᶜ).ι ≫ a := by
    apply (cancel_mono u).mp
    rw [Category.assoc, ht, nerveCone.inr_extend, Category.assoc, ha]
  let e : (slice ((face {r.val}ᶜ).ι ≫ a ≫ f)) _⦋0⦌ :=
    slice.objEquiv.symm ⟨t ≫ f, by rw [← Category.assoc, ht', Category.assoc]⟩
  have he : (slice.objEquiv e).val = t ≫ f :=
    congrArg Subtype.val (Equiv.apply_symm_apply _ _)
  refine ⟨e, ?_, by rw [he]; exact (Category.assoc _ _ _).symm⟩
  let s := square.coneIso.inv ≫ join.map (𝟙 Δ[0]) B.test ≫ t
  have hs : s ≫ u = B.corner := by
    unfold s
    rw [Category.assoc, Category.assoc, ht, B.map_test, Iso.inv_hom_id_assoc]
  refine (B.isLimit_iff e (s ≫ f) ?_).mpr (H.square bot_le B.le le_top s hs)
  unfold s
  rw [he, ← Category.assoc square.coneIso.hom, Iso.hom_inv_id_assoc, Category.assoc]

/-- **Inner horn extension for interval diagrams.** In dimension at least
three, a diagram on the union of the prescribed faces extends to the entire
interval poset, with admissible horizontal edges and Cartesian rectangles.
The index of the missing face is any interior point. -/
theorem Valid.exists_extension [Mono u] [Nonempty (Interior k)] (H : Valid E u f)
    (hE : IsGeometricSetup C E) (hk₀ : k ≠ ⊥) (hk₁ : k ≠ ⊤)
    (hu : Subcomplex.range u = hornSupport k) :
    ∃ g : nerve (Poset α) ⟶ C, u ≫ g = f ∧
      (∀ ⦃i j l : α⦄ (h : i ≤ j) (e : j ≤ l), yonedaEquiv (step h e ≫ g) ∈ E) ∧
      Cartesian g := by
  have hs := hu.trans (hornSupport_eq hk₀ hk₁)
  obtain ⟨a, ha⟩ := (Subcomplex.exists_comp_eq_iff_range_le (base α).ι u).mpr
    ((Subfunctor.range_ι _).le.trans (le_sup_left.trans hs.ge))
  obtain ⟨d, hd⟩ := (Subcomplex.exists_comp_eq_iff_range_le
    (nerveCone.extend ((partialBase k).ι ≫ (base α).ι) (least α)) u).mpr
    (le_sup_right.trans hs.ge)
  obtain ⟨c, hc, h⟩ := H.exists_compatible_limit hE hk₀ hk₁ a ha
  obtain ⟨r⟩ := ‹Nonempty (Interior k)›
  obtain ⟨e, he, hv⟩ := H.isLimit_face hk₀ hk₁ a ha d hd r
  obtain ⟨g, hg, hl⟩ := nerveCone.exists_extension_iSup (least α)
    (fun j : Interior k ↦ face {j.val}ᶜ) u a d ha hd hs.le f c hc h r e he hv
  refine ⟨g, hg, fun _ _ _ h e ↦ H.step_mem hE hk₀ hk₁ hu.ge hg h e, ?_⟩
  obtain ⟨x, y, B⟩ := Bounds.exists_of_mem (Set.mem_univ _) (Set.mem_univ _)
    (Set.mem_univ k) hk₀ hk₁
  have hbase : (base α).ι ≫ g = a ≫ f := by rw [← ha, Category.assoc, hg]
  exact ((H.cartesianAway a ha hbase).cartesian_iff_isLimit B).mpr hl

end SSet.properIntervals
