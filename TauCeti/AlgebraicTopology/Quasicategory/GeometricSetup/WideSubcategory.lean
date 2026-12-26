/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.GeometricSetup

/-!
# The wide subcategory of a geometric setup

The simplices all of whose edges are admissible form a simplicial subset. Its inclusion
is an inner fibration, since the only edge missing from an inner horn occurs in dimension
two and is a composite. In particular the admissible morphisms form a quasicategory when
the ambient simplicial set is a quasicategory.
-/

@[expose] public section

universe u

open CategoryTheory Simplicial Opposite

namespace SSet

variable {C D : SSet.{u}} {E : Set (C _⦋1⦌)} {F : Set (D _⦋1⦌)}

/-- The simplicial subset of all simplices whose edges lie in `E`. -/
def wideSubcategory (C : SSet.{u}) (E : Set (C _⦋1⦌)) : C.Subcomplex where
  obj n := {s | ∀ a : ⦋1⦌ ⟶ n.unop, C.map a.op s ∈ E}
  map θ s hs a := by simpa using hs (a ≫ θ.unop)

lemma mem_wideSubcategory_iff {n : SimplexCategoryᵒᵖ} (s : C.obj n) :
    s ∈ (wideSubcategory C E).obj n ↔ ∀ a : ⦋1⦌ ⟶ n.unop, C.map a.op s ∈ E := Iff.rfl

lemma le_wideSubcategory_iff (A : C.Subcomplex) :
    A ≤ wideSubcategory C E ↔ A.obj (op ⦋1⦌) ⊆ E := by
  refine ⟨fun h s hs ↦ ?_, fun h _ _ hs a ↦ h (A.map a.op hs)⟩
  simpa using (mem_wideSubcategory_iff _).mp (h _ hs) (𝟙 _)

lemma range_le_wideSubcategory_iff (f : D ⟶ C) :
    Subcomplex.range f ≤ wideSubcategory C E ↔ ∀ s : D _⦋1⦌, f.app _ s ∈ E := by
  rw [le_wideSubcategory_iff]
  exact ⟨fun h s ↦ h ⟨s, rfl⟩, by rintro h _ ⟨s, rfl⟩; exact h s⟩

/-- Functors preserving the specified classes of edges restrict to the wide subcategories. -/
def wideSubcategory.map (f : C ⟶ D) (hf : Set.MapsTo (f.app (op ⦋1⦌)) E F) :
    (wideSubcategory C E : SSet) ⟶ (wideSubcategory D F : SSet) :=
  Subcomplex.lift ((wideSubcategory C E).ι ≫ f)
    ((range_le_wideSubcategory_iff _).2 fun s ↦ hf
      ((le_wideSubcategory_iff _).mp le_rfl s.property))

@[reassoc (attr := simp)]
lemma wideSubcategory.map_ι (f : C ⟶ D) (hf : Set.MapsTo (f.app (op ⦋1⦌)) E F) :
    wideSubcategory.map f hf ≫ (wideSubcategory D F).ι = (wideSubcategory C E).ι ≫ f := rfl

namespace IsGeometricSetup

variable (hE : IsGeometricSetup C E)

include hE

lemma mem_wideSubcategory_zero (x : C _⦋0⦌) : x ∈ (wideSubcategory C E).obj (op ⦋0⦌) :=
  (le_wideSubcategory_iff _).mpr hE.core_obj_subset _ (mem_core_obj_zero _)

lemma mem_wideSubcategory_one_iff (s : C _⦋1⦌) :
    s ∈ (wideSubcategory C E).obj (op ⦋1⦌) ↔ s ∈ E := by
  refine ⟨fun h ↦ (le_wideSubcategory_iff _).mp le_rfl h, fun h a ↦ ?_⟩
  obtain ⟨i, rfl⟩ | rfl := SimplexCategory.eq_of_one_to_one a
  · exact hE.mem_of_isEquivalence (Edge.mk' _) (Edge.isEquivalence_mk'_map_of_eq _ _ rfl)
  · simpa

/-- Admissibility of the short edges implies admissibility of the long edge. -/
lemma mem_of_δ_two_of_δ_zero {s : C _⦋2⦌} (ha : C.δ 2 s ∈ E) (hb : C.δ 0 s ∈ E) :
    C.δ 1 s ∈ E := by
  obtain ⟨_, _, _, _, _, _, t, rfl⟩ := Edge.CompStruct.exists_of_simplex s
  rw [t.d₂] at ha
  rw [t.d₀] at hb
  rw [t.d₁]
  exact hE.mem_of_compStruct t ha hb

lemma mem_wideSubcategory_two_iff (s : C _⦋2⦌) :
    s ∈ (wideSubcategory C E).obj (op ⦋2⦌) ↔ C.δ 2 s ∈ E ∧ C.δ 0 s ∈ E := by
  refine ⟨fun h ↦ ⟨h (SimplexCategory.δ 2), h (SimplexCategory.δ 0)⟩, ?_⟩
  rintro ⟨ha, hb⟩ a
  obtain rfl | rfl | rfl | ⟨i, rfl⟩ := SimplexCategory.eq_of_one_to_two' a
  · exact hb
  · exact hE.mem_of_δ_two_of_δ_zero ha hb
  · exact ha
  · exact hE.mem_of_isEquivalence (Edge.mk' _) (Edge.isEquivalence_mk'_map_of_eq _ _ rfl)

private lemma range_le_of_horn₂₁ {a : (Λ[2, 1] : SSet) ⟶ (wideSubcategory C E : SSet)}
    {b : Δ[2] ⟶ C} (sq : CommSq a Λ[2, 1].ι (wideSubcategory C E).ι b) :
    Subcomplex.range b ≤ wideSubcategory C E := by
  rw [Subcomplex.range_eq_ofSimplex, Subcomplex.ofSimplex_le_iff, hE.mem_wideSubcategory_two_iff]
  have H (i : Fin 3) (hi : i ≠ 1) : C.δ i (yonedaEquiv b) ∈ E := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, ← horn.ι_ι 1 i hi, Category.assoc, ← sq.w,
      ← Category.assoc, yonedaEquiv_comp]
    exact (hE.mem_wideSubcategory_one_iff _).mp (yonedaEquiv (horn.ι 1 i hi ≫ a)).property
  exact ⟨H 2 (by decide), H 0 (by decide)⟩

/-- The wide subcategory lifts inner horns relative to the ambient simplicial set. -/
lemma innerFibration_ι : InnerFibration (wideSubcategory C E).ι where
  mem := by
    rintro _ _ _ ⟨i, h0, hn⟩
    constructor
    intro a b sq
    have hb : Subcomplex.range b ≤ wideSubcategory C E := by
      rename_i n
      obtain _ | n := n
      · obtain rfl : i = 1 := by
          rw [Fin.lt_def] at h0 hn
          ext
          simp at h0 hn ⊢
          lia
        exact hE.range_le_of_horn₂₁ sq
      · apply (range_le_wideSubcategory_iff _).mpr
        intro y
        have hy : y ∈ Λ[_, i].obj (op ⦋1⦌) := horn_obj_eq_univ i 1 (by lia) ▸ Set.mem_univ y
        have H : b.app _ y = (a.app _ ⟨y, hy⟩).val := congr($(sq.w).app _ ⟨y, hy⟩).symm
        rw [H]
        exact (hE.mem_wideSubcategory_one_iff _).mp (a.app _ ⟨y, hy⟩).property
    exact ⟨⟨{ l := Subcomplex.lift b hb
              fac_left := by rw [← cancel_mono (Subcomplex.ι _)]; simp [sq.w] }⟩⟩

/-- The admissible edges of a geometric setup span a quasicategory. -/
theorem quasicategory_wideSubcategory [Quasicategory C] :
    Quasicategory (wideSubcategory C E : SSet) := by
  have := hE.innerFibration_ι
  exact quasicategory_of_innerFibration (wideSubcategory C E).ι

end IsGeometricSetup

end SSet
