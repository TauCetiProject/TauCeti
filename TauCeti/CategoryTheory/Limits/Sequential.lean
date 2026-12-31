/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Functor.OfSequence
public import Mathlib.CategoryTheory.Limits.IsLimit

/-!
# Isomorphisms out of the colimit of a sequence

Let `X` receive compatible maps from a sequence `A 0 ⟶ A 1 ⟶ ⋯`. This file gives a criterion for a
map `f : X ⟶ Y` to be an isomorphism, when the sequence is isomorphic to a functor `F : ℕ ⥤ C` with
a known colimit (`CategoryTheory.Limits.IsColimit.isIso_of_nat`). The object `X` need not be given
as a colimit: it is enough that the maps `A n ⟶ X` determine the endomorphisms of `X`. The
isomorphism of sequences is given by its components, which only have to commute with the maps from
each stage to the next.
-/

public section

namespace CategoryTheory.Limits.IsColimit

/-- Let `X` receive compatible maps `t n` from a sequence `A 0 ⟶ A 1 ⟶ ⋯` which determine the
endomorphisms of `X`, and let the sequence be isomorphic to one with colimit `c`. A map `f : X ⟶ Y`
is an isomorphism if it restricts on each `A n` to the leg of `c` followed by an isomorphism `q`. -/
theorem isIso_of_nat {C : Type*} [Category* C] {F : ℕ ⥤ C} {c : Cocone F}
    (hc : IsColimit c) {A : ℕ → C} (a : ∀ n, A n ⟶ A (n + 1)) {X Y : C} (t : ∀ n, A n ⟶ X)
    (ht : ∀ n, a n ≫ t (n + 1) = t n)
    (hext : ∀ {g h : X ⟶ X}, (∀ n, t n ≫ g = t n ≫ h) → g = h) (e : ∀ n, A n ≅ F.obj n)
    (he : ∀ n, a n ≫ (e (n + 1)).hom = (e n).hom ≫ F.map (homOfLE n.le_succ)) (f : X ⟶ Y)
    (q : c.pt ≅ Y) (hf : ∀ n, t n ≫ f = (e n).hom ≫ c.ι.app n ≫ q.hom) : IsIso f := by
  let d : Cocone F :=
    { pt := X
      ι := NatTrans.ofSequence (fun n ↦ (e n).inv ≫ t n) fun n ↦ by
        simp only [Functor.const_obj_obj, Functor.const_obj_map, Category.comp_id]
        rw [Iso.eq_inv_comp, ← reassoc_of% he, Iso.hom_inv_id_assoc, ht] }
  have hd (n : ℕ) : c.ι.app n ≫ hc.desc d = (e n).inv ≫ t n := hc.fac d n
  refine ⟨q.inv ≫ hc.desc d, hext fun n ↦ ?_, ?_⟩
  · rw [reassoc_of% hf, Iso.hom_inv_id_assoc, hd, Iso.hom_inv_id_assoc, Category.comp_id]
  · rw [Category.assoc, Iso.inv_comp_eq, Category.comp_id]
    exact hc.hom_ext fun n ↦ by rw [reassoc_of% hd, hf, Iso.inv_hom_id_assoc]

end CategoryTheory.Limits.IsColimit
