/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.BinaryBiproducts
public import Mathlib.CategoryTheory.Retract

/-!
# Preserving indecomposability by lifting retracts

A decomposition of an image object supplies two complementary split idempotents. If each
lifts to a split idempotent and the functor is injective on endomorphisms, the lifts give
a decomposition of the original object. This only needs zero morphisms and binary
biproducts. In particular, the source category need not be idempotent complete.
-/

public section

namespace CategoryTheory.Functor

open Limits

variable {A B : Type*} [Category* A] [Category* B] [HasZeroMorphisms A] [HasZeroMorphisms B]
  [HasBinaryBiproducts A] [HasBinaryBiproducts B]

attribute [local simp] BinaryBicone.retract_left BinaryBicone.retract_right

/-- A functor injective on endomorphisms of `X` preserves its indecomposability if
every split idempotent on `G.obj X` lifts to a split idempotent on `X`. -/
theorem indecomposable_obj_of_lifts_retract (G : A ⥤ B) {X : A} (hX : Indecomposable X)
    (hinj : Function.Injective (G.map (X := X) (Y := X)))
    (hlift : ∀ {Y : B} (r : Retract Y (G.obj X)),
      ∃ Z, ∃ s : Retract Z X, G.map (s.r ≫ s.i) = r.r ≫ r.i) :
    Indecomposable (G.obj X) := by
  refine ⟨fun h ↦ hX.1 ((IsZero.iff_id_eq_zero X).mpr (hinj (h.eq_of_src _ _))),
    fun Y Z e ↦ ?_⟩
  let r := (BinaryBiproduct.bicone Y Z).retract_left.trans e.symm.retract
  let s := (BinaryBiproduct.bicone Y Z).retract_right.trans e.symm.retract
  obtain ⟨Y', r', hr⟩ := hlift r
  obtain ⟨Z', s', hs⟩ := hlift s
  -- The composite of the lifted projections maps to zero, so zero itself maps to zero.
  have hzero : G.map (0 : X ⟶ X) = 0 := by
    calc
      _ = G.map (((r'.r ≫ r'.i) ≫ (s'.r ≫ s'.i)) ≫ 0) := by rw [comp_zero]
      _ = 0 := by rw [G.map_comp, G.map_comp, hr, hs]; simp [r, s]
  have orth {P Q} (a : Retract P X) (b : Retract Q X)
      (h : G.map (a.r ≫ a.i) ≫ G.map (b.r ≫ b.i) = 0) : a.i ≫ b.r = 0 := by
    refine (cancel_epi a.r).mp ((cancel_mono b.i).mp (hinj ?_))
    rw [Category.assoc, Category.assoc, ← Category.assoc a.r, G.map_comp, h, comp_zero,
      zero_comp, hzero]
  have hrs := orth r' s' (by rw [hr, hs]; simp [r, s])
  have hsr := orth s' r' (by rw [hs, hr]; simp [r, s])
  let m := biprod.lift r'.r s'.r
  let n := biprod.desc r'.i s'.i
  have hm : r'.i ≫ m = biprod.inl := by ext <;> simp [m, hrs]
  have hn : s'.i ≫ m = biprod.inr := by ext <;> simp [m, hsr]
  have hnm : n ≫ m = 𝟙 _ := by
    refine biprod.hom_ext' _ _ ?_ ?_ <;> simp [n, hm, hn]
  -- The image of the comparison endomorphism fixes both summand inclusions.
  have fixes {P Q} (a : Retract P (G.obj X)) (b : Retract Q X)
      (ha : G.map (b.r ≫ b.i) = a.r ≫ a.i) (hb : b.i ≫ m ≫ n = b.i) :
      a.i ≫ G.map (m ≫ n) = a.i := by
    have ht : (a.r ≫ a.i) ≫ G.map (m ≫ n) = a.r ≫ a.i := by
      rw [← ha, ← G.map_comp, Category.assoc, hb]
    simpa using a.i ≫= ht
  have hmn : m ≫ n = 𝟙 _ := by
    apply hinj
    rw [G.map_id]
    apply (cancel_epi e.inv).mp
    refine biprod.hom_ext' _ _ ?_ ?_
    · simpa [r] using fixes r r' hr (by rw [← Category.assoc, hm]; simp [n])
    · simpa [s] using fixes s s' hs (by rw [← Category.assoc, hn]; simp [n])
  have hz {P Q} (a : Retract P (G.obj X)) (b : Retract Q X)
      (ha : G.map (b.r ≫ b.i) = a.r ≫ a.i) (hq : IsZero Q) : IsZero P := by
    rw [hq.eq_zero_of_src b.i, comp_zero, hzero] at ha
    exact IsZero.of_mono_eq_zero a.i (by simpa using (a.i ≫= ha.symm))
  exact (hX.2 _ _ ⟨m, n, hmn, hnm⟩).imp (hz r r' hr) (hz s s' hs)

end CategoryTheory.Functor
