/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Abelian.TorsionPair
public import TauCeti.CategoryTheory.Triangulated.TStructure.Heart.Basic

/-!
# Torsion pairs in the heart of a t-structure

Let `s` be a t-structure on a pretriangulated category `C`, with abelian heart `H`. For any
torsion pair `(T, F)` of `H`, the torsion sequence of an object of `H` is a distinguished triangle
of `C`, so the heart of `s`, as a class of objects of `C`, consists of the extensions of objects of
`F` by objects of `T`.

Let `t` and `s` be t-structures on a triangulated category with `t.le 0 ≤ s.le 0 ≤ t.le 1`, and let
the abelian category `H` be a heart of `s`, with inclusion `s.ιHeart : H ⥤ C`. The truncation
triangle for `t` of an object of `H` has its vertices in the heart of `s`, so it is a short exact
sequence of `H`. Hence the objects of `H` which are `≤ 0` for `t`, and those which are `≥ 1` for
`t`, form a torsion pair of `H`.

## Main results

* `CategoryTheory.Triangulated.TStructure.heart_eq_extensionProduct`: the heart of `s` consists of
  the objects `X` sitting in a distinguished triangle `A ⟶ X ⟶ B ⟶ A⟦1⟧` with `A` in `T` and `B`
  in `F`, for any torsion pair `(T, F)` of a heart of `s`.
* `CategoryTheory.Triangulated.TStructure.torsionPair_inverseImage_ιHeart`: the torsion pair of a
  heart of `s` defined by `t`.
-/

public section

namespace CategoryTheory.Triangulated.TStructure

open Abelian Limits Pretriangulated

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  {t s : TStructure C}

/-- Let `(T, F)` be a torsion pair of a heart `H` of `s`. An object of `C` lies in the heart of `s`
if and only if it sits in a distinguished triangle `A ⟶ X ⟶ B ⟶ A⟦1⟧` with `A` isomorphic to an
object of `T` and `B` isomorphic to an object of `F`. -/
theorem heart_eq_extensionProduct {H : Type*} [Category* H] [Abelian H] [s.Heart H]
    {T F : ObjectProperty H} (h : TorsionPair T F) :
    s.heart = (T.map s.ιHeart).extensionProduct (F.map s.ιHeart) := by
  refine le_antisymm (fun X hX ↦ ?_) (ObjectProperty.extensionProduct_le_of_isTriangulatedClosed₂
    (fun _ ⟨Y, _, ⟨e⟩⟩ ↦ s.heart.prop_of_iso e (s.ιHeart_obj_mem Y))
    fun _ ⟨Y, _, ⟨e⟩⟩ ↦ s.heart.prop_of_iso e (s.ιHeart_obj_mem Y))
  -- The torsion sequence of `X` is a distinguished triangle.
  obtain ⟨Y, ⟨e⟩⟩ := s.exists_iso_ιHeart_obj H hX
  obtain ⟨A, B, i, p, w, hS, hA, hB⟩ := h.exists_shortExact Y
  obtain ⟨δ, hδ⟩ := s.exists_distTriang_of_shortExact hS
  exact ObjectProperty.prop_of_iso _ e
    ⟨_, _, _, _, _, hδ, T.prop_map_obj _ hA, F.prop_map_obj _ hB⟩

/-- Let `t` and `s` be t-structures such that `t.le 0 ≤ s.le 0` and `t.ge 1 ≤ s.ge 0`, or
equivalently `t.le 0 ≤ s.le 0 ≤ t.le 1`, and let `H` be a heart of `s`. Then the objects of `H`
whose image in `C` is `≤ 0` for `t`, and those whose image is `≥ 1` for `t`, form a torsion pair of
`H`. -/
theorem torsionPair_inverseImage_ιHeart {H : Type*} [Category* H] [Abelian H] [s.Heart H]
    (hle : t.le 0 ≤ s.le 0) (hge : t.ge 1 ≤ s.ge 0) :
    TorsionPair ((t.le 0).inverseImage (s.ιHeart (H := H)))
      ((t.ge 1).inverseImage (s.ιHeart (H := H))) := by
  refine .of_le_rightOrthogonal (fun Y hY X f hX ↦ ?_) fun X ↦ ?_
  · rw [ObjectProperty.prop_inverseImage_iff] at hX hY
    exact s.ιHeart.map_injective
      ((t.zero' (s.ιHeart.map f) hX hY).trans (s.ιHeart.map_zero _ _).symm)
  · -- The vertices of the truncation triangle of `X` for `t` lie in the heart of `s`.
    obtain ⟨A, B, hA, hB, f, g, δ, hT⟩ := t.exists_triangle_zero_one (s.ιHeart.obj X)
    have hA' : s.IsLE A 0 := ⟨hle A hA⟩
    have hB' : s.IsGE B 0 := ⟨hge B hB⟩
    have : s.IsGE A 0 := s.isGE₁ _ hT 0 (by dsimp; infer_instance) (s.isGE_of_ge B (0 - 1) 0)
    have : s.IsLE B 0 := s.isLE₃ _ hT 0 (s.isLE_of_le A 0 (0 + 1)) (by dsimp; infer_instance)
    obtain ⟨A', ⟨eA⟩⟩ := s.exists_iso_ιHeart_obj H ((s.mem_heart_iff A).2 ⟨‹_›, ‹_›⟩)
    obtain ⟨B', ⟨eB⟩⟩ := s.exists_iso_ιHeart_obj H ((s.mem_heart_iff B).2 ⟨‹_›, ‹_›⟩)
    have hw : f ≫ g = 0 := comp_distTriang_mor_zero₁₂ _ hT
    have hS : (ShortComplex.mk (s.ιHeart.preimage (eA.hom ≫ f)) (s.ιHeart.preimage (g ≫ eB.inv))
        (s.ιHeart.map_injective (by simp [reassoc_of% hw]))).ShortExact :=
      (s.shortExact_iff_exists_distTriang _).2 ⟨eB.hom ≫ δ ≫ eA.inv⟦1⟧',
        by simpa using distinguished_mk_of_iso hT eA.symm (Iso.refl _) eB.symm⟩
    exact ⟨_, _, _, _, _, hS,
      (ObjectProperty.prop_inverseImage_iff _ _ _).2 ((t.le 0).prop_of_iso eA.symm hA),
      (ObjectProperty.prop_inverseImage_iff _ _ _).2 ((t.ge 1).prop_of_iso eB.symm hB)⟩

end CategoryTheory.Triangulated.TStructure
