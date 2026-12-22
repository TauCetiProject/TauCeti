/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.ObjectProperty.Map
public import TauCeti.CategoryTheory.Triangulated.Slicing.Filtration.Map
public import TauCeti.CategoryTheory.Triangulated.Slicing.Metric
import TauCeti.CategoryTheory.Limits.Shapes.ZeroMorphisms

/-!
# The image of a slicing under a triangulated equivalence

Let `F : C ⥤ D` be an equivalence of pretriangulated categories that is a triangulated functor. It
carries a slicing `s` of `C` to the slicing `s.map F` of `D` whose slice of phase `φ` is the
essential image `F(P(φ))` of the slice `P(φ)` of `s`. The functor moves objects and keeps phases:
it carries a Harder–Narasimhan filtration of `E` for `s` to one of `F.obj E` for `s.map F` with the
same phases (`TauCeti.HNFiltration.map`). For `D = C` this is the action of triangulated
autoequivalences on slicings.

An equivalence is given here by a functor `F` with `[F.IsEquivalence]`, so that identity functors
and composites need no further data. For `Φ : C ≌ D`, take `F = Φ.functor`.

## Main definitions

* `TauCeti.Slicing.map`: the image of a slicing under a triangulated equivalence.

## Main results

* `TauCeti.Slicing.map_P_obj_iff`: `F.obj E` lies in the slice of `s.map F` of phase `φ` exactly
  when `E` lies in the slice of `s` of phase `φ`.
* `TauCeti.Slicing.map_id`, `TauCeti.Slicing.map_map`, `TauCeti.Slicing.map_congr`: `s.map` is
  compatible with identity functors, with composition and with isomorphisms of functors.
* `TauCeti.Slicing.phiPlus_map_obj`, `TauCeti.Slicing.phiMinus_map_obj`: the extreme phases of
  `F.obj E` for `s.map F` are those of `E` for `s`.
* `TauCeti.Slicing.isometry_map`: `s ↦ s.map F` is an isometry for the generalised metric on
  slicings.

## References

* Tom Bridgeland, *Stability conditions on triangulated categories*, Ann. of Math. 166 (2007),
  Lemma 8.2.
* `derived-alg-geo-lean`, https://github.com/chris-dare-dev/derived-alg-geo-lean, at commit
  `0f72cbc2`, folder `DerivedAlgGeo/CategoryTheory/Triangulated/StabilityCondition/` (MIT licence):
  `Slicing.mapEquiv` in `Symmetry/Autoequivalence/Slicing/Transport.lean` is the counterpart of
  `Slicing.map`; `TriEquiv.act_id`, `act_comp` and `act_congr` in
  `Symmetry/Autoequivalence/Slicing/Quotient.lean` are those of `Slicing.map_id`, `map_map` and
  `map_congr`; `mapEquiv_phiPlus`, `mapEquiv_phiMinus` and `mapEquiv_slicingDist` in
  `Metric/Isometry/Phase.lean` are those of `Slicing.phiPlus_map_obj`, `phiMinus_map_obj` and
  `edist_map_map`.
-/

public section

namespace TauCeti

open CategoryTheory Limits Pretriangulated

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  {D : Type*} [Category* D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]

namespace Slicing

variable (s t : Slicing C) (F : C ⥤ D) [F.IsEquivalence] [F.CommShift ℤ] [F.IsTriangulated]

/-- The image of a slicing `s` of `C` under a triangulated equivalence `F : C ⥤ D`: the slicing of
`D` whose slice of phase `φ` is the essential image under `F` of the slice of `s` of phase `φ`. -/
def map : Slicing D where
  P φ := (s.P φ).map F
  isClosedUnderIsomorphisms _ := inferInstance
  containsZero _ := inferInstance
  shift_iff φ X := by
    let e := F.objObjPreimageIso X
    rw [← ((s.P (φ + 1)).map F).prop_iff_of_iso
        ((F.commShiftIso (1 : ℤ)).app _ ≪≫ (shiftFunctor D (1 : ℤ)).mapIso e),
      ← ((s.P φ).map F).prop_iff_of_iso e]
    simp
  hom_eq_zero _ _ h _ _ := by
    rintro ⟨A, hA, ⟨a⟩⟩ ⟨B, hB, ⟨b⟩⟩ f
    have := s.hom_eq_zero h hA hB (F.preimage (a.hom ≫ f ≫ b.inv))
    simpa using congrArg F.map this
  nonempty_hnFiltration E := (s.nonempty_hnFiltration (F.objPreimage E)).map fun G ↦
    (G.map F fun i ↦ (s.P _).prop_map_obj F (G.mem_factor i)).ofIso (F.objObjPreimageIso E)

/-- The slice of `s.map F` of phase `φ` is the essential image under `F` of the slice of `s` of
phase `φ`. -/
@[simp]
lemma map_P (φ : ℝ) : (s.map F).P φ = (s.P φ).map F :=
  (rfl)

/-- `F.obj E` lies in the slice of `s.map F` of phase `φ` exactly when `E` lies in the slice of `s`
of phase `φ`: the equivalence preserves and reflects semistable objects and their phases. -/
theorem map_P_obj_iff {φ : ℝ} {E : C} : (s.map F).P φ (F.obj E) ↔ s.P φ E := by
  simp

/-- The image of a slicing under the identity functor is the slicing itself. -/
@[simp]
theorem map_id : s.map (𝟭 C) = s := by
  ext φ : 2
  simp

/-- The image of an image under triangulated equivalences is the image under their composite. -/
@[simp]
theorem map_map {D' : Type*} [Category* D'] [Preadditive D'] [HasZeroObject D'] [HasShift D' ℤ]
    [∀ n : ℤ, (shiftFunctor D' n).Additive] [Pretriangulated D'] (G : D ⥤ D') [G.IsEquivalence]
    [G.CommShift ℤ] [G.IsTriangulated] : (s.map F).map G = s.map (F ⋙ G) := by
  ext φ : 2
  simp

/-- Triangulated equivalences with isomorphic values on every object, such as isomorphic functors,
have the same effect on slicings. -/
theorem map_congr {F' : C ⥤ D} [F'.IsEquivalence] [F'.CommShift ℤ] [F'.IsTriangulated]
    (h : ∀ X : C, Nonempty (F.obj X ≅ F'.obj X)) : s.map F = s.map F' := by
  ext φ : 2
  rw [map_P, map_P, (s.P φ).map_congr fun X _ ↦ h X]

variable (E : C)

/-- `φ⁺(F.obj E)` for `s.map F` is `φ⁺(E)` for `s`. -/
@[simp]
theorem phiPlus_map_obj : (s.map F).phiPlus (F.obj E) = s.phiPlus E := by
  by_cases hE : IsZero E
  · simp [hE]
  obtain ⟨G⟩ := s.nonempty_hnFiltration E
  have := NeZero.of_pos (G.n_pos hE)
  rw [s.phiPlus_eq_phase G,
    (s.map F).phiPlus_eq_phase (G.map F fun i ↦ (s.map_P_obj_iff F).2 (G.mem_factor i))]
  simp

/-- `φ⁻(F.obj E)` for `s.map F` is `φ⁻(E)` for `s`. -/
@[simp]
theorem phiMinus_map_obj : (s.map F).phiMinus (F.obj E) = s.phiMinus E := by
  by_cases hE : IsZero E
  · simp [hE]
  obtain ⟨G⟩ := s.nonempty_hnFiltration E
  have := NeZero.of_pos (G.n_pos hE)
  rw [s.phiMinus_eq_phase G,
    (s.map F).phiMinus_eq_phase (G.map F fun i ↦ (s.map_P_obj_iff F).2 (G.mem_factor i))]
  simp

/-- Taking images under a triangulated equivalence does not change the distance of two slicings. -/
@[simp]
theorem edist_map_map : edist (s.map F) (t.map F) = edist s t := by
  rw [edist_eq_iSup, edist_eq_iSup]
  refine le_antisymm (iSup_le fun Y ↦ le_iSup_of_le (F.objPreimage Y) ?_)
    (iSup_le fun E ↦ le_iSup_of_le (F.obj E) (by simp))
  have e := F.objObjPreimageIso Y
  simp [← phiPlus_congr _ e, ← phiMinus_congr _ e]

/-- `s ↦ s.map F` is an isometry for the generalised metric on slicings. -/
theorem isometry_map : Isometry fun s : Slicing C ↦ s.map F :=
  fun s t ↦ s.edist_map_map t F

end Slicing

end TauCeti
