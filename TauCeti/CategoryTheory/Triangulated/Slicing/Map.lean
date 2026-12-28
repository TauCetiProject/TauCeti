/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.ObjectProperty.Map
public import TauCeti.CategoryTheory.Triangulated.Slicing.Filtration.Map
public import TauCeti.CategoryTheory.Triangulated.Slicing.Metric
import TauCeti.CategoryTheory.EssentialImage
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

* `TauCeti.Slicing.map_id`, `TauCeti.Slicing.map_comp`, `TauCeti.Slicing.map_congr`: `s.map` is
  compatible with identity functors, with composition and with isomorphisms of functors.
* `TauCeti.Slicing.interval_map`: the objects with phases in `I` for `s.map F` form the essential
  image of those for `s`.
* `TauCeti.Slicing.map_smul`, `TauCeti.Slicing.map_shift`: taking images commutes with relabelling
  the phases, and with moving them by a real number.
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
  `Slicing.map`; `TriEquiv.act_id` and `act_congr` in
  `Symmetry/Autoequivalence/Slicing/Quotient.lean` are those of `Slicing.map_id` and `map_congr`;
  `Slicing.mapEquiv_trans` in `Symmetry/Autoequivalence/Stability/Composition.lean` is that of
  `Slicing.map_comp`; `mapEquiv_phiPlus`, `mapEquiv_phiMinus` and `mapEquiv_slicingDist` in
  `Metric/Isometry/Phase.lean` are those of `Slicing.phiPlus_map_obj`, `phiMinus_map_obj` and
  `edist_map_map`; `relabel_mapEquiv` in `Symmetry/Combined/Action.lean` is that of
  `Slicing.map_smul`; `mapEquiv_intervalProp_iff` in
  `Symmetry/Autoequivalence/Foundations/FiniteLength.lean` is that of `Slicing.interval_map`, for
  open intervals. For two categories, `Slicing.preimage` in `Phase/Transfer/Basic.lean` pulls a
  slicing back along a functor.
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
phase `φ`. In particular `F.obj E` lies in it exactly when `E` lies in the slice of `s`
(`CategoryTheory.ObjectProperty.prop_map_obj_iff`). -/
@[simp]
lemma map_P (φ : ℝ) : (s.map F).P φ = (s.P φ).map F :=
  (rfl)

/-- The objects with phases in `I` for `s.map F` form the essential image under `F` of those for
`s`. -/
@[simp]
theorem interval_map (I : Set ℝ) : (s.map F).interval I = (s.interval I).map F := by
  suffices ((s.map F).interval I).inverseImage F = s.interval I by
    rw [← this, ObjectProperty.map_inverseImage, F.essSurj_iff_essImage_eq_top.mp inferInstance,
      inf_top_eq]
  ext X
  obtain ⟨G⟩ := s.nonempty_hnFiltration X
  rw [ObjectProperty.prop_inverseImage_iff, s.interval_iff_forall_phase_mem G,
    (s.map F).interval_iff_forall_phase_mem (G.map F fun i ↦ by simpa using G.mem_factor i)]
  simp only [← Set.range_subset_iff, HNFiltration.range_map_phase]

/-- The image of a slicing under the identity functor is the slicing itself. -/
@[simp]
theorem map_id : s.map (𝟭 C) = s := by
  ext φ : 2
  simp

/-- The image under a composite of triangulated equivalences is the image of the image. -/
@[simp]
theorem map_comp {D' : Type*} [Category* D'] [Preadditive D'] [HasZeroObject D'] [HasShift D' ℤ]
    [∀ n : ℤ, (shiftFunctor D' n).Additive] [Pretriangulated D'] (G : D ⥤ D') [G.IsEquivalence]
    [G.CommShift ℤ] [G.IsTriangulated] : s.map (F ⋙ G) = (s.map F).map G := by
  ext φ : 2
  simp

/-- Triangulated equivalences with isomorphic values on every object, such as isomorphic functors,
have the same effect on slicings. -/
theorem map_congr {F' : C ⥤ D} [F'.IsEquivalence] [F'.CommShift ℤ] [F'.IsTriangulated]
    (h : ∀ X : C, Nonempty (F.obj X ≅ F'.obj X)) : s.map F = s.map F' := by
  ext φ : 2
  rw [map_P, map_P, (s.P φ).map_congr fun X _ ↦ h X]

/-- Taking the image of a slicing under a triangulated equivalence commutes with relabelling its
phases by an invertible lift `f` of a degree one circle map. -/
@[simp]
protected theorem map_smul (f : CircleDeg1Liftˣ) : (f • s).map F = f • s.map F := by
  ext φ : 2
  simp

/-- Taking the image of a slicing under a triangulated equivalence commutes with moving its phases
by a real number `c`. -/
@[simp]
theorem map_shift (c : ℝ) : (s.shift c).map F = (s.map F).shift c := by
  ext φ : 2
  simp

variable (E : C)

/-- `φ⁺(F.obj E)` for `s.map F` is `φ⁺(E)` for `s`. -/
@[simp]
theorem phiPlus_map_obj : (s.map F).phiPlus (F.obj E) = s.phiPlus E := by
  by_cases hE : IsZero E
  · simp [hE]
  obtain ⟨G⟩ := s.nonempty_hnFiltration E
  have := NeZero.of_pos (G.n_pos hE)
  rw [s.phiPlus_eq_phase G,
    (s.map F).phiPlus_eq_phase (G.map F fun i ↦ by simpa using G.mem_factor i)]
  simp

/-- `φ⁻(F.obj E)` for `s.map F` is `φ⁻(E)` for `s`. -/
@[simp]
theorem phiMinus_map_obj : (s.map F).phiMinus (F.obj E) = s.phiMinus E := by
  by_cases hE : IsZero E
  · simp [hE]
  obtain ⟨G⟩ := s.nonempty_hnFiltration E
  have := NeZero.of_pos (G.n_pos hE)
  rw [s.phiMinus_eq_phase G,
    (s.map F).phiMinus_eq_phase (G.map F fun i ↦ by simpa using G.mem_factor i)]
  simp

/-- Taking images under a triangulated equivalence does not change the distance of two slicings. -/
@[simp]
theorem edist_map_map : edist (s.map F) (t.map F) = edist s t := by
  rw [edist_eq_iSup, edist_eq_iSup, ← F.iSup_comp_obj fun _ _ e ↦ by
    simp only [phiPlus_congr _ e, phiMinus_congr _ e]]
  simp

/-- `s ↦ s.map F` is an isometry for the generalised metric on slicings. -/
theorem isometry_map : Isometry fun s : Slicing C ↦ s.map F :=
  fun s t ↦ s.edist_map_map t F

end Slicing

end TauCeti
