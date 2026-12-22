/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Basic
public import TauCeti.LinearAlgebra.Matrix.RaisesDegree
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Discrete
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.GradedBessel

/-!
# The rational parabolic subgroup of a degree in the adelic unitary group

Let `V = (J, x)` be a hermitian space with an adelic frame of signs `s` over a CM field `E`, and
give its coordinates an integer degree `d`. The **rational parabolic subgroup** of `d` consists of
the rational points `x⁻¹ γ x` of the adelic unitary group `G(s)` for the isometries `γ` of `J` over
`E` that do not lower `d`, that is whose entry `(i, j)` vanishes if `d i < d j`. It interpolates
between two groups under which the constant terms of a theta value are invariant: for a constant
degree it is the group `Γ_V` of all rational points, and for the grade of a grading of `V` it
contains the rational points of the Bessel group.

The rational parabolic subgroup of an isotropic splitting
(`TauCeti.IsotropicSplitting.rationalParabolic`) is the stabiliser of one isotropic subspace, given
by a splitting; here the subgroup preserves the filtration by the degree, which may have several
steps, and `d` need not be related to `J`.

## Main definitions

* `TauCeti.FramedHermitianSpace.degreeRationalParabolic`: the rational parabolic subgroup of `d`.

## Main results

* `TauCeti.FramedHermitianSpace.mem_degreeRationalParabolic_iff`,
  `TauCeti.FramedHermitianSpace.rationalEmbedding_mem_degreeRationalParabolic_iff`: membership in
  terms of isometries over `E`.
* `TauCeti.FramedHermitianSpace.mem_degreeRationalParabolic_iff_raisesDegree`: membership in terms
  of the rational coordinates at the infinite and at the finite places.
* `TauCeti.FramedHermitianSpace.degreeRationalParabolic_le_rationalPoints`: the subgroup consists of
  rational points, so it is discrete.
* `TauCeti.FramedHermitianSpace.degreeRationalParabolic_const`: for a constant degree it is `Γ_V`.
* `TauCeti.FramedHermitianSpace.besselRationalPoints_le_degreeRationalParabolic`: rational points
  of the Bessel group of a grading do not lower the grade.

## References

Adapted from `New.Space.ratParabolic` and the first step of
`New.Grading.constTermAtStringMap_rat_mul` in `src/Lib/Weil/Periods/ConstantTerm.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC).
-/

public section
noncomputable section

open Matrix NumberField
open scoped NumberField.AdeleRing

namespace TauCeti.FramedHermitianSpace

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {ι : Type*} [Fintype ι]
  [DecidableEq ι] {s : ι → ℤˣ} (V : FramedHermitianSpace E s) (d : ι → ℤ)

/-- The **rational parabolic subgroup of a degree** `d` on the coordinates of `V`: the rational
points `x⁻¹ γ x` of `G(s)` for the isometries `γ` of `J` over `E` that do not lower `d`. These `γ`
are the block triangular ones for the reversed order of the degrees. -/
def degreeRationalParabolic : Subgroup (adelicUnitaryGroup E s) :=
  ((blockTriangularGroup E (OrderDual.toDual ∘ d)).subgroupOf (unitaryGroupOf V.gram)).map
    V.rationalEmbedding

/-- The rational parabolic subgroup of `d` is the image of the isometries of `J` that are block
triangular for the reversed order of the degrees. -/
theorem degreeRationalParabolic_def : V.degreeRationalParabolic d =
    ((blockTriangularGroup E (OrderDual.toDual ∘ d)).subgroupOf (unitaryGroupOf V.gram)).map
      V.rationalEmbedding := (rfl)

/-- The elements of the rational parabolic subgroup of `d` are the images of the isometries of `J`
over `E` that do not lower `d`. -/
theorem mem_degreeRationalParabolic_iff {g : adelicUnitaryGroup E s} :
    g ∈ V.degreeRationalParabolic d ↔
      ∃ γ : unitaryGroupOf V.gram, RaisesDegree d 0 γ.val.val ∧ V.rationalEmbedding γ = g := by
  simp only [degreeRationalParabolic_def, Subgroup.mem_map, Subgroup.mem_subgroupOf,
    mem_blockTriangularGroup_iff, raisesDegree_zero_iff_blockTriangular]

/-- The rational point `x⁻¹ γ x` lies in the rational parabolic subgroup of `d` exactly when `γ`
does not lower `d`. -/
@[simp]
theorem rationalEmbedding_mem_degreeRationalParabolic_iff (γ : unitaryGroupOf V.gram) :
    V.rationalEmbedding γ ∈ V.degreeRationalParabolic d ↔ RaisesDegree d 0 γ.val.val := by
  rw [degreeRationalParabolic_def, Subgroup.mem_map_iff_mem V.rationalEmbedding_injective,
    Subgroup.mem_subgroupOf, mem_blockTriangularGroup_iff, raisesDegree_zero_iff_blockTriangular]

/-- The rational parabolic subgroup of `d` consists of rational points. -/
theorem degreeRationalParabolic_le_rationalPoints :
    V.degreeRationalParabolic d ≤ V.rationalPoints := by
  rw [degreeRationalParabolic_def, rationalPoints_def]
  exact Subgroup.map_le_range _ _

/-- The rational parabolic subgroup of `d` is discrete in `G(s)`, as `Γ_V` is. -/
instance discreteTopology_degreeRationalParabolic :
    DiscreteTopology (V.degreeRationalParabolic d) :=
  .of_subset V.discreteTopology_rationalPoints (V.degreeRationalParabolic_le_rationalPoints d)

/-- **The rational parabolic subgroup in adelic coordinates**: its elements are the rational points
whose rational coordinates, at the infinite and at the finite places, do not lower `d`. -/
theorem mem_degreeRationalParabolic_iff_raisesDegree {g : adelicUnitaryGroup E s} :
    g ∈ V.degreeRationalParabolic d ↔ g ∈ V.rationalPoints ∧
      RaisesDegree d 0 (V.rationalCoords g).1 ∧ RaisesDegree d 0 (V.rationalCoords g).2 := by
  have h_coords (γ : unitaryGroupOf V.gram) :
      V.rationalCoords (V.rationalEmbedding γ) =
        (γ.val.val.map (algebraMap E (InfiniteAdeleRing E)),
          γ.val.val.map (algebraMap E 𝔸ᶠ[E])) := by
    refine Prod.ext ?_ ?_ <;>
    simp [rationalCoords_fst, rationalCoords_snd, ← coe_units_inv, Matrix.mul_assoc]
  have h_iff (γ : unitaryGroupOf V.gram) : RaisesDegree d 0 γ.val.val ↔
      RaisesDegree d 0 (V.rationalCoords (V.rationalEmbedding γ)).1 ∧
        RaisesDegree d 0 (V.rationalCoords (V.rationalEmbedding γ)).2 := by
    -- the finite places give nothing new, and the infinite ones already determine the entries
    simp only [h_coords, raisesDegree_iff, Matrix.map_apply, ne_eq,
      map_eq_zero_iff _ (algebraMap E (InfiniteAdeleRing E)).injective]
    exact ⟨fun h ↦ ⟨h, fun i j hij ↦ h i j (mt (by simp +contextual) hij)⟩, And.left⟩
  rw [rationalPoints_def, MonoidHom.mem_range]
  constructor
  · intro hg
    obtain ⟨γ, hγ, rfl⟩ := (V.mem_degreeRationalParabolic_iff d).1 hg
    exact ⟨⟨γ, rfl⟩, (h_iff γ).1 hγ⟩
  · rintro ⟨⟨γ, rfl⟩, hγ⟩
    exact (V.rationalEmbedding_mem_degreeRationalParabolic_iff d γ).2 ((h_iff γ).2 hγ)

/-- For a constant degree, for instance `d = 0`, every rational point lies in the rational parabolic
subgroup. -/
@[simp]
theorem degreeRationalParabolic_const (a : ℤ) :
    V.degreeRationalParabolic (fun _ ↦ a) = V.rationalPoints := by
  rw [degreeRationalParabolic_def, Function.comp_def, blockTriangularGroup_const,
    Subgroup.top_subgroupOf, ← MonoidHom.range_eq_map, rationalPoints_def]

variable {X : Type*} [Fintype X] [DecidableEq X] {m : ℕ} {N c : E} (Y : V.gram.Grading X m N c)

/-- The rational points of the Bessel group of a grading lie in the rational parabolic subgroup of
the grade. -/
theorem besselRationalPoints_le_degreeRationalParabolic :
    V.besselRationalPoints Y ≤ V.degreeRationalParabolic Y.grade := fun g hg ↦ by
  obtain ⟨γ, hγ, rfl⟩ := (V.mem_besselRationalPoints_iff Y).1 hg
  exact (V.rationalEmbedding_mem_degreeRationalParabolic_iff _ γ).2
    (Y.raisesDegree_grade_of_mem_gradedBesselGroup hγ)

end TauCeti.FramedHermitianSpace
