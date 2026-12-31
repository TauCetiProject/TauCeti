/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.DehnSurgery.Filling
public import TauCeti.LowDimTopology.DehnSurgery.SeifertFraming

/-!
# Reflection of a solid torus neighbourhood

Precomposing a solid torus neighbourhood with reflection in its disc coordinate does not change
its open image or its exterior.  On the first homology of the boundary it negates the meridian
coordinate and fixes the longitude coordinate.  Consequently it negates every slope value and,
when the first two reduced integral homology groups of the ambient space vanish, negates the
framing number while fixing the preferred longitude.

## Module map

* `TauCeti.LowDimTopology.DehnSurgery.Reflection.Basic` (this file): the reflected
  neighbourhood, its boundary homology identification, and the negation of slope values, of the
  framing number and of filling-slope values.
* `TauCeti.LowDimTopology.DehnSurgery.Reflection.Consumers`: the reflected unknot framing and
  the lens-space filling theorem read through the reflected boundary framing.
-/

public section

noncomputable section

open scoped OnePoint

open ContinuousMap (singularHomologyMap singularHomologyMap_comp)
open CategoryTheory Limits
open Set

namespace TauCeti

namespace SolidTorus

/-- Reflection of the first circle factor of the boundary torus. -/
@[expose]
noncomputable def boundaryConjDisc : Circle × Circle ≃ₜ Circle × Circle :=
  (Homeomorph.inv Circle).prodCongr (Homeomorph.refl Circle)

@[simp]
theorem boundaryConjDisc_apply (q : Circle × Circle) : boundaryConjDisc q = (q.1⁻¹, q.2) :=
  rfl

end SolidTorus

namespace IsSolidTorusNeighborhood

variable {X : Type} [TopologicalSpace X] {f : Circle → X} {Φ : SolidTorus → X}

/-- Reflecting the disc coordinate of a solid torus neighbourhood leaves its open image fixed. -/
theorem image_open_comp_conjDisc (_h : IsSolidTorusNeighborhood f Φ) :
    (Φ ∘ SolidTorus.conjDisc) '' {p | ‖(p.1 : ℂ)‖ < 1} =
      Φ '' {p | ‖(p.1 : ℂ)‖ < 1} := by
  rw [Set.image_comp]
  congr 1
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    simpa using hq
  · intro hp
    exact ⟨SolidTorus.conjDisc p, by simpa using hp, SolidTorus.conjDisc_conjDisc p⟩

/-- The frontiers of a solid torus neighbourhood and its disc reflection are canonically
homeomorphic.  The homeomorphism is the identity on their common underlying subset of `X`. -/
@[expose]
def exteriorFrontierHomeomorphCompConjDisc (h : IsSolidTorusNeighborhood f Φ) :
    frontier ((Φ ∘ SolidTorus.conjDisc) '' {p | ‖(p.1 : ℂ)‖ < 1})ᶜ ≃ₜ
      frontier (Φ '' {p | ‖(p.1 : ℂ)‖ < 1})ᶜ :=
  Homeomorph.setCongr (congrArg (fun s : Set X ↦ frontier sᶜ) h.image_open_comp_conjDisc)

@[simp]
theorem coe_exteriorFrontierHomeomorphCompConjDisc_apply
    (h : IsSolidTorusNeighborhood f Φ)
    (x : frontier ((Φ ∘ SolidTorus.conjDisc) '' {p | ‖(p.1 : ℂ)‖ < 1})ᶜ) :
    (h.exteriorFrontierHomeomorphCompConjDisc x : X) = x :=
  rfl

variable [T2Space X]

/-- The induced equivalence on first integral homology of the common exterior frontier. -/
@[expose]
def boundaryHomologyEquivCompConjDisc (h : IsSolidTorusNeighborhood f Φ) :
    (h.comp_conjDisc).framedBoundaryTorus.H ≃ₗ[ℤ] h.framedBoundaryTorus.H :=
  LinearEquiv.ofLinearMap
    (singularHomologyMap ℤ 1 h.exteriorFrontierHomeomorphCompConjDisc.toContinuousMap)
    (singularHomologyMap ℤ 1 h.exteriorFrontierHomeomorphCompConjDisc.symm.toContinuousMap)
    (LinearMap.ext fun x ↦
      h.exteriorFrontierHomeomorphCompConjDisc.singularHomologyMap_apply_symm_apply x)
    (LinearMap.ext fun x ↦
      h.exteriorFrontierHomeomorphCompConjDisc.singularHomologyMap_symm_apply_apply x)

/-- Reflection sends the class of the `(a,b)` curve to that of the `(-a,b)` curve. -/
@[simp]
theorem boundaryHomologyEquivCompConjDisc_torusCurveClass
    (h : IsSolidTorusNeighborhood f Φ) (a b : ℤ) :
    h.boundaryHomologyEquivCompConjDisc
        (FramedBoundaryTorus.torusCurveClass
          (h.comp_conjDisc).exteriorFrontierHomeomorph a b) =
      FramedBoundaryTorus.torusCurveClass h.exteriorFrontierHomeomorph (-a) b := by
  change singularHomologyMap ℤ 1 h.exteriorFrontierHomeomorphCompConjDisc.toContinuousMap
      (FramedBoundaryTorus.torusCurveClass
        (h.comp_conjDisc).exteriorFrontierHomeomorph a b) = _
  refine FramedBoundaryTorus.singularHomologyMap_torusCurveClass_of_apply _ _ _ fun t ↦
    Subtype.ext ?_
  change (h.exteriorFrontierHomeomorphCompConjDisc
      ((h.comp_conjDisc).exteriorFrontierHomeomorph (torusCurve a b t)) : X) =
    h.exteriorFrontierHomeomorph (torusCurve (-a) b t)
  rw [coe_exteriorFrontierHomeomorphCompConjDisc_apply,
    coe_exteriorFrontierHomeomorph_apply, coe_exteriorFrontierHomeomorph_apply,
    torusCurve_eq_zpow, torusCurve_eq_zpow, zpow_neg]
  refine congrArg Φ (Prod.ext (Subtype.ext ?_) (by
    simp only [SolidTorus.conjDisc_snd, SolidTorus.boundaryInclusion_snd]))
  simp [-Circle.coe_inv, Circle.coe_inv_eq_conj]

/-- In the boundary framings, disc reflection acts by `(a,b) ↦ (-a,b)`. -/
@[simp]
theorem coord_boundaryHomologyEquivCompConjDisc
    (h : IsSolidTorusNeighborhood f Φ) (x : (h.comp_conjDisc).framedBoundaryTorus.H) :
    h.framedBoundaryTorus.coord (h.boundaryHomologyEquivCompConjDisc x) =
      (-((h.comp_conjDisc).framedBoundaryTorus.coord x).1,
        ((h.comp_conjDisc).framedBoundaryTorus.coord x).2) := by
  conv_lhs => rw [FramedBoundaryTorus.eq_torusCurveClass_coord
    (h.comp_conjDisc).exteriorFrontierHomeomorph x]
  rw [boundaryHomologyEquivCompConjDisc_torusCurveClass,
    FramedBoundaryTorus.coord_torusCurveClass]

/-- The reflected meridian is the negative of the original meridian. -/
@[simp]
theorem boundaryHomologyEquivCompConjDisc_basis_zero
    (h : IsSolidTorusNeighborhood f Φ) :
    h.boundaryHomologyEquivCompConjDisc ((h.comp_conjDisc).framedBoundaryTorus.basis 0) =
      -h.framedBoundaryTorus.basis 0 := by
  apply h.framedBoundaryTorus.coord.injective
  rw [coord_boundaryHomologyEquivCompConjDisc, FramedBoundaryTorus.coord_basis_zero, map_neg,
    FramedBoundaryTorus.coord_basis_zero]
  rfl

/-- The reflected longitude is the original longitude. -/
@[simp]
theorem boundaryHomologyEquivCompConjDisc_basis_one
    (h : IsSolidTorusNeighborhood f Φ) :
    h.boundaryHomologyEquivCompConjDisc ((h.comp_conjDisc).framedBoundaryTorus.basis 1) =
      h.framedBoundaryTorus.basis 1 := by
  apply h.framedBoundaryTorus.coord.injective
  rw [coord_boundaryHomologyEquivCompConjDisc, FramedBoundaryTorus.coord_basis_one,
    FramedBoundaryTorus.coord_basis_one]
  rfl

/-- Transport of slopes along disc reflection. -/
def slopeEquivCompConjDisc (h : IsSolidTorusNeighborhood f Φ) :
    Slope (h.comp_conjDisc).framedBoundaryTorus.H ≃ Slope h.framedBoundaryTorus.H :=
  Slope.congr h.boundaryHomologyEquivCompConjDisc

/-- Negating only the meridian coordinate negates a finite slope value and fixes infinity. -/
theorem slopeValue_neg_fst (v : ℤ × ℤ) :
    slopeValue (-v.1, v.2) = OnePoint.map Neg.neg (slopeValue v) := by
  by_cases hq : v.2 = 0
  · rw [slopeValue_of_snd_eq_zero (v := (-v.1, v.2)) hq,
      slopeValue_of_snd_eq_zero (v := v) hq, OnePoint.map_infty]
  · rw [slopeValue_of_snd_ne_zero (v := (-v.1, v.2)) hq,
      slopeValue_of_snd_ne_zero (v := v) hq, OnePoint.map_some]
    congr 1
    push_cast
    rw [neg_div]

/-- Every slope value is negated when transported from the reflected neighbourhood to the
original neighbourhood. -/
theorem value_slopeEquivCompConjDisc (h : IsSolidTorusNeighborhood f Φ)
    (s : Slope (h.comp_conjDisc).framedBoundaryTorus.H) :
    h.framedBoundaryTorus.value (h.slopeEquivCompConjDisc s) =
      OnePoint.map Neg.neg ((h.comp_conjDisc).framedBoundaryTorus.value s) := by
  induction s using Slope.induction_on with
  | h v hv =>
      rw [slopeEquivCompConjDisc, Slope.congr_mk,
        FramedBoundaryTorus.value_mk, FramedBoundaryTorus.value_mk,
        coord_boundaryHomologyEquivCompConjDisc, slopeValue_neg_fst]

/-- In the direction from the original neighbourhood to the reflected one, slope values are also
negated. -/
theorem value_slopeEquivCompConjDisc_symm (h : IsSolidTorusNeighborhood f Φ)
    (s : Slope h.framedBoundaryTorus.H) :
    (h.comp_conjDisc).framedBoundaryTorus.value (h.slopeEquivCompConjDisc.symm s) =
      OnePoint.map Neg.neg (h.framedBoundaryTorus.value s) := by
  have hs := h.value_slopeEquivCompConjDisc (h.slopeEquivCompConjDisc.symm s)
  rw [Equiv.apply_symm_apply] at hs
  have hinv (x : OnePoint ℚ) : OnePoint.map Neg.neg (OnePoint.map Neg.neg x) = x := by
    cases x <;> simp
  calc
    _ = OnePoint.map Neg.neg (OnePoint.map Neg.neg
        ((h.comp_conjDisc).framedBoundaryTorus.value (h.slopeEquivCompConjDisc.symm s))) :=
      (hinv _).symm
    _ = OnePoint.map Neg.neg (h.framedBoundaryTorus.value s) := congrArg _ hs.symm

/-- A slope with negated value in the reflected framing transports to the slope with the original
value in the original framing. -/
theorem slopeEquivCompConjDisc_slopeEquiv_symm_map_neg
    (h : IsSolidTorusNeighborhood f Φ) (r : OnePoint ℚ) :
    h.slopeEquivCompConjDisc
        ((h.comp_conjDisc).framedBoundaryTorus.slopeEquiv.symm (OnePoint.map Neg.neg r)) =
      h.framedBoundaryTorus.slopeEquiv.symm r := by
  apply h.framedBoundaryTorus.slopeEquiv.injective
  rw [FramedBoundaryTorus.slopeEquiv_apply, FramedBoundaryTorus.slopeEquiv_apply,
    value_slopeEquivCompConjDisc,
    ← FramedBoundaryTorus.slopeEquiv_apply, Equiv.apply_symm_apply,
    ← FramedBoundaryTorus.slopeEquiv_apply, Equiv.apply_symm_apply]
  cases r <;> simp

/-- The inclusion of the common frontier in the knot complement commutes with the homology
identification induced by reflection. -/
theorem boundaryHomologyMap_boundaryHomologyEquivCompConjDisc
    (h : IsSolidTorusNeighborhood f Φ) (x : (h.comp_conjDisc).framedBoundaryTorus.H) :
    h.boundaryHomologyMap (h.boundaryHomologyEquivCompConjDisc x) =
      (h.comp_conjDisc).boundaryHomologyMap x := by
  have hcomp : (ContinuousMap.inclusion h.frontier_subset_compl_range).comp
      h.exteriorFrontierHomeomorphCompConjDisc.toContinuousMap =
        ContinuousMap.inclusion (h.comp_conjDisc).frontier_subset_compl_range := by
    ext y
    change (h.exteriorFrontierHomeomorphCompConjDisc y : X) = y
    exact h.coe_exteriorFrontierHomeomorphCompConjDisc_apply y
  have hmaps := ContinuousMap.singularHomologyMap_comp
    (k := ℤ) (n := 1) (ContinuousMap.inclusion h.frontier_subset_compl_range)
      h.exteriorFrontierHomeomorphCompConjDisc.toContinuousMap
  rw [hcomp] at hmaps
  rw [h.boundaryHomologyMap_def, (h.comp_conjDisc).boundaryHomologyMap_def]
  unfold boundaryHomologyEquivCompConjDisc
  exact (hmaps x).symm

variable
  (h₁ : IsZero
    ((reducedSingularHomologyFunctor (ModuleCat.of ℤ ℤ) 1).obj (TopCat.of X)))
  (h₂ : IsZero
    ((reducedSingularHomologyFunctor (ModuleCat.of ℤ ℤ) 2).obj (TopCat.of X)))

/-- Reflecting the disc coordinate negates the framing number. -/
theorem framingNumber_comp_conjDisc (h : IsSolidTorusNeighborhood f Φ) :
    (h.comp_conjDisc).framingNumber h₁ h₂ = -h.framingNumber h₁ h₂ := by
  rw [(h.comp_conjDisc).framingNumber_eq_iff]
  rw [← h.boundaryHomologyMap_boundaryHomologyEquivCompConjDisc,
    boundaryHomologyEquivCompConjDisc_basis_one,
    ← h.boundaryHomologyMap_boundaryHomologyEquivCompConjDisc,
    boundaryHomologyEquivCompConjDisc_basis_zero, map_neg]
  rw [h.boundaryHomologyMap_framedBoundaryTorus_basis_one h₁ h₂]
  rw [zsmul_neg, neg_zsmul, neg_neg]

/-- Under the homology identification, reflection fixes the preferred longitude.  This is not a
simp lemma: simp already unfolds the preferred framings on its left-hand side. -/
theorem boundaryHomologyEquivCompConjDisc_preferred_basis_one
    (h : IsSolidTorusNeighborhood f Φ) :
    h.boundaryHomologyEquivCompConjDisc
        (((h.comp_conjDisc).preferredFramedBoundaryTorus h₁ h₂).basis 1) =
      ((h.preferredFramedBoundaryTorus h₁ h₂).basis 1) := by
  rw [(h.comp_conjDisc).preferredFramedBoundaryTorus_basis_one,
    h.preferredFramedBoundaryTorus_basis_one, map_sub, map_zsmul,
    boundaryHomologyEquivCompConjDisc_basis_one,
    boundaryHomologyEquivCompConjDisc_basis_zero, framingNumber_comp_conjDisc h₁ h₂ h]
  simp only [zsmul_neg, neg_zsmul, neg_neg]

/-- In preferred framings, reflection still acts in coordinates by `(a,b) ↦ (-a,b)`.  This is not
a simp lemma: simp already unfolds the preferred framings on its left-hand side. -/
theorem coord_preferred_boundaryHomologyEquivCompConjDisc
    (h : IsSolidTorusNeighborhood f Φ) (x : (h.comp_conjDisc).framedBoundaryTorus.H) :
    (h.preferredFramedBoundaryTorus h₁ h₂).coord (h.boundaryHomologyEquivCompConjDisc x) =
      (-(((h.comp_conjDisc).preferredFramedBoundaryTorus h₁ h₂).coord x).1,
        (((h.comp_conjDisc).preferredFramedBoundaryTorus h₁ h₂).coord x).2) := by
  change (h.framedBoundaryTorus.shiftLongitude (-h.framingNumber h₁ h₂)).coord
      (h.boundaryHomologyEquivCompConjDisc x) =
    (-(((h.comp_conjDisc).framedBoundaryTorus.shiftLongitude
        (-(h.comp_conjDisc).framingNumber h₁ h₂)).coord x).1,
      (((h.comp_conjDisc).framedBoundaryTorus.shiftLongitude
        (-(h.comp_conjDisc).framingNumber h₁ h₂)).coord x).2)
  rw [FramedBoundaryTorus.coord_shiftLongitude,
    coord_boundaryHomologyEquivCompConjDisc,
    FramedBoundaryTorus.coord_shiftLongitude, framingNumber_comp_conjDisc h₁ h₂ h]
  ring_nf

/-- Preferred-framing slope values are negated by disc reflection. -/
theorem preferredValue_slopeEquivCompConjDisc (h : IsSolidTorusNeighborhood f Φ)
    (s : Slope (h.comp_conjDisc).framedBoundaryTorus.H) :
    (h.preferredFramedBoundaryTorus h₁ h₂).value (h.slopeEquivCompConjDisc s) =
      OnePoint.map Neg.neg
        ((h.comp_conjDisc).preferredFramedBoundaryTorus h₁ h₂ |>.value s) := by
  induction s using Slope.induction_on with
  | h v hv =>
      rw [slopeEquivCompConjDisc, Slope.congr_mk,
        FramedBoundaryTorus.value_mk, FramedBoundaryTorus.value_mk,
        coord_preferred_boundaryHomologyEquivCompConjDisc, slopeValue_neg_fst]

section Filling

/-- The filling slope of the reflected neighbourhood corresponds to postcomposing the gluing
with reflection of the first boundary-circle factor. -/
theorem slopeEquivCompConjDisc_fillingSlope (h : IsSolidTorusNeighborhood f Φ)
    (g : Circle × Circle ≃ₜ Circle × Circle) :
    h.slopeEquivCompConjDisc ((h.comp_conjDisc).fillingSlope g) =
      h.fillingSlope (g.trans SolidTorus.boundaryConjDisc) := by
  let c : (h.comp_conjDisc).framedBoundaryTorus.H :=
    FramedBoundaryTorus.torusCurveClass
      (g.trans (h.comp_conjDisc).exteriorFrontierHomeomorph) 1 0
  have hc : IsPrimitive c :=
    (FramedBoundaryTorus.isPrimitive_torusCurveClass_iff _ 1 0).2 isCoprime_one_left
  have hs : (h.comp_conjDisc).fillingSlope g = Slope.mk c hc := by
    rw [(h.comp_conjDisc).fillingSlope_def]
    apply Slope.mk_eq_mk
    exact Or.inl rfl
  rw [hs, slopeEquivCompConjDisc, Slope.congr_mk, h.fillingSlope_def]
  refine Slope.mk_eq_mk _ _ (Or.inl ?_)
  dsimp only [c]
  change singularHomologyMap ℤ 1 h.exteriorFrontierHomeomorphCompConjDisc.toContinuousMap
      (FramedBoundaryTorus.torusCurveClass
        (g.trans (h.comp_conjDisc).exteriorFrontierHomeomorph) 1 0) = _
  refine FramedBoundaryTorus.singularHomologyMap_torusCurveClass_of_apply _ _ _ fun t ↦
    Subtype.ext ?_
  change (h.exteriorFrontierHomeomorphCompConjDisc
      ((h.comp_conjDisc).exteriorFrontierHomeomorph (g (torusCurve 1 0 t))) : X) =
    h.exteriorFrontierHomeomorph
      (SolidTorus.boundaryConjDisc (g (torusCurve 1 0 t)))
  rw [coe_exteriorFrontierHomeomorphCompConjDisc_apply,
    coe_exteriorFrontierHomeomorph_apply, coe_exteriorFrontierHomeomorph_apply]
  refine congrArg Φ (Prod.ext (Subtype.ext ?_) (by
    simp only [SolidTorus.conjDisc_snd, SolidTorus.boundaryInclusion_snd,
      SolidTorus.boundaryConjDisc_apply]))
  simp only [SolidTorus.coe_conjDisc_fst, SolidTorus.coe_boundaryInclusion_fst,
    SolidTorus.boundaryConjDisc_apply, Circle.coe_inv_eq_conj]

/-- Thus the filling-slope value is negated by reflection. -/
theorem value_fillingSlope_comp_conjDisc (h : IsSolidTorusNeighborhood f Φ)
    (g : Circle × Circle ≃ₜ Circle × Circle) :
    h.framedBoundaryTorus.value
        (h.fillingSlope (g.trans SolidTorus.boundaryConjDisc)) =
      OnePoint.map Neg.neg
        ((h.comp_conjDisc).framedBoundaryTorus.value ((h.comp_conjDisc).fillingSlope g)) := by
  rw [← slopeEquivCompConjDisc_fillingSlope]
  exact h.value_slopeEquivCompConjDisc _

/-- Equivalently, reading the reflected filling first also gives the negative of the value read in
the original framing after postcomposing the gluing by reflection. -/
theorem value_fillingSlope_comp_conjDisc' (h : IsSolidTorusNeighborhood f Φ)
    (g : Circle × Circle ≃ₜ Circle × Circle) :
    (h.comp_conjDisc).framedBoundaryTorus.value ((h.comp_conjDisc).fillingSlope g) =
      OnePoint.map Neg.neg
        (h.framedBoundaryTorus.value
          (h.fillingSlope (g.trans SolidTorus.boundaryConjDisc))) := by
  have hinv (x : OnePoint ℚ) : OnePoint.map Neg.neg (OnePoint.map Neg.neg x) = x := by
    cases x <;> simp
  rw [value_fillingSlope_comp_conjDisc]
  exact (hinv _).symm

end Filling

end IsSolidTorusNeighborhood

end TauCeti
