/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fredholm.DeterminantLine.FamilyOrientation
public import TauCeti.Geometry.Symplectic.Floer.Plane.AsymptoticMap.Fredholm

/-!
# Orienting the linearized Floer operators of the plane

Let `y` be a loop in a symplectic vector space. This file orients the determinant lines of the
linearized Floer operators `D_u : W^{1,2}(ℂ) → L²(ℂ)` along all maps `u` of the plane asymptotic to
`y` at once, continuously in `u`. The operators are those of a perturbation `K` and almost complex
structures `J(z, x)` which far out on the end of the positive PSS plane are `H(t) dt` and
`J_e(t, x)`, for a Hamiltonian `H` of period one.

The operator `D_u` depends continuously on `u`
(`TauCeti.Floer.PlaneAsymptoticMap.continuous_floerConformalSobolevOperator`), and if `y` is a
nondegenerate orbit of `H` and `J` is compatible with `ω = Im ⟪·, ·⟫`, then `D_u` is Fredholm
(`TauCeti.Floer.PlaneAsymptoticMap.isFredholm_floerConformalSobolevOperator_and_index_eq`). The
space of the maps `u` is contractible, so then the determinant lines have a continuous orientation,
and any two are equal or opposite. Such an orientation, for every orbit, is the datum from which
Floer planes are counted with signs.

No relation is required here between the orientations for different loops. Orientations compatible
with the gluing of cylinders to the end are called coherent. The transport of an orientation along a
path of Floer data, for a fixed family of maps, is in
`TauCeti.Geometry.Symplectic.Floer.Plane.Orientation`.

## Main definitions

* `TauCeti.Floer.PlaneAsymptoticMap.FloerOrientation ω K J y`: the continuous orientations of the
  determinant lines of `D_u`, over the maps `u` asymptotic to `y`.

## Main results

* `TauCeti.Floer.PlaneAsymptoticMap.FloerOrientation.nonempty`: an orientation exists when `y` is a
  nondegenerate orbit.
* `TauCeti.Floer.PlaneAsymptoticMap.FloerOrientation.eq_or_eq_neg`: two orientations are equal or
  opposite.

## References

* A. Floer and H. Hofer, *Coherent orientations for periodic orbit problems in symplectic
  geometry*, Math. Z. 212 (1993), 13–38.
* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on orientations for surfaces with cylindrical ends.

## Provenance

The type `FloerOrientation` and the proofs that an orientation exists and is unique up to sign are
adapted from the formalization for the pair of pants in
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.AsymptoticMap.Orientation`.
-/

public section

noncomputable section

open Function Set TauCeti.Floer.PSSPlane
open TauCeti.Complex (realChart)
open scoped NNReal Manifold

namespace TauCeti.Floer.PlaneAsymptoticMap

section Defs

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {K : ℂ → V → ℂ →L[ℝ] ℝ} {H : ℝ → V → ℝ} {T₀ : ℝ}
  {J : ℝ × ℝ → V → AlmostComplexStructure V} {Je : ℝ → V → AlmostComplexStructure V} {y : ℝ → V}

variable (ω K J y) in
/-- A **continuous orientation of the linearized Floer operators of the plane** along the maps
asymptotic to the loop `y`: an orientation of the determinant line of `D_u : W^{1,2}(ℂ) → L²(ℂ)` for
every such map `u`, varying continuously with `u`. -/
abbrev FloerOrientation : Type _ :=
  DetLineFamilyOrientation fun u : PlaneAsymptoticMap y ↦
    ω.floerConformalSobolevOperator univ cylindricalWeight
      (fun z x ↦ (J z x).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u

/-- **There are at most two continuous orientations.** If far out on the end the perturbation `K` is
`H(t) dt`, for a Hamiltonian `H` of period one, and the structures `J` depend only on the angular
coordinate and the target point, then any two continuous orientations of the linearized Floer
operators along the maps of the plane with a given asymptotic loop are equal or opposite. -/
theorem FloerOrientation.eq_or_eq_neg
    (hKH : ∀ w x, w ≠ 0 → T₀ ≤ (positive.endCoord w).re →
      K w x = H (positive.endCoord w).im x • positive.endAngularForm w)
    (hH : Periodic H 1)
    (hJeq : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (realChart positive.cylindricalEndLift ζ) = Je ζ.2)
    (hKs : ContDiff ℝ 3 (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1))
    (hKt : ContDiff ℝ 3 (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I))
    (hJ : ContDiff ℝ 2 (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap))
    (o o' : FloerOrientation ω K J y) : o = o' ∨ o = -o' := by
  rcases isEmpty_or_nonempty (PlaneAsymptoticMap y) with h | h
  · exact .inl (DetLineFamilyOrientation.ext fun u ↦ h.elim u)
  · have := contractibleSpace (y := y)
    exact DetLineFamilyOrientation.eq_or_eq_neg
      (continuous_floerConformalSobolevOperator hKH hH hJeq hKs hKt hJ) o o'

end Defs

section Fredholm

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  {ω : SymplecticForm F} {K : ℂ → F → ℂ →L[ℝ] ℝ} {H : ℝ → F → ℝ} {T₀ : ℝ}
  {J : ℝ × ℝ → F → AlmostComplexStructure F} {Je : ℝ → F → AlmostComplexStructure F}
  {L : ℝ≥0} {y : ℝ → F}

/-- **The linearized Floer operators of the plane can be oriented.** Under the assumptions of
`TauCeti.Floer.PlaneAsymptoticMap.isFredholm_floerConformalSobolevOperator_and_index_eq`, in
particular for a nondegenerate one-periodic orbit `y` of the end Hamiltonian, the determinant lines
of the operators `D_u` along the maps asymptotic to `y` have a continuous orientation. -/
theorem FloerOrientation.nonempty
    (hω : ∀ v w, ω v w = (inner ℂ v w).im)
    (hKH : ∀ w x, w ≠ 0 → T₀ ≤ (positive.endCoord w).re →
      K w x = H (positive.endCoord w).im x • positive.endAngularForm w)
    (hH : Periodic H 1)
    (hJeq : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (realChart positive.cylindricalEndLift ζ) = Je ζ.2)
    (hKs : ContDiff ℝ 4 (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1))
    (hKt : ContDiff ℝ 4 (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I))
    (hJ : ContDiff ℝ 3 (fun p : (ℝ × ℝ) × F ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap))
    (hJc : ∀ z x, ω.Compatible (J z x))
    (hL : LipschitzWith L (ω.timeDependentHamiltonianSuspension H))
    (hy : ∀ t, HasDerivAt y (ω.hamiltonianVectorField (H t) (y t)) t)
    (hnd : ∀ x : ℝ → F, Periodic x 1 →
      (∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t) → (∀ t, x t ∈ range y) →
      IsNondegenerateFixedPt 𝓘(ℝ, F) (ω.timeDependentHamiltonianFlow H hL 0 1) (x 0))
    (hHs : ContDiff ℝ 2 (uncurry H)) :
    Nonempty (FloerOrientation ω K J y) := by
  rcases isEmpty_or_nonempty (PlaneAsymptoticMap y) with h | h
  · exact ⟨.ofIsDetLineCoherentOn (fun u ↦ h.elim u) (isDetLineCoherentOn_iff.2 fun u ↦ h.elim u)⟩
  · have := contractibleSpace (y := y)
    exact DetLineFamilyOrientation.nonempty_of_contractibleSpace
      (continuous_floerConformalSobolevOperator hKH hH hJeq (hKs.of_le (by norm_num))
        (hKt.of_le (by norm_num)) (hJ.of_le (by norm_num))) fun u ↦
          (isFredholm_floerConformalSobolevOperator_and_index_eq hω hKH hH hJeq hKs hKt hJ hJc hL hy
            hnd hHs u).1

end Fredholm

end TauCeti.Floer.PlaneAsymptoticMap
