/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.MinimalGenus
public import TauCeti.Geometry.Manifold.Complex.FundamentalClass
public import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace.HolomorphicSphere
public import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace.Line.Map
import TauCeti.Geometry.Manifold.Instances.OnePoint.Projectivization
import TauCeti.Topology.Algebra.Projectivization.Homotopy

/-!
# Any two lines of `CPⁿ⁺¹` are homotopic

A line of `CPⁿ⁺¹`, parametrized by the Riemann sphere, is a map `u : ℂℙ¹ → CPⁿ⁺¹` of the form
`[x] ↦ [A x]` for an injective linear map `A : ℂ² → ℂⁿ⁺²`, read through the identifications
`OnePoint.equivProjectivization` of the Riemann sphere with `ℙ ℂ (Fin 2 → ℂ)` and
`TauCeti.ComplexProjectiveSpace.homeomorphProjectivization` of `CPⁿ⁺¹` with
`ℙ ℂ (Fin (n + 2) → ℂ)`. The holomorphic spheres of Fubini–Study area `1` are exactly these maps
(`TauCeti.ComplexProjectiveSpace.sphereIntegral_fubiniStudyForm_eq_one_iff`). This file proves that
any two of them are homotopic
(`TauCeti.ComplexProjectiveSpace.homotopic_of_eq_map`), so that they carry the fundamental class of
the Riemann sphere to the same class of `H₂(CPⁿ⁺¹; ℤ)`
(`TauCeti.ComplexProjectiveSpace.mapFundamentalClass_eq_of_eq_map`): every line lies in the line
class `L`, the class of the coordinate line `TauCeti.ComplexProjectiveSpace.coordinateLine`, which
is itself a line (`TauCeti.ComplexProjectiveSpace.exists_eq_map_coordinateLine`). This file names
that class `TauCeti.ComplexProjectiveSpace.lineHomologyClass`, the class of the line of every
injective linear map (`TauCeti.ComplexProjectiveSpace.mapFundamentalClass_line`).

Through these identifications a line is the map `Projectivization.map A` of projective spaces, and
any two such maps are homotopic (`Projectivization.homotopic_of_forall_eq_map`): a path in the
automorphism group of `ℂⁿ⁺²` carries `A` to `B` through injective linear maps.

This is the class identification behind the description of the genus-zero maps in the line class
in `TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace.Line.Class`: a map from a nodal curve
of Riemann spheres that is a line on one component and constant on the others has the class of a
line.

## Main results

* `TauCeti.ComplexProjectiveSpace.homotopic_of_eq_map`: any two lines of `CPⁿ⁺¹` are homotopic.
* `TauCeti.ComplexProjectiveSpace.mapFundamentalClass_eq_of_eq_map`: any two lines of `CPⁿ⁺¹`
  have the same class.
* `TauCeti.ComplexProjectiveSpace.exists_eq_map_coordinateLine`: the coordinate line is a line.
* `TauCeti.ComplexProjectiveSpace.lineHomologyClass`: the line class `L ∈ H₂(CPⁿ⁺¹; ℤ)`, the class
  of the coordinate line.
* `TauCeti.ComplexProjectiveSpace.mapFundamentalClass_line`: every line has the line class.

## References

* W. Fulton and R. Pandharipande, *Notes on stable maps and quantum cohomology*, in *Algebraic
  geometry, Santa Cruz 1995*, Proc. Sympos. Pure Math. 62, Part 2, AMS (1997), 45–96, Section 10
  (the lines of projective space and their class).
-/

public section

open Function
open scoped LinearAlgebra.Projectivization

namespace TauCeti.ComplexProjectiveSpace

variable {n : ℕ}

/-- **Any two lines of `CPⁿ⁺¹` are homotopic.** Let `u` and `w` be the lines `[x] ↦ [A x]` and
`[x] ↦ [B x]` of injective linear maps `A, B : ℂ² → ℂⁿ⁺²`, read through the identifications
`OnePoint.equivProjectivization` of the Riemann sphere with `ℙ ℂ (Fin 2 → ℂ)` and
`TauCeti.ComplexProjectiveSpace.homeomorphProjectivization` of `CPⁿ⁺¹` with
`ℙ ℂ (Fin (n + 2) → ℂ)`. Then `u` and `w` are homotopic, as the maps of projective spaces induced
by `A` and `B` are (`Projectivization.homotopic_of_forall_eq_map`). -/
theorem homotopic_of_eq_map {u w : C(OnePoint ℂ, ComplexProjectiveSpace (n + 1))}
    {A B : (Fin 2 → ℂ) →ₗ[ℂ] Fin (n + 2) → ℂ} (hA : Injective A) (hB : Injective B)
    (hu : ∀ x, homeomorphProjectivization (n + 1) (u x) =
      Projectivization.map A hA (OnePoint.equivProjectivization ℂ x))
    (hw : ∀ x, homeomorphProjectivization (n + 1) (w x) =
      Projectivization.map B hB (OnePoint.equivProjectivization ℂ x)) :
    u.Homotopic w := by
  -- Both lines factor through the maps of projective spaces induced by `A` and `B`.
  let P : C(OnePoint ℂ, ℙ ℂ (Fin 2 → ℂ)) := ⟨_, OnePoint.continuous_equivProjectivization⟩
  let f : C(ℙ ℂ (Fin 2 → ℂ), ℙ ℂ (Fin (n + 2) → ℂ)) :=
    ⟨_, Projectivization.continuous_map hA A.continuous_of_finiteDimensional⟩
  let g : C(ℙ ℂ (Fin 2 → ℂ), ℙ ℂ (Fin (n + 2) → ℂ)) :=
    ⟨_, Projectivization.continuous_map hB B.continuous_of_finiteDimensional⟩
  have hu' : u = (homeomorphProjectivization (n + 1)).symm.toContinuousMap.comp (f.comp P) :=
    ContinuousMap.ext fun x ↦ ((Homeomorph.symm_apply_eq _).2 (hu x).symm).symm
  have hw' : w = (homeomorphProjectivization (n + 1)).symm.toContinuousMap.comp (g.comp P) :=
    ContinuousMap.ext fun x ↦ ((Homeomorph.symm_apply_eq _).2 (hw x).symm).symm
  rw [hu', hw']
  exact (ContinuousMap.Homotopic.refl _).comp
    ((Projectivization.homotopic_of_forall_eq_map hA hB (fun _ ↦ rfl) fun _ ↦ rfl).comp (.refl _))

/-- **Any two lines of `CPⁿ⁺¹` have the same class.** The lines `[x] ↦ [A x]` and `[x] ↦ [B x]` of
injective linear maps `A, B : ℂ² → ℂⁿ⁺²`, read as in
`TauCeti.ComplexProjectiveSpace.homotopic_of_eq_map`, carry the fundamental class of the Riemann
sphere, with its complex orientation, to the same class in `H₂(CPⁿ⁺¹; ℤ)`: the line class `L`. -/
theorem mapFundamentalClass_eq_of_eq_map {u w : C(OnePoint ℂ, ComplexProjectiveSpace (n + 1))}
    {A B : (Fin 2 → ℂ) →ₗ[ℂ] Fin (n + 2) → ℂ} (hA : Injective A) (hB : Injective B)
    (hu : ∀ x, homeomorphProjectivization (n + 1) (u x) =
      Projectivization.map A hA (OnePoint.equivProjectivization ℂ x))
    (hw : ∀ x, homeomorphProjectivization (n + 1) (w x) =
      Projectivization.map B hB (OnePoint.equivProjectivization ℂ x)) :
    (complexHomologicalOrientation (OnePoint ℂ)).mapFundamentalClass Complex.finrank_real_complex
        u =
      (complexHomologicalOrientation (OnePoint ℂ)).mapFundamentalClass Complex.finrank_real_complex
        w :=
  HomologicalOrientation.mapFundamentalClass_eq_of_homotopic _ _ (homotopic_of_eq_map hA hB hu hw)

/-- **The coordinate line is a line**: the coordinate line `[1 : z : 0 : ⋯ : 0]` of `CPⁿ⁺¹` is the
map `[x] ↦ [A x]` of an injective linear map `A : ℂ² → ℂⁿ⁺²`, read as in
`TauCeti.ComplexProjectiveSpace.homotopic_of_eq_map`. So the line class `L`, the class of the
coordinate line, is the class of every line
(`TauCeti.ComplexProjectiveSpace.mapFundamentalClass_eq_of_eq_map`). -/
theorem exists_eq_map_coordinateLine :
    ∃ (A : (Fin 2 → ℂ) →ₗ[ℂ] Fin (n + 2) → ℂ) (hA : Injective A),
      ∀ x, homeomorphProjectivization (n + 1) (coordinateLine n x) =
        Projectivization.map A hA (OnePoint.equivProjectivization ℂ x) := by
  -- The coordinate line is holomorphic of Fubini–Study area `1`.
  -- The area is computed at the base point `affineParam 1 0`, which is `coordinateLine n ∞`.
  have harea : ∀ y (hy : coordinateLine n OnePoint.infty = y),
      sphereIntegral (fubiniStudyForm (n + 1)).val y
          (HomotopyGroup.map (coordinateLine n) hy ⟦riemannSphereSquare⟧) = 1 →
        sphereIntegral (fubiniStudyForm (n + 1)).val (coordinateLine n OnePoint.infty)
          (HomotopyGroup.map (coordinateLine n) rfl ⟦riemannSphereSquare⟧) = 1 := by
    rintro y rfl h
    exact h
  refine (sphereIntegral_fubiniStudyForm_eq_one_iff (isPseudoholomorphic_ofComplexManifold_iff.2
    (contMDiff_coordinateLine.mdifferentiable (by decide)))).1 (harea _ coordinateLine_infty ?_)
  rw [← mk_lineSquare_eq_map]
  exact sphereIntegral_fubiniStudyForm_lineSquare

variable (n) in
/-- **The line class** `L ∈ H₂(CPⁿ⁺¹; ℤ)`: the image of the fundamental class of the Riemann
sphere, with its complex orientation, under the coordinate line
`TauCeti.ComplexProjectiveSpace.coordinateLine`. Every line has this class
(`TauCeti.ComplexProjectiveSpace.mapFundamentalClass_line`). -/
noncomputable def lineHomologyClass : secondHomology (ComplexProjectiveSpace (n + 1)) :=
  (complexHomologicalOrientation (OnePoint ℂ)).mapFundamentalClass Complex.finrank_real_complex
    (coordinateLine n)

variable (n) in
/-- Unfolding `TauCeti.ComplexProjectiveSpace.lineHomologyClass`. -/
theorem lineHomologyClass_def :
    lineHomologyClass n = (complexHomologicalOrientation (OnePoint ℂ)).mapFundamentalClass
      Complex.finrank_real_complex (coordinateLine n) :=
  (rfl)

/-- **Every line of `CPⁿ⁺¹` has the line class**: the line of an injective linear map
`A : ℂ² → ℂⁿ⁺²` is homotopic to the coordinate line. -/
@[simp]
theorem mapFundamentalClass_line {A : (Fin 2 → ℂ) →ₗ[ℂ] Fin (n + 2) → ℂ} (hA : Injective A) :
    (complexHomologicalOrientation (OnePoint ℂ)).mapFundamentalClass Complex.finrank_real_complex
        (line A hA) =
      lineHomologyClass n := by
  obtain ⟨B, hB, hcoord⟩ := exists_eq_map_coordinateLine (n := n)
  exact mapFundamentalClass_eq_of_eq_map hA hB (homeomorphProjectivization_line hA) hcoord

end TauCeti.ComplexProjectiveSpace
