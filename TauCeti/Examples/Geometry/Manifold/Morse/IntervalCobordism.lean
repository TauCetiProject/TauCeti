/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.DegreeZero
public import TauCeti.AlgebraicTopology.Singular.Contractible
public import TauCeti.AlgebraicTopology.Singular.DiskSphere
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Model
public import TauCeti.Geometry.Manifold.Morse.CriticalPoints.Icc
public import TauCeti.Geometry.Manifold.Morse.Triad.Basic
public import TauCeti.Topology.UnitInterval.Contractible

/-!
# Checks: the homology of the interval cobordism

The interval `X = [0, 1]` is a cobordism from `X₀ = {0}` to `X₁ = {1}`, cut out by the function
`f(t) = t`. This file records the homological checks of the relative Morse comparison for it.

* **No critical points, no relative homology.** The function `f(t) = t` is a triad function for
  `([0, 1]; {0}, {1})` (`TauCeti.isTriadFunction_Icc`) without critical points
  (`TauCeti.criticalPoints_subtypeVal_Icc`), so its relative Morse complex modulo the incoming end
  `X₀` is zero. So is the relative singular homology `H_*([0, 1], {0})` in every degree, as a
  case of `TauCeti.isZero_localHomology_of_contractibleSpace`, whereas the absolute group
  `H₀([0, 1])` is the coefficient object, through the augmentation, and is not zero. Comparing
  the Morse complex of `f` with absolute homology would give the wrong answer.
* **The complementary relative target of duality.** For the interval, `H⁰(X)` is the coefficient
  ring (`TauCeti.singularCohomologyZeroEvalEquiv`) and so is `H₁(X, ∂X)`, transported from the
  cube along `boundaryPairIsoCubeBoundaryPair`, while `H₁(X) = 0`. Poincaré–Lefschetz duality
  pairs `H⁰(X)` with the relative group `H₁(X, ∂X)`, not with the absolute group `H₁(X)`.

The check that the flow of `-∂ₜ` stopped at its exit from `[0, 1]` ends at `0` is in
`TauCeti.Examples.Dynamics.Flow.ExitTime`.
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory Set AlgebraicTopology
open scoped unitInterval Manifold

namespace TauCeti.Examples.IntervalCobordism

/-! ### The function `f(t) = t` -/

section Function

/-- The fact `0 < 1`, needed for the charted-space and manifold instances on `Icc 0 1`. -/
local instance : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩

/-- The function `f(t) = t` on `[0, 1]` has no critical point. -/
example : criticalPoints (𝓡∂ 1) (Subtype.val : Icc (0 : ℝ) 1 → ℝ) = ∅ :=
  criticalPoints_subtypeVal_Icc

/-- The function `f(t) = t` is a triad function for the interval cobordism `([0, 1]; {0}, {1})`. -/
example :
    IsTriadFunction (𝓡∂ 1) {z : Icc (0 : ℝ) 1 | (z : ℝ) = 0} {z | (z : ℝ) = 1} Subtype.val := by
  simpa using isTriadFunction_Icc (a := (0 : ℝ)) (b := 1)

end Function

/-! ### The homology of `[0, 1]` modulo its incoming end -/

section Homology

variable {C : Type*} [Category C] [Abelian C] [HasCoproducts.{0} C] (R : C)

/-- The pair `([0, 1], {0})` of the interval cobordism and its incoming end. -/
abbrev incomingPair : TopPair.{0} :=
  TopPair.ofSubset ({0} : Set (TopCat.of I))

/-- The pair `([0, 1], {0, 1})` of the interval and its boundary. -/
abbrev boundaryPair : TopPair.{0} :=
  TopPair.ofSubset ({0, 1} : Set (TopCat.of I))

/-- The relative homology `H_*([0, 1], {0})` vanishes in every degree: it is the local homology of
the contractible interval along `{0}ᶜ`, whose complement `{0}` is contractible. -/
example (n : ℕ) : IsZero (incomingPair.singularHomology R n) := by
  have := isZero_localHomology_of_contractibleSpace R (K := ({0}ᶜ : Set I))
    (by rw [compl_compl]; infer_instance) n
  rwa [localHomology, compl_compl] at this

/-- The absolute homology `H₀([0, 1])` is the coefficient object, through the augmentation, so for
nonzero coefficients it does not vanish, unlike the relative homology `H₀([0, 1], {0})` of
`incomingPair` checked above. -/
example (hR : ¬IsZero R) : ¬IsZero (((singularHomologyFunctor C 0).obj R).obj (TopCat.of I)) :=
  fun h ↦ hR (h.of_iso (asIso ((TopCat.of I).singularHomology₀ε R)).symm)

/-- The absolute homology `H₁([0, 1])` vanishes. -/
example : IsZero (((singularHomologyFunctor C 1).obj R).obj (TopCat.of I)) :=
  isZero_singularHomologyFunctor_of_contractibleSpace R (TopCat.of I) one_ne_zero

/-- The interval and its boundary are the cube `I¹` and its boundary `∂I¹`, through the
homeomorphism `t ↦ (fun _ ↦ t)`. -/
def boundaryPairIsoCubeBoundaryPair : boundaryPair ≅ cubeBoundaryPair.{0} 1 :=
  TopPair.ofSubsetIso ((Homeomorph.funUnique (Fin 1) I).symm.trans Homeomorph.ulift.symm)
    -- `Homeomorph.ulift` has no `simp` lemma for its inverse; unfolding it exposes the `ULift.up`
    -- of the constant function `uniqueElim t`, which `simp` reduces to `t` by `uniqueElim_const`.
    fun t ↦ by simp [Cube.boundary, Homeomorph.ulift]

/-- The relative homology `H₁([0, 1], {0, 1})` is the coefficient object, transported from the
cube `(I¹, ∂I¹)` (`TauCeti.singularHomologyCubeBoundaryPairIso`). -/
example : Nonempty (boundaryPair.singularHomology R 1 ≅ R) :=
  ⟨TopPair.singularHomologyMapIso R boundaryPairIsoCubeBoundaryPair 1 ≪≫
    singularHomologyCubeBoundaryPairIso R 1⟩

end Homology

/-! ### The cohomology of `[0, 1]` in degree zero -/

section Cohomology

variable (k : Type) [CommRing k]

/-- The cohomology `H⁰([0, 1]; k)` is `k`, by evaluation at the point `0`. -/
example :
    Nonempty ((TopCat.of I).singularCohomology (𝟙_ (ModuleCat.{0} k)) k (𝟙_ (ModuleCat.{0} k)) 0
      ≃ₗ[k] k) :=
  ⟨singularCohomologyZeroEvalEquiv (X := TopCat.of I) 0⟩

end Cohomology

end TauCeti.Examples.IntervalCobordism
