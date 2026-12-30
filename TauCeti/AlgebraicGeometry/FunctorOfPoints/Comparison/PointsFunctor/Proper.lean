/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.ValuativeCriterion
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import TauCeti.AlgebraicGeometry.FunctorOfPoints.Comparison.PointsFunctor.Ring
public import TauCeti.AlgebraicGeometry.Scheme.SpecAlgHom
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Proper
import Mathlib.NumberTheory.Padics.PadicNumbers
import TauCeti.AlgebraicGeometry.AffineScheme.ComparableCover
import TauCeti.AlgebraicGeometry.Morphisms.Separated
import TauCeti.AlgebraicGeometry.Normalization.SpecIntegralClosure
import TauCeti.FieldTheory.IsAlgClosed.InfiniteDegree
import TauCeti.RingTheory.TestRing

/-!
# The functor of points of a proper scheme is proper

For a scheme `X`, the functor of points on rings sends a ring `A` to the set of morphisms `Spec A ⟶
X`. A morphism `s : X ⟶ Spec R` gives each point `x : Spec A ⟶ X` a structure map `R ⟶ A`, the ring
map whose spectrum is `x ≫ s`. When `s` is separated and universally closed, for instance proper,
the functor of points with these structure maps is proper over `R` in the sense of
`CategoryTheory.Functor.IsProperOver`: two points agree exactly after the ring maps that kill an
ideal, because `X` is separated, and one point `a ∈ X(T)` is universal for the valuative criterion.
For `a` take the disjoint union of a finite affine open cover of `X`. A point with values in an
algebraically closed field `K` whose structure map sends `R` into a valuation ring `O` of `K`
extends to an `O`-point by the valuative criterion for the universally closed `s`, and every
`O`-point factors through `a`, since any two elements of `O` are comparable for divisibility.

The spectrum of the algebraic integers has a proper functor of points over `ℤ`. Its structure
morphism fails to be locally of finite type.

## Main results

* `AlgebraicGeometry.Scheme.Hom.isProperOver_ringPointsToBase`: for a separated and universally
  closed morphism `s`, the functor of points of `X` (`AlgebraicGeometry.Scheme.ringPoints`, with
  the structure maps `AlgebraicGeometry.Scheme.Hom.ringPointsToBase`) is proper over `R`. In
  particular this holds for a proper `s`.
* `TauCeti.isProperOver_ringPoints_and_not_locallyOfFiniteType_algebraicIntegers`: the functor of
  points of the spectrum of the algebraic integers is proper over `ℤ`, and the structure morphism
  fails to be locally of finite type.

## References

* `grh-lean`, https://github.com/lsernau/grh-lean (revision `72fead1`), file
  `src/Lib/General/Geometry/PointsOfProperSchemes.lean` (declaration
  `New.Variety.isProperOver_pointsToBase`); Apache 2.0, Copyright 2026 Anthropic, PBC.
-/

public section

open CategoryTheory Limits Opposite

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {X : Scheme.{u}} {R : CommRingCat.{u}} (s : X ⟶ Spec R)

/-- **The functor of points of a proper scheme is proper.** For a separated and universally
closed morphism `s : X ⟶ Spec R`, for instance a proper one, the functor of points of `X` on rings,
with the structure maps given by `s`, is proper over `R`. -/
theorem isProperOver_ringPointsToBase [IsSeparated s] [UniversallyClosed s] :
    X.ringPoints.IsProperOver s.ringPointsToBase where
  isSeparated := by
    have : X.IsSeparated := .of_isSeparated s
    exact Functor.isSeparated_iff.2 fun A x y ↦
      exists_ideal_le_ker_iff_points_eq (X := X) x y |>.imp fun I hI B f ↦ by
        rw [ringPoints_map_apply, ringPoints_map_apply]
        exact hI B f
  exists_universal_valuative_lift := by
    have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace s
    obtain ⟨T, a, -, ha⟩ := Scheme.exists_locallyOfFiniteType_forall_factors X
    refine ⟨T, a, fun K _ _ O z hz ↦ ?_⟩
    -- The structure map `R ⟶ K` of `z` lands in `O`, which gives a valuative square for `s`.
    let ρ₀ : R ⟶ CommRingCat.of O :=
      CommRingCat.ofHom ((s.ringPointsToBase.app _ z).down.hom.codRestrict O hz)
    have h_comm : z ≫ s = Spec.map (CommRingCat.ofHom (algebraMap O K)) ≫ Spec.map ρ₀ := by
      rw [← specMap_ringPointsToBase_app_down s z, ← Spec.map_comp]
      -- `ρ₀` followed by the inclusion `O ⊆ K` is the structure map of `z`.
      exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun r ↦ by simp [ρ₀]))
    have h_val : ValuativeCriterion.Existence s :=
      (UniversallyClosed.eq_valuativeCriterion.le X (Spec R) s inferInstance).left
    obtain ⟨⟨lifting⟩⟩ :=
      h_val { R := O, K := K, i₁ := z, i₂ := Spec.map ρ₀, commSq := ⟨h_comm⟩ }
    -- The `O`-point `lifting.l` factors through `a`, as the valuation ring `O` is a test ring.
    obtain ⟨u, hu⟩ :=
      ha (CommRingCat.of O) TauCeti.IsTestRing.exists_isIdempotentElem_dvd_mul lifting.l
    refine ⟨u, (ringPoints_map_apply X _ a).trans ?_⟩
    rw [Spec.map_comp, Category.assoc, hu]
    exact lifting.fac_left

end AlgebraicGeometry.Scheme.Hom

open AlgebraicGeometry

namespace TauCeti

/-- The spectrum of the algebraic integers has a proper points functor over `ℤ`. Its structure
morphism fails to be locally of finite type. -/
theorem isProperOver_ringPoints_and_not_locallyOfFiniteType_algebraicIntegers :
    let A := integralClosure ℤ (AlgebraicClosure ℚ)
    let s := Spec.algebraMap ℤ A
    (Spec (CommRingCat.of A)).ringPoints.IsProperOver s.ringPointsToBase ∧
      ¬ LocallyOfFiniteType s := by
  dsimp only
  refine ⟨Scheme.Hom.isProperOver_ringPointsToBase _, ?_⟩
  refine AlgebraicGeometry.not_locallyOfFiniteType_spec_algebraMap_integralClosure_of_not_finite
    ℤ ℚ (AlgebraicClosure ℚ) ?_
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact (Rat.padicValuation 2).not_finite_of_isAlgClosed (x := ((2 : ℕ) : ℚ))
    (by rw [Rat.padicValuation_self]; exact WithZero.exp_ne_zero)
    (by
      rw [Rat.padicValuation_self]
      exact fun h ↦ (by decide : (-1 : ℤ) ≠ 0) (WithZero.exp_eq_one.mp h))

end TauCeti
