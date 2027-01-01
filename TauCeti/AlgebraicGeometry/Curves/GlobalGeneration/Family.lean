/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.Curves.Cohomology.HighDegree.Family
public import TauCeti.AlgebraicGeometry.Curves.Degree.Twist
public import TauCeti.AlgebraicGeometry.Curves.GlobalGeneration.Basic
import TauCeti.AlgebraicGeometry.Cohomology.Fiber.StructureSheaf
import TauCeti.AlgebraicGeometry.LineBundle.GlobalGeneration.Fiber.Cohomology

/-!
# Global generation in high degree in families of curves

For a smooth proper family of geometrically connected curves over a Noetherian affine
base, degree at least twice the genus on the closed fibres implies global generation.
The genus and the degree may vary. Global sections generate on each closed fibre and lift
from it. The failure of generation has closed image by properness, and every nonempty
closed subset of an affine scheme contains a closed point.

When the family is a base change of a fixed curve, the genus is that of the original curve.
The twist degree comes from
`eulerDegree_residueFiber_tensorProduct_pullback_tensorZPow_of_geometricallyIntegral`.
-/

public section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory Limits
open Module (finrank)

namespace TauCeti.AlgebraicGeometry.InvertibleSheaf

open TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

section Relative

variable {R : Type u} [CommRing R] {X : Scheme.{u}} [X.Over (Spec (.of R))]
  [IsProper (X ↘ Spec (.of R))] [SmoothOfRelativeDimension 1 (X ↘ Spec (.of R))]
  [GeometricallyConnected (X ↘ Spec (.of R))]

/-- For a smooth proper family of geometrically connected curves, a line bundle is generated
by its sections on any residue fibre where its degree is at least twice the fibre genus. -/
theorem isGloballyGenerated_residueFiber_of_smooth_of_two_mul_genus_le_eulerDegree
    (L : InvertibleSheaf X) (p : PrimeSpectrum R)
    (h : 2 * (fiberCohomologyFinrank (trivial X).obj (X ↘ Spec (.of R)) 1 p : ℤ) ≤
      (L.residueFiber p).eulerDegree p.asIdeal.ResidueField) :
    (L.residueFiber p).IsGloballyGenerated := by
  let K := p.asIdeal.ResidueField
  let Y := Limits.pullback (X ↘ Spec (.of R)) (Spec.algebraMap R K)
  have H : IsPullback (pullback.fst _ _) (Y ↘ Spec (.of K)) (X ↘ Spec (.of R))
      (Spec.algebraMap R K) := .of_hasPullback _ _
  let f := Y ↘ Spec (.of K)
  have : IsProper f := MorphismProperty.of_isPullback H inferInstance
  have : SmoothOfRelativeDimension 1 f := MorphismProperty.of_isPullback H inferInstance
  have : GeometricallyConnected f := MorphismProperty.of_isPullback H inferInstance
  rw [fiberCohomologyFinrank_trivial_eq_finrank_cohomology_pullback p] at h
  exact isGloballyGenerated_of_smooth_of_two_mul_genus_le_eulerDegree (L.residueFiber p) h

/-- On a smooth proper family of geometrically connected curves over a Noetherian affine
base, a line bundle is globally generated if its degree on every closed fibre is at least
twice the genus of that fibre. -/
theorem isGloballyGenerated_of_two_mul_genus_le_eulerDegree
    [IsNoetherianRing R] (L : InvertibleSheaf X)
    (hL : ∀ p : PrimeSpectrum R, p.asIdeal.IsMaximal →
      2 * (fiberCohomologyFinrank (trivial X).obj (X ↘ Spec (.of R)) 1 p : ℤ) ≤
        (L.residueFiber p).eulerDegree p.asIdeal.ResidueField) : L.IsGloballyGenerated := by
  obtain ⟨_, _, _, _, hbc⟩ :=
    L.finite_and_projective_and_subsingleton_cohomology_of_two_mul_genus_sub_two_lt_eulerDegree
      (R := R) fun p hp ↦ lt_of_lt_of_le (sub_lt_self _ (by decide : (0 : ℤ) < 2)) (hL p hp)
  refine L.isGloballyGenerated_of_residueFibers (X ↘ Spec (.of R)).isClosedMap
    (fun p hp ↦ ?_) fun p _ ↦ (hbc _ _ (.of_hasPullback _ _)).2
  exact L.isGloballyGenerated_residueFiber_of_smooth_of_two_mul_genus_le_eulerDegree p (hL p hp)

end Relative

variable {k R : Type u} [Field k] [CommRing R] [Algebra k R]
  {C X : Scheme.{u}} [C.Over (Spec (.of k))] [X.Over (Spec (.of R))]
  [IsProper (C ↘ Spec (.of k))] [SmoothOfRelativeDimension 1 (C ↘ Spec (.of k))]
  [GeometricallyConnected (C ↘ Spec (.of k))] {g : X ⟶ C}

/-- On the base change of a fixed smooth proper geometrically connected curve, a line bundle
is globally generated on the residue fibre at any prime where its fibre degree is at least
twice the genus of the curve. -/
theorem isGloballyGenerated_residueFiber_of_two_mul_genus_le_eulerDegree
    (L : InvertibleSheaf X)
    (H : IsPullback g (X ↘ Spec (.of R)) (C ↘ Spec (.of k)) (Spec.algebraMap k R))
    (p : PrimeSpectrum R)
    (h : 2 * (finrank k (Scheme.Modules.Cohomology (trivial C).obj 1) : ℤ) ≤
      (L.residueFiber p).eulerDegree p.asIdeal.ResidueField) :
    (L.residueFiber p).IsGloballyGenerated := by
  let f := X ↘ Spec (.of R)
  have : IsProper f := MorphismProperty.of_isPullback H inferInstance
  have : SmoothOfRelativeDimension 1 f := MorphismProperty.of_isPullback H inferInstance
  have : GeometricallyConnected f := MorphismProperty.of_isPullback H inferInstance
  apply L.isGloballyGenerated_residueFiber_of_smooth_of_two_mul_genus_le_eulerDegree p
  rwa [H.fiberCohomologyFinrank_trivial_eq_finrank_cohomology 1 p]

variable [IsNoetherianRing R]

/-- A line bundle on the base change of a smooth proper geometrically connected curve to a
Noetherian affine base is globally generated if its degree on each closed fibre is at least
twice the genus of the curve. -/
theorem isGloballyGenerated_of_curve_baseChange (L : InvertibleSheaf X)
    (hX : IsPullback g (X ↘ Spec (.of R)) (C ↘ Spec (.of k)) (Spec.algebraMap k R))
    (hL : ∀ p : PrimeSpectrum R, p.asIdeal.IsMaximal →
      2 * (finrank k (Cohomology (trivial C).obj 1) : ℤ) ≤
        (L.residueFiber p).eulerDegree p.asIdeal.ResidueField) : L.IsGloballyGenerated := by
  let f := X ↘ Spec (.of R)
  have : IsProper f := MorphismProperty.of_isPullback hX inferInstance
  have : SmoothOfRelativeDimension 1 f := MorphismProperty.of_isPullback hX inferInstance
  have : GeometricallyConnected f := MorphismProperty.of_isPullback hX inferInstance
  apply L.isGloballyGenerated_of_two_mul_genus_le_eulerDegree (R := R)
  intro p hp
  rw [hX.fiberCohomologyFinrank_trivial_eq_finrank_cohomology 1 p]
  exact hL p hp

/-- On a smooth proper geometrically connected curve base changed to a Noetherian affine
base, the twist `L ⊗ g⁎(A^⊗n)` for an integer exponent `n` is globally generated if
`deg(Lₚ) + n deg(A) ≥ 2·dim_k H¹(C, 𝒪_C)` on every closed fibre. -/
theorem isGloballyGenerated_twist (L : InvertibleSheaf X)
    (hX : IsPullback g (X ↘ Spec (.of R)) (C ↘ Spec (.of k)) (Spec.algebraMap k R))
    (A : InvertibleSheaf C) (n : ℤ)
    (hL : ∀ p : PrimeSpectrum R, p.asIdeal.IsMaximal →
      2 * (finrank k (Cohomology (trivial C).obj 1) : ℤ) ≤
        (L.residueFiber p).eulerDegree p.asIdeal.ResidueField + n * A.eulerDegree k) :
    (L.tensorProduct ((pullback g).obj (A.tensorZPow n))).IsGloballyGenerated := by
  apply isGloballyGenerated_of_curve_baseChange _ hX
  intro p hp
  rw [L.eulerDegree_residueFiber_tensorProduct_pullback_tensorZPow_of_geometricallyIntegral
    hX A n p]
  exact hL p hp

end TauCeti.AlgebraicGeometry.InvertibleSheaf
