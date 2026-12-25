/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.Curves.Cohomology.HighDegree.Family
public import TauCeti.AlgebraicGeometry.Curves.Degree.Twist
public import TauCeti.AlgebraicGeometry.Curves.GlobalGeneration.Basic
import TauCeti.AlgebraicGeometry.LineBundle.GlobalGeneration.Fiber.Cohomology

/-!
# Global generation in high degree in families of curves

For a family over a Noetherian affine base obtained from a smooth proper geometrically
connected curve, degree at least twice the genus on the closed fibres implies global
generation. Degree-zero cohomology commutes with specialization, so sections of the
family generate on each closed fibre. The failure of generation has closed image by
properness; an affine scheme has a closed point in every nonempty closed subset.
The fibrewise input is
`InvertibleSheaf.isGloballyGenerated_residueFiber_of_two_mul_genus_le_eulerDegree`;
`InvertibleSheaf.bijective_cohomologyBaseChange_zero_of_curve_baseChange` supplies specialization
and `InvertibleSheaf.isGloballyGenerated_of_residueFibers` supplies descent to the family.
The twist degree comes from
`eulerDegree_residueFiber_tensorProduct_pullback_tensorZPow_of_geometricallyIntegral`.
-/

public section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory Limits
open Module (finrank)

namespace TauCeti.AlgebraicGeometry.InvertibleSheaf

open TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

variable {k R : Type u} [Field k] [CommRing R] [Algebra k R]
  {C X : Scheme.{u}} [C.Over (Spec (.of k))] [X.Over (Spec (.of R))]
  [IsProper (C ↘ Spec (.of k))] [SmoothOfRelativeDimension 1 (C ↘ Spec (.of k))]
  [GeometricallyConnected (C ↘ Spec (.of k))] {g : X ⟶ C}

/-- On the base change of a fixed smooth proper geometrically connected curve, a line bundle
is globally generated on the residue fibre at any prime where its fibre degree is at least
twice the genus of the curve. -/
theorem isGloballyGenerated_residueFiber_of_two_mul_genus_le_eulerDegree
    {k R : Type u} [Field k] [CommRing R] [Algebra k R] {C X : Scheme.{u}}
    [C.Over (Spec (.of k))] [X.Over (Spec (.of R))]
    [IsProper (C ↘ Spec (.of k))] [SmoothOfRelativeDimension 1 (C ↘ Spec (.of k))]
    [GeometricallyConnected (C ↘ Spec (.of k))] {g : X ⟶ C}
    (L : InvertibleSheaf X)
    (H : IsPullback g (X ↘ Spec (.of R)) (C ↘ Spec (.of k)) (Spec.algebraMap k R))
    (p : PrimeSpectrum R)
    (h : 2 * (finrank k (Scheme.Modules.Cohomology (trivial C).obj 1) : ℤ) ≤
      (L.residueFiber p).eulerDegree p.asIdeal.ResidueField) :
    (L.residueFiber p).IsGloballyGenerated := by
  let K := p.asIdeal.ResidueField
  let Y := Limits.pullback (X ↘ Spec (.of R)) (Spec.algebraMap R K)
  let : Y.Over (Spec (.of K)) := ⟨pullback.snd _ _⟩
  have hf := H.isPullback_residueFiber p
  have : IsProper (Y ↘ Spec (.of K)) := MorphismProperty.of_isPullback hf inferInstance
  have : SmoothOfRelativeDimension 1 (Y ↘ Spec (.of K)) :=
    MorphismProperty.of_isPullback hf inferInstance
  have : GeometricallyConnected (Y ↘ Spec (.of K)) :=
    MorphismProperty.of_isPullback hf inferInstance
  have : CompactSpace C := compactSpace_of_universallyClosed (C ↘ Spec (.of k))
  have : QuasiSeparatedSpace C := quasiSeparatedSpace_of_quasiSeparated (C ↘ Spec (.of k))
  exact isGloballyGenerated_of_smooth_of_two_mul_genus_le_eulerDegree (k := K) (L.residueFiber p)
    (by rwa [finrank_cohomology_trivial_eq_of_isPullback
      (k := k) (K := K) (X := C) (Y := Y) hf 1])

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
  refine L.isGloballyGenerated_of_residueFibers f.isClosedMap
    (fun p hp ↦
      L.isGloballyGenerated_residueFiber_of_two_mul_genus_le_eulerDegree hX p (hL p hp)) ?_
  intro p _
  dsimp only
  let K := p.asIdeal.ResidueField
  let Y := Limits.pullback f (Spec.algebraMap R K)
  let : Y.Over (Spec (.of K)) := ⟨pullback.snd f (Spec.algebraMap R K)⟩
  refine (L.bijective_cohomologyBaseChange_zero_of_curve_baseChange hX
    (IsPullback.of_hasPullback f (Spec.algebraMap R K)) ?_).surjective
  intro q hq
  have := hL q hq
  omega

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
