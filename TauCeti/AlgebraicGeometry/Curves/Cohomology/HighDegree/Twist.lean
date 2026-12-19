/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.Curves.Cohomology.HighDegree.Family
public import TauCeti.AlgebraicGeometry.Curves.Degree.Twist

/-!
# Positive twists of line-bundle families

For a family `L` obtained from a fixed smooth proper geometrically connected curve
over a Noetherian affine base, twisting by the pullback of `A^⊗n` gives fibre degree
`deg(Lₚ) + n * deg(A)`. If this exceeds `2g - 2` on the closed fibres, first
cohomology vanishes and zeroth cohomology is finite projective.
For a family of degree zero on the closed fibres and a bundle `A` of degree one,
the twist with exponent `2g + 1` has constant section rank `g + 2`.
-/

public section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory Limits
open Module (finrank rankAtStalk)

namespace TauCeti.AlgebraicGeometry.InvertibleSheaf

open TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

noncomputable section

variable {k R : Type u} [Field k] [CommRing R] [Algebra k R]
    {C X : Scheme.{u}} [C.Over (Spec (.of k))] [X.Over (Spec (.of R))]
    [IsProper (C ↘ Spec (.of k))] [SmoothOfRelativeDimension 1 (C ↘ Spec (.of k))]
    [GeometricallyConnected (C ↘ Spec (.of k))]
    {g : X ⟶ C}
    [IsNoetherianRing R]

/-- For a family obtained from a smooth proper geometrically connected curve over a
Noetherian affine base, a power twist of closed-fibre degree greater than `2g - 2` has
vanishing first cohomology and finite projective zeroth cohomology. -/
theorem subsingleton_cohomology_one_and_finite_and_projective_cohomology_zero_twist
    (L : InvertibleSheaf X)
    (hX : IsPullback g (X ↘ Spec (.of R)) (C ↘ Spec (.of k)) (Spec.algebraMap k R))
    (A : InvertibleSheaf C) (n : ℕ)
    (hL : ∀ p : PrimeSpectrum R, p.asIdeal.IsMaximal →
      2 * (finrank k (Cohomology (trivial C).obj 1) : ℤ) - 2 <
        (L.residueFiber p).eulerDegree p.asIdeal.ResidueField + n * A.eulerDegree k) :
    let M := L.tensorProduct ((pullback g).obj (TauCeti.tensorPow A n))
    Subsingleton (Cohomology M.obj 1) ∧ Module.Finite R (Cohomology M.obj 0) ∧
      Module.Projective R (Cohomology M.obj 0) := by
  dsimp only
  have := SmoothOfRelativeDimension.smooth 1 (C ↘ Spec (.of k))
  apply subsingleton_cohomology_one_and_finite_and_projective_cohomology_zero_of_curve_baseChange
    _ hX
  intro p hp
  rw [L.eulerDegree_residueFiber_tensorProduct_pullback_tensorPow hX]
  exact hL p hp

/-- For a degree-zero family from a smooth proper geometrically connected curve over a
Noetherian affine base,
the twist by a degree-one bundle to the power `2g + 1` has finite projective
zeroth cohomology of constant rank `g + 2`, with vanishing first cohomology.
The degree-zero condition is imposed on the closed fibres. -/
theorem
    subsingleton_cohomology_one_and_rankAtStalk_cohomology_zero_twist_eq_of_eulerDegree_eq_zero
    (L : InvertibleSheaf X)
    (hX : IsPullback g (X ↘ Spec (.of R)) (C ↘ Spec (.of k)) (Spec.algebraMap k R))
    (A : InvertibleSheaf C) (hA : A.eulerDegree k = 1)
    (hL : ∀ p : PrimeSpectrum R, p.asIdeal.IsMaximal →
      (L.residueFiber p).eulerDegree p.asIdeal.ResidueField = 0) :
    let gC := finrank k (Cohomology (trivial C).obj 1)
    let M := L.tensorProduct ((pullback g).obj (TauCeti.tensorPow A (2 * gC + 1)))
    Subsingleton (Cohomology M.obj 1) ∧ Module.Finite R (Cohomology M.obj 0) ∧
      Module.Projective R (Cohomology M.obj 0) ∧
        ∀ p : PrimeSpectrum R, rankAtStalk (Cohomology M.obj 0) p = gC + 2 := by
  dsimp only
  let gC := finrank k (Cohomology (trivial C).obj 1)
  let n := 2 * gC + 1
  let M := L.tensorProduct ((pullback g).obj (TauCeti.tensorPow A n))
  have := SmoothOfRelativeDimension.smooth 1 (C ↘ Spec (.of k))
  have hM (p : PrimeSpectrum R) (hp : p.asIdeal.IsMaximal) :
      (M.residueFiber p).eulerDegree p.asIdeal.ResidueField = (n : ℤ) := by
    simp only [M, L.eulerDegree_residueFiber_tensorProduct_pullback_tensorPow hX, hL p hp, hA,
      mul_one, zero_add]
  have hn : 2 * (gC : ℤ) - 2 < (n : ℤ) := by dsimp only [n]; omega
  obtain ⟨hv, hf, hp⟩ :=
    L.subsingleton_cohomology_one_and_finite_and_projective_cohomology_zero_twist hX A n
    (fun p hp ↦ by simpa only [hL p hp, hA, mul_one, zero_add] using hn)
  refine ⟨hv, hf, hp, fun p ↦ ?_⟩
  have hr := M.rankAtStalk_cohomology_zero_eq_of_forall_eulerDegree_residueFiber_eq hX hn hM p
  -- Express the rank in terms of the same named twist as the closed-fibre formula.
  suffices rankAtStalk (Cohomology M.obj 0) p = gC + 2 from this
  dsimp only [n] at hr
  omega

end

end TauCeti.AlgebraicGeometry.InvertibleSheaf
