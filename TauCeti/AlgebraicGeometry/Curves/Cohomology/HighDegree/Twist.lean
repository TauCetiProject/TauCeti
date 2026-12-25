/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.Curves.Cohomology.HighDegree.Family
public import TauCeti.AlgebraicGeometry.Curves.Degree.Twist

/-!
# High-degree twists of line-bundle families

For a family `L` obtained from a fixed smooth proper geometrically connected curve
over a Noetherian affine base, twisting by the pullback of an integer power `A^⊗n`
gives fibre degree `deg(Lₚ) + n * deg(A)`. If this exceeds `2g - 2` on the closed fibres, first
cohomology vanishes and zeroth cohomology is finite projective.
If `L` has constant closed-fibre degree `d` and `m = d + n * deg(A)` exceeds `2g - 2`,
the zeroth cohomology has rank `m + 1 - g` at every stalk, and its comparison with
every affine base change is bijective.
For a family of degree zero on the closed fibres and a bundle `A` of degree one,
the twist with exponent `2g + 1` has constant section rank `g + 2`.

## References

* S. L. Kleiman, *The Picard scheme*, in *Fundamental Algebraic Geometry: Grothendieck's FGA
  Explained*, §3.10 and the proof of Theorem 4.8.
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

variable [IsNoetherianRing R]

/-- For a family obtained from a smooth proper geometrically connected curve over a
Noetherian affine base, a power twist of closed-fibre degree greater than `2g - 2` has
vanishing first cohomology and finite projective zeroth cohomology. -/
theorem subsingleton_cohomology_one_and_finite_and_projective_cohomology_zero_twist
    (L : InvertibleSheaf X)
    (hX : IsPullback g (X ↘ Spec (.of R)) (C ↘ Spec (.of k)) (Spec.algebraMap k R))
    (A : InvertibleSheaf C) (n : ℤ)
    (hL : ∀ p : PrimeSpectrum R, p.asIdeal.IsMaximal →
      2 * (finrank k (Cohomology (trivial C).obj 1) : ℤ) - 2 <
        (L.residueFiber p).eulerDegree p.asIdeal.ResidueField + n * A.eulerDegree k) :
    let M := L.tensorProduct ((pullback g).obj (A.tensorZPow n))
    Subsingleton (Cohomology M.obj 1) ∧ Module.Finite R (Cohomology M.obj 0) ∧
      Module.Projective R (Cohomology M.obj 0) := by
  dsimp only
  have := SmoothOfRelativeDimension.smooth 1 (C ↘ Spec (.of k))
  apply subsingleton_cohomology_one_and_finite_and_projective_cohomology_zero_of_curve_baseChange
    _ hX
  intro p hp
  rw [L.eulerDegree_residueFiber_tensorProduct_pullback_tensorZPow_of_geometricallyIntegral
    hX A n p]
  exact hL p hp

/-- For a line-bundle family on a smooth proper geometrically connected curve over a
Noetherian affine base with constant closed-fibre degree `d`, the twist by the pullback of
`A^⊗n` has degree `m = d + n * deg(A)`. If `2g - 2 < m`, first
cohomology vanishes, zeroth cohomology is finite projective of rank `m + 1 - g`,
and its comparison with every affine base change is bijective. -/
theorem subsingleton_cohomology_one_and_rankAtStalk_cohomology_zero_twist_eq_of_eulerDegree_eq
    (L : InvertibleSheaf X)
    (hX : IsPullback g (X ↘ Spec (.of R)) (C ↘ Spec (.of k)) (Spec.algebraMap k R))
    {d : ℤ} (hL : ∀ p : PrimeSpectrum R, p.asIdeal.IsMaximal →
      (L.residueFiber p).eulerDegree p.asIdeal.ResidueField = d)
    (A : InvertibleSheaf C) (n : ℤ)
    (hpos : 2 * (finrank k (Cohomology (trivial C).obj 1) : ℤ) - 2 < d + n * A.eulerDegree k) :
    let gC := finrank k (Cohomology (trivial C).obj 1)
    let M := L.tensorProduct ((pullback g).obj (A.tensorZPow n))
    Subsingleton (Cohomology M.obj 1) ∧ Module.Finite R (Cohomology M.obj 0) ∧
      Module.Projective R (Cohomology M.obj 0) ∧
      (∀ p : PrimeSpectrum R, (rankAtStalk (Cohomology M.obj 0) p : ℤ) =
        d + n * A.eulerDegree k + 1 - gC) ∧
      ∀ (B : Type u) [CommRing B] [Algebra R B] (Y : Scheme.{u}) [Y.Over (Spec (.of B))]
        {j : Y ⟶ X} (hj : IsPullback j (Y ↘ Spec (.of B)) (X ↘ Spec (.of R))
          (Spec.algebraMap R B)),
        Function.Bijective (cohomologyBaseChange hj.toCommSq M.obj 0) := by
  dsimp only
  let M := L.tensorProduct ((pullback g).obj (A.tensorZPow n))
  have := SmoothOfRelativeDimension.smooth 1 (C ↘ Spec (.of k))
  have hdeg (p : PrimeSpectrum R) (hp : p.asIdeal.IsMaximal) :
      (M.residueFiber p).eulerDegree p.asIdeal.ResidueField = d + n * A.eulerDegree k := by
    dsimp only [M]
    rw [L.eulerDegree_residueFiber_tensorProduct_pullback_tensorZPow_of_geometricallyIntegral
      hX A n p, hL p hp]
  obtain ⟨hv, hf, hp⟩ :=
    L.subsingleton_cohomology_one_and_finite_and_projective_cohomology_zero_twist
      hX A n (fun p hp ↦ by rw [hL p hp]; exact hpos)
  have hr := M.rankAtStalk_cohomology_zero_eq_of_forall_eulerDegree_residueFiber_eq hX hpos hdeg
  exact ⟨hv, hf, hp, hr, fun B _ _ Y _ j hj ↦
    M.bijective_cohomologyBaseChange_zero_of_curve_baseChange hX hj
      (fun p hp ↦ by rw [hdeg p hp]; exact hpos)⟩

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
  let n : ℕ := 2 * gC + 1
  have hn : 2 * (gC : ℤ) - 2 < 0 + n * A.eulerDegree k := by rw [hA]; dsimp only [n]; omega
  obtain ⟨hv, hf, hp, hr, -⟩ :=
    L.subsingleton_cohomology_one_and_rankAtStalk_cohomology_zero_twist_eq_of_eulerDegree_eq
      hX hL A n hn
  refine ⟨hv, hf, hp, fun p ↦ ?_⟩
  have h := hr p
  rw [tensorZPow_natCast, hA, Int.mul_one, Int.zero_add] at h
  dsimp only [n, gC] at h
  omega

end

end TauCeti.AlgebraicGeometry.InvertibleSheaf
