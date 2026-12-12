/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import TauCeti.AlgebraicGeometry.Cohomology.Fiber.EulerCharacteristic
public import TauCeti.AlgebraicGeometry.LineBundle.Degree
public import TauCeti.AlgebraicGeometry.LineBundle.Functoriality
public import TauCeti.AlgebraicGeometry.Modules.BaseStalk
import TauCeti.AlgebraicGeometry.Cohomology.Proper.Basic
import TauCeti.AlgebraicGeometry.Curves.Cohomology.Disconnected.Basic
import TauCeti.AlgebraicGeometry.LineBundle.EulerCharacteristic
import TauCeti.AlgebraicGeometry.LineBundle.Stalk
import TauCeti.AlgebraicGeometry.Modules.FinitePresentation.Instances
import TauCeti.AlgebraicGeometry.Morphisms.Flat.BaseStalk
import TauCeti.AlgebraicGeometry.Morphisms.Separated

/-!
# Local constancy of the degree in a family of curves

Let `R` be a Noetherian ring and `X` a proper smooth scheme of relative dimension one over
`Spec R`, a family of curves. For a prime `p` of `R`, write `X_p = X ×_R κ(p)` for the fibre and
`L_p` for the pullback to it of a line bundle `L` on `X`. Then the degree
`p ↦ deg_{κ(p)} L_p = χ(X_p, L_p) - χ(X_p, 𝒪_{X_p})` is a locally constant function on `Spec R`
(`TauCeti.AlgebraicGeometry.LineBundleClass.isLocallyConstant_eulerDegree_fiber`).

Both `L` and `𝒪_X` are flat over `R`, since `X` is, and they have finitely generated cohomology
because `X` is proper. Their restrictions to the fibres, which are curves, have no cohomology in
degrees at least two, so the fibrewise Euler characteristics are locally constant
(`TauCeti.AlgebraicGeometry.isLocallyConstant_eulerCharBelow_fiber`), and so is their difference.
The fibres need not be connected or have rational points.

This is the Noetherian case of the local constancy of the degree on the fibres of a family of
curves over an arbitrary base, through which the relative Picard functor splits into pieces of
fixed degree.

## References

* S. Kleiman, *The Picard scheme*, arXiv:math/0504020, proof of Theorem 4.8.
* D. Mumford, *Abelian Varieties*, §5, Corollary (b).
* [The Stacks Project, Lemma 0B9T](https://stacks.math.columbia.edu/tag/0B9T).
-/

public section

open CategoryTheory AlgebraicGeometry Limits

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {R : Type u} [CommRing R] [IsNoetherianRing R] {X : Scheme.{u}} [X.Over (Spec (.of R))]
  [IsProper (X ↘ Spec (.of R))] [SmoothOfRelativeDimension 1 (X ↘ Spec (.of R))]

/-- The Euler characteristic of a finitely presented quasi-coherent module with base-flat
stalks is locally constant on the residue fibres of a proper smooth curve over a Noetherian
affine base. These fibres have cohomology only in degrees zero and one. -/
theorem isLocallyConstant_eulerCharBelow_two_fiber_of_smoothOfRelativeDimension_one
    (M : X.Modules) [M.IsFinitePresentation]
    (hM : ∀ x, Module.Flat R (M.presheaf.stalk x)) :
    IsLocallyConstant fun p : PrimeSpectrum R ↦
      let ξ := Spec.map (CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField))
      Scheme.Modules.eulerCharBelow p.asIdeal.ResidueField (Limits.pullback (X ↘ Spec (.of R)) ξ)
        ((Scheme.Modules.pullback (pullback.fst (X ↘ Spec (.of R)) ξ)).obj M) 2 := by
  let f := X ↘ Spec (.of R)
  let : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  let : X.IsSeparated := Scheme.IsSeparated.of_isSeparated f
  refine TauCeti.AlgebraicGeometry.isLocallyConstant_eulerCharBelow_fiber M hM
    (Scheme.Modules.finite_cohomology_of_isProper R M) 2 ?_
  intro p n hn
  let ξ := Spec.map (CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField))
  have : IsProper (Limits.pullback f ξ ↘ Spec (.of p.asIdeal.ResidueField)) :=
    inferInstanceAs (IsProper (pullback.snd f ξ))
  have : SmoothOfRelativeDimension 1 (Limits.pullback f ξ ↘ Spec (.of p.asIdeal.ResidueField)) :=
    inferInstanceAs (SmoothOfRelativeDimension 1 (pullback.snd f ξ))
  exact Scheme.Modules.subsingleton_cohomology_of_two_le_of_smooth
    p.asIdeal.ResidueField _ n hn

end AlgebraicGeometry.Scheme.Modules

namespace TauCeti.AlgebraicGeometry.LineBundleClass

variable {R : Type u} [CommRing R] [IsNoetherianRing R] {X : Scheme.{u}} [X.Over (Spec (.of R))]
  [IsProper (X ↘ Spec (.of R))] [SmoothOfRelativeDimension 1 (X ↘ Spec (.of R))]

/-- **The degree is locally constant in a family of curves.** For a proper smooth curve `X` over
a Noetherian ring `R` and a line-bundle class `a` on `X`, the degree of the restriction of `a` to
the fibre `X ×_R κ(p)` is a locally constant function of `p ∈ Spec R`. -/
theorem isLocallyConstant_eulerDegree_fiber (a : LineBundleClass X) :
    IsLocallyConstant fun p : PrimeSpectrum R ↦ eulerDegree p.asIdeal.ResidueField
      (pullback (Limits.pullback.fst (X ↘ Spec (.of R))
        (Spec.map (CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField)))) a) := by
  -- A line bundle on `X` is flat over `R` and has finitely generated cohomology, and its
  -- restrictions to the fibres, which are curves, have no cohomology in degrees `≥ 2`.
  have key (b : LineBundleClass X) : IsLocallyConstant fun p : PrimeSpectrum R ↦
      eulerCharBelow p.asIdeal.ResidueField (pullback (Limits.pullback.fst (X ↘ Spec (.of R))
        (Spec.map (CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField)))) b) 2 := by
    obtain ⟨L, rfl⟩ := mk_surjective b
    simp only [pullback_mk, eulerCharBelow_mk, InvertibleSheaf.pullback_obj_obj]
    have := SmoothOfRelativeDimension.smooth 1 (X ↘ Spec (.of R))
    exact L.obj.isLocallyConstant_eulerCharBelow_two_fiber_of_smoothOfRelativeDimension_one
      (fun x ↦ L.obj.flat_stalk_over_base R x)
  simpa only [eulerDegree_eq_eulerCharBelow_sub, pullback_one, Pi.sub_def] using
    (key a).sub (key 1)

end TauCeti.AlgebraicGeometry.LineBundleClass
