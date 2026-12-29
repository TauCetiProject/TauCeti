/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import TauCeti.AlgebraicGeometry.LineBundle.Degree
public import TauCeti.AlgebraicGeometry.LineBundle.Functoriality
public import TauCeti.AlgebraicGeometry.Morphisms.RelativeDimension
import TauCeti.AlgebraicGeometry.Cohomology.Fiber.DimensionOne
import TauCeti.AlgebraicGeometry.Cohomology.Fiber.Semicontinuity
import TauCeti.AlgebraicGeometry.Curves.Cohomology.Fiber.EulerCharacteristic
import TauCeti.AlgebraicGeometry.LineBundle.Stalk
import TauCeti.AlgebraicGeometry.Modules.BaseStalk

/-!
# Local constancy of the degree in a family of curves

Let `R` be a Noetherian ring and `X` a proper smooth scheme of relative dimension one over
`Spec R`, a family of curves. For a prime `p` of `R`, write `X_p = X ×_R κ(p)` for the fibre and
`L_p` for the pullback to it of a line bundle `L` on `X`. Then the degree
`p ↦ deg_{κ(p)} L_p = χ(X_p, L_p) - χ(X_p, 𝒪_{X_p})` is a locally constant function on `Spec R`
(`TauCeti.AlgebraicGeometry.LineBundleClass.isLocallyConstant_eulerDegree_fiber`). More
generally, for a proper flat morphism `f : X ⟶ S` of relative dimension at most one to a locally
Noetherian scheme and a line bundle `L` on `X`, the degree `s ↦ deg_{κ(s)} L_s` on the fibres
`f.fiber s` is locally constant on `S`
(`TauCeti.AlgebraicGeometry.InvertibleSheaf.isLocallyConstant_eulerDegree_fiber`).

Both `L` and `𝒪_X` are flat over `R`, since `X` is, and they have finitely generated cohomology
because `X` is proper. Their restrictions to the fibres, which are curves, have no cohomology in
degrees at least two, so the fibrewise Euler characteristics and their difference are locally
constant.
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

namespace TauCeti.AlgebraicGeometry.InvertibleSheaf

open Scheme.Modules

variable {X S : Scheme.{u}} (f : X ⟶ S) [IsProper f] [Flat f] [RelativeDimensionLE 1 f]
  [IsLocallyNoetherian S]

/-- **The degree on the fibres of a family of curves is locally constant.** For a proper flat
morphism `f : X ⟶ S` of relative dimension at most one to a locally Noetherian scheme and a line
bundle `L` on `X`, the degree of the pullback of `L` to the fibre `f.fiber s` over the residue
field of `s` is a locally constant function of `s ∈ S`. The fibres need not be smooth, connected
or reduced. -/
theorem isLocallyConstant_eulerDegree_fiber (L : InvertibleSheaf X) :
    IsLocallyConstant fun s : S ↦
      letI := f.fiberOverSpecResidueField s
      ((pullback (f.fiberι s)).obj L).eulerDegree (S.residueField s) := by
  -- The fibres are curves, so the coefficient cohomology vanishes in degrees `≥ 2`.
  have key (M : InvertibleSheaf X) := f.isLocallyConstant_eulerCharBelow_fiber M.obj
    (fun x ↦ M.obj.flat_stalk_over_target f x) 2 fun s m hm ↦
      f.subsingleton_cohomology_fiber_of_two_le_of_relativeDimensionLE_one s _ m hm
  convert (key L).sub (key (trivial X)) using 2 with s
  let := f.fiberOverSpecResidueField s
  rw [eulerDegree_def, pullback_obj_obj,
    eulerCharBelow_congr _ (pullbackTrivialObjIso (f.fiberι s)).symm, Pi.sub_apply]

end TauCeti.AlgebraicGeometry.InvertibleSheaf
