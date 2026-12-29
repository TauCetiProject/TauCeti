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
import TauCeti.AlgebraicGeometry.LineBundle.BaseChange
import TauCeti.AlgebraicGeometry.LineBundle.Stalk
import TauCeti.AlgebraicGeometry.Modules.BaseStalk

/-!
# Local constancy of the degree in a family of curves

Let `f : X ⟶ S` be a proper flat morphism of relative dimension at most one to a locally
Noetherian scheme, a family of curves. For a point `s` of `S`, write `X_s` for the fibre over the
residue field `κ(s)` and `L_s` for the pullback to it of a line bundle `L` on `X`. Then the degree
`s ↦ deg_{κ(s)} L_s = χ(X_s, L_s) - χ(X_s, 𝒪_{X_s})` is a locally constant function on `S`
(`TauCeti.AlgebraicGeometry.InvertibleSheaf.isLocallyConstant_eulerDegree_fiber`). In particular,
for a proper flat scheme `X` of relative dimension at most one over a Noetherian ring `R`, such as
a proper smooth curve, the degree of a line-bundle class on the fibres `X ×_R κ(p)` is locally
constant on `Spec R`
(`TauCeti.AlgebraicGeometry.LineBundleClass.isLocallyConstant_eulerDegree_fiber`).

Both `L` and `𝒪_X` are flat over `S`, since `X` is, and they have finitely generated cohomology
because `f` is proper. Their restrictions to the fibres, which are curves, have no cohomology in
degrees at least two, so the fibrewise Euler characteristics and their difference are locally
constant.
The fibres need not be smooth, connected or reduced, or have rational points.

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

namespace TauCeti.AlgebraicGeometry.LineBundleClass

variable {R : Type u} [CommRing R] [IsNoetherianRing R] {X : Scheme.{u}} [X.Over (Spec (.of R))]
  [IsProper (X ↘ Spec (.of R))] [Flat (X ↘ Spec (.of R))] [RelativeDimensionLE 1 (X ↘ Spec (.of R))]

/-- **The degree is locally constant in a family of curves.** For a proper flat scheme `X` of
relative dimension at most one over a Noetherian ring `R` and a line-bundle class `a` on `X`, the
degree of the restriction of `a` to the fibre `X ×_R κ(p)` is a locally constant function of
`p ∈ Spec R`. -/
theorem isLocallyConstant_eulerDegree_fiber (a : LineBundleClass X) :
    IsLocallyConstant fun p : PrimeSpectrum R ↦ eulerDegree p.asIdeal.ResidueField
      (pullback (Limits.pullback.fst (X ↘ Spec (.of R))
        (Spec.map (CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField)))) a) := by
  obtain ⟨L, rfl⟩ := mk_surjective a
  -- The fibre `X ×_R κ(p)` is the scheme-theoretic fibre over the point `p` of `Spec R`.
  have h (p : PrimeSpectrum R) : eulerDegree p.asIdeal.ResidueField
      (pullback (Limits.pullback.fst (X ↘ Spec (.of R))
        (Spec.map (CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField)))) (mk L)) =
      (L.residueFiber p).eulerDegree p.asIdeal.ResidueField := by
    rw [pullback_mk, eulerDegree_mk, InvertibleSheaf.residueFiber_def]
  simp only [h, ← L.eulerDegree_fiber_eq_eulerDegree_residueFiber]
  exact InvertibleSheaf.isLocallyConstant_eulerDegree_fiber (X ↘ Spec (.of R)) L

end TauCeti.AlgebraicGeometry.LineBundleClass
