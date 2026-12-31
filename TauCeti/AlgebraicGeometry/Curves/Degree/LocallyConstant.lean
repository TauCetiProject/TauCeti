/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import TauCeti.AlgebraicGeometry.LineBundle.Degree
public import TauCeti.AlgebraicGeometry.LineBundle.Functoriality
public import TauCeti.AlgebraicGeometry.Morphisms.RelativeDimension
import TauCeti.AlgebraicGeometry.Curves.Cohomology.Fiber.EulerCharacteristic
import TauCeti.AlgebraicGeometry.Fibers.ResidueField
import TauCeti.AlgebraicGeometry.LineBundle.BaseChange
import TauCeti.AlgebraicGeometry.LineBundle.Stalk

/-!
# Local constancy of the degree in a family of curves

Let `R` be a Noetherian ring and `X` a proper flat scheme of relative dimension at most one over
`Spec R`, for instance a family of curves. For a prime `p` of `R`, write `X_p = X ×_R κ(p)` for the
fibre and `L_p` for the pullback to it of a line bundle `L` on `X`. Then the degree
`p ↦ deg_{κ(p)} L_p = χ(X_p, L_p) - χ(X_p, 𝒪_{X_p})` is a locally constant function on `Spec R`
(`TauCeti.AlgebraicGeometry.LineBundleClass.isLocallyConstant_eulerDegree_fiber`). If `Spec R` is
connected, for instance if `R` is a domain, a line bundle has the same degree on any two fibres of
`X` over points of `Spec R` with values in fields
(`TauCeti.AlgebraicGeometry.LineBundleClass.eulerDegree_pullback_eq_of_isPullback`).

Both `L` and `𝒪_X` are flat over `R`, since `X` is, and they have finitely generated cohomology
because `X` is proper. Their restrictions to the fibres, of dimension at most one, have no
cohomology in degrees at least two, so the fibrewise Euler characteristics and their difference are
locally constant.
The fibres may be singular, reducible or nonreduced; they need not be connected or have rational
points.

This is the Noetherian case of the local constancy of the degree on the fibres of a family of
curves over an arbitrary base, through which the relative Picard functor of a smooth family splits
into pieces of fixed degree.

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
  [IsProper (X ↘ Spec (.of R))] [Flat (X ↘ Spec (.of R))]
  [RelativeDimensionLE 1 (X ↘ Spec (.of R))]

/-- **The degree is locally constant in a family of curves.** For a proper flat scheme `X` of
relative dimension at most one over a Noetherian ring `R` and a line-bundle class `a` on `X`, the
degree of the restriction of `a` to the fibre `X ×_R κ(p)` is a locally constant function of
`p ∈ Spec R`. -/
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
    exact L.obj.isLocallyConstant_eulerCharBelow_two_fiber_of_relativeDimensionLE_one
      (fun x ↦ L.obj.flat_stalk_over_base R x)
  simpa only [eulerDegree_eq_eulerCharBelow_sub, pullback_one, Pi.sub_def] using
    (key a).sub (key 1)

omit [IsNoetherianRing R] [IsProper (X ↘ Spec (.of R))] [Flat (X ↘ Spec (.of R))]
  [RelativeDimensionLE 1 (X ↘ Spec (.of R))] in
/-- The degree on the fibre over a point of `Spec R` with values in a field `K` is the degree on
the residue fibre over the image of that point. -/
private theorem eulerDegree_pullback_eq_residueFiber [QuasiCompact (X ↘ Spec (.of R))]
    [QuasiSeparated (X ↘ Spec (.of R))] (a : LineBundleClass X) {K : Type u} [Field K]
    {Y : Scheme.{u}} [Y.Over (Spec (.of K))] {g : Y ⟶ X} {x : Spec (.of K) ⟶ Spec (.of R)}
    (H : IsPullback g (Y ↘ Spec (.of K)) (X ↘ Spec (.of R)) x) :
    ∃ p : PrimeSpectrum R, eulerDegree K (pullback g a) = eulerDegree p.asIdeal.ResidueField
      (pullback (Limits.pullback.fst (X ↘ Spec (.of R))
        (Spec.map (CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField)))) a) := by
  let f := X ↘ Spec (.of R)
  obtain ⟨l, hl, Hl⟩ := H.exists_isPullback_fiberToSpecResidueField
  let s := x (IsLocalRing.closedPoint K)
  let := f.fiberOverSpecResidueField s
  let : Algebra ((Spec (.of R)).residueField s) K :=
    ((Spec (.of R)).descResidueField (Scheme.stalkClosedPointTo x)).hom.toAlgebra
  refine ⟨s, ?_⟩
  obtain ⟨L, rfl⟩ := mk_surjective a
  have h := L.eulerDegree_fiber_eq_eulerDegree_residueFiber (R := R) s
  rw [InvertibleSheaf.residueFiber_def (R := R) L s] at h
  have : QuasiCompact (f.fiberToSpecResidueField s) :=
    inferInstanceAs (QuasiCompact (pullback.snd f _))
  have : CompactSpace (f.fiber s) :=
    QuasiCompact.compactSpace_of_compactSpace (f.fiberToSpecResidueField s)
  have : QuasiSeparated (f.fiberToSpecResidueField s) :=
    inferInstanceAs (QuasiSeparated (pullback.snd f _))
  have : QuasiSeparatedSpace (f.fiber s) :=
    quasiSeparatedSpace_of_quasiSeparated (f.fiberToSpecResidueField s)
  rw [← hl, ← pullback_comp, eulerDegree_pullback (k := (Spec (.of R)).residueField s) Hl]
  simpa only [pullback_mk, eulerDegree_mk] using h

/-- **The degree is constant in a family of curves over a connected base.** Let `X` be a proper flat
scheme of relative dimension at most one over a Noetherian ring `R` with connected spectrum, for
instance a domain. A line-bundle class on `X` has the same degree on the fibres `Y` and `Y'` of `X`
over any two points of `Spec R` with values in fields `K` and `K'`. -/
theorem eulerDegree_pullback_eq_of_isPullback [PreconnectedSpace (PrimeSpectrum R)]
    (a : LineBundleClass X) {K K' : Type u} [Field K] [Field K'] {Y Y' : Scheme.{u}}
    [Y.Over (Spec (.of K))] [Y'.Over (Spec (.of K'))] {g : Y ⟶ X} {g' : Y' ⟶ X}
    {x : Spec (.of K) ⟶ Spec (.of R)} {x' : Spec (.of K') ⟶ Spec (.of R)}
    (H : IsPullback g (Y ↘ Spec (.of K)) (X ↘ Spec (.of R)) x)
    (H' : IsPullback g' (Y' ↘ Spec (.of K')) (X ↘ Spec (.of R)) x') :
    eulerDegree K (pullback g a) = eulerDegree K' (pullback g' a) := by
  obtain ⟨p, hp⟩ := a.eulerDegree_pullback_eq_residueFiber H
  obtain ⟨q, hq⟩ := a.eulerDegree_pullback_eq_residueFiber H'
  rw [hp, hq]
  exact a.isLocallyConstant_eulerDegree_fiber.apply_eq_of_preconnectedSpace p q

end TauCeti.AlgebraicGeometry.LineBundleClass
