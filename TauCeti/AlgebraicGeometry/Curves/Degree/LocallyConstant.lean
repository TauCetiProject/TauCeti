/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Fiber
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Noetherian
public import TauCeti.AlgebraicGeometry.LineBundle.Degree
public import TauCeti.AlgebraicGeometry.LineBundle.Functoriality
public import TauCeti.AlgebraicGeometry.Morphisms.RelativeDimension
import TauCeti.AlgebraicGeometry.LineBundle.BaseChange
import TauCeti.AlgebraicGeometry.VectorBundle.FiberDegree

/-!
# Local constancy of the degree in a family of curves

Let `S` be a locally Noetherian scheme and `f : X ⟶ S` a proper flat morphism of relative dimension
at most one, for instance a family of curves. For a point `s` of `S`, write `X_s` for the fibre and
`L_s` for the restriction to it of a line bundle `L` on `X`. Then the degree
`s ↦ deg_{κ(s)} L_s = χ(X_s, L_s) - χ(X_s, 𝒪_{X_s})` is a locally constant function on `S`
(`TauCeti.AlgebraicGeometry.LineBundleClass.isLocallyConstant_eulerDegree_pullback_fiberι`). Over
`S = Spec R` the fibre at a prime `p` may be written as `X ×_R κ(p)`
(`TauCeti.AlgebraicGeometry.LineBundleClass.isLocallyConstant_eulerDegree_fiber`). If `S` is
connected, for instance the spectrum of a domain, a line bundle has the same degree on any two
fibres of `f` over points of `S` with values in fields
(`TauCeti.AlgebraicGeometry.LineBundleClass.eulerDegree_pullback_eq_of_isPullback`).

This is the rank one case of the local constancy of the fibre degree of a vector bundle
(`TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank.isLocallyConstant_fiberDegree`).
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

open CategoryTheory AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry.LineBundleClass

/-- **The degree is locally constant in a family of curves.** Let `f : X ⟶ S` be a proper flat
morphism of relative dimension at most one to a locally Noetherian scheme. For a line-bundle class
`a` on `X`, the degree of the restriction of `a` to the fibre of `f` over `s` is a locally constant
function of `s ∈ S`. -/
theorem isLocallyConstant_eulerDegree_pullback_fiberι {X S : Scheme.{u}} (f : X ⟶ S)
    [IsLocallyNoetherian S] [IsProper f] [Flat f] [RelativeDimensionLE 1 f]
    (a : LineBundleClass X) :
    IsLocallyConstant fun s : S ↦
      letI := f.fiberOverSpecResidueField s
      eulerDegree (S.residueField s) (pullback (f.fiberι s) a) := by
  obtain ⟨L, rfl⟩ := mk_surjective a
  convert FiniteLocallyFreeSheaf.FixedRank.isLocallyConstant_fiberDegree f
    ((InvertibleSheaf.toFixedRankOne X).obj L) using 1
  funext s
  let := f.fiberOverSpecResidueField s
  rw [pullback_mk, eulerDegree_mk, InvertibleSheaf.eulerDegree_def,
    FiniteLocallyFreeSheaf.FixedRank.fiberDegree_def,
    FiniteLocallyFreeSheaf.FixedRank.vectorBundleDegree_def,
    FiniteLocallyFreeSheaf.FixedRank.pullback_obj_obj, FiniteLocallyFreeSheaf.pullback_obj_obj,
    InvertibleSheaf.toFixedRankOne_obj_obj, ObjectProperty.ιOfLE_obj_obj,
    InvertibleSheaf.pullback_obj_obj, Nat.cast_one, one_mul]

/-- **The degree is locally constant in a family of curves over an affine base.** For a proper flat
scheme `X` of relative dimension at most one over a Noetherian ring `R` and a line-bundle class `a`
on `X`, the degree of the restriction of `a` to the fibre `X ×_R κ(p)` is a locally constant
function of `p ∈ Spec R`. -/
theorem isLocallyConstant_eulerDegree_fiber {R : Type u} [CommRing R] [IsNoetherianRing R]
    {X : Scheme.{u}} [X.Over (Spec (.of R))] [IsProper (X ↘ Spec (.of R))]
    [Flat (X ↘ Spec (.of R))] [RelativeDimensionLE 1 (X ↘ Spec (.of R))] (a : LineBundleClass X) :
    IsLocallyConstant fun p : PrimeSpectrum R ↦ eulerDegree p.asIdeal.ResidueField
      (pullback (Limits.pullback.fst (X ↘ Spec (.of R))
        (Spec.map (CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField)))) a) := by
  -- The points of `Spec (.of R)` are by definition the primes of `R`, with the same topology.
  have h : IsLocallyConstant fun p : PrimeSpectrum R ↦ _ :=
    isLocallyConstant_eulerDegree_pullback_fiberι (X ↘ Spec (.of R)) a
  convert h using 1
  funext p
  obtain ⟨L, rfl⟩ := mk_surjective a
  have h := L.eulerDegree_fiber_eq_eulerDegree_residueFiber (R := R) p
  rw [InvertibleSheaf.residueFiber_def (R := R) L p] at h
  simpa only [pullback_mk, eulerDegree_mk] using h.symm

/-- **The degree is constant in a family of curves over a connected base.** Let `f : X ⟶ S` be a
proper flat morphism of relative dimension at most one to a connected locally Noetherian scheme, for
instance the spectrum of a Noetherian domain. A line-bundle class on `X` has the same degree on the
fibres `Y` and `Y'` of `f` over any two points of `S` with values in fields `K` and `K'`. -/
theorem eulerDegree_pullback_eq_of_isPullback {X S : Scheme.{u}} {f : X ⟶ S}
    [IsLocallyNoetherian S] [PreconnectedSpace S] [IsProper f] [Flat f] [RelativeDimensionLE 1 f]
    (a : LineBundleClass X) {K K' : Type u} [Field K] [Field K'] {Y Y' : Scheme.{u}}
    [Y.Over (Spec (.of K))] [Y'.Over (Spec (.of K'))] {g : Y ⟶ X} {g' : Y' ⟶ X}
    {x : Spec (.of K) ⟶ S} {x' : Spec (.of K') ⟶ S}
    (H : IsPullback g (Y ↘ Spec (.of K)) f x) (H' : IsPullback g' (Y' ↘ Spec (.of K')) f x') :
    eulerDegree K (pullback g a) = eulerDegree K' (pullback g' a) := by
  have (s : S) : QuasiSeparatedSpace (f.fiber s) :=
    have : QuasiSeparated (f.fiberToSpecResidueField s) :=
      inferInstanceAs (QuasiSeparated (Limits.pullback.snd f (S.fromSpecResidueField s)))
    quasiSeparatedSpace_of_quasiSeparated (f.fiberToSpecResidueField s)
  rw [H.eulerDegree_pullback_eq_eulerDegree_pullback_fiberι rfl,
    H'.eulerDegree_pullback_eq_eulerDegree_pullback_fiberι rfl]
  exact (isLocallyConstant_eulerDegree_pullback_fiberι f a).apply_eq_of_preconnectedSpace _ _

end TauCeti.AlgebraicGeometry.LineBundleClass
