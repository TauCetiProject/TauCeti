/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.OrderOfVanishing.Basic
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Rational
public import TauCeti.AlgebraicGeometry.Modules.Differentials.SimplePole.Basic
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import TauCeti.AlgebraicGeometry.Modules.Differentials.SimplePole.Unique
import TauCeti.RingTheory.Kaehler.LocalRing

/-!
# The rational form of a differential with a simple pole

Let `X` be an integral, locally Noetherian scheme over a field `K`, and `y` a point such that
`𝒪_{X,y}` is essentially of finite type and `κ(y)` is separable over `K`; the first holds at every
point when `X` is locally of finite type over `K`, for instance a curve. A differential `ω` on a
nonempty open subset of `X`, with at most a simple pole at `y`, is `(a / f) df` in `Ω[K(X)⁄K]`, for
a rational function `f` of order `1` at `y` and a germ `a` at `y` whose value is the residue of `ω`.
Moreover `K(X)` is separable over `K(f)`.

## Main results

* `HasAtMostSimplePoleWithResidue.exists_rationalDifferential_eq`: the statement above.

## References

* J.-P. Serre, *Algebraic Groups and Class Fields*, Chapter II, for residues of
  differentials on curves in terms of a local coordinate, over an algebraically closed field.
-/

public section

open AlgebraicGeometry IsLocalRing

namespace TauCeti.AlgebraicGeometry

universe u

/-- Let `X` be an integral, locally Noetherian scheme over a field `K`, and `y` a point such that
`𝒪_{X,y}` is essentially of finite type and `κ(y)` is separable over `K`. If a differential `ω` on a
nonempty open subset `W` has at most a simple pole at `y`, with residue `c`, then `ω = (a / f) df`
in `Ω[K(X)⁄K]`, for a rational function `f` of order `1` at `y` such that `K(X)` is separable over
`K(f)`, and a germ `a` at `y` with residue `a(y) = c`. -/
theorem HasAtMostSimplePoleWithResidue.exists_rationalDifferential_eq {K : Type u} [Field K]
    {X : Scheme.{u}} [X.Over (Spec (.of K))] [IsIntegral X] [IsLocallyNoetherian X]
    {W : X.Opens} [Nonempty W] {ω : Γ(X.relativeDifferentials K, W)} {y : X}
    [Algebra.EssFiniteType K (X.presheaf.stalk y)] [Algebra.IsSeparable K (X.residueField y)]
    {c : X.residueField y} (h : HasAtMostSimplePoleWithResidue K ω y c) :
    ∃ (f : X.functionField) (a : X.presheaf.stalk y), X.ord f y = 1 ∧
      Algebra.IsSeparable (IntermediateField.adjoin K {f}) X.functionField ∧
      rationalDifferential K W ω = (algebraMap (X.presheaf.stalk y) X.functionField a * f⁻¹) •
        KaehlerDifferential.D K X.functionField f ∧
      X.residue y a = c := by
  have hA := h.not_isField_stalk
  obtain ⟨p, a, hp, hreg, hω, hc⟩ := h.exists_smul_rationalDifferential_eq
  let f := algebraMap (X.presheaf.stalk y) X.functionField p
  -- `X.residueField y` is by definition the residue field of the stalk.
  have : Subsingleton Ω[ResidueField (X.presheaf.stalk y)⁄K] :=
    inferInstanceAs (Subsingleton Ω[X.residueField y⁄K])
  -- The function field is a localization of the local ring at `y`.
  have : Algebra.EssFiniteType (X.presheaf.stalk y) X.functionField :=
    .of_isLocalization _ (nonZeroDivisors (X.presheaf.stalk y))
  have : Algebra.EssFiniteType K X.functionField := .comp K (X.presheaf.stalk y) _
  have : Algebra.FormallyUnramified (X.presheaf.stalk y) X.functionField :=
    .of_isLocalization (nonZeroDivisors (X.presheaf.stalk y))
  have : Algebra.EssFiniteType (IntermediateField.adjoin K
      (algebraMap (X.presheaf.stalk y) X.functionField '' {p})) X.functionField := .of_comp K _ _
  have hsep := KaehlerDifferential.isSeparable_adjoin_of_span_eq_maximalIdeal K
    (F := X.functionField) hp
  rw [Set.image_singleton] at hsep
  have hprin : (maximalIdeal (X.presheaf.stalk y)).IsPrincipal := ⟨p, hp.symm⟩
  have : IsDiscreteValuationRing (X.presheaf.stalk y) :=
    ((IsDiscreteValuationRing.TFAE _ hA).out 1 5).mpr hprin
  refine ⟨f, a, Scheme.ord_algebraMap_irreducible
    ((IsDiscreteValuationRing.irreducible_iff_uniformizer p).mpr hp.symm), hsep, ?_, hc⟩
  rw [mul_comm, mul_smul, ← hω, inv_smul_smul₀
    (Scheme.algebraMap_functionField_ne_zero (nonZeroDivisors.ne_zero hreg))]

end TauCeti.AlgebraicGeometry
