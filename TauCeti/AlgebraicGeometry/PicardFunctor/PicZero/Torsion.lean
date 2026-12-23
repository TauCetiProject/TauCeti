/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.GroupScheme.Torsion.Basic
public import TauCeti.AlgebraicGeometry.PicardFunctor.ComponentTorsor.Basic
public import TauCeti.AlgebraicGeometry.PicardFunctor.Degree.Representability
public import TauCeti.AlgebraicGeometry.PicardFunctor.PicZero.Curve
import TauCeti.AlgebraicGeometry.Curves.Picard.Smooth
import TauCeti.AlgebraicGeometry.GroupScheme.Torsion.Etale
import TauCeti.AlgebraicGeometry.GroupScheme.Torsion.Finite
import TauCeti.AlgebraicGeometry.PicardFunctor.FinitePresentation

/-!
# Torsion of the degree-zero Picard scheme of a curve

Let `X` be a smooth proper geometrically connected curve over a field `K`. Its degree-zero
Picard component `Pic⁰_{X/K}` is represented by a scheme `picardComponent (X ↘ Spec K) 0`
(`TauCeti.AlgebraicGeometry.hasPicardComponent_of_field`), which is proper and smooth over `K`,
with no rational point of `X` assumed, so for `n` nonzero in `K` its `n`-torsion `Pic⁰_{X/K}[n]`
is finite and étale over `K`.

## Main declarations

In the namespace `AlgebraicGeometry.Scheme`:

* `isFinite_torsion_picardComponent_zero`: for `n` nonzero in `K`, `Pic⁰_{X/K}[n]` is finite
  over `K`.
* `etale_torsion_picardComponent_zero`: for `n` nonzero in `K`, `Pic⁰_{X/K}[n]` is étale
  over `K`.

## References

* J. S. Milne, *Abelian Varieties* (2022), §8, Theorem 8.2.
-/

public section

open CategoryTheory Limits TauCeti TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry.Scheme

universe u

variable {K : Type u} [Field K] (X : Scheme.{u}) [X.Over (Spec (.of K))]
  [IsProper (X ↘ Spec (.of K))] [SmoothOfRelativeDimension 1 (X ↘ Spec (.of K))]
  [GeometricallyConnected (X ↘ Spec (.of K))] {n : ℤ}

/-- **The `n`-torsion of `Pic⁰` is finite.** Let `X` be a smooth proper geometrically connected
curve over `K`. Then for `n` nonzero in `K` the `n`-torsion `Pic⁰_{X/K}[n]` of the scheme
`picardComponent (X ↘ Spec K) 0` representing `Pic⁰_{X/K}` is finite over `K`. -/
theorem isFinite_torsion_picardComponent_zero (hn : (n : K) ≠ 0) :
    IsFinite (GroupScheme.torsion (CommGrp.mk (picardComponent (X ↘ Spec (.of K)) 0)) n).X.hom := by
  have := isProper_picardComponent_of_field (X ↘ Spec (.of K)) 0
  exact GroupScheme.isFinite_torsion_hom_of_isUnit _
    ((CommRingCat.isUnit_intCast_ΓSpec_iff (.of K) n).2 (isUnit_iff_ne_zero.mpr hn))

/-- **The `n`-torsion of `Pic⁰` is étale.** Let `X` be a smooth proper geometrically connected
curve over `K`. Then for `n` nonzero in `K` the `n`-torsion `Pic⁰_{X/K}[n]` of the scheme
`picardComponent (X ↘ Spec K) 0` representing `Pic⁰_{X/K}` is étale over `K`. No rational point of
`X` is assumed. -/
theorem etale_torsion_picardComponent_zero (hn : (n : K) ≠ 0) :
    Etale (GroupScheme.torsion (CommGrp.mk (picardComponent (X ↘ Spec (.of K)) 0)) n).X.hom := by
  have := isProper_picardComponent_of_field (X ↘ Spec (.of K)) 0
  have := smooth_picardComponent_zero_of_geometricallyConnected (X ↘ Spec (.of K))
  exact GroupScheme.etale_torsion_hom_of_intCast_ne_zero _ hn

end AlgebraicGeometry.Scheme
