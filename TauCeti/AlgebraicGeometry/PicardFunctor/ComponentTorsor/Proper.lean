/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.PicardFunctor.ComponentTorsor.Basic
public import TauCeti.AlgebraicGeometry.PicardFunctor.PicZero.Curve

/-!
# Properness of the Picard components of a curve over a field

Let `X` be a smooth proper geometrically connected curve over a field `k`, possibly without a
rational point, whose degree-zero Picard sheaf `Pic⁰_{X/k}` is represented by a scheme locally of
finite type over `k`. Then every degree component `Picᵈ_{X/k}` that is representable is proper
over `k` (`isProper_picardComponent_of_field`).

Two inputs combine. First, `Pic⁰_{X/k}` itself is proper: it is universally closed, because
after base change along `X ⟶ Spec k` the curve acquires the diagonal section and the Abel–Jacobi
map from a power of the curve covers it, and separated, because it is a group scheme over a
field (`isProper_picZero_of_field`). Second, `Picᵈ_{X/k}` is a `Pic⁰_{X/k}`-torsor for the fppf
topology (`isTorsor_picardComponent`), so it inherits properness by fppf descent
(`isProper_picardComponent`). Neither step needs a `k`-point of `X` or of `Picᵈ_{X/k}`.

## Main declarations

* `TauCeti.AlgebraicGeometry.isProper_picardComponent_of_field`: `Picᵈ_{X/k}` is proper over `k`.

## References

* The Stacks Project, *Picard schemes of curves*,
  [Tag 0BA0](https://stacks.math.columbia.edu/tag/0BA0).
* B. Poonen, M. Stoll, *The Cassels–Tate pairing on polarized abelian varieties*, Ann. of Math.
  150 (1999), Section 2, for the torsors `Picᵈ_{X/k}` under `Pic⁰_{X/k}`.
-/

public section

open CategoryTheory

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry

universe u

variable (k : Type u) [Field k] (X : Scheme.{u}) [X.Over (Spec (.of k))]
  [IsProper (X ↘ Spec (.of k))] [SmoothOfRelativeDimension 1 (X ↘ Spec (.of k))]
  [GeometricallyConnected (X ↘ Spec (.of k))]

/-- **The Picard components of a curve over a field are proper.** Let `X` be a smooth proper
geometrically connected curve over a field `k`, possibly without a rational point, whose
degree-zero Picard component `Pic⁰_{X/k}` is represented by a scheme locally of finite type over
`k`. Then for every `d`, a representing scheme `picardComponent (X ↘ Spec k) d` of the degree-`d`
component `Picᵈ_{X/k}` is proper over `k`. -/
theorem isProper_picardComponent_of_field (d : ℤ)
    [HasPicardComponent (X ↘ Spec (.of k)) 0] [HasPicardComponent (X ↘ Spec (.of k)) d]
    [LocallyOfFiniteType (picardComponent (X ↘ Spec (.of k)) 0).hom] :
    IsProper (picardComponent (X ↘ Spec (.of k)) d).hom :=
  have := isProper_picZero_of_field k (picardComponentZeroRepresentableBy (X ↘ Spec (.of k)))
  isProper_picardComponent _ d

end TauCeti.AlgebraicGeometry
