/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Unipotent.Comodule
public import TauCeti.AlgebraicGeometry.AffineGroupScheme.Comodule.Orbit
import TauCeti.Algebra.AlgebraicGroup.Unipotent.Orbit

/-!
# Orbits of unipotent groups on affine schemes are closed

Let a unipotent affine group scheme `G = Spec H` over a field `k` act on an affine scheme
`X = Spec A`. The **Kostant–Rosenlicht theorem** says that the orbit of every rational point of `X`
is closed. Here `k` is any field, `G` need not be smooth or connected, and neither `G` nor `X` needs
to be of finite type or reduced.

## Main results

* `TauCeti.unipotentCommHopfAlgProperty.hasClosedOrbit`: the orbit of a rational point of an affine
  scheme under a unipotent affine group scheme is closed.

## References

* J. S. Milne, *Algebraic Groups* (2017), Theorem 17.64, p. 374, for a unipotent group variety and
  an affine scheme of finite type over an algebraically closed field. The proof here is different,
  see `TauCeti.Algebra.AlgebraicGroup.Unipotent.Orbit`.
-/

public section

namespace TauCeti.unipotentCommHopfAlgProperty

open ComoduleAlgebra

universe u

/-- **Kostant–Rosenlicht theorem**: let a unipotent affine group scheme `G = Spec H` over a field
`k` act on an affine scheme `X = Spec A`. Then the orbit of every rational point `q : A → k` of `X`
is closed. -/
theorem hasClosedOrbit {k H A : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing A]
    [Algebra k A] [ComoduleAlgebra k H A]
    (hH : unipotentCommHopfAlgProperty k (CommHopfAlgCat.of k H)) (q : A →ₐ[k] k) :
    HasClosedOrbit H q := by
  rw [hasClosedOrbit_iff_isClosed_range_comap_orbitAlgHom, hH.range_comap_orbitAlgHom]
  exact PrimeSpectrum.isClosed_zeroLocus _

end TauCeti.unipotentCommHopfAlgProperty
