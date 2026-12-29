/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.GroupScheme.Mumford.ClosedSubgroup
public import TauCeti.AlgebraicGeometry.LineBundle.RelativelyAmple
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
import TauCeti.AlgebraicGeometry.GroupScheme.Mumford.Ample
import TauCeti.AlgebraicGeometry.RationalPoint.Finite.Affine

/-!
# Finiteness of `K(L)` for a relatively ample line bundle

Let `G` be a proper flat group scheme with geometrically integral fibres over a locally Noetherian
scheme `S`, for instance an abelian scheme, and `c` a line-bundle class on `G`. The points `a` of
`G` with `t_a^*c = c` up to classes from the test scheme are the points of a closed subgroup scheme
`K(c)` (`TauCeti.AlgebraicGeometry.LineBundleClass.pairingKernelScheme`). This file proves that
`K(c)` is finite over `S` when `c` is ample relative to `S`
(`TauCeti.GroupScheme.isFinite_pairingKernelScheme_of_isRelativelyAmple`). Over a field this is the
finiteness of `K(L)` for ample `L` in Mumford's §6, which makes the Mumford map `φ_L` of an ample
line bundle on an abelian variety an isogeny onto the dual abelian variety.

The restriction of `c` to `K(c)` is a relatively ample class in the kernel of the Mumford
correspondence of the proper group scheme `K(c)`, and `[-1]^*` inverts such a class up to a class
from the base, so `K(c)` is finite
(`TauCeti.GroupScheme.isFinite_hom_of_isRelativelyAmple_of_mem_pairingKernel`).

A finite scheme has finitely many points above each field-valued point of the base, so for every
field `F` and every point `s : Spec F ⟶ S` the group of points of `K(c)` above `s` is finite
(`TauCeti.GroupScheme.finite_pairingKernel_of_isRelativelyAmple`). For `S` the spectrum of a field
`K` this includes the rational points and the points with values in an algebraic closure of `K`.

## Main results

* `TauCeti.GroupScheme.isFinite_pairingKernelScheme_of_isRelativelyAmple`: for relatively ample `c`
  the closed subgroup scheme `K(c)` is finite over `S`.
* `TauCeti.GroupScheme.finite_pairingKernel_of_isRelativelyAmple`: for relatively ample `c`, the
  group of points of `K(c)` above a field-valued point of `S` is finite.

## References

* D. Mumford, *Abelian Varieties*, §6, Application 1, and §8, Theorem 1.
* J. S. Milne, *Abelian Varieties* (2008), I, Proposition 8.1 and Proposition 9.1.
-/

public section

open CategoryTheory AlgebraicGeometry
open TauCeti.AlgebraicGeometry LineBundleClass

universe u

namespace TauCeti.GroupScheme

variable {S : Scheme.{u}} [IsLocallyNoetherian S] (G : Over S) [GrpObj G] [IsProper G.hom]
  [Flat G.hom] [GeometricallyIntegral G.hom] {c : LineBundleClass G.left}

/-- **`K(L)` is finite for relatively ample `L`.** For a class `c`, ample relative to `S`, on a
proper flat group scheme `G` with geometrically integral fibres over a locally Noetherian scheme
`S`, such as an abelian scheme, the closed subgroup scheme `K(c)` of `G` is finite over `S`. -/
theorem isFinite_pairingKernelScheme_of_isRelativelyAmple (hc : c.IsRelativelyAmple G.hom) :
    IsFinite (c.pairingKernelScheme.val : Grp (Over S)).X.hom :=
  isFinite_hom_of_isRelativelyAmple_of_mem_pairingKernel _ hc
    (pairingKernelScheme_arrow_mem_pairingKernel c)

/-- **`K(L)` has finitely many points for relatively ample `L`.** For a class `c`, ample relative to
`S`, on a proper flat group scheme `G` with geometrically integral fibres over a locally Noetherian
scheme `S`, and a point `s` of `S` with values in a field `F`, the group of points `a` of `G` above
`s` with `t_a^*c = c` is finite. For `S` the spectrum of an algebraically closed field `F` and `s`
the identity, this is the finiteness of the kernel of the Mumford map `φ_L` on rational points. -/
theorem finite_pairingKernel_of_isRelativelyAmple (hc : c.IsRelativelyAmple G.hom) {F : Type u}
    [Field F] (s : Spec (.of F) ⟶ S) : Finite (pairingKernel c (Over.mk s)) := by
  have := isFinite_pairingKernelScheme_of_isRelativelyAmple G hc
  have := finite_over_hom_of_isFinite s (c.pairingKernelScheme.val : Grp (Over S)).X
  choose f hf using fun a : pairingKernel c (Over.mk s) ↦
    exists_comp_pairingKernelScheme_arrow_iff.2 a.property
  exact .of_injective f fun a b hab ↦ Subtype.ext (by rw [← hf a, ← hf b, hab])

end TauCeti.GroupScheme
