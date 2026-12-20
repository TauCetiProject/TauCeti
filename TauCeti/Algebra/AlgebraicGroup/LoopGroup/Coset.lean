/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.LoopGroup.Basic
public import TauCeti.CategoryTheory.CosetPresheaf

/-!
# Cosets of the positive loop group

Let `G` be the affine group over a commutative ring `k` with coordinate Hopf algebra `H`, with
loop group `LG(R) = G(R⸨t⸩)` and positive loop group `L⁺G(R) = G(R⟦t⟧)`. The presheaf quotient
`R ↦ LG(R) / L⁺G(R)` is `TauCeti.CategoryTheory.cosetPresheaf (positiveLoopToLoop k H)`, and the
affine Grassmannian is its sheafification.

This file proves that the presheaf quotient is separated: for an injective map `R → S`, the map
`LG(R) / L⁺G(R) → LG(S) / L⁺G(S)` is injective. Faithfully flat maps are injective, so the
presheaf quotient embeds in its sheafification for the topologies that they define. The proof
reads positivity on coefficients: a loop `g` is positive exactly when no Laurent series `g(h)` has
a polar part, and the vanishing of a coefficient can be tested after an injective map.

## Main declarations

* `TauCeti.HopfAlgebra.cosetPresheaf_positiveLoopToLoop_map_injective`: the presheaf quotient is
  separated.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*, §VI.1.
* X. Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*, in
  *Geometry of moduli spaces and representation theory*, IAS/Park City Math. Ser. 24 (2017), §1.2.
-/

public section

open CategoryTheory

universe u v w w'

namespace TauCeti.HopfAlgebra

variable {k : Type u} [CommRing k] {H : Type v} [Semiring H] [_root_.HopfAlgebra k H]

/-- **The presheaf quotient `LG / L⁺G` is separated for injective maps**: an injective map of
coefficient algebras induces an injective map on the cosets. -/
theorem cosetPresheaf_positiveLoopToLoop_map_injective {R S : CommAlgCat.{w} k} {f : R ⟶ S}
    (hf : Function.Injective f) :
    Function.Injective ((CategoryTheory.cosetPresheaf.{w'} (positiveLoopToLoop k H)).map f) :=
  (CategoryTheory.cosetPresheaf.map_injective_iff _ f).mpr fun _ ↦
    (map_mem_range_positiveLoopToLoop_app_iff hf).mp

end TauCeti.HopfAlgebra
