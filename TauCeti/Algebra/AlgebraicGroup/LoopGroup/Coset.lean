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

This file proves that for an injective map `R → S`, the map `LG(R) / L⁺G(R) → LG(S) / L⁺G(S)` is
injective. Hence the presheaf is separated for each covering sieve that contains one injective map
of algebras, for example a faithfully flat one. For a covering family that is only jointly
injective, use `TauCeti.CategoryTheory.cosetPresheaf.isSeparated_iff`, which asks for the descent of
membership in the positive loops. Separatedness for a topology is not proved here.

## Main declarations

* `TauCeti.HopfAlgebra.cosetPresheaf_positiveLoopToLoop_map_injective`: an injective map of
  coefficient algebras induces an injective map on the cosets.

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

/-- **Injectivity on the cosets `LG / L⁺G`**: an injective map of coefficient algebras induces an
injective map on the cosets. -/
theorem cosetPresheaf_positiveLoopToLoop_map_injective {R S : CommAlgCat.{w} k} {f : R ⟶ S}
    (hf : Function.Injective f) :
    Function.Injective ((CategoryTheory.cosetPresheaf.{w'} (positiveLoopToLoop k H)).map f) :=
  (CategoryTheory.cosetPresheaf.map_injective_iff _ f).mpr fun _ ↦
    (map_mem_range_positiveLoopToLoop_app_iff hf).mp

end TauCeti.HopfAlgebra
