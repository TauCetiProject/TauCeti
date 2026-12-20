/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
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
* `TauCeti.HopfAlgebra.cosetPresheaf_positiveLoopToLoop_ext_of_isReduced`: over a reduced algebra,
  a coset is determined by its values at the residue fields.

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

/-- **Over a reduced algebra, a coset is determined by its values at the residue fields.** The maps
to the residue fields are in general not flat. This is false for a nonreduced algebra: for
`R = k[ε]` with `ε² = 0` and the additive group, the cosets of `ε t⁻¹` and `0` are different and
have the same value at the residue field. -/
theorem cosetPresheaf_positiveLoopToLoop_ext_of_isReduced {R : CommAlgCat.{w} k} [IsReduced R]
    {x y : (CategoryTheory.cosetPresheaf.{w'} (positiveLoopToLoop k H)).obj R}
    (h : ∀ (p : Ideal R) [p.IsPrime],
      (CategoryTheory.cosetPresheaf.{w'} (positiveLoopToLoop k H)).map
          (CommAlgCat.ofHom (IsScalarTower.toAlgHom k R p.ResidueField)) x =
        (CategoryTheory.cosetPresheaf.{w'} (positiveLoopToLoop k H)).map
          (CommAlgCat.ofHom (IsScalarTower.toAlgHom k R p.ResidueField)) y) : x = y := by
  induction x using CategoryTheory.cosetPresheaf.induction_on with | h g =>
  induction y using CategoryTheory.cosetPresheaf.induction_on with | h g' =>
  refine (CategoryTheory.cosetPresheaf.mk_eq_mk_iff _ R g g').2 <|
    mem_range_positiveLoopToLoop_app_iff.2 fun a n hn ↦ ?_
  refine (nilpotent_iff_mem_prime.2 fun p hp ↦ ?_).eq_zero
  -- `rw` cannot rewrite in `h p`: the types of the cosets agree only after unfolding.
  have h1 := (CategoryTheory.cosetPresheaf.mk_eq_mk_iff _ _ _ _).1 <|
    (CategoryTheory.cosetPresheaf.map_mk _ _ g).symm.trans <|
      (h p).trans (CategoryTheory.cosetPresheaf.map_mk _ _ g')
  have hpos : (loopGroup k H).map (CommAlgCat.ofHom (IsScalarTower.toAlgHom k R p.ResidueField))
      (g⁻¹ * g') ∈ ((positiveLoopToLoop k H).app _).hom.range := by
    rw [map_mul, map_inv]
    exact h1
  have h0 := mem_range_positiveLoopToLoop_app_iff.1 hpos a n hn
  rw [coeff_loopGroup_map_apply] at h0
  exact Ideal.algebraMap_residueField_eq_zero.1 h0

end TauCeti.HopfAlgebra
