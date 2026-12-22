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
injective. More generally, a jointly injective family of maps `R → Sᵢ` detects equality of cosets.
Hence the presheaf is separated for each covering sieve that contains a jointly injective family
of algebras, for example one faithfully flat map. Separatedness for a topology is not proved here.

## Main declarations

* `TauCeti.HopfAlgebra.cosetPresheaf_positiveLoopToLoop_ext`: a jointly injective family of maps of
  coefficient algebras detects equality of cosets.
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

/-- **A jointly injective family of coefficient maps detects the cosets `LG / L⁺G`**: two cosets
over `R` are equal if their images along all maps `f i : R ⟶ S i` are equal. The maps need not be
flat. -/
theorem cosetPresheaf_positiveLoopToLoop_ext {ι : Type*} {R : CommAlgCat.{w} k}
    {S : ι → CommAlgCat.{w} k} (f : ∀ i, R ⟶ S i) (hf : ∀ r : R, (∀ i, f i r = 0) → r = 0)
    {x y : (CategoryTheory.cosetPresheaf.{w'} (positiveLoopToLoop k H)).obj R}
    (h : ∀ i, (CategoryTheory.cosetPresheaf.{w'} (positiveLoopToLoop k H)).map (f i) x =
      (CategoryTheory.cosetPresheaf.{w'} (positiveLoopToLoop k H)).map (f i) y) : x = y := by
  induction x using CategoryTheory.cosetPresheaf.induction_on with | h g =>
  induction y using CategoryTheory.cosetPresheaf.induction_on with | h g' =>
  refine (CategoryTheory.cosetPresheaf.mk_eq_mk_iff _ R g g').2 <|
    mem_range_positiveLoopToLoop_app_iff.2 fun a n hn ↦ hf _ fun i ↦ ?_
  -- `rw` cannot rewrite in `h i`: the types of the cosets agree only after unfolding.
  have h1 := (CategoryTheory.cosetPresheaf.mk_eq_mk_iff _ _ _ _).1 <|
    (CategoryTheory.cosetPresheaf.map_mk _ _ g).symm.trans <|
      (h i).trans (CategoryTheory.cosetPresheaf.map_mk _ _ g')
  have hpos : (loopGroup k H).map (f i) (g⁻¹ * g') ∈
      ((positiveLoopToLoop k H).app _).hom.range := by
    rw [map_mul, map_inv]
    exact h1
  have h0 := mem_range_positiveLoopToLoop_app_iff.1 hpos a n hn
  rwa [coeff_loopGroup_map_apply] at h0

/-- **Injectivity on the cosets `LG / L⁺G`**: an injective map of coefficient algebras induces an
injective map on the cosets. -/
theorem cosetPresheaf_positiveLoopToLoop_map_injective {R S : CommAlgCat.{w} k} {f : R ⟶ S}
    (hf : Function.Injective f) :
    Function.Injective ((CategoryTheory.cosetPresheaf.{w'} (positiveLoopToLoop k H)).map f) :=
  fun _ _ h ↦ cosetPresheaf_positiveLoopToLoop_ext (fun _ : Unit ↦ f)
    (fun _ hr ↦ hf ((hr ()).trans (map_zero f.hom).symm)) fun _ ↦ h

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
          (CommAlgCat.ofHom (IsScalarTower.toAlgHom k R p.ResidueField)) y) : x = y :=
  cosetPresheaf_positiveLoopToLoop_ext
    (fun p : PrimeSpectrum R ↦
      CommAlgCat.ofHom (IsScalarTower.toAlgHom k R p.asIdeal.ResidueField))
    (fun _ hr ↦ (nilpotent_iff_mem_prime.2 fun p hp ↦
      Ideal.algebraMap_residueField_eq_zero.1 (hr ⟨p, hp⟩)).eq_zero)
    fun p ↦ h p.asIdeal

end TauCeti.HopfAlgebra
