/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.RealCharacterSpace.Basic
public import TauCeti.Algebra.AlgebraicGroup.Reductive.Basic
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Central
import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.CharacterLattice.Finite
import TauCeti.Algebra.AlgebraicGroup.LinearlyReductive.CentralSubgroup
import TauCeti.Algebra.AlgebraicGroup.MultiplicativeType.Character.SplitTorus
import TauCeti.Algebra.AlgebraicGroup.Reductive.CenterQuotient

/-!
# Rational characters of a reductive group and its split centre

Let `G` be a connected reductive group over a field `k` of characteristic zero, with split centre
`A_G`, the largest central split torus. The restriction `X*_k(G) → X*(A_G)` of rational characters
is injective, and its cokernel is finite
(`TauCeti.FiniteTypeCommHopfAlgCat.finite_quotient_range_mapGroupLike_splitCenterDefiningIdeal`).
So the inclusion of `A_G` in `G` induces an isomorphism of the real vector spaces
`a_{A_G} = Hom(X*(A_G), ℝ)` and `a_G = Hom(X*_k(G), ℝ)`.

A character of `G` is determined by its restriction to the centre `Z(G)`, which is a group of
multiplicative type, and a rational character of such a group which is trivial on all its split
subtori has finite order.

## Main declarations

* `TauCeti.reductiveCommHopfAlgProperty.mapGroupLike_mkQuotient_splitCenterDefiningIdeal_injective`:
  a rational character of `G` is determined by its restriction to `A_G`.
* `TauCeti.reductiveCommHopfAlgProperty.splitCenterRealCharacterSpaceEquiv`: the isomorphism
  `a_{A_G} ≃ a_G`.

## References

* J. Arthur, *An introduction to the trace formula*, Clay Math. Proc. 4 (2005), §3, pp. 15-16.
-/

public section

open CategoryTheory

namespace TauCeti.reductiveCommHopfAlgProperty

universe u

variable {k : Type u} [Field k] [CharZero k] {G : FiniteTypeCommHopfAlgCat.{u, u} k}

/-- **A rational character of a connected reductive group is determined by its restriction to the
split centre**, in characteristic zero. -/
theorem mapGroupLike_mkQuotient_splitCenterDefiningIdeal_injective
    (hG : reductiveCommHopfAlgProperty k G) :
    Function.Injective (Bialgebra.Quotient.mkBialgHom (R := k)
      (FiniteTypeCommHopfAlgCat.splitCenterDefiningIdeal G).toIdeal).mapGroupLike := by
  refine (injective_iff_map_eq_one _).2 fun χ hχ ↦ ?_
  let Z := CommHopfAlgCat.centerDefiningIdeal G.obj
  obtain ⟨T, ν, hT, hν⟩ := hG.multiplicativeType_center.exists_splitTorus_hom
  -- The image of the torus `T → Z(G) → G` is a central split torus, so it lies in `A_G`.
  let f : G.obj ⟶ T.obj := _root_.CommHopfAlgCat.mkQuotient G.obj Z ≫ ν
  have hZ : Z ≤ HopfIdeal.ker f.hom := fun h hh ↦ (HopfIdeal.mem_ker f.hom).2 <| by
    rw [_root_.CommHopfAlgCat.comp_apply,
      (_root_.CommHopfAlgCat.mkQuotient_eq_zero_iff G.obj Z h).2 hh, map_zero]
  have hle : FiniteTypeCommHopfAlgCat.splitCenterDefiningIdeal G ≤ HopfIdeal.ker f.hom :=
    FiniteTypeCommHopfAlgCat.splitCenterDefiningIdeal_le <| HopfIdeal.isCentralSplitTorus_ker hT f
      ((CommHopfAlgCat.isCentral_centerDefiningIdeal G.obj).mono hZ)
  have hmem : (χ.val - 1 : G.obj) ∈ FiniteTypeCommHopfAlgCat.splitCenterDefiningIdeal G := by
    refine HopfIdeal.mem_toIdeal.1 (Ideal.Quotient.eq.1 ?_)
    have h := congrArg GroupLike.val hχ
    rwa [BialgHom.val_mapGroupLike, GroupLike.val_one,
      ← map_one (Bialgebra.Quotient.mkBialgHom (R := k) _)] at h
  -- So the restriction of `χ` to the centre has finite order, and `χ` is trivial.
  have hfin : IsOfFinOrder
      ((_root_.CommHopfAlgCat.mkQuotient G.obj Z).hom.mapGroupLike χ) := by
    refine (hν _).1 (GroupLike.val_injective ?_)
    have h := (HopfIdeal.mem_ker f.hom).1 (hle hmem)
    rw [map_sub, map_one, sub_eq_zero] at h
    rwa [BialgHom.val_mapGroupLike, BialgHom.val_mapGroupLike, GroupLike.val_one,
      ← _root_.CommHopfAlgCat.comp_apply]
  have hχfin := hG.mapGroupLike_mkQuotient_centerDefiningIdeal_injective.isOfFinOrder_iff.1 hfin
  have : Module.Free ℤ (Additive (GroupLike k G.obj)) :=
    CommHopfAlgCat.free_additive_groupLike_of_smooth G.obj
      ((smoothCommHopfAlgProperty_iff _).2 hG.smooth) hG.geometricallyConnected
  obtain ⟨n, hn, h⟩ := isOfFinOrder_iff_pow_eq_one.1 hχfin
  have h' : (n : ℤ) • Additive.ofMul χ = 0 := by rw [natCast_zsmul, ← ofMul_pow, h, ofMul_one]
  have hn' : (n : ℤ) ≠ 0 := by exact_mod_cast hn.ne'
  exact ofMul_eq_zero.1 ((smul_eq_zero.1 h').resolve_left hn')

/-- **The spaces `a_{A_G}` and `a_G` are isomorphic**: the inclusion of the split centre `A_G` in a
connected reductive group `G` over a field of characteristic zero induces an isomorphism from the
dual of the characters of `A_G` to the dual of the rational characters of `G`. -/
noncomputable def splitCenterRealCharacterSpaceEquiv (hG : reductiveCommHopfAlgProperty k G) :
    RealCharacterSpace k (G ⧸ (FiniteTypeCommHopfAlgCat.splitCenterDefiningIdeal G).toIdeal) ≃ₗ[ℝ]
      RealCharacterSpace k G :=
  .ofBijective (RealCharacterSpace.map (Bialgebra.Quotient.mkBialgHom _))
    (RealCharacterSpace.map_bijective_of_forall_exists_pow
      (FiniteTypeCommHopfAlgCat.isCentralSplitTorus_splitCenterDefiningIdeal
        G).exists_mapGroupLike_eq_pow
      fun _ hχ ↦ (map_eq_one_iff _
        hG.mapGroupLike_mkQuotient_splitCenterDefiningIdeal_injective).1 hχ ▸ .one)

/-- The isomorphism `a_{A_G} ≃ a_G` pairs an element with a character of `G` by restricting the
character to `A_G`. -/
@[simp]
theorem splitCenterRealCharacterSpaceEquiv_apply (hG : reductiveCommHopfAlgProperty k G)
    (a : RealCharacterSpace k (G ⧸ (FiniteTypeCommHopfAlgCat.splitCenterDefiningIdeal G).toIdeal))
    (χ : GroupLike k G) :
    hG.splitCenterRealCharacterSpaceEquiv a χ =
      a ((Bialgebra.Quotient.mkBialgHom _).mapGroupLike χ) :=
  RealCharacterSpace.map_apply _ a χ

end TauCeti.reductiveCommHopfAlgProperty
