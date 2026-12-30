/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Center.Basic
public import TauCeti.Algebra.AlgebraicGroup.Reductive.Basic
public import TauCeti.Algebra.Bialgebra.GroupLike.Map
import TauCeti.Algebra.AlgebraicGroup.Center.BaseChange
import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.CharacterKernel
import TauCeti.Algebra.AlgebraicGroup.Hopf.ClassFunction.Restriction
import TauCeti.Algebra.AlgebraicGroup.Reductive.BaseChange
import TauCeti.Algebra.AlgebraicGroup.Reductive.WeylInvariant
import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Cocharacter
import TauCeti.Algebra.AlgebraicGroup.Torus.Maximal.Character
import TauCeti.Algebra.AlgebraicGroup.Torus.Maximal.Split
import TauCeti.Algebra.Bialgebra.GroupLike.BaseChange
import TauCeti.RingTheory.Smooth.GeometricallyReduced

/-!
# Characters of a reductive group are determined on the center

Let `G` be a reductive group over a field of any characteristic, with scheme-theoretic center `Z`.
A character `G → 𝔾ₘ` that is trivial on `Z` is trivial.

Over an algebraically closed field let `T` be a maximal torus of `G`, with Weyl group `W`, and let
`x` be the restriction to `T` of a character `χ` that is trivial on `Z`. Then `x` is fixed by `W`.
For a cocharacter `ψ` of `T` the product `ψ'` of the translates of `ψ` under `W` is fixed by `W`, so
it is central in `G`, and hence `0 = ⟨x, ψ'⟩ = |W| ⟨x, ψ⟩`. So `x` is trivial, and a character that
is trivial on a maximal torus is trivial. Over a general field the statement follows by extension of
scalars to an algebraic closure, since the formation of the center commutes with base change.

## Main declarations

* `TauCeti.reductiveCommHopfAlgProperty.groupLike_eq_one_of_sub_one_mem_centerDefiningIdeal`: a
  character trivial on the center is trivial.
* `TauCeti.reductiveCommHopfAlgProperty.mapGroupLike_mkQuotient_centerDefiningIdeal_injective`:
  a character of `G` is determined by its restriction to the center.

## References

* A. Borel, *Linear Algebraic Groups*, 2nd ed. (1991), §14.2.
* J. S. Milne, *Algebraic Groups* (2017), Chapters 19 and 21.
-/

public section

open CategoryTheory WithConv

namespace TauCeti.reductiveCommHopfAlgProperty

universe u

variable {k : Type u} [Field k] {G : FiniteTypeCommHopfAlgCat.{u, u} k}

private theorem groupLike_eq_one_of_sub_one_mem_centerDefiningIdeal_of_isAlgClosed [IsAlgClosed k]
    (hG : reductiveCommHopfAlgProperty k G) {χ : GroupLike k G}
    (hχ : (χ : G) - 1 ∈ CommHopfAlgCat.centerDefiningIdeal G.obj) : χ = 1 := by
  have := hG.smooth
  have : IsReduced G := isReduced_of_smooth k G
  have : ConnectedSpace (PrimeSpectrum G) := hG.geometricallyConnected.connectedSpace
  obtain ⟨r, ⟨T⟩⟩ := SplitMaximalTorus.exists_nonempty_of_isAlgClosed (k := k) (H := G.obj)
  have hT := T.isMaximalTorus_definingIdeal
  rw [T.definingIdeal_eq_kerOfSurjective] at hT
  let π := T.coordinateMap.hom
  -- The restriction of `χ` to the torus is a character `x` of the torus.
  obtain ⟨x, hx⟩ := MonoidAlgebra.isGroupLikeElem_iff_mem_range_of.mp
    (χ.isGroupLikeElem_val.map π)
  replace hx : π χ = MonoidAlgebra.single x 1 := hx.symm
  have hx1 : x = 1 := by
    have := BialgHom.finite_weylGroup π T.surjective
    refine Multiplicative.toAdd.injective
      (SplitTorus.eq_zero_of_forall_pairing_eq_zero fun ψ₀ ↦ ?_)
    obtain ⟨ψ, hψ, hpair⟩ := DiagonalizableGroup.exists_forall_comp_eq_and_pairing_eq
      (BialgHom.weylGroup π T.surjective)
      (fun w hw ↦
        BialgHom.apply_eq_self_of_mem_weylGroup_of_map_eq_single π T.surjective hw χ hx) ψ₀
    have hval : π.cocharacter ψ χ =
        AddMonoidAlgebra.single (DiagonalizableGroup.pairing x ψ) 1 := by
      rw [← BialgHom.cocharacter_id_comp, BialgHom.comp_apply, hx, BialgHom.cocharacter_id_single,
        DiagonalizableGroup.pairing_def]
    -- The Weyl-invariant cocharacter `ψ` is central, so `χ` is trivial on it.
    have h := (CommHopfAlgCat.mem_centerDefiningIdeal_iff G.obj).mp hχ (.of k _) _
      (hG.isCentralPoint_cocharacter_of_forall_comp_eq π T.surjective hT hψ)
    rw [ofConv_toConv, BialgHom.coe_toAlgHom, map_sub, map_one, sub_eq_zero, hval,
      AddMonoidAlgebra.one_def] at h
    have h0 := AddMonoidAlgebra.single_left_injective one_ne_zero h
    rw [hpair] at h0
    exact (mul_eq_zero.mp h0).resolve_left (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  refine hT.groupLike_eq_one_of_sub_one_mem ?_
  rw [HopfIdeal.mem_kerOfSurjective, map_sub, map_one, sub_eq_zero]
  exact hx.trans (by rw [hx1, MonoidAlgebra.one_def])

/-- **A character of a reductive group that is trivial on the center is trivial**, over a field of
any characteristic. That the character `χ` is trivial on the scheme-theoretic center is the
condition that `χ - 1` lies in the ideal defining the center. -/
theorem groupLike_eq_one_of_sub_one_mem_centerDefiningIdeal
    (hG : reductiveCommHopfAlgProperty k G) {χ : GroupLike k G}
    (hχ : (χ : G) - 1 ∈ CommHopfAlgCat.centerDefiningIdeal G.obj) : χ = 1 := by
  let K := AlgebraicClosure k
  refine groupLikeBaseChange_injective (R := k) (K := K)
    ((groupLike_eq_one_of_sub_one_mem_centerDefiningIdeal_of_isAlgClosed
      (hG.baseChange (K := K)) ?_).trans (map_one _).symm)
  rw [← CommHopfAlgCat.baseChangeHopfIdeal_centerDefiningIdeal]
  convert CommHopfAlgCat.one_tmul_mem_baseChangeHopfIdeal hχ using 1
  rw [val_groupLikeBaseChange, TensorProduct.tmul_sub, Algebra.TensorProduct.one_def]

/-- **A character of a reductive group is determined by its restriction to the center**, over a
field of any characteristic. -/
theorem mapGroupLike_mkQuotient_centerDefiningIdeal_injective
    (hG : reductiveCommHopfAlgProperty k G) :
    Function.Injective (CommHopfAlgCat.mkQuotient G.obj
      (CommHopfAlgCat.centerDefiningIdeal G.obj)).hom.mapGroupLike :=
  (injective_iff_map_eq_one _).2 fun _ hχ ↦
    hG.groupLike_eq_one_of_sub_one_mem_centerDefiningIdeal
      (CommHopfAlgCat.mapGroupLike_mkQuotient_eq_one_iff.mp hχ)

/-- Only the trivial character of a reductive group is trivial on the center, so characters trivial
on the center have finite order. This is the form of
`mapGroupLike_mkQuotient_centerDefiningIdeal_injective` used for
`TauCeti.RealCharacterSpace.positiveProjection`. -/
theorem isOfFinOrder_of_mapGroupLike_mkQuotient_centerDefiningIdeal_eq_one
    (hG : reductiveCommHopfAlgProperty k G) (χ : GroupLike k G.obj)
    (hχ : (CommHopfAlgCat.mkQuotient G.obj
      (CommHopfAlgCat.centerDefiningIdeal G.obj)).hom.mapGroupLike χ = 1) : IsOfFinOrder χ :=
  (map_eq_one_iff _ hG.mapGroupLike_mkQuotient_centerDefiningIdeal_injective).1 hχ ▸ .one

end TauCeti.reductiveCommHopfAlgProperty
