/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Bialgebra.GroupLike.Map
public import TauCeti.Algebra.Bialgebra.GroupLike.ScalarAut
public import TauCeti.Algebra.HopfAlgebra.WeilRestriction.Factor
import TauCeti.Algebra.Algebra.Subalgebra.Lattice
import TauCeti.Algebra.Coalgebra.Convolution

/-!
# The characters of a Weil restriction

Let `B` be a commutative `K`-algebra that is finitely generated and projective as a `K`-module,
and let `G = Spec H` be an affine monoid or group scheme over `B`. Let `Ω` be a field over `B` that
splits `B` over `K`. Choose automorphisms `s i` of `Ω` over `K` such that `i ↦ s i ∘ (B → Ω)` is a
bijection onto the maps `B →ₐ[K] Ω`. Such a choice exists if these automorphisms act transitively on
the maps, for example if `B` is a field that is finite separable over `K` and `Ω` is an algebraic
closure. Over `Ω` the Weil restriction `Res_{B/K} G` is the product of the conjugates of `G` by the
maps `s i ∘ (B → Ω)`, see `TauCeti.Algebra.HopfAlgebra.WeilRestriction.Factor`.

We show that every character `y` of `Res_{B/K} G` over `Ω` is the product over `i` of the pullbacks
of its restrictions to the factors. Hence the characters of `Res_{B/K} G` over `Ω` are the families
of characters of `G` over `Ω` indexed by `i`. The automorphisms of `Ω` over `K` act on these
families by the formula for an induced module. If the characters of `G` span the coordinate ring
over `Ω`, so do the characters of `Res_{B/K} G`.

## Main definitions

In the namespace `TauCeti.Algebra.WeilRestriction`:

* `groupLikeEquiv hs`: the isomorphism from the families of characters of `G` over `Ω` to the
  characters of `Res_{B/K} G` over `Ω`.

## Main results

* `prod_smul_factorProjection_factorInclusion`: a character is the product of the pullbacks of its
  restrictions to the factors.
* `groupLikeEquiv_symm_smul`: the action of the automorphisms of `Ω` over `K` on the families.
* `span_groupLike_eq_top`: the characters of `Res_{B/K} G` span the coordinate ring over `Ω` if the
  characters of `G` do.

## References

* F. Bruhat, J. Tits, *Groupes réductifs sur un corps local. II*, Publ. Math. IHÉS 60 (1984),
  §1.5.17, pp. 31–32.
* J. S. Milne, *Algebraic Groups* (2017), Lemma 14.39.
-/

public section

open WithConv Bialgebra
open scoped TensorProduct

namespace TauCeti.Algebra.WeilRestriction

variable {K B H Ω : Type*} [CommRing K] [CommRing B] [Algebra K B] [Module.Finite K B]
  [Module.Projective K B] [CommRing H] [Bialgebra B H] [Field Ω] [Algebra K Ω]
  [Algebra.IsFiniteSplit Ω (Ω ⊗[K] B)] [Algebra B Ω] [IsScalarTower K B Ω]
  {ι : Type*} [Fintype ι] {s : ι → Ω ≃ₐ[K] Ω}

/-- **A character is the product of the pullbacks of its restrictions to the factors.** -/
theorem prod_smul_factorProjection_factorInclusion
    (hs : Function.Bijective fun i ↦ s i • IsScalarTower.toAlgHom K B Ω)
    {x : Ω ⊗[K] WeilRestriction K B H} (hx : IsGroupLikeElem Ω x) :
    ∏ i, s i • factorProjection K B H Ω (factorInclusion K B H Ω ((s i)⁻¹ • x)) = x := by
  -- evaluation at a group-like element is multiplicative for the convolution product
  let e : WithConv (Ω ⊗[K] WeilRestriction K B H →ₐ[Ω] Ω ⊗[K] WeilRestriction K B H) →*
      Ω ⊗[K] WeilRestriction K B H :=
    (hx.evalConv (C := Ω ⊗[K] WeilRestriction K B H)).toMonoidHom.comp
      { toFun f := toConv f.ofConv.toLinearMap
        map_one' := AlgHom.toLinearMap_convOne
        map_mul' := AlgHom.toLinearMap_convMul }
  have he (g) : e g = g.ofConv x := hx.evalConv_apply _
  have h := congrArg e (prod_scalarConj_factorProjection_comp_factorInclusion (H := H) hs)
  rw [map_list_prod e, List.map_map, Finset.prod_map_toList] at h
  simpa only [Function.comp_apply, he, ofConv_toConv, AlgHom.scalarConj_apply, AlgHom.id_apply,
    BialgHom.coe_toAlgHom, BialgHom.comp_apply] using h

/-- **The characters of `Res_{B/K} G` span its coordinate ring over `Ω` if the characters of `G`
do.** Here `Ω` splits `B` over `K`, and every map `B →ₐ[K] Ω` is the composite of the structure map
with an automorphism of `Ω` over `K`. For a finite separable extension of fields this shows that the
Weil restriction of a group of multiplicative type is of multiplicative type. -/
theorem span_groupLike_eq_top
    (hΩ : ∀ φ : B →ₐ[K] Ω, ∃ σ : Ω ≃ₐ[K] Ω, σ • IsScalarTower.toAlgHom K B Ω = φ)
    (hspan : Submodule.span Ω (Set.range (GroupLike.val (R := Ω) (A := Ω ⊗[B] H))) = ⊤) :
    Submodule.span Ω
      (Set.range (GroupLike.val (R := Ω) (A := Ω ⊗[K] WeilRestriction K B H))) = ⊤ := by
  have := IsFiniteSplit.finite_algHom K Ω B
  let _ := Fintype.ofFinite (B →ₐ[K] Ω)
  choose s hs using hΩ
  -- products of group-like elements are group-like, so their span is a subalgebra
  let S := Algebra.adjoin Ω
    (Set.range (GroupLike.val (R := Ω) (A := Ω ⊗[K] WeilRestriction K B H)))
  have hspanS : Subalgebra.toSubmodule S =
      Submodule.span Ω (Set.range (GroupLike.val (R := Ω))) :=
    Algebra.adjoin_coe_eq_span Ω (MonoidHom.mrange (GroupLike.valMonoidHom (R := Ω)
      (A := Ω ⊗[K] WeilRestriction K B H)))
  -- it contains the values of the endomorphisms whose product is the identity
  have hS (i : B →ₐ[K] Ω) (x : Ω ⊗[K] WeilRestriction K B H) :
      s i • factorProjection K B H Ω (factorInclusion K B H Ω ((s i)⁻¹ • x)) ∈ S := by
    rw [← Subalgebra.mem_toSubmodule, hspanS]
    generalize factorInclusion K B H Ω ((s i)⁻¹ • x) = z
    induction hspan ▸ Submodule.mem_top (x := z) using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨χ, rfl⟩ := hz
      exact Submodule.subset_span
        ⟨s i • (factorProjection K B H Ω).mapGroupLike χ, by simp⟩
    | zero =>
      rw [map_zero, ← ScalarAut.semilinearMap_apply, map_zero]
      exact zero_mem _
    | add y z _ _ hy hz =>
      rw [map_add, ScalarAut.smul_add_tensor]
      exact add_mem hy hz
    | smul a z _ hz =>
      rw [map_smul, ScalarAut.smul_smulₛₗ]
      exact Submodule.smul_mem _ _ hz
  have hid : toConv (AlgHom.id Ω (Ω ⊗[K] WeilRestriction K B H)) ∈
      MonoidHom.mrange (AlgHom.mapValue (H := Ω ⊗[K] WeilRestriction K B H) S.val) := by
    rw [← prod_scalarConj_factorProjection_comp_factorInclusion (s := s)
      ((funext hs : _ = id) ▸ Function.bijective_id)]
    refine Submonoid.list_prod_mem _ fun f hf ↦ ?_
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hf
    refine (AlgHom.mem_mrange_mapValue_iff Subtype.val_injective).2 fun x ↦ ⟨⟨_, hS i x⟩, ?_⟩
    exact ((AlgHom.scalarConj_apply _ (s i) x).trans
      (by rw [BialgHom.coe_toAlgHom, BialgHom.comp_apply]; simp)).symm
  rw [← hspanS]
  refine Submodule.eq_top_iff'.2 fun x ↦ ?_
  obtain ⟨y, hy⟩ := (AlgHom.mem_mrange_mapValue_iff Subtype.val_injective).1 hid x
  exact Set.mem_of_eq_of_mem hy.symm y.property

/-- **The characters of a Weil restriction.** Let `Ω` be a field over `B` that splits `B` over `K`,
and let `s i` be automorphisms of `Ω` over `K` such that the composites `s i ∘ (B → Ω)` are the
distinct maps `B →ₐ[K] Ω`. A family `x` of characters of `G` over `Ω` gives the character
`∏ i, s i • p^*(x i)` of `Res_{B/K} G`, where `p` is the projection `factorProjection K B H Ω`.
Every character of `Res_{B/K} G` over `Ω` comes from exactly one family. -/
noncomputable def groupLikeEquiv
    (hs : Function.Bijective fun i ↦ s i • IsScalarTower.toAlgHom K B Ω) :
    (ι → GroupLike Ω (Ω ⊗[B] H)) ≃* GroupLike Ω (Ω ⊗[K] WeilRestriction K B H) where
  toFun x := ∏ i, s i • (factorProjection K B H Ω).mapGroupLike (x i)
  invFun y i := (factorInclusion K B H Ω).mapGroupLike ((s i)⁻¹ • y)
  left_inv x := by
    funext i
    dsimp only
    rw [Finset.smul_prod', map_prod, Finset.prod_eq_single i]
    · rw [inv_smul_smul]
      exact GroupLike.val_injective (by simp [factorInclusion_factorProjection])
    · intro j _ hj
      have hj' : ((s i)⁻¹ * s j) • IsScalarTower.toAlgHom K B Ω ≠ IsScalarTower.toAlgHom K B Ω :=
        fun h ↦ hj (hs.1 (by simpa [mul_smul, inv_smul_eq_iff] using h))
      rw [smul_smul]
      refine GroupLike.val_injective ?_
      rw [BialgHom.val_mapGroupLike, ScalarAut.val_smul, BialgHom.val_mapGroupLike,
        factorInclusion_smul_factorProjection hj', (x j).isGroupLikeElem_val.counit_eq_one, map_one,
        map_one, GroupLike.val_one]
    · simp
  right_inv y := by
    refine GroupLike.val_injective ?_
    have h := prod_smul_factorProjection_factorInclusion hs y.isGroupLikeElem_val
    refine (map_prod (GroupLike.valMonoidHom Ω (Ω ⊗[K] WeilRestriction K B H)) _ _).trans ?_
    simpa using h
  map_mul' x y := by
    simp only [Pi.mul_apply, map_mul, smul_mul', Finset.prod_mul_distrib]

/-- The character of `Res_{B/K} G` attached to a family of characters of `G`.

This is not a simp lemma, because it would rewrite `groupLikeEquiv hs x` before
`MulEquiv.symm_apply_apply` applies. -/
theorem groupLikeEquiv_apply
    (hs : Function.Bijective fun i ↦ s i • IsScalarTower.toAlgHom K B Ω)
    (x : ι → GroupLike Ω (Ω ⊗[B] H)) :
    groupLikeEquiv hs x = ∏ i, s i • (factorProjection K B H Ω).mapGroupLike (x i) := (rfl)

/-- The `i`-th member of the family of a character `y` of `Res_{B/K} G` is the restriction of
`(s i)⁻¹ • y` to the factor of the structure map. -/
-- low priority, so that `MulEquiv.symm_apply_apply` applies first
@[simp low]
theorem groupLikeEquiv_symm_apply
    (hs : Function.Bijective fun i ↦ s i • IsScalarTower.toAlgHom K B Ω)
    (y : GroupLike Ω (Ω ⊗[K] WeilRestriction K B H)) (i : ι) :
    (groupLikeEquiv hs).symm y i = (factorInclusion K B H Ω).mapGroupLike ((s i)⁻¹ • y) := (rfl)

/-- **The Galois action on the characters of a Weil restriction is induced.** Let `σ` be an
automorphism of `Ω` over `K`. If `σ * s j = s i * u` for an automorphism `u` of `Ω` over `B`, the
`i`-th member of the family of `σ • y` is `u` applied to the `j`-th member of the family of `y`. -/
theorem groupLikeEquiv_symm_smul
    (hs : Function.Bijective fun i ↦ s i • IsScalarTower.toAlgHom K B Ω) {σ : Ω ≃ₐ[K] Ω} {i j : ι}
    {u : Ω ≃ₐ[B] Ω} (h : σ * s j = s i * u.restrictScalars K)
    (y : GroupLike Ω (Ω ⊗[K] WeilRestriction K B H)) :
    (groupLikeEquiv hs).symm (σ • y) i = u • (groupLikeEquiv hs).symm y j := by
  have h' : (s i)⁻¹ * σ = u.restrictScalars K * (s j)⁻¹ := by
    rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, ← h, mul_inv_cancel_right]
  refine GroupLike.val_injective ?_
  rw [groupLikeEquiv_symm_apply, groupLikeEquiv_symm_apply, smul_smul, h', mul_smul,
    BialgHom.val_mapGroupLike, ScalarAut.val_smul, factorInclusion_smul]
  exact ((ScalarAut.val_smul u _).trans (by rw [BialgHom.val_mapGroupLike])).symm

end TauCeti.Algebra.WeilRestriction
