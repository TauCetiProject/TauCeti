/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.FiniteEtale.Fiber
public import TauCeti.AlgebraicGeometry.FiniteEtale.FrobeniusCover.Basic
public import TauCeti.AlgebraicGeometry.FiniteEtale.Limits

/-!
# External products of finite étale covers of several schemes

Let `P` be a product of finitely many schemes `X i` over a finite field `k`. For finite étale covers
`U i` of the `X i`, the product `E` over `k` of the schemes `U i` is a finite étale cover of `P`,
and the partial Frobenius maps of `E` lie over those of `P`. This is the external product of the
`U i`, a finite étale cover with partial Frobenius maps. If the `U i` are connected, the only open
and closed subsets of `E` stable under the partial Frobenius maps are the trivial ones, although `E`
itself need not be connected.

The external product is constructed as the product of the base changes of the `U i` in the category
of finite étale covers of `P`, and `TauCeti.FiniteEtaleScheme.isLimitExternalProductPi` identifies
it with the product of the `U i` over `k`. The external product of two covers with the partial
Frobenius in the second factor is `TauCeti.FiniteEtaleScheme.externalProduct`.

## Main definitions

* `TauCeti.FiniteEtaleScheme.externalProductPi`: the external product of covers `U i` of the `X i`,
  with its projections `TauCeti.FiniteEtaleScheme.externalProductPiProj`.

## Main results

* `TauCeti.FiniteEtaleScheme.isLimitExternalProductPi`: the external product of the `U i` is their
  product over `k`.
* `TauCeti.FiniteEtaleScheme.isPullback_externalProductPiProj_projCompl`: an external product is the
  product of one of the covers and of the external product of the others.
* `TauCeti.FiniteEtaleScheme.eq_empty_or_eq_univ_of_externalProductPi_act_preimage_eq_self`:
  external products of connected covers are connected as covers with partial Frobenius maps.

## References

* V. G. Drinfeld, *Moduli varieties of `F`-sheaves*, Funct. Anal. Appl. 21 (1987), 107–122.
* V. Lafforgue, *Chtoucas pour les groupes réductifs et paramétrisation de Langlands globale*,
  J. Amer. Math. Soc. 31 (2018), 719–891, §8.
-/

public section

open CategoryTheory Limits AlgebraicGeometry

universe u

namespace TauCeti.FiniteEtaleScheme

variable {p : ℕ} [Fact p.Prime] {k : Type u} [Field k] [CharP k p] {a : ℕ}
  (ha : Nat.card k = p ^ a) {ι : Type*} [Finite ι] {X : ι → Over (Spec (.of k))} {c : Fan X}
  (hc : IsLimit c)

section Cover

variable (c) (U : ∀ i, FiniteEtaleScheme (X i).left)

/-- The finite étale cover underlying the external product of finite étale covers `U i` of the
factors `X i` of a product: the product of their base changes along the projections. -/
private noncomputable def externalProductPiCover : FiniteEtaleScheme c.pt.left :=
  ∏ᶜ fun i ↦ (pullback (c.proj i).left).obj (U i)

/-- The projection of the external product of covers `U i` to the base change of `U i`. -/
private noncomputable def externalProductPiCoverπ (i : ι) :
    externalProductPiCover c U ⟶ (pullback (c.proj i).left).obj (U i) :=
  Pi.π _ i

/-- The projections of the external product of covers `U i` to the `U i`, as a fan of schemes over
`k`. -/
private noncomputable def externalProductPiFan : Fan fun i ↦ Over.mk ((U i).obj.hom ≫ (X i).hom) :=
  Fan.mk (Over.mk ((externalProductPiCover c U).obj.hom ≫ c.pt.hom)) fun i ↦
    Over.homMk ((externalProductPiCoverπ c U i).hom.left ≫ pullbackFst (c.proj i).left (U i)) <| by
      simp [hom_left_pullbackFst_hom_assoc]

/-- The morphism underlying a projection of `externalProductPiFan` is the projection to the base
change of `U i`, followed by the projection to `U i`. -/
private theorem externalProductPiFan_proj_left (i : ι) : ((externalProductPiFan c U).proj i).left =
    (externalProductPiCoverπ c U i).hom.left ≫ pullbackFst (c.proj i).left (U i) :=
  rfl

/-- The structure morphism of the external product of covers `U i` lies over that of `U i`. -/
private theorem externalProductPiFan_proj_left_hom (i : ι) :
    ((externalProductPiFan c U).proj i).left ≫ (U i).obj.hom =
      (externalProductPiCover c U).obj.hom ≫ (c.proj i).left :=
  -- The first step uses `externalProductPiFan_proj_left`, which holds by definition.
  (Category.assoc _ _ _).trans (hom_left_pullbackFst_hom _ (externalProductPiCoverπ c U i))

/-- The structure morphism of the external product of covers `U i`, as a morphism of schemes over
`k`. -/
private noncomputable def externalProductPiFanHom : (externalProductPiFan c U).pt ⟶ c.pt :=
  Over.homMk (externalProductPiCover c U).obj.hom

/-- The morphism of schemes underlying `externalProductPiFanHom` is the structure morphism of the
external product. -/
private theorem externalProductPiFanHom_left :
    (externalProductPiFanHom c U).left = (externalProductPiCover c U).obj.hom :=
  rfl

/-- The structure morphism of the external product of covers `U i` lies over that of `U i`, in
schemes over `k`. -/
private theorem externalProductPiFanHom_proj (i : ι) : externalProductPiFanHom c U ≫ c.proj i =
    (externalProductPiFan c U).proj i ≫ Over.homMk (U i).obj.hom :=
  Over.OverMorphism.ext (externalProductPiFan_proj_left_hom c U i).symm

/-- In schemes over the product of the `X i`, the external product of the covers `U i` is a product
of their base changes. -/
private noncomputable def isLimitExternalProductPiCover :
    IsLimit (Fan.mk (externalProductPiCover c U).obj fun i ↦ (externalProductPiCoverπ c U i).hom) :=
  Fan.isLimitMapConeEquiv _ _ _ (isLimitOfPreserves (finiteEtaleSchemeProperty c.pt.left).ι
    (productIsProduct fun i ↦ (pullback (c.proj i).left).obj (U i)))

variable {c}

include hc in
/-- Morphisms to the external product of covers `U i` in schemes over `k` agree if their composites
with the projections to the `U i` do. -/
private theorem externalProductPiFan_hom_ext {A : Over (Spec (.of k))}
    (m m' : A ⟶ (externalProductPiFan c U).pt)
    (h : ∀ i, m ≫ (externalProductPiFan c U).proj i = m' ≫ (externalProductPiFan c U).proj i) :
    m = m' := by
  have hmw : m ≫ externalProductPiFanHom c U = m' ≫ externalProductPiFanHom c U :=
    Fan.IsLimit.hom_ext hc _ _ fun i ↦ by
      rw [Category.assoc, Category.assoc, externalProductPiFanHom_proj, reassoc_of% h i]
  have hmw : m'.left ≫ (externalProductPiCover c U).obj.hom =
      m.left ≫ (externalProductPiCover c U).obj.hom := by
    simpa only [Over.comp_left, externalProductPiFanHom_left] using congr(($hmw).left).symm
  let n : Over.mk (m.left ≫ (externalProductPiCover c U).obj.hom) ⟶
      (externalProductPiCover c U).obj := Over.homMk m.left
  let n' : Over.mk (m.left ≫ (externalProductPiCover c U).obj.hom) ⟶
      (externalProductPiCover c U).obj := Over.homMk m'.left hmw
  have hn (i : ι) : (n ≫ (externalProductPiCoverπ c U i).hom).left ≫ pullbackFst _ _ =
      (n' ≫ (externalProductPiCoverπ c U i).hom).left ≫ pullbackFst _ _ := by
    have hi := congr(($(h i)).left)
    rw [Over.comp_left, Over.comp_left, externalProductPiFan_proj_left] at hi
    rw [Over.comp_left, Over.comp_left, Category.assoc, Category.assoc]
    -- The morphisms underlying `n` and `n'` are those underlying `m` and `m'`, see
    -- `Over.homMk_left`.
    exact hi
  have key : n = n' := Fan.IsLimit.hom_ext (isLimitExternalProductPiCover c U) _ _ fun i ↦
    Over.OverMorphism.ext <| (isPullback_pullbackFst (c.proj i).left (U i)).hom_ext (hn i)
      ((Over.w (n ≫ (externalProductPiCoverπ c U i).hom)).trans
        (Over.w (n' ≫ (externalProductPiCoverπ c U i).hom)).symm)
  exact Over.OverMorphism.ext congr(($key).left)

include hc in
/-- The fan `externalProductPiFan c U` is a limit fan. The definition is
`isLimitExternalProductPiFan`. -/
private theorem nonempty_isLimit_externalProductPiFan :
    Nonempty (IsLimit (externalProductPiFan c U)) := by
  have hB (i : ι) := isPullback_pullbackFst (c.proj i).left (U i)
  have h (s : Fan fun i ↦ Over.mk ((U i).obj.hom ≫ (X i).hom)) :
      ∃ m : s.pt ⟶ (externalProductPiFan c U).pt, ∀ i, m ≫ (externalProductPiFan c U).proj i =
        s.proj i := by
    let q : s.pt ⟶ c.pt := Fan.IsLimit.lift hc fun i ↦ s.proj i ≫ Over.homMk (U i).obj.hom
    have hq (i : ι) : (s.proj i).left ≫ (U i).obj.hom = q.left ≫ (c.proj i).left := by
      rw [← Over.comp_left, Fan.IsLimit.fac]
      simp
    let m := Fan.IsLimit.lift (isLimitExternalProductPiCover c U) fun i ↦
      (Over.homMk ((hB i).lift _ _ (hq i)) ((hB i).lift_snd ..) : Over.mk q.left ⟶ _)
    have hm : m.left ≫ (externalProductPiCover c U).obj.hom = q.left := Over.w m
    refine ⟨Over.homMk m.left ((reassoc_of% hm) c.pt.hom |>.trans (Over.w q)), fun i ↦ ?_⟩
    have hi : m ≫ (externalProductPiCoverπ c U i).hom = _ :=
      Fan.IsLimit.fac (isLimitExternalProductPiCover c U) _ i
    have hi : m.left ≫ (externalProductPiCoverπ c U i).hom.left ≫ pullbackFst _ _ =
        (s.proj i).left := by
      rw [← Over.comp_left_assoc, hi]
      exact (hB i).lift_fst ..
    refine Over.OverMorphism.ext ?_
    rw [Over.comp_left, externalProductPiFan_proj_left]
    -- The morphism underlying `Over.homMk m.left` is `m.left`, see `Over.homMk_left`.
    exact hi
  choose m hm using h
  exact ⟨Fan.IsLimit.mk _ m hm fun s m' hm' ↦
    externalProductPiFan_hom_ext hc U _ _ fun i ↦ (hm' i).trans (hm s i).symm⟩

/-- The external product `externalProductPiFan c U` is a product of the covers `U i` in schemes over
`k`. -/
private noncomputable def isLimitExternalProductPiFan : IsLimit (externalProductPiFan c U) :=
  (nonempty_isLimit_externalProductPiFan hc U).some

end Cover

/-- **The external product** of finite étale covers `U i` of the factors `X i` of a product of
finitely many schemes over a finite field. The partial Frobenius maps are those of the product of
the schemes `U i` over `k`. -/
-- By definition, its cover is `externalProductPiCover c U`, and its action, `externalProductPiProj`
-- and `externalProductPiProjCompl` are the morphisms underlying those of the product
-- `externalProductPiFan c U`. The proofs below which apply a result on products over `k` to this
-- fan use this; other files use `isLimitExternalProductPi`.
noncomputable def externalProductPi (U : ∀ i, FiniteEtaleScheme (X i).left) :
    FrobeniusCover ha hc where
  cover := externalProductPiCover c U
  act := ((Over.forget _).mapEnd (externalProductPiFan c U).pt).comp
    (Scheme.partialFrobeniusPi ha (isLimitExternalProductPiFan hc U))
  act_hom n := by
    have h := congr(($(Scheme.partialFrobeniusPi_naturality ha
      (isLimitExternalProductPiFan hc U) hc id _ (externalProductPiFanHom_proj c U) n)).left)
    rw [Over.comp_left, Over.comp_left, externalProductPiFanHom_left] at h
    -- `Functor.mapEnd` of the forgetful functor takes the underlying morphism, by definition.
    exact h
  act_const_ofAdd_one :=
    -- As for `act_hom`, the action is by the underlying morphisms, by definition.
    congr(($(Scheme.partialFrobeniusPi_const_ofAdd_one ha (isLimitExternalProductPiFan hc U))).left)
      |>.trans (Scheme.qPowerFrobeniusOver_left ..)

/-- The projection of the external product of covers `U i` to `U i`. -/
noncomputable def externalProductPiProj (U : ∀ i, FiniteEtaleScheme (X i).left) (i : ι) :
    (externalProductPi ha hc U).cover.obj.left ⟶ (U i).obj.left :=
  ((externalProductPiFan c U).proj i).left

/-- The structure morphism of the external product of covers `U i` lies over that of `U i`. -/
@[reassoc (attr := simp)]
theorem externalProductPiProj_hom (U : ∀ i, FiniteEtaleScheme (X i).left) (i : ι) :
    externalProductPiProj ha hc U i ≫ (U i).obj.hom =
      (externalProductPi ha hc U).cover.obj.hom ≫ (c.proj i).left :=
  externalProductPiFan_proj_left_hom c U i

/-- **The external product is a product over `k`.** With its projections, the external product of
covers `U i` of the `X i` is a product of the schemes `U i` over `k`. -/
noncomputable def isLimitExternalProductPi (U : ∀ i, FiniteEtaleScheme (X i).left) :
    IsLimit (Fan.mk (Over.mk ((externalProductPi ha hc U).cover.obj.hom ≫ c.pt.hom)) fun i ↦
      (Over.homMk (externalProductPiProj ha hc U i)
        (by simp) : _ ⟶ Over.mk ((U i).obj.hom ≫ (X i).hom))) :=
  -- By definition, this is the fan `externalProductPiFan c U`.
  isLimitExternalProductPiFan hc U

/-- The tuple `n` acts on the external product of covers `U i` over the `n i`-th power of the
`q`-power Frobenius of `U i`. -/
@[reassoc (attr := simp)]
theorem externalProductPi_act_proj (U : ∀ i, FiniteEtaleScheme (X i).left)
    (n : ι → Multiplicative ℕ) (i : ι) :
    ((externalProductPi ha hc U).act n).asHom ≫ externalProductPiProj ha hc U i =
      externalProductPiProj ha hc U i ≫ (End.of (Scheme.qPowerFrobeniusOver k a ha
        (Over.mk ((U i).obj.hom ≫ (X i).hom))) ^ (n i).toAdd).asHom.left :=
  congr(($(Scheme.partialFrobeniusPi_proj ha (isLimitExternalProductPiFan hc U) n i)).left)

/-- The partial Frobenius map of an external product in the factor `U j` lies over the identity of
`U i` for `i ≠ j`. -/
@[reassoc]
theorem externalProductPi_act_mulSingle_proj_of_ne [DecidableEq ι]
    (U : ∀ i, FiniteEtaleScheme (X i).left) {i j : ι} (hij : i ≠ j) (m : Multiplicative ℕ) :
    ((externalProductPi ha hc U).act (Pi.mulSingle j m)).asHom ≫ externalProductPiProj ha hc U i =
      externalProductPiProj ha hc U i := by
  rw [externalProductPi_act_proj, Pi.mulSingle_eq_of_ne hij, toAdd_one, pow_zero]
  -- The remaining factor is the morphism underlying the identity of `U i` over `k`.
  exact Category.comp_id _

section SplitAt

variable (U : ∀ i, FiniteEtaleScheme (X i).left) (i₀ : ι) {c' : Fan fun i : {i // i ≠ i₀} ↦ X i}
  (hc' : IsLimit c')

/-- The projection of the external product of covers `U i` to the external product of the covers
`U i` with `i ≠ i₀`. -/
noncomputable def externalProductPiProjCompl : (externalProductPi ha hc U).cover.obj.left ⟶
    (externalProductPi ha hc' fun i ↦ U i.val).cover.obj.left :=
  (Fan.IsLimit.lift (isLimitExternalProductPiFan hc' fun i ↦ U i.val)
    fun i ↦ (externalProductPiFan c U).proj i).left

/-- The projection of an external product to the external product of the covers other than `U i₀` is
compatible with the projections to these covers. -/
@[reassoc (attr := simp)]
theorem externalProductPiProjCompl_proj (i : {i // i ≠ i₀}) :
    externalProductPiProjCompl ha hc U i₀ hc' ≫ externalProductPiProj ha hc' (fun i ↦ U i.val) i =
      externalProductPiProj ha hc U i :=
  congr(($(Fan.IsLimit.fac (isLimitExternalProductPiFan hc' fun i ↦ U i.val)
    (fun i ↦ (externalProductPiFan c U).proj i) i)).left)

/-- **Splitting off a factor of an external product.** The external product of covers `U i` is the
fibre product over `k` of `U i₀` and of the external product of the other covers. -/
theorem isPullback_externalProductPiProj_projCompl :
    IsPullback (externalProductPiProj ha hc U i₀) (externalProductPiProjCompl ha hc U i₀ hc')
      ((U i₀).obj.hom ≫ (X i₀).hom)
      ((externalProductPi ha hc' fun i ↦ U i.val).cover.obj.hom ≫ c'.pt.hom) :=
  Over.isPullback_proj_lift_left (isLimitExternalProductPiFan hc U) i₀
    (isLimitExternalProductPiFan hc' fun i ↦ U i.val)

/-- The projection of an external product to the external product of the covers other than `U i₀`
lies over the projection to the product of the schemes other than `X i₀`. -/
@[reassoc (attr := simp)]
theorem externalProductPiProjCompl_hom : externalProductPiProjCompl ha hc U i₀ hc' ≫
    (externalProductPi ha hc' fun i ↦ U i.val).cover.obj.hom =
      (externalProductPi ha hc U).cover.obj.hom ≫
        (Fan.IsLimit.lift hc' fun i ↦ c.proj i).left := by
  have h : Fan.IsLimit.lift (isLimitExternalProductPiFan hc' fun i ↦ U i.val)
      (fun i ↦ (externalProductPiFan c U).proj i) ≫ externalProductPiFanHom c' (fun i ↦ U i.val) =
        externalProductPiFanHom c U ≫ Fan.IsLimit.lift hc' fun i ↦ c.proj i :=
    Fan.IsLimit.hom_ext hc' _ _ fun i ↦ by
      rw [Category.assoc, Category.assoc, Fan.IsLimit.fac, externalProductPiFanHom_proj,
        externalProductPiFanHom_proj, Fan.IsLimit.fac_assoc]
  have h := congr(($h).left)
  rw [Over.comp_left, Over.comp_left, externalProductPiFanHom_left,
    externalProductPiFanHom_left] at h
  -- By definition, `externalProductPiProjCompl` is the morphism underlying the lift.
  exact h

variable [DecidableEq ι]

/-- The partial Frobenius map of an external product in the factor `U i₀` is that of the product of
`U i₀` and the external product of the other covers. -/
theorem externalProductPi_act_mulSingle_ofAdd_one :
    ((externalProductPi ha hc U).act (Pi.mulSingle i₀ (.ofAdd 1))).asHom =
      Scheme.partialFrobenius (isPullback_externalProductPiProj_projCompl ha hc U i₀ hc').flip ha :=
  Scheme.partialFrobeniusPi_mulSingle_ofAdd_one_left ha (isLimitExternalProductPiFan hc U) i₀
    (isLimitExternalProductPiFan hc' fun i ↦ U i.val)

/-- The partial Frobenius maps of an external product in the covers other than `U i₀` are compatible
with the projection to the external product of these covers. -/
@[reassoc]
theorem externalProductPi_act_mulSingle_comp_projCompl (i : {i // i ≠ i₀}) (m : Multiplicative ℕ) :
    ((externalProductPi ha hc U).act (Pi.mulSingle i.val m)).asHom ≫
        externalProductPiProjCompl ha hc U i₀ hc' =
      externalProductPiProjCompl ha hc U i₀ hc' ≫
        ((externalProductPi ha hc' fun i ↦ U i.val).act (Pi.mulSingle i m)).asHom :=
  congr(($(Scheme.partialFrobeniusPi_mulSingle_comp_lift ha (isLimitExternalProductPiFan hc U) i₀
    (isLimitExternalProductPiFan hc' fun i ↦ U i.val) i m)).left)

end SplitAt

/-- **External products of connected covers are connected**: if the `U i` are connected, an open and
closed subset of their external product stable under all partial Frobenius maps is empty or
everything. -/
theorem eq_empty_or_eq_univ_of_externalProductPi_act_preimage_eq_self [DecidableEq ι]
    (U : ∀ i, FiniteEtaleScheme (X i).left) [∀ i, PreconnectedSpace (U i).obj.left]
    {W : Set (externalProductPi ha hc U).cover.obj.left} (hW : IsClopen W)
    (hφ : ∀ i, ((externalProductPi ha hc U).act (Pi.mulSingle i (.ofAdd 1))).asHom ⁻¹' W = W) :
    W = ∅ ∨ W = Set.univ :=
  have (i : ι) : PreconnectedSpace (Over.mk ((U i).obj.hom ≫ (X i).hom)).left :=
    inferInstanceAs (PreconnectedSpace (U i).obj.left)
  Scheme.eq_empty_or_eq_univ_of_partialFrobeniusPi_preimage_eq_self ha
    (isLimitExternalProductPiFan hc U) hW hφ

end TauCeti.FiniteEtaleScheme
