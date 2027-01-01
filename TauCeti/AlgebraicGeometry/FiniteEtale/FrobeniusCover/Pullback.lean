/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.FiniteEtale.FrobeniusCover.Basic

/-!
# Base change from a factor to covers with partial Frobenius maps

Let `P` be a product of schemes `X i` over a finite field `k`. A finite étale cover `U` of one
factor `X i` has a base change to `P`, the fibre product `P ×_{X i} U`. The partial Frobenius of `P`
in the factor `X i` and the Frobenius of `U` induce a partial Frobenius map of the base change, and
so do the partial Frobenius of `P` in another factor and the identity of `U`. This gives a functor
from the finite étale covers of `X i` to the covers of `P` with partial Frobenius maps,
`TauCeti.FiniteEtaleScheme.pullbackFrobeniusCover`. Its composite with a geometric fibre of covers
of `P` is a geometric fibre of covers of `X i`, which compares the fundamental groups in Drinfeld's
lemma.

For a cover equivariant for one endomorphism of the base, the analogous functor is
`TauCeti.FiniteEtaleScheme.pullbackEquivariant`.

## Main definitions

* `TauCeti.FiniteEtaleScheme.pullbackAct`: the action of tuples of natural numbers on the base
  change of a cover of the factor `X i`.
* `TauCeti.FiniteEtaleScheme.pullbackFrobeniusCover`: base change from the factor `X i` to covers
  with partial Frobenius maps.
* `TauCeti.FiniteEtaleScheme.pullbackFrobeniusCoverCompFiberIso`: the geometric fibres of such a
  base change.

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
  (ha : Nat.card k = p ^ a) {ι : Type*} {X : ι → Over (Spec (.of k))} {c : Fan X} (hc : IsLimit c)
  (i : ι)

section Act

variable (U : FiniteEtaleScheme (X i).left)

/-- The endomorphism of the base change to the product of a finite étale cover `U` of `X i` which
lies over the action of a tuple `n` on the product and over the `n i`-th power of the `q`-power
Frobenius of `U`. As a homomorphism in `n` it is `pullbackAct`. -/
private noncomputable def pullbackActHom (n : ι → Multiplicative ℕ) :
    ((pullback (c.proj i).left).obj U).obj.left ⟶ ((pullback (c.proj i).left).obj U).obj.left :=
  (isPullback_pullbackFst (c.proj i).left U).lift
    (pullbackFst (c.proj i).left U ≫ (End.of (Scheme.qPowerFrobeniusOver k a ha
      (Over.mk (U.obj.hom ≫ (X i).hom))) ^ (n i).toAdd).asHom.left)
    (((pullback (c.proj i).left).obj U).obj.hom ≫ (Scheme.partialFrobeniusPi ha hc n).asHom.left) <|
    by
      -- The structure morphism of `U`, as a morphism over `k`, commutes with the Frobenius maps.
      have h := congr(($(Scheme.comp_qPowerFrobeniusOver_pow k a ha
        (Over.homMk U.obj.hom : Over.mk (U.obj.hom ≫ (X i).hom) ⟶ X i) (n i).toAdd)).left)
      simp only [Over.comp_left, Over.homMk_left] at h
      rw [Category.assoc, ← h, Category.assoc, ← Over.comp_left, Scheme.partialFrobeniusPi_proj,
        Over.comp_left, (isPullback_pullbackFst (c.proj i).left U).w_assoc]

@[reassoc]
private theorem pullbackActHom_fst (n : ι → Multiplicative ℕ) :
    pullbackActHom ha hc i U n ≫ pullbackFst (c.proj i).left U =
      pullbackFst (c.proj i).left U ≫ (End.of (Scheme.qPowerFrobeniusOver k a ha
        (Over.mk (U.obj.hom ≫ (X i).hom))) ^ (n i).toAdd).asHom.left :=
  (isPullback_pullbackFst _ U).lift_fst ..

@[reassoc]
private theorem pullbackActHom_hom (n : ι → Multiplicative ℕ) :
    pullbackActHom ha hc i U n ≫ ((pullback (c.proj i).left).obj U).obj.hom =
      ((pullback (c.proj i).left).obj U).obj.hom ≫ (Scheme.partialFrobeniusPi ha hc n).asHom.left :=
  (isPullback_pullbackFst _ U).lift_snd ..

private theorem pullbackActHom_one : pullbackActHom ha hc i U 1 = 𝟙 _ := by
  apply (isPullback_pullbackFst _ U).hom_ext
  · rw [pullbackActHom_fst, Pi.one_apply, toAdd_one, pow_zero, Category.id_comp]
    -- The remaining factor is the morphism underlying the identity of `U` over `k`.
    exact Category.comp_id _
  · rw [pullbackActHom_hom, map_one, Category.id_comp]
    -- The remaining factor is the morphism underlying the identity of the product over `k`.
    exact Category.comp_id _

private theorem pullbackActHom_mul (m n : ι → Multiplicative ℕ) :
    pullbackActHom ha hc i U (m * n) =
      pullbackActHom ha hc i U n ≫ pullbackActHom ha hc i U m := by
  apply (isPullback_pullbackFst _ U).hom_ext
  · rw [Category.assoc, pullbackActHom_fst, pullbackActHom_fst, pullbackActHom_fst_assoc,
      Pi.mul_apply, toAdd_mul, pow_add, End.mul_asHom, Over.comp_left]
  · rw [Category.assoc, pullbackActHom_hom, pullbackActHom_hom, pullbackActHom_hom_assoc, map_mul,
      End.mul_asHom, Over.comp_left]

/-- The action of tuples of natural numbers on the base change to a product of a finite étale cover
`U` of the factor `X i`. The tuple `n` acts through its action on the product and the `n i`-th power
of the `q`-power Frobenius of `U`. -/
noncomputable def pullbackAct :
    (ι → Multiplicative ℕ) →* End ((pullback (c.proj i).left).obj U).obj.left where
  toFun n := .of (pullbackActHom ha hc i U n)
  map_one' := End.ext (pullbackActHom_one ha hc i U)
  map_mul' m n := End.ext (pullbackActHom_mul ha hc i U m n)

/-- The tuple `n` acts on the base change of `U` over the `n i`-th power of the `q`-power Frobenius
of `U`. -/
@[reassoc (attr := simp)]
theorem pullbackAct_fst (n : ι → Multiplicative ℕ) :
    (pullbackAct ha hc i U n).asHom ≫ pullbackFst (c.proj i).left U =
      pullbackFst (c.proj i).left U ≫ (End.of (Scheme.qPowerFrobeniusOver k a ha
        (Over.mk (U.obj.hom ≫ (X i).hom))) ^ (n i).toAdd).asHom.left :=
  pullbackActHom_fst ha hc i U n

/-- The tuple `n` acts on the base change of `U` over its action on the product. -/
@[reassoc (attr := simp)]
theorem pullbackAct_hom (n : ι → Multiplicative ℕ) :
    (pullbackAct ha hc i U n).asHom ≫ ((pullback (c.proj i).left).obj U).obj.hom =
      ((pullback (c.proj i).left).obj U).obj.hom ≫ (Scheme.partialFrobeniusPi ha hc n).asHom.left :=
  pullbackActHom_hom ha hc i U n

/-- The partial Frobenius map of the base change of a cover `U` of `X i` in another factor `X j`
lies over the identity of `U`. -/
@[reassoc]
theorem pullbackAct_mulSingle_fst_of_ne [DecidableEq ι] {j : ι} (hij : i ≠ j)
    (m : Multiplicative ℕ) :
    (pullbackAct ha hc i U (Pi.mulSingle j m)).asHom ≫ pullbackFst (c.proj i).left U =
      pullbackFst (c.proj i).left U := by
  rw [pullbackAct_fst, Pi.mulSingle_eq_of_ne hij, toAdd_one, pow_zero]
  -- The remaining factor is the morphism underlying the identity of `U` over `k`.
  exact Category.comp_id _

/-- The constant tuple `1` acts on the base change of `U` by its `q`-power Frobenius. -/
theorem pullbackAct_const_ofAdd_one : (pullbackAct ha hc i U fun _ ↦ .ofAdd 1).asHom =
    Scheme.qPowerFrobenius k (((pullback (c.proj i).left).obj U).obj.hom ≫ c.pt.hom) a ha := by
  apply (isPullback_pullbackFst _ U).hom_ext
  · rw [pullbackAct_fst, toAdd_ofAdd, pow_one, Scheme.qPowerFrobeniusOver_left]
    -- The structure morphism of `Over.mk (U.obj.hom ≫ (X i).hom)` is `U.obj.hom ≫ (X i).hom` by
    -- definition, see `Over.mk_hom`.
    exact (Scheme.qPowerFrobenius_naturality k _ (U.obj.hom ≫ (X i).hom) _ a ha).symm
  · rw [pullbackAct_hom, Scheme.partialFrobeniusPi_const_ofAdd_one,
      Scheme.qPowerFrobeniusOver_left, Scheme.qPowerFrobenius_naturality k _ c.pt.hom]

/-- The base change of a morphism of finite étale covers of `X i` commutes with the actions of
tuples. -/
@[reassoc]
theorem pullbackAct_comp_pullback_map {U V : FiniteEtaleScheme (X i).left} (α : U ⟶ V)
    (n : ι → Multiplicative ℕ) :
    (pullbackAct ha hc i U n).asHom ≫ ((pullback (c.proj i).left).map α).hom.left =
      ((pullback (c.proj i).left).map α).hom.left ≫ (pullbackAct ha hc i V n).asHom := by
  have h := congr(($(Scheme.comp_qPowerFrobeniusOver_pow k a ha
    (Over.homMk α.hom.left : Over.mk (U.obj.hom ≫ (X i).hom) ⟶ Over.mk (V.obj.hom ≫ (X i).hom))
      (n i).toAdd)).left)
  simp only [Over.comp_left, Over.homMk_left] at h
  apply (isPullback_pullbackFst _ V).hom_ext
  · rw [Category.assoc, Category.assoc, pullback_map_fst, pullbackAct_fst_assoc, pullbackAct_fst,
      pullback_map_fst_assoc, h]
  · rw [Category.assoc, Category.assoc, Over.w, pullbackAct_hom, pullbackAct_hom, Over.w_assoc]

/-- A morphism of covers from a cover `T` with partial Frobenius maps to the base change of `U`
commutes with the actions of a tuple if its composite with the projection to `U` does. -/
theorem act_comp_hom_left_eq_comp_pullbackAct {T : FrobeniusCover ha hc}
    {U : FiniteEtaleScheme (X i).left} (α : T.cover ⟶ (pullback (c.proj i).left).obj U)
    {n : ι → Multiplicative ℕ}
    (h : (T.act n).asHom ≫ α.hom.left ≫ pullbackFst (c.proj i).left U =
      α.hom.left ≫ pullbackFst (c.proj i).left U ≫ (End.of (Scheme.qPowerFrobeniusOver k a ha
        (Over.mk (U.obj.hom ≫ (X i).hom))) ^ (n i).toAdd).asHom.left) :
    (T.act n).asHom ≫ α.hom.left = α.hom.left ≫ (pullbackAct ha hc i U n).asHom := by
  apply (isPullback_pullbackFst _ U).hom_ext
  · rw [Category.assoc, Category.assoc, pullbackAct_fst, h]
  · rw [Category.assoc, Category.assoc, pullbackAct_hom, Over.w, Over.w_assoc,
      FrobeniusCover.act_hom]

end Act

/-- **Base change from a factor to covers with partial Frobenius maps.** For a finite étale cover
`U` of the factor `X i` of a product over a finite field, a tuple acts on the base change of `U` to
the product by `pullbackAct`. -/
-- Exposed, since the two sides of `pullbackFrobeniusCover_map_hom` have the same type only by
-- unfolding `pullbackFrobeniusCover`.
@[expose, simps]
noncomputable def pullbackFrobeniusCover : FiniteEtaleScheme (X i).left ⥤ FrobeniusCover ha hc where
  obj U :=
    { cover := (pullback (c.proj i).left).obj U
      act := pullbackAct ha hc i U
      act_hom := pullbackAct_hom ha hc i U
      act_const_ofAdd_one := pullbackAct_const_ofAdd_one ha hc i U }
  map α :=
    { hom := (pullback (c.proj i).left).map α
      comm := pullbackAct_comp_pullback_map ha hc i α }
  map_id _ := FrobeniusCover.hom_ext ((pullback _).map_id _)
  map_comp _ _ := FrobeniusCover.hom_ext ((pullback _).map_comp _ _)

/-- Forgetting the partial Frobenius maps, `pullbackFrobeniusCover` is base change. -/
theorem pullbackFrobeniusCover_comp_forget :
    pullbackFrobeniusCover ha hc i ⋙ FrobeniusCover.forget ha hc = pullback (c.proj i).left :=
  (rfl)

section Fiber

variable {Ω : Type u} [Field Ω] [IsSepClosed Ω] (z : Spec (.of Ω) ⟶ c.pt.left)

/-- The geometric fibre at `z` of the base change of a finite étale cover of `X i`, as a cover with
partial Frobenius maps, is the geometric fibre of this cover at the image of `z` in `X i`. -/
noncomputable def pullbackFrobeniusCoverCompFiberIso :
    pullbackFrobeniusCover ha hc i ⋙ FrobeniusCover.forget ha hc ⋙ fiber z ≅
      fiber (z ≫ (c.proj i).left) :=
  -- By definition the left hand side is `pullback (c.proj i).left ⋙ fiber z`, see
  -- `pullbackFrobeniusCover_comp_forget`.
  pullbackCompFiberIso (c.proj i).left z

/-- The components of `pullbackFrobeniusCoverCompFiberIso` are those of `pullbackCompFiberIso`. -/
@[simp]
theorem pullbackFrobeniusCoverCompFiberIso_hom_app (U : FiniteEtaleScheme (X i).left) :
    (pullbackFrobeniusCoverCompFiberIso ha hc i z).hom.app U =
      (pullbackCompFiberIso (c.proj i).left z).hom.app U :=
  (rfl)

/-- The components of the inverse of `pullbackFrobeniusCoverCompFiberIso` are those of the inverse
of `pullbackCompFiberIso`. -/
@[simp]
theorem pullbackFrobeniusCoverCompFiberIso_inv_app (U : FiniteEtaleScheme (X i).left) :
    (pullbackFrobeniusCoverCompFiberIso ha hc i z).inv.app U =
      (pullbackCompFiberIso (c.proj i).left z).inv.app U :=
  (rfl)

end Fiber

end TauCeti.FiniteEtaleScheme
