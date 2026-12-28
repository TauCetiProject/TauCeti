/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.FiniteEtale.ComplementaryFrobenius
public import TauCeti.AlgebraicGeometry.FiniteEtale.Equivariant.Galois
public import TauCeti.AlgebraicGeometry.FiniteEtale.NormalProduct
public import TauCeti.CategoryTheory.Galois.Product
import TauCeti.AlgebraicGeometry.FiniteEtale.Galois.Connected
import TauCeti.AlgebraicGeometry.Frobenius.Partial.Clopen

/-!
# Drinfeld's lemma: equivariant covers and the product of the fundamental groups

Let `k` be a finite field, `X` a connected smooth `k`-scheme and `Y` an integral normal `k`-scheme.
The étale fundamental group of `X ×_k Y` is in general not the product of those of `X` and `Y`; for
instance `X ×_k Y` need not be connected. Drinfeld's lemma says that it becomes the product after
adding a partial Frobenius: the finite étale covers of `X ×_k Y` equivariant for the partial
Frobenius `id × Frob_Y` are equivalent to the finite sets with a continuous action of
`π₁(X) × π₁(Y)` (`TauCeti.FiniteEtaleScheme.equivariantEquivContAction`). Under this equivalence the
base change of a cover of `X` or of `Y` is its geometric fibre, with the action through the
corresponding factor.

## Proof

As `X` and `Y` are connected, `X ×_k Y` has no nontrivial open and closed subset stable under the
partial Frobenius, so the equivariant covers form a Galois category with the geometric fibres as
fibre functors. Finite étale covers `U` of `X` and `V` of `Y` have an external product `U ×_k V`,
which is equivariant through `id × Frob_V`. It is the product of the base changes of `U` and `V`,
and it is connected as an equivariant cover if `U` and `V` are, for the same reason as above. This
gives surjectivity of the homomorphism from the fundamental group of equivariant covers to
`π₁(X) × π₁(Y)`. It is injective as every equivariant cover is a quotient of an external product
(`TauCeti.FiniteEtaleScheme.Equivariant.exists_isGalois_forall_exists_isPullback`); this is the only
step which uses that `X` is smooth and `Y` is integral and normal.

## Main definitions

* `TauCeti.FiniteEtaleScheme.pullbackEquivariantSnd`: base change of finite étale `Y`-schemes to
  covers of `X ×_k Y` equivariant for `id × Frob_Y`. The base change from `X` is
  `TauCeti.FiniteEtaleScheme.pullbackEquivariant`.
* `TauCeti.FiniteEtaleScheme.externalProduct`: the external product of covers of `X` and of `Y`.
* `TauCeti.FiniteEtaleScheme.autEquivariantFiberEquivProd`: the fundamental group of the category of
  equivariant covers is `π₁(X) × π₁(Y)`.
* `TauCeti.FiniteEtaleScheme.equivariantEquivContAction`: Drinfeld's lemma, as an equivalence of
  categories.

## Main results

* `TauCeti.FiniteEtaleScheme.isConnected_externalProduct`: external products of connected covers are
  connected equivariant covers.
* `TauCeti.FiniteEtaleScheme.exists_epi_externalProduct`: every equivariant cover is a quotient of
  an external product.
* `TauCeti.FiniteEtaleScheme.pullbackEquivariantCompEquivContActionIso` and
  `TauCeti.FiniteEtaleScheme.pullbackEquivariantSndCompEquivContActionIso`: the base changes from
  the factors under Drinfeld's lemma.

## References

* V. G. Drinfeld, *Moduli varieties of `F`-sheaves*, Funct. Anal. Appl. 21 (1987), 107–122.
* V. Lafforgue, *Chtoucas pour les groupes réductifs et paramétrisation de Langlands globale*,
  J. Amer. Math. Soc. 31 (2018), 719–891, §8, Lemma 8.11.
* A. Grothendieck, *SGA 1*, Exposé V.
-/

public section

open CategoryTheory Limits AlgebraicGeometry PreGaloisCategory TauCeti.AlgebraicGeometry
open scoped FintypeCatDiscrete

universe u

namespace TauCeti.FiniteEtaleScheme

section Fiber

variable {S X : Scheme.{u}} {φ : S ⟶ S} {Ω : Type u} [Field Ω] [IsSepClosed Ω]

/-- The geometric fibre at `z` of the base change along `p : S ⟶ X` of a finite étale `X`-scheme,
as an equivariant scheme, is its geometric fibre at `z ≫ p`. -/
noncomputable def pullbackEquivariantCompFiberIso (p : S ⟶ X) (hp : φ ≫ p = p)
    (z : Spec (.of Ω) ⟶ S) :
    pullbackEquivariant p hp ⋙ Equivariant.forget φ ⋙ fiber z ≅ fiber (z ≫ p) :=
  -- By definition the left hand side is `pullback p ⋙ fiber z`, see
  -- `pullbackEquivariant_comp_forget`.
  pullbackCompFiberIso p z

end Fiber

variable {p : ℕ} [Fact p.Prime] {k : Type u} [Field k] [CharP k p] {P X Y : Scheme.{u}}
  {fst : P ⟶ X} {snd : P ⟶ Y} {f : X ⟶ Spec (.of k)} {g : Y ⟶ Spec (.of k)}
  (h : IsPullback fst snd f g) {a : ℕ} (ha : Nat.card k = p ^ a)

/-- **Base change from the second factor to equivariant covers.** For a finite étale `Y`-scheme `V`,
the base change `X ×_k V` to `X ×_k Y` is equivariant for the partial Frobenius `id × Frob_Y`,
through the partial Frobenius `id × Frob_V`. -/
-- Exposed, since the types of its values in later statements match only by unfolding it.
@[expose]
noncomputable def pullbackEquivariantSnd :
    FiniteEtaleScheme Y ⥤ Equivariant (Scheme.partialFrobenius h ha) :=
  pullbackEquivariant snd (Scheme.partialFrobenius_fst h.flip ha) ⋙
    (partialFrobeniusFlipEquivalence h ha).inverse

/-- Forgetting the endomorphism, `pullbackEquivariantSnd` is base change. -/
theorem pullbackEquivariantSnd_comp_forget :
    pullbackEquivariantSnd h ha ⋙ Equivariant.forget _ = pullback snd :=
  (rfl)

/-- The geometric fibre at `z` of the base change of a finite étale `Y`-scheme, as an equivariant
scheme, is its geometric fibre at `z ≫ snd`. -/
noncomputable def pullbackEquivariantSndCompFiberIso {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (z : Spec (.of Ω) ⟶ P) :
    pullbackEquivariantSnd h ha ⋙ Equivariant.forget _ ⋙ fiber z ≅ fiber (z ≫ snd) :=
  -- By definition the left hand side is `pullback snd ⋙ fiber z`, see
  -- `pullbackEquivariantSnd_comp_forget`.
  pullbackCompFiberIso snd z

/-- The endomorphism of the base change of a finite étale `Y`-scheme `V` is the `q`-power Frobenius
on `V`. -/
theorem pullbackEquivariantSnd_obj_act_fst (V : FiniteEtaleScheme Y) :
    ((pullbackEquivariantSnd h ha).obj V).act ≫ pullback.fst V.obj.hom snd =
      pullback.fst V.obj.hom snd ≫ Scheme.qPowerFrobenius k (V.obj.hom ≫ g) a ha := by
  let T := (pullbackEquivariant snd (Scheme.partialFrobenius_fst h.flip ha)).obj V
  -- By definition the scheme underlying `T` is `Limits.pullback V.obj.hom snd`, and the
  -- endomorphism in the statement is `complementAct` of `T`, see `complementFunctor_obj_act`.
  let v : T.cover.obj.left ⟶ V.obj.left := pullback.fst V.obj.hom snd
  have hT : T.act ≫ v = v := pullback.mapSnd_fst ..
  change T.complementAct _ ≫ v = v ≫ _
  conv_lhs => rw [← hT, Equivariant.complementAct_act_assoc]
  rw [Scheme.qPowerFrobenius_eq_iterated, Scheme.iterateFrobenius_naturality]

section ExternalProduct

variable (U : FiniteEtaleScheme X) (V : FiniteEtaleScheme Y)

-- The schemes underlying the two base changes are pullbacks of schemes only by unfolding
-- `pullbackEquivariant` and `pullbackEquivariantSnd`. Their projections are given names, so that
-- the unfolding is confined to the next six statements.
/-- The projection of the base change of `U` to `U`. -/
private noncomputable def baseChangeFst : ((pullbackEquivariant fst
    (Scheme.partialFrobenius_fst h ha)).obj U).cover.obj.left ⟶ U.obj.left :=
  pullback.fst U.obj.hom fst

/-- The projection of the base change of `V` to `V`. -/
private noncomputable def baseChangeSnd :
    ((pullbackEquivariantSnd h ha).obj V).cover.obj.left ⟶ V.obj.left :=
  pullback.fst V.obj.hom snd

private theorem isPullback_baseChangeFst : IsPullback (baseChangeFst h ha U) (((pullbackEquivariant
    fst (Scheme.partialFrobenius_fst h ha)).obj U).cover.obj.hom) U.obj.hom fst :=
  .of_hasPullback U.obj.hom fst

private theorem isPullback_baseChangeSnd : IsPullback (baseChangeSnd h ha V)
    (((pullbackEquivariantSnd h ha).obj V).cover.obj.hom) V.obj.hom snd :=
  .of_hasPullback V.obj.hom snd

private theorem act_baseChangeFst : ((pullbackEquivariant fst
    (Scheme.partialFrobenius_fst h ha)).obj U).act ≫ baseChangeFst h ha U = baseChangeFst h ha U :=
  pullback.mapSnd_fst ..

private theorem act_baseChangeSnd :
    ((pullbackEquivariantSnd h ha).obj V).act ≫ baseChangeSnd h ha V =
      baseChangeSnd h ha V ≫ Scheme.qPowerFrobenius k (V.obj.hom ≫ g) a ha :=
  pullbackEquivariantSnd_obj_act_fst h ha V

/-- **The external product** `U ×_k V` of finite étale covers `U` of `X` and `V` of `Y`: the product
of their base changes in the category of finite étale covers of `X ×_k Y` equivariant for the
partial Frobenius. -/
noncomputable abbrev externalProduct : Equivariant (Scheme.partialFrobenius h ha) :=
  (pullbackEquivariant fst (Scheme.partialFrobenius_fst h ha)).obj U ⨯
    (pullbackEquivariantSnd h ha).obj V

/-- The projection of the external product `U ×_k V` to `U`. -/
noncomputable def externalProductFst : (externalProduct h ha U V).cover.obj.left ⟶ U.obj.left :=
  (prod.fst : externalProduct h ha U V ⟶ _).hom.hom.left ≫ baseChangeFst h ha U

/-- The projection of the external product `U ×_k V` to `V`. -/
noncomputable def externalProductSnd : (externalProduct h ha U V).cover.obj.left ⟶ V.obj.left :=
  (prod.snd : externalProduct h ha U V ⟶ _).hom.hom.left ≫ baseChangeSnd h ha V

/-- The scheme underlying the external product of `U` and `V` is `U ×_k V`. -/
theorem isPullback_externalProduct :
    IsPullback (externalProductFst h ha U V) (externalProductSnd h ha U V) (U.obj.hom ≫ f)
      (V.obj.hom ≫ g) :=
  ((Equivariant.isPullback_of_isLimit_binaryFan (prodIsProd _ _)).paste_vert
    (isPullback_baseChangeSnd h ha V).flip).paste_horiz
      ((isPullback_baseChangeFst h ha U).paste_vert h)

/-- The structure morphism `U ×_k V ⟶ X ×_k Y` is that of `U` on the first factor. -/
@[reassoc]
theorem externalProduct_hom_fst : (externalProduct h ha U V).cover.obj.hom ≫ fst =
    externalProductFst h ha U V ≫ U.obj.hom := by
  rw [externalProductFst, Category.assoc, (isPullback_baseChangeFst h ha U).w,
    ← Over.w (prod.fst : externalProduct h ha U V ⟶ _).hom.hom, Category.assoc]

/-- The structure morphism `U ×_k V ⟶ X ×_k Y` is that of `V` on the second factor. -/
@[reassoc]
theorem externalProduct_hom_snd : (externalProduct h ha U V).cover.obj.hom ≫ snd =
    externalProductSnd h ha U V ≫ V.obj.hom := by
  rw [externalProductSnd, Category.assoc, (isPullback_baseChangeSnd h ha V).w,
    ← Over.w (prod.snd : externalProduct h ha U V ⟶ _).hom.hom, Category.assoc]

/-- The endomorphism of the external product `U ×_k V` is the partial Frobenius `id × Frob_V`. -/
theorem externalProduct_act : (externalProduct h ha U V).act =
    Scheme.partialFrobenius (isPullback_externalProduct h ha U V) ha := by
  apply (isPullback_externalProduct h ha U V).hom_ext
  · rw [Scheme.partialFrobenius_fst, externalProductFst, Equivariant.Hom.comm_assoc,
      act_baseChangeFst]
  · rw [Scheme.partialFrobenius_snd, externalProductSnd, Equivariant.Hom.comm_assoc,
      act_baseChangeSnd, Category.assoc]

/-- The external product of connected finite étale covers of `X` and of `Y` is a connected
equivariant cover of `X ×_k Y`. -/
theorem isConnected_externalProduct [IsConnected U] [IsConnected V] :
    IsConnected (externalProduct h ha U V) := by
  have : ConnectedSpace U.obj.left := (isConnected_iff_connectedSpace U).mp ‹_›
  have : ConnectedSpace V.obj.left := (isConnected_iff_connectedSpace V).mp ‹_›
  have hS := isPullback_externalProduct h ha U V
  refine (Equivariant.isConnected_iff _).mpr ⟨?_, fun W hW hWact ↦ ?_⟩
  · have : Surjective (externalProductFst h ha U V) :=
      MorphismProperty.of_isPullback hS.flip inferInstance
    obtain ⟨x⟩ : Nonempty U.obj.left := inferInstance
    exact ⟨((externalProductFst h ha U V).surjective x).choose⟩
  · exact Scheme.eq_empty_or_eq_univ_of_partialFrobenius_preimage_eq_self hS ha hW
      (externalProduct_act h ha U V ▸ hWact)

end ExternalProduct

/-- **Equivariant covers are quotients of external products.** Let `X` be preconnected and smooth
over `k` and `Y` integral and normal. For every finite étale cover `T` of `X ×_k Y` equivariant for
the partial Frobenius, there are finite étale covers `U` of `X` and `V` of `Y` with an equivariant
epimorphism `U ×_k V ⟶ T`. -/
theorem exists_epi_externalProduct [PreconnectedSpace X] [Smooth f] [IsIntegral Y]
    [IsNormalScheme Y] (T : Equivariant (Scheme.partialFrobenius h ha)) :
    ∃ (U : FiniteEtaleScheme X) (V : FiniteEtaleScheme Y) (β : externalProduct h ha U V ⟶ T),
      Epi β := by
  obtain hX | hX := isEmpty_or_nonempty X
  · -- If `X` is empty, all equivariant covers are empty.
    have hE (T : Equivariant (Scheme.partialFrobenius h ha)) : IsEmpty T.cover.obj.left :=
      ⟨fun t ↦ hX.false ((T.cover.obj.hom ≫ fst) t)⟩
    obtain ⟨h₀⟩ := (Equivariant.isInitial_iff_isEmpty (externalProduct h ha (⊥_ _) (⊥_ _))).mpr
      (hE _)
    have : Surjective (h₀.to T).hom.hom.left := ⟨fun t ↦ ((hE T).false t).elim⟩
    exact ⟨_, _, h₀.to T, Equivariant.epi_of_surjective _⟩
  have : ConnectedSpace X := ⟨hX⟩
  obtain ⟨U, V, hU, hUV⟩ := Equivariant.exists_isGalois_forall_exists_isPullback h ha T
  obtain ⟨β, hβ, hβU, hβact⟩ := hUV (isPullback_externalProduct h ha U V)
  have hβP : β ≫ T.cover.obj.hom = (externalProduct h ha U V).cover.obj.hom := by
    apply h.hom_ext
    · rw [Category.assoc, hβU.w, externalProduct_hom_fst]
    · rw [Category.assoc, hβ, externalProduct_hom_snd]
  have : ConnectedSpace U.obj.left := (isConnected_iff_connectedSpace U).mp inferInstance
  have : Surjective β := MorphismProperty.of_isPullback hβU.flip (surjective_hom U)
  let β' : externalProduct h ha U V ⟶ T :=
    { hom := ObjectProperty.homMk (Over.homMk β hβP)
      comm := (externalProduct_act h ha U V).symm ▸ hβact }
  -- `β` is the morphism of schemes underlying `β'` by definition.
  have : Surjective β'.hom.hom.left := this
  exact ⟨U, V, β', Equivariant.epi_of_surjective β'⟩

section FundamentalGroup

/-- **Equivariant covers form a Galois category.** For connected `X` and `Y` over a finite field, so
do the finite étale covers of `X ×_k Y` equivariant for the partial Frobenius. -/
theorem galoisCategory_equivariant_partialFrobenius [ConnectedSpace X] [ConnectedSpace Y] :
    GaloisCategory (Equivariant (Scheme.partialFrobenius h ha)) :=
  have : Surjective fst := MorphismProperty.of_isPullback h.flip inferInstance
  have : Nonempty P := ⟨(fst.surjective (Classical.arbitrary X)).choose⟩
  Equivariant.galoisCategory fun _ ↦
    Scheme.eq_empty_or_eq_univ_of_partialFrobenius_preimage_eq_self h ha

variable [PreconnectedSpace X] {Ω : Type u} [Field Ω] [IsSepClosed Ω] (z : Spec (.of Ω) ⟶ P)

/-- For connected `X` and `Y` over a finite field, the geometric fibre at any geometric point of
`X ×_k Y` is a fibre functor on the finite étale covers equivariant for the partial Frobenius. -/
theorem fiberFunctor_equivariant_partialFrobenius [PreconnectedSpace Y] :
    FiberFunctor (Equivariant.forget (Scheme.partialFrobenius h ha) ⋙ fiber z) :=
  Equivariant.fiberFunctor_forget_comp_fiber (fun _ ↦
    Scheme.eq_empty_or_eq_univ_of_partialFrobenius_preimage_eq_self h ha) z

variable [Smooth f] [IsIntegral Y] [IsNormalScheme Y]

/-- **Drinfeld's lemma for fundamental groups.** Let `X` be connected and smooth over a finite field
`k`, and `Y` integral and normal. The fundamental group at `z` of the category of finite étale
covers of `X ×_k Y` equivariant for the partial Frobenius is the product of the étale fundamental
groups `π₁(X)` and `π₁(Y)` at the images of `z`. -/
noncomputable def autEquivariantFiberEquivProd :
    Aut (Equivariant.forget (Scheme.partialFrobenius h ha) ⋙ fiber z) ≃ₜ*
      Aut (fiber (z ≫ fst)) × Aut (fiber (z ≫ snd)) :=
  have := fiberFunctor_equivariant_partialFrobenius h ha z
  autProdEquiv (fun U V _ _ ↦ isConnected_externalProduct h ha U V)
    (fun T _ ↦ have ⟨U, V, β, hβ⟩ := exists_epi_externalProduct h ha T
      ⟨U, V, _, 𝟙 _, β, inferInstance, hβ⟩)
    (pullbackEquivariantCompFiberIso fst (Scheme.partialFrobenius_fst h ha) z)
    (pullbackEquivariantSndCompFiberIso h ha z)

/-- An automorphism `σ` of the fibre functor on equivariant covers acts on the fibres of finite
étale `X`-schemes through the first component of `autEquivariantFiberEquivProd`. -/
theorem autEquivariantFiberEquivProd_apply_fst_smul
    (σ : Aut (Equivariant.forget (Scheme.partialFrobenius h ha) ⋙ fiber z))
    {U : FiniteEtaleScheme X}
    (y : (Equivariant.forget (Scheme.partialFrobenius h ha) ⋙ fiber z).obj
      ((pullbackEquivariant fst (Scheme.partialFrobenius_fst h ha)).obj U)) :
    (autEquivariantFiberEquivProd h ha z σ).1 •
        (pullbackEquivariantCompFiberIso fst (Scheme.partialFrobenius_fst h ha) z).hom.app U y =
      (pullbackEquivariantCompFiberIso fst (Scheme.partialFrobenius_fst h ha) z).hom.app U
        (σ • y) :=
  have := fiberFunctor_equivariant_partialFrobenius h ha z
  autProdEquiv_apply_fst_smul _ _ _ _ σ y

/-- An automorphism `σ` of the fibre functor on equivariant covers acts on the fibres of finite
étale `Y`-schemes through the second component of `autEquivariantFiberEquivProd`. -/
theorem autEquivariantFiberEquivProd_apply_snd_smul
    (σ : Aut (Equivariant.forget (Scheme.partialFrobenius h ha) ⋙ fiber z))
    {V : FiniteEtaleScheme Y}
    (y : (Equivariant.forget (Scheme.partialFrobenius h ha) ⋙ fiber z).obj
      ((pullbackEquivariantSnd h ha).obj V)) :
    (autEquivariantFiberEquivProd h ha z σ).2 •
        (pullbackEquivariantSndCompFiberIso h ha z).hom.app V y =
      (pullbackEquivariantSndCompFiberIso h ha z).hom.app V (σ • y) :=
  have := fiberFunctor_equivariant_partialFrobenius h ha z
  autProdEquiv_apply_snd_smul _ _ _ _ σ y

/-- **Drinfeld's lemma for finite étale covers.** Let `X` be connected and smooth over a finite
field `k`, and `Y` integral and normal, with a geometric point `z` of `X ×_k Y`. The finite étale
covers of `X ×_k Y` equivariant for the partial Frobenius `id × Frob_Y` are equivalent to the finite
sets with a continuous action of `π₁(X) × π₁(Y)`. The set of a cover is its geometric fibre at
`z`. -/
-- Exposed, since the two sides of `pullbackEquivariantCompEquivContActionIso_hom_app_hom_hom` have
-- the same type only by unfolding `equivariantEquivContAction`.
@[expose]
noncomputable def equivariantEquivContAction :
    Equivariant (Scheme.partialFrobenius h ha) ≌
      ContAction FintypeCat (Aut (fiber (z ≫ fst)) × Aut (fiber (z ≫ snd))) :=
  have := fiberFunctor_equivariant_partialFrobenius h ha z
  equivContActionProd (fun U V _ _ ↦ isConnected_externalProduct h ha U V)
    (fun T _ ↦ have ⟨U, V, β, hβ⟩ := exists_epi_externalProduct h ha T
      ⟨U, V, _, 𝟙 _, β, inferInstance, hβ⟩)
    (pullbackEquivariantCompFiberIso fst (Scheme.partialFrobenius_fst h ha) z)
    (pullbackEquivariantSndCompFiberIso h ha z)

/-- The set underlying the image of an equivariant cover is its geometric fibre. -/
theorem equivariantEquivContAction_functor_comp_forget :
    (equivariantEquivContAction h ha z).functor ⋙ ObjectProperty.ι _ ⋙ Action.forget _ _ =
      Equivariant.forget _ ⋙ fiber z :=
  (rfl)

/-- Under Drinfeld's lemma, the base change of a finite étale `X`-scheme corresponds to its fibre,
with `π₁(X) × π₁(Y)` acting through `π₁(X)`. -/
noncomputable def pullbackEquivariantCompEquivContActionIso :
    pullbackEquivariant fst (Scheme.partialFrobenius_fst h ha) ⋙
        (equivariantEquivContAction h ha z).functor ≅
      functorToContAction (fiber (z ≫ fst)) ⋙ ContAction.res _ (.fst _ _) :=
  have := fiberFunctor_equivariant_partialFrobenius h ha z
  compEquivContActionProdFstIso _ _ _ _

/-- Under Drinfeld's lemma, the base change of a finite étale `Y`-scheme corresponds to its fibre,
with `π₁(X) × π₁(Y)` acting through `π₁(Y)`. -/
noncomputable def pullbackEquivariantSndCompEquivContActionIso :
    pullbackEquivariantSnd h ha ⋙ (equivariantEquivContAction h ha z).functor ≅
      functorToContAction (fiber (z ≫ snd)) ⋙ ContAction.res _ (.snd _ _) :=
  have := fiberFunctor_equivariant_partialFrobenius h ha z
  compEquivContActionProdSndIso _ _ _ _

/-- The components of `pullbackEquivariantCompEquivContActionIso` are those of
`pullbackEquivariantCompFiberIso`. -/
@[simp]
theorem pullbackEquivariantCompEquivContActionIso_hom_app_hom_hom (U : FiniteEtaleScheme X) :
    ((pullbackEquivariantCompEquivContActionIso h ha z).hom.app U).hom.hom =
      (pullbackEquivariantCompFiberIso fst (Scheme.partialFrobenius_fst h ha) z).hom.app U :=
  have := fiberFunctor_equivariant_partialFrobenius h ha z
  compEquivContActionProdFstIso_hom_app_hom_hom _ _ _ _ U

/-- The components of `pullbackEquivariantSndCompEquivContActionIso` are those of
`pullbackEquivariantSndCompFiberIso`. -/
@[simp]
theorem pullbackEquivariantSndCompEquivContActionIso_hom_app_hom_hom (V : FiniteEtaleScheme Y) :
    ((pullbackEquivariantSndCompEquivContActionIso h ha z).hom.app V).hom.hom =
      (pullbackEquivariantSndCompFiberIso h ha z).hom.app V :=
  have := fiberFunctor_equivariant_partialFrobenius h ha z
  compEquivContActionProdSndIso_hom_app_hom_hom _ _ _ _ V

end FundamentalGroup

end TauCeti.FiniteEtaleScheme
