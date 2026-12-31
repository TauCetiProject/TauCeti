/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AbelianScheme.AbelianVariety
public import TauCeti.AlgebraicGeometry.AbelianVariety.Hom.FieldMap

/-!
# Homomorphisms over an extension field and base change of abelian schemes

Let `A` and `B` be abelian varieties over a field `K` and `L / K` a field extension. The base change
`A_L` can be formed as an abelian variety or, along `Spec L ⟶ Spec K`, as an abelian scheme. The two
agree (`AbelianScheme.ofAbelianVariety_baseChange`), and this file compares the homomorphisms: the
extension of scalars of a homomorphism over `K` and the transport along a map `L →ₐ[K] M` of
extensions of `K` become the base change and the pullback of homomorphisms of abelian schemes. So
results on abelian schemes over a general base apply to homomorphisms over extension fields.

## Main definitions

* `AbelianVariety.homBaseChangeEquiv`: the bijection between the homomorphisms `A_L ⟶ B_L` of
  abelian varieties and of abelian schemes.

## Main results

* `AbelianVariety.toOverHom_homBaseChangeEquiv`: the underlying morphism over `Spec L`.
* `AbelianVariety.homBaseChangeEquiv_id` and `AbelianVariety.homBaseChangeEquiv_comp`: compatibility
  with identities and composition.
* `AbelianVariety.homBaseChangeEquiv_baseChange`: compatibility with base change from `K` to `L`.
* `AbelianVariety.homBaseChangeEquiv_homMapField`: compatibility with transport along `L →ₐ[K] M`.
-/

public section

open CategoryTheory Limits AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry.AbelianVariety

universe u

variable {K : Type u} [Field K] {A B C : AbelianVariety K}
variable {L M : Type u} [Field L] [Algebra K L] [Field M] [Algebra K M]

/-- A homomorphism `A_L ⟶ B_L`, as a morphism between the pullbacks of `A` and `B` to `Spec L`. -/
private noncomputable def pullbackHom (f : A.baseChange L ⟶ B.baseChange L) :
    (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap K L)))).obj A.toOver ⟶
      (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap K L)))).obj B.toOver :=
  eqToHom (baseChange_toOver A L).symm ≫ Hom.toOverHom f ≫ eqToHom (baseChange_toOver B L)

variable (A B L) in
/-- **Homomorphisms `A_L ⟶ B_L` of abelian varieties are homomorphisms between the base changes of
the abelian schemes `A` and `B`** along `Spec L ⟶ Spec K`. This compares the base change of abelian
varieties along `L / K` with the base change of abelian schemes. It does not change the underlying
morphism over `Spec L` (`AbelianVariety.toOverHom_homBaseChangeEquiv`). -/
noncomputable def homBaseChangeEquiv : (A.baseChange L ⟶ B.baseChange L) ≃
    ((AbelianScheme.ofAbelianVariety A).baseChange
        (Spec.map (CommRingCat.ofHom (algebraMap K L))) ⟶
      (AbelianScheme.ofAbelianVariety B).baseChange
        (Spec.map (CommRingCat.ofHom (algebraMap K L)))) :=
  (Functor.FullyFaithful.ofFullyFaithful AbelianScheme.ofAbelianVarietyFunctor).homEquiv.trans <|
    (eqToIso (AbelianScheme.ofAbelianVariety_baseChange A L)).homCongr
      (eqToIso (AbelianScheme.ofAbelianVariety_baseChange B L))

/-- `AbelianVariety.homBaseChangeEquiv` does not change the underlying morphism over `Spec L`, up to
the identification of the two base changes. -/
theorem toOverHom_homBaseChangeEquiv (f : A.baseChange L ⟶ B.baseChange L) :
    AbelianScheme.toOverHom (homBaseChangeEquiv A B L f) =
      eqToHom congr(($(AbelianScheme.ofAbelianVariety_baseChange A L)).toOver).symm ≫
        Hom.toOverHom f ≫
          eqToHom congr(($(AbelianScheme.ofAbelianVariety_baseChange B L)).toOver) := by
  -- By definition, the equivalence is the functor `ofAbelianVarietyFunctor` followed by conjugation
  -- with the isomorphisms `eqToIso (ofAbelianVariety_baseChange _ L)`.
  refine (AbelianScheme.toOverHom_comp _ _).trans <| congrArg₂ (· ≫ ·)
    (eqToHom_map AbelianScheme.toOverFunctor
      (AbelianScheme.ofAbelianVariety_baseChange A L).symm) ?_
  exact (AbelianScheme.toOverHom_comp _ _).trans <| congrArg₂ (· ≫ ·)
    (AbelianScheme.toOverHom_ofAbelianVarietyFunctor_map f)
    (eqToHom_map AbelianScheme.toOverFunctor (AbelianScheme.ofAbelianVariety_baseChange B L))

/-- The morphism underlying `AbelianVariety.homBaseChangeEquiv`, between the pullbacks of `A` and
`B` to `Spec L`. -/
private theorem toOverHom_homBaseChangeEquiv_eq_pullbackHom (f : A.baseChange L ⟶ B.baseChange L) :
    AbelianScheme.toOverHom (homBaseChangeEquiv A B L f) = pullbackHom f :=
  -- The two sides differ only in how the pullbacks are written: `((ofAbelianVariety A).baseChange
  -- q).toOver` is by definition `(Over.pullback q).obj A.toOver`.
  toOverHom_homBaseChangeEquiv f

/-- `AbelianVariety.homBaseChangeEquiv` preserves identities. -/
@[simp]
theorem homBaseChangeEquiv_id : homBaseChangeEquiv A A L (𝟙 (A.baseChange L)) = 𝟙 _ :=
  -- By definition, the equivalence is a functor followed by conjugation with isomorphisms.
  let e := eqToIso (AbelianScheme.ofAbelianVariety_baseChange A L)
  congr(e.homCongr e $(AbelianScheme.ofAbelianVarietyFunctor.map_id _)).trans <|
    congr(e.inv ≫ $(Category.id_comp e.hom)).trans e.inv_hom_id

/-- `AbelianVariety.homBaseChangeEquiv` preserves composition. -/
@[simp]
theorem homBaseChangeEquiv_comp (f : A.baseChange L ⟶ B.baseChange L)
    (g : B.baseChange L ⟶ C.baseChange L) :
    homBaseChangeEquiv A C L (f ≫ g) =
      homBaseChangeEquiv A B L f ≫ homBaseChangeEquiv B C L g :=
  -- As above, by the definition of the equivalence.
  (congrArg (Iso.homCongr _ _) (AbelianScheme.ofAbelianVarietyFunctor.map_comp f g)).trans
    (Iso.homCongr_comp _ _ _ _ _)

/-- The inverse of `AbelianVariety.homBaseChangeEquiv` preserves identities. -/
@[simp]
theorem homBaseChangeEquiv_symm_id : (homBaseChangeEquiv A A L).symm (𝟙 _) = 𝟙 (A.baseChange L) :=
  (Equiv.symm_apply_eq _).mpr homBaseChangeEquiv_id.symm

/-- The inverse of `AbelianVariety.homBaseChangeEquiv` preserves composition. -/
@[simp]
theorem homBaseChangeEquiv_symm_comp
    (f : (AbelianScheme.ofAbelianVariety A).baseChange
        (Spec.map (CommRingCat.ofHom (algebraMap K L))) ⟶
      (AbelianScheme.ofAbelianVariety B).baseChange
        (Spec.map (CommRingCat.ofHom (algebraMap K L))))
    (g : (AbelianScheme.ofAbelianVariety B).baseChange
        (Spec.map (CommRingCat.ofHom (algebraMap K L))) ⟶
      (AbelianScheme.ofAbelianVariety C).baseChange
        (Spec.map (CommRingCat.ofHom (algebraMap K L)))) :
    (homBaseChangeEquiv A C L).symm (f ≫ g) =
      (homBaseChangeEquiv A B L).symm f ≫ (homBaseChangeEquiv B C L).symm g :=
  (Equiv.symm_apply_eq _).mpr (by simp)

/-- `AbelianVariety.homBaseChangeEquiv` is compatible with the base change of homomorphisms from `K`
to `L`. -/
theorem homBaseChangeEquiv_baseChange (g : A ⟶ B) :
    homBaseChangeEquiv A B _ (Hom.baseChange g L) =
      (AbelianScheme.baseChangeFunctor _).map (AbelianScheme.ofAbelianVarietyFunctor.map g) := by
  have h : pullbackHom (Hom.baseChange g L) =
      (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap K L)))).map (Hom.toOverHom g) := by
    simp [pullbackHom]
  apply AbelianScheme.toOverHom_injective
  rw [toOverHom_homBaseChangeEquiv_eq_pullbackHom, h]
  -- As above, the pullbacks are written differently on the two sides, so `rw` fails here.
  exact ((AbelianScheme.toOverHom_baseChangeFunctor_map _ _).trans <| congrArg (Over.pullback _).map
    (AbelianScheme.toOverHom_ofAbelianVarietyFunctor_map g)).symm

/-- The identification of the total spaces of `A_L`, constructed as an abelian scheme and as an
abelian variety. -/
private noncomputable def totalIso (A : AbelianVariety K) (L : Type u) [Field L] [Algebra K L] :
    ((AbelianScheme.ofAbelianVariety A).baseChange
      (Spec.map (CommRingCat.ofHom (algebraMap K L)))).toOver.left ⟶ (A.baseChange L).toScheme :=
  (eqToHom (baseChange_toOver A L).symm).left

private theorem totalIso_baseChangeπ (A : AbelianVariety K) (L : Type u) [Field L] [Algebra K L] :
    totalIso A L ≫ A.baseChangeπ L = (AbelianScheme.ofAbelianVariety A).baseChangeπ _ := by
  rw [baseChangeπ_def, totalIso, Over.eqToHom_left]
  -- `((ofAbelianVariety A).baseChange q).toOver.left` is by definition the pullback in
  -- `baseChange_toOver`; `rw` and `simp` do not identify the two.
  exact (eqToHom_trans_assoc _ _ _).trans <| (Category.id_comp _).trans
    (AbelianScheme.baseChangeπ_def (AbelianScheme.ofAbelianVariety A) _).symm

private theorem totalIso_hom (A : AbelianVariety K) (L : Type u) [Field L] [Algebra K L] :
    totalIso A L ≫ (A.baseChange L).toOver.hom = ((AbelianScheme.ofAbelianVariety A).baseChange
      (Spec.map (CommRingCat.ofHom (algebraMap K L)))).toOver.hom :=
  -- `totalIso` is by definition the morphism of schemes underlying this `eqToHom`.
  Over.w (eqToHom (baseChange_toOver A L).symm)

private theorem homBaseChangeEquiv_left_baseChangeπ (f : A.baseChange L ⟶ B.baseChange L) :
    (AbelianScheme.toOverHom (homBaseChangeEquiv A B _ f)).left ≫
        (AbelianScheme.ofAbelianVariety B).baseChangeπ _ =
      totalIso A L ≫ Hom.toSchemeHom f ≫ B.baseChangeπ L := by
  have h : (AbelianScheme.toOverHom (homBaseChangeEquiv A B _ f)).left ≫ totalIso B L =
      totalIso A L ≫ Hom.toSchemeHom f := by
    have h' : pullbackHom f ≫ eqToHom (baseChange_toOver B L).symm =
        eqToHom (baseChange_toOver A L).symm ≫ Hom.toOverHom f := by simp [pullbackHom]
    rw [toOverHom_homBaseChangeEquiv_eq_pullbackHom]
    -- By definition, `totalIso` is the morphism of schemes underlying the `eqToHom` in `h'`.
    exact congr(($h').left)
  -- Substitute `h` and `totalIso_baseChangeπ`, as terms because of the two forms of the pullback.
  exact congr(_ ≫ $(totalIso_baseChangeπ B L)).symm.trans <| (Category.assoc _ _ _).symm.trans <|
    congr($h ≫ _).trans (Category.assoc _ _ _)

/-- Under `AbelianVariety.homBaseChangeEquiv`, transport along `τ : L →ₐ[K] M` is the pullback along
`Spec M ⟶ Spec L` of homomorphisms between base changes of abelian schemes. -/
theorem homBaseChangeEquiv_homMapField (τ : L →ₐ[K] M) (f : A.baseChange L ⟶ B.baseChange L) :
    homBaseChangeEquiv A B _ (homMapField τ f) =
      AbelianScheme.baseChangeHomOfComp (homBaseChangeEquiv A B _ f)
        (Spec.map (CommRingCat.ofHom (τ : L →+* M))) (Spec.map_algHom_comp_map_algebraMap τ)
        (Spec.map_algHom_comp_map_algebraMap τ) := by
  have h : totalIso A M ≫ A.baseChangeMap τ =
      (AbelianScheme.ofAbelianVariety A).baseChangeMap (Spec.map (CommRingCat.ofHom (τ : L →+* M)))
        (Spec.map_algHom_comp_map_algebraMap τ) ≫ totalIso A L := by
    apply (A.isPullback_baseChangeπ L).hom_ext
    · rw [Category.assoc, Category.assoc, baseChangeMap_baseChangeπ, totalIso_baseChangeπ,
        totalIso_baseChangeπ]
      exact (AbelianScheme.baseChangeMap_baseChangeπ ..).symm
    · simp only [Category.assoc, baseChangeMap_hom, totalIso_hom,
        AbelianScheme.baseChangeMap_hom, reassoc_of% totalIso_hom, AlgHom.toRingHom_eq_coe]
  apply AbelianScheme.hom_ext_baseChangeπ
  rw [AbelianScheme.baseChangeHomOfComp_left_baseChangeπ, homBaseChangeEquiv_left_baseChangeπ,
    homBaseChangeEquiv_left_baseChangeπ, toSchemeHom_homMapField_baseChangeπ, reassoc_of% h]
  -- The two sides differ only in how the intermediate object of the composite is written.
  rfl

end TauCeti.AlgebraicGeometry.AbelianVariety
