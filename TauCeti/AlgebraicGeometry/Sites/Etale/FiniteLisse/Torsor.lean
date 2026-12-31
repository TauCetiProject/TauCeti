/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Sites.Etale.ConstantSheaf.Representation
public import TauCeti.AlgebraicGeometry.Sites.Etale.ModuleSheaf
public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.ContractedProduct.Linear
public import TauCeti.RepresentationTheory.LinearCharacter.Basic

/-!
# Lisse sheaves attached to a torsor and a representation

Let `S` be a scheme, `G` a group and `P` a torsor on the small étale site of `S` under the constant
sheaf of groups `G`. A representation `ρ` of `G` on a `Λ`-module `N` turns `P` into an étale sheaf
of `Λ`-modules `P ×^G N` on `S`, the twist of the constant sheaf `N` by `P`
(`CategoryTheory.Sheaf.Torsor.associatedSheaf`). Over an étale `S`-scheme over which `P` has a
section it is the constant sheaf `N`, so it is locally constant with stalks isomorphic to `N`, and
it is finite lisse if `N` is finitely generated.

For a character `χ : G →* Λˣ`, acting on `Λ` by multiplication, this gives the sheaf `P ×^G Λ(χ)`
(`CategoryTheory.Sheaf.Torsor.characterSheaf`), which is finite lisse of rank one. For the Lang
torsor of a commutative algebraic group over a finite field and a character of its group of rational
points, these are the character sheaves of Deligne's *Sommes trigonométriques*, up to replacing `χ`
by `χ⁻¹` according to the convention chosen; the Artin–Schreier sheaves are the case of the additive
group.

Nothing is assumed about the order of `G` or the characteristic of `Λ`.

## Main declarations

* `CategoryTheory.Sheaf.Torsor.associatedSheaf P ρ`: the sheaf of `Λ`-modules `P ×^G N`.
* `CategoryTheory.Sheaf.Torsor.associatedSheafIsoLinearContractedProduct`: it is the twist by `P` of
  the constant sheaf `N` with the action of `G` through `ρ`
  (`AlgebraicGeometry.Scheme.etaleRepresentationSheaf S ρ`).
* `CategoryTheory.Sheaf.Torsor.associatedSheafLinearEquiv`: a section of `P` over `U` identifies
  the sections of `P ×^G N` over `U` with the locally constant functions `U → N`.
* `CategoryTheory.Sheaf.Torsor.characterSheaf P χ`: the sheaf `P ×^G Λ(χ)`.

## Main results

* `CategoryTheory.Sheaf.Torsor.isFiniteLisse_associatedSheaf`,
  `CategoryTheory.Sheaf.Torsor.nonempty_etaleStalk_associatedSheaf_iso`: `P ×^G N` is finite lisse
  for `N` finitely generated, with stalks isomorphic to `N`.
* `CategoryTheory.Sheaf.Torsor.isFiniteLisse_characterSheaf`,
  `CategoryTheory.Sheaf.Torsor.nonempty_etaleStalk_characterSheaf_iso`: `P ×^G Λ(χ)` is finite
  lisse of rank one.
* `CategoryTheory.Sheaf.Torsor.associatedSheafTrivialIso`,
  `CategoryTheory.Sheaf.Torsor.associatedSheafIsoOfIsTrivial`,
  `CategoryTheory.Sheaf.Torsor.characterSheafTrivialIso`,
  `CategoryTheory.Sheaf.Torsor.characterSheafOneIso`: the associated sheaf is constant if the
  torsor or the representation is trivial.
* `CategoryTheory.Sheaf.Torsor.nonempty_associatedSheaf_iso_of_mk_eq`: the isomorphism class of the
  associated sheaf depends only on the class of the torsor in `NonabelianH1`.
* `CategoryTheory.Sheaf.Torsor.associatedSheafMapIso`,
  `CategoryTheory.Sheaf.Torsor.characterSheafMapIso`: compatibility with extension of the structure
  group along `φ : G →* G'`.

## References

* P. Deligne, *SGA 4½*, Applications de la formule des traces aux sommes trigonométriques, §1.
-/

public section

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry Scheme

namespace CategoryTheory.Sheaf.Torsor

open TauCeti.AlgebraicGeometry.Scheme

variable {S : Scheme.{u}} {G : Type u} [Group G]

section Representation

variable {Λ : Type u} [Ring Λ] {N : Type u} [AddCommGroup N] [Module Λ N]

/-- The **sheaf associated to a torsor and a representation**: for a torsor `P` on the small étale
site of `S` under the constant sheaf of groups `G`, and a representation `ρ` of `G` on a `Λ`-module
`N`, the étale sheaf of `Λ`-modules `P ×^G N` obtained by twisting the constant sheaf `N` by `P`
through `ρ`. -/
noncomputable def associatedSheaf (P : Torsor (etaleLocallyConstantGrpSheaf S G))
    (ρ : Representation Λ G N) : Sheaf (smallEtaleTopology S) (ModuleCat.{u} Λ) :=
  P.linearContractedProduct (etaleRepresentationSheaf S ρ)

variable (P : Torsor (etaleLocallyConstantGrpSheaf S G)) (ρ : Representation Λ G N)

/-- A section `p` of the torsor `P` over `U` identifies the sections of `P ×^G N` over `U` with the
locally constant functions `U → N`, by `s ↦ [p, s]`. -/
noncomputable def associatedSheafLinearEquiv {U : S.Etaleᵒᵖ} (p : P.sheaf.obj.obj U) :
    LocallyConstant U.unop.left N ≃ₗ[Λ] (P.associatedSheaf ρ).obj.obj U :=
  contractedProductLinearEquiv (M := etaleRepresentationSheaf S ρ) p

/-- The sheaf associated to `P` and `ρ` is the twist by `P` of the constant sheaf `N` with the
action of `G` through `ρ`. Through this isomorphism the universal property of the twist
(`linearContractedProductDesc`) and the description of its global sections
(`linearContractedProductSectionsEquiv`) apply to `P ×^G N`. -/
noncomputable def associatedSheafIsoLinearContractedProduct :
    P.associatedSheaf ρ ≅ P.linearContractedProduct (etaleRepresentationSheaf S ρ) :=
  Iso.refl _

/-- The isomorphism `associatedSheafIsoLinearContractedProduct` sends the class `[p, s]` of
`associatedSheafLinearEquiv` to the class `[p, s]` of `contractedProductLinearEquiv`. -/
@[simp]
lemma associatedSheafIsoLinearContractedProduct_hom_hom_app {U : S.Etaleᵒᵖ}
    (p : P.sheaf.obj.obj U) (s : LocallyConstant U.unop.left N) :
    (P.associatedSheafIsoLinearContractedProduct ρ).hom.hom.app U
        (P.associatedSheafLinearEquiv ρ p s) =
      contractedProductLinearEquiv (M := etaleRepresentationSheaf S ρ) p s :=
  (rfl)

-- In the statements below, a section of a constant sheaf is by definition a locally constant
-- function. The ascription `show (etaleLocallyConstantGrpSheaf S G).obj.obj U from g` selects the
-- action of the sheaf of groups on `P`, and `show LocallyConstant _ _ from t` presents a section as
-- a function, so that it can be evaluated.

/-- The classes of `(g • p, x ↦ ρ (g x) (s x))` and `(p, s)` agree. -/
lemma associatedSheafLinearEquiv_smul {U : S.Etaleᵒᵖ} (g : LocallyConstant U.unop.left G)
    (p : P.sheaf.obj.obj U) (s t : LocallyConstant U.unop.left N)
    (h : ∀ x, t x = ρ (g x) (s x)) :
    P.associatedSheafLinearEquiv ρ
        ((show (etaleLocallyConstantGrpSheaf S G).obj.obj U from g) • p) t =
      P.associatedSheafLinearEquiv ρ p s := by
  -- The ascriptions select the action in the bundled sheaf `etaleRepresentationSheaf S ρ`.
  obtain rfl : t = (show LocallyConstant U.unop.left N from
      (show (etaleLocallyConstantGrpSheaf S G).obj.obj U from g) •
        (show (etaleRepresentationSheaf S ρ).sheaf.obj.obj U from s)) :=
    LocallyConstant.ext fun x ↦ (h x).trans (etaleRepresentationSheaf_smul_apply S ρ g s x).symm
  exact contractedProductLinearEquiv_smul_smul (M := etaleRepresentationSheaf S ρ) _ p s

/-- Restriction sends the class of `(p, s)` to the class of the restrictions. -/
@[simp]
lemma associatedSheaf_map_associatedSheafLinearEquiv {U V : S.Etaleᵒᵖ} (f : U ⟶ V)
    (p : P.sheaf.obj.obj U) (s : LocallyConstant U.unop.left N) :
    (P.associatedSheaf ρ).obj.map f (P.associatedSheafLinearEquiv ρ p s) =
      P.associatedSheafLinearEquiv ρ (P.sheaf.obj.map f p) (s.comap f.unop.left.base.hom) :=
  linearContractedProduct_map_contractedProductLinearEquiv
    (M := etaleRepresentationSheaf S ρ) f p s

/-- The sheaf associated to a torsor and a representation on `N` is étale locally isomorphic to the
constant sheaf with value `N`. -/
theorem isLocallyConstantIn_associatedSheaf :
    (P.associatedSheaf ρ).IsLocallyConstantIn (smallEtaleTopology S)
      fun M : ModuleCat.{u} Λ ↦ Nonempty (M ≅ ModuleCat.of Λ N) :=
  P.isLocallyConstantIn_linearContractedProduct (etaleRepresentationSheaf S ρ)
    ((isLocallyConstantIn_constantSheaf ⟨Iso.refl _⟩).of_iso
      (constantSheafIsoEtaleLocallyConstantModuleSheaf S Λ N))

/-- **The sheaf associated to a torsor and a representation on a finitely generated module is finite
lisse.** The order of `G` and the characteristic of `Λ` are arbitrary. -/
theorem isFiniteLisse_associatedSheaf [Module.Finite Λ N] :
    (P.associatedSheaf ρ).IsFiniteLisse :=
  (P.isLocallyConstantIn_associatedSheaf ρ).mono fun _ ⟨e⟩ ↦
    Module.Finite.equiv e.symm.toLinearEquiv

/-- The stalks at geometric points of the sheaf associated to a torsor and a representation on `N`
are isomorphic to `N`. -/
theorem nonempty_etaleStalk_associatedSheaf_iso {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (s : Spec (.of Ω) ⟶ S) :
    Nonempty ((etaleStalk Λ s).obj (P.associatedSheaf ρ) ≅ ModuleCat.of Λ N) := by
  obtain ⟨M, ⟨e⟩, ⟨e'⟩⟩ :=
    (P.isLocallyConstantIn_associatedSheaf ρ).exists_sheafFiber_iso (pointSmallEtale s)
  exact ⟨e' ≪≫ e⟩

/-- The sheaf associated to the trivial torsor and any representation on `N` is the sheaf of locally
constant functions with values in `N`, which is the constant sheaf by
`AlgebraicGeometry.Scheme.constantSheafIsoEtaleLocallyConstantModuleSheaf`. -/
noncomputable def associatedSheafTrivialIso :
    (trivial (etaleLocallyConstantGrpSheaf S G)).associatedSheaf ρ ≅
      etaleLocallyConstantModuleSheaf S Λ N :=
  linearContractedProductTrivialIso (etaleRepresentationSheaf S ρ)

/-- The isomorphism `associatedSheafTrivialIso` sends `[g, s]` to `x ↦ ρ (g x)⁻¹ (s x)`. -/
@[simp]
lemma associatedSheafTrivialIso_hom_hom_app {U : S.Etaleᵒᵖ}
    (g : LocallyConstant U.unop.left G) (s : LocallyConstant U.unop.left N) (x : U.unop.left) :
    (show LocallyConstant U.unop.left N from (associatedSheafTrivialIso ρ).hom.hom.app U
      (associatedSheafLinearEquiv (trivial (etaleLocallyConstantGrpSheaf S G)) ρ g s)) x =
      ρ (g x)⁻¹ (s x) :=
  have h :=
    linearContractedProductTrivialIso_hom_hom_app (etaleRepresentationSheaf S ρ) (U := U) g s
  (congrArg (fun t : LocallyConstant U.unop.left N ↦ t x) h).trans
    (etaleRepresentationSheaf_smul_apply S ρ g⁻¹ s x)

/-- The sheaf associated to any torsor and a representation which acts trivially on `N` is the
sheaf of locally constant functions with values in `N`, which is the constant sheaf by
`AlgebraicGeometry.Scheme.constantSheafIsoEtaleLocallyConstantModuleSheaf`. -/
noncomputable def associatedSheafIsoOfIsTrivial [ρ.IsTrivial] :
    P.associatedSheaf ρ ≅ etaleLocallyConstantModuleSheaf S Λ N :=
  P.linearContractedProductIsoOfSMulEqSelf (etaleRepresentationSheaf S ρ)
    fun U (g : LocallyConstant U.unop.left G) (s : LocallyConstant U.unop.left N) ↦
      LocallyConstant.ext fun x ↦
        (etaleRepresentationSheaf_smul_apply S ρ g s x).trans (ρ.isTrivial_apply (g x) (s x))

/-- The isomorphism `associatedSheafIsoOfIsTrivial` sends `[p, s]` to `s`. -/
@[simp]
lemma associatedSheafIsoOfIsTrivial_hom_hom_app [ρ.IsTrivial] {U : S.Etaleᵒᵖ}
    (p : P.sheaf.obj.obj U) (s : LocallyConstant U.unop.left N) :
    (P.associatedSheafIsoOfIsTrivial ρ).hom.hom.app U (P.associatedSheafLinearEquiv ρ p s) = s :=
  linearContractedProductIsoOfSMulEqSelf_hom_hom_app (etaleRepresentationSheaf S ρ) _ p s

variable {P} in
/-- Isomorphic torsors have isomorphic associated sheaves. -/
noncomputable def associatedSheafCongr {Q : Torsor (etaleLocallyConstantGrpSheaf S G)}
    (f : P ⟶ Q) : P.associatedSheaf ρ ≅ Q.associatedSheaf ρ :=
  linearContractedProductCongr (etaleRepresentationSheaf S ρ) f

variable {P} in
/-- The isomorphism induced by a morphism of torsors `f : P ⟶ Q` sends `[p, s]` to `[f p, s]`. -/
@[simp]
lemma associatedSheafCongr_hom_hom_app {Q : Torsor (etaleLocallyConstantGrpSheaf S G)}
    (f : P ⟶ Q) {U : S.Etaleᵒᵖ} (p : P.sheaf.obj.obj U) (s : LocallyConstant U.unop.left N) :
    (associatedSheafCongr ρ f).hom.hom.app U (P.associatedSheafLinearEquiv ρ p s) =
      Q.associatedSheafLinearEquiv ρ (f.hom.hom.app U p) s :=
  linearContractedProductCongr_hom_hom_app (M := etaleRepresentationSheaf S ρ) f p s

variable {P} in
/-- Up to isomorphism, the sheaf associated to `P` and `ρ` depends only on the class of `P` in
`NonabelianH1`. -/
theorem nonempty_associatedSheaf_iso_of_mk_eq {Q : Torsor (etaleLocallyConstantGrpSheaf S G)}
    (h : NonabelianH1.mk P = NonabelianH1.mk Q) :
    Nonempty (P.associatedSheaf ρ ≅ Q.associatedSheaf ρ) :=
  nonempty_linearContractedProduct_iso_of_mk_eq (etaleRepresentationSheaf S ρ) h

variable {ρ} in
/-- **Extension of the structure group.** If `ρ` is the restriction of a representation `ρ'` of `G'`
along a group homomorphism `φ : G →* G'`, then the sheaf associated to `P` and `ρ` is the sheaf
associated to `ρ'` and the `G'`-torsor obtained by pushing `P` out along `φ`. -/
noncomputable def associatedSheafMapIso {G' : Type u} [Group G'] (φ : G →* G')
    {ρ' : Representation Λ G' N} (h : ρ'.comp φ = ρ) :
    P.associatedSheaf ρ ≅ (P.map (etaleLocallyConstantGrpSheafMap S φ)).associatedSheaf ρ' :=
  P.linearContractedProductMapIso (M := etaleRepresentationSheaf S ρ)
    (M' := etaleRepresentationSheaf S ρ') (etaleLocallyConstantGrpSheafMap S φ) (Iso.refl _)
    fun U (g : LocallyConstant U.unop.left G) (s : LocallyConstant U.unop.left N) ↦
      LocallyConstant.ext fun x ↦ by
        refine (etaleRepresentationSheaf_smul_apply S ρ g s x).trans (Eq.trans ?_
          (etaleRepresentationSheaf_smul_apply S ρ'
            ((etaleLocallyConstantGrpSheafMap S φ).hom.app U g) s x).symm)
        rw [etaleLocallyConstantGrpSheafMap_hom_app, ← h]
        -- Both sides are `ρ' (φ (g x)) (s x)`, by definition of `ρ'.comp φ`, `g.map φ` and
        -- `Iso.refl`.
        rfl

variable {ρ} in
/-- The isomorphism `associatedSheafMapIso` sends `[p, s]` to `[q, s]`, where `q` is the image of
`p` in the push-out of `P`. -/
@[simp]
lemma associatedSheafMapIso_hom_hom_app {G' : Type u} [Group G'] (φ : G →* G')
    {ρ' : Representation Λ G' N} (h : ρ'.comp φ = ρ) {U : S.Etaleᵒᵖ} (p : P.sheaf.obj.obj U)
    (s : LocallyConstant U.unop.left N) :
    (P.associatedSheafMapIso φ h).hom.hom.app U (P.associatedSheafLinearEquiv ρ p s) =
      associatedSheafLinearEquiv _ ρ'
        ((P.toMap (etaleLocallyConstantGrpSheafMap S φ)).hom.app U p) s :=
  linearContractedProductMapIso_hom_hom_app (M := etaleRepresentationSheaf S ρ)
    (M' := etaleRepresentationSheaf S ρ') _ (Iso.refl _) _ p s

end Representation

section Character

variable {Λ : Type u} [CommRing Λ] (P : Torsor (etaleLocallyConstantGrpSheaf S G)) (χ : G →* Λˣ)

/-- The **rank-one lisse sheaf attached to a torsor and a character**: for a torsor `P` on the small
étale site of `S` under the constant sheaf of groups `G` and a character `χ : G →* Λˣ`, the sheaf
of `Λ`-modules `P ×^G Λ(χ)`, where `Λ(χ)` is `Λ` on which `g : G` acts by multiplication by
`χ g`. This is an abbreviation, so that the results on `associatedSheaf` apply to it. -/
noncomputable abbrev characterSheaf : Sheaf (smallEtaleTopology S) (ModuleCat.{u} Λ) :=
  P.associatedSheaf (Representation.ofLinearCharacter χ)

/-- **The transition functions of `P ×^G Λ(χ)`** are given by `χ`: changing the section of `P`
by the constant `g : G` multiplies the trivialization by `χ g⁻¹`. -/
lemma associatedSheafLinearEquiv_const_smul {U : S.Etaleᵒᵖ} (g : G) (p : P.sheaf.obj.obj U)
    (s : LocallyConstant U.unop.left Λ) :
    P.associatedSheafLinearEquiv (Representation.ofLinearCharacter χ)
        ((show (etaleLocallyConstantGrpSheaf S G).obj.obj U from
          LocallyConstant.const U.unop.left g) • p) s =
      (χ g⁻¹ : Λ) • P.associatedSheafLinearEquiv (Representation.ofLinearCharacter χ) p s := by
  rw [← _root_.map_smul]
  refine P.associatedSheafLinearEquiv_smul _ _ p _ s fun x ↦ ?_
  simp [← mul_assoc, ← Units.val_mul]

/-- **The sheaf attached to a torsor and a character is finite lisse.** -/
theorem isFiniteLisse_characterSheaf : (P.characterSheaf χ).IsFiniteLisse :=
  P.isFiniteLisse_associatedSheaf _

/-- **The sheaf attached to a torsor and a character has rank one**: its stalks at geometric points
are isomorphic to `Λ`. -/
theorem nonempty_etaleStalk_characterSheaf_iso {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (s : Spec (.of Ω) ⟶ S) :
    Nonempty ((etaleStalk Λ s).obj (P.characterSheaf χ) ≅ ModuleCat.of Λ Λ) :=
  P.nonempty_etaleStalk_associatedSheaf_iso _ s

/-- The sheaf attached to the trivial torsor and any character is the constant sheaf `Λ`. -/
noncomputable def characterSheafTrivialIso :
    (trivial (etaleLocallyConstantGrpSheaf S G)).characterSheaf χ ≅
      (constantSheaf (smallEtaleTopology S) (ModuleCat.{u} Λ)).obj (ModuleCat.of Λ Λ) :=
  associatedSheafTrivialIso _ ≪≫ (constantSheafIsoEtaleLocallyConstantModuleSheaf S Λ Λ).symm

/-- Under the identification of the constant sheaf `Λ` with locally constant functions, the
isomorphism `characterSheafTrivialIso` sends `[g, s]` to `x ↦ χ (g x)⁻¹ * s x`. -/
@[simp]
lemma constantSheafIsoEtaleLocallyConstantModuleSheaf_characterSheafTrivialIso_hom_hom_app
    {U : S.Etaleᵒᵖ} (g : LocallyConstant U.unop.left G) (s : LocallyConstant U.unop.left Λ)
    (x : U.unop.left) :
    (show LocallyConstant U.unop.left Λ from
      (constantSheafIsoEtaleLocallyConstantModuleSheaf S Λ Λ).hom.hom.app U
        ((characterSheafTrivialIso χ).hom.hom.app U
          (associatedSheafLinearEquiv (trivial (etaleLocallyConstantGrpSheaf S G))
            (Representation.ofLinearCharacter χ) g s))) x = (χ (g x)⁻¹ : Λ) * s x := by
  let e := constantSheafIsoEtaleLocallyConstantModuleSheaf S Λ Λ
  let t := associatedSheafLinearEquiv (trivial (etaleLocallyConstantGrpSheaf S G))
    (Representation.ofLinearCharacter χ) g s
  let y := (associatedSheafTrivialIso (Representation.ofLinearCharacter χ)).hom.hom.app U t
  -- `characterSheafTrivialIso χ` is `associatedSheafTrivialIso _` followed by the inverse of `e`.
  have h : e.hom.hom.app U ((characterSheafTrivialIso χ).hom.hom.app U t) = y :=
    congr($(e.inv_hom_id).hom.app U y)
  refine (congrArg (fun t : LocallyConstant U.unop.left Λ ↦ t x) h).trans
    ((associatedSheafTrivialIso_hom_hom_app _ g s x).trans ?_)
  simp

/-- The sheaf attached to any torsor and the trivial character is the constant sheaf `Λ`. -/
noncomputable def characterSheafOneIso :
    P.characterSheaf (1 : G →* Λˣ) ≅
      (constantSheaf (smallEtaleTopology S) (ModuleCat.{u} Λ)).obj (ModuleCat.of Λ Λ) :=
  have : (Representation.ofLinearCharacter (1 : G →* Λˣ)).IsTrivial := by
    rw [Representation.ofLinearCharacter_one]
    infer_instance
  P.associatedSheafIsoOfIsTrivial _ ≪≫
    (constantSheafIsoEtaleLocallyConstantModuleSheaf S Λ Λ).symm

/-- Under the identification of the constant sheaf `Λ` with locally constant functions, the
isomorphism `characterSheafOneIso` sends `[p, s]` to `s`. -/
@[simp]
lemma constantSheafIsoEtaleLocallyConstantModuleSheaf_characterSheafOneIso_hom_hom_app
    {U : S.Etaleᵒᵖ} (p : P.sheaf.obj.obj U) (s : LocallyConstant U.unop.left Λ) :
    (constantSheafIsoEtaleLocallyConstantModuleSheaf S Λ Λ).hom.hom.app U
        (P.characterSheafOneIso.hom.hom.app U
          (P.associatedSheafLinearEquiv (Representation.ofLinearCharacter 1) p s)) = s := by
  have : (Representation.ofLinearCharacter (1 : G →* Λˣ)).IsTrivial := by
    rw [Representation.ofLinearCharacter_one]
    infer_instance
  let e := constantSheafIsoEtaleLocallyConstantModuleSheaf S Λ Λ
  let t := P.associatedSheafLinearEquiv (Representation.ofLinearCharacter (1 : G →* Λˣ)) p s
  let y := (P.associatedSheafIsoOfIsTrivial
    (Representation.ofLinearCharacter (1 : G →* Λˣ))).hom.hom.app U t
  -- `characterSheafOneIso` is `associatedSheafIsoOfIsTrivial _` followed by the inverse of `e`.
  have h : e.hom.hom.app U (P.characterSheafOneIso.hom.hom.app U t) = y :=
    congr($(e.inv_hom_id).hom.app U y)
  exact h.trans (P.associatedSheafIsoOfIsTrivial_hom_hom_app _ p s)

/-- **Functoriality in the group.** For a group homomorphism `φ : G →* G'` and a character `χ'` of
`G'`, the sheaf attached to `P` and `χ' ∘ φ` is the sheaf attached to `χ'` and the `G'`-torsor
obtained by pushing `P` out along `φ`. Its values are given by
`associatedSheafMapIso_hom_hom_app`. -/
noncomputable abbrev characterSheafMapIso {G' : Type u} [Group G'] (φ : G →* G')
    (χ' : G' →* Λˣ) :
    P.characterSheaf (χ'.comp φ) ≅
      (P.map (etaleLocallyConstantGrpSheafMap S φ)).characterSheaf χ' :=
  P.associatedSheafMapIso φ (Representation.ofLinearCharacter_comp χ' φ)

end Character

end CategoryTheory.Sheaf.Torsor
