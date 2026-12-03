/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.IdealSheaf.TensorSequence
public import TauCeti.AlgebraicGeometry.LineBundle.Pullback
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Monoidal.Basic
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
import Mathlib.CategoryTheory.Yoneda
import TauCeti.AlgebraicGeometry.LineBundle.Dual

/-!
# The canonical projection morphism for a line bundle

For a morphism of schemes `f : X ⟶ Y`, a sheaf of modules `M` on `Y` and a sheaf of modules `N`
on `X`, the **canonical projection morphism**

`M ⊗ f_* N ⟶ f_* (f^* M ⊗ N)`

is the unit `M ⟶ f_* f^* M` of the pullback–pushforward adjunction, tensored with `f_* N` and
followed by the tensor comparison of the lax monoidal functor `f_*`
(`AlgebraicGeometry.Scheme.Hom.tensorPushforwardHom`). Under the adjunction it corresponds to the
tensor comparison of `f^*` followed by the counit on `N`
(`AlgebraicGeometry.Scheme.Hom.tensorPushforwardHom_transpose`), and it is an isomorphism when `M`
is an invertible sheaf (`AlgebraicGeometry.Scheme.Hom.isIso_tensorPushforwardHom`): both sides
then turn morphisms out of `M ⊗ A` into morphisms out of `A`, compatibly.

Tau Ceti's `TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pushforwardTensorLeftIso` proves the
projection formula abstractly, by uniqueness of right adjoints. The canonical morphism here is
instead given by an explicit formula, which makes its composite with restriction computable.

For the closed subscheme `ι : Z ⟶ X` cut out by an ideal sheaf `I` and a line bundle `M` on `X`,
the case `N = 𝒪_Z` identifies the restriction `M ⊗ ι_* 𝒪_Z` of `M` to `Z`, seen on `X`, with the
direct image `ι_* (ι^* M)` of the pullback
(`AlgebraicGeometry.Scheme.IdealSheafData.tensorRestrictionHom`), in such a way that the quotient
map `M ⟶ M ⊗ ι_* 𝒪_Z` becomes the adjunction unit `M ⟶ ι_* ι^* M`
(`AlgebraicGeometry.Scheme.IdealSheafData.tensorRestrictionHom_unit`). Consequently, global
sections of `ι^* M` lift to global sections of `M` as soon as `H¹(X, M ⊗ I) = 0`
(`IdealSheafData.surjective_pullbackSectionsLE_of_subsingleton_cohomology_one`).

## References

* R. Hartshorne, *Algebraic Geometry*, Exercise II.5.1(d).
* [The Stacks Project, Lemma 20.54.2](https://stacks.math.columbia.edu/tag/01E8).
* The canonical morphism and its comparison with restriction are adapted from
  [QPainleve's projection morphism](https://github.com/q-painleve-lean/QPainleve/blob/fbf24d0498f093cb364f38006b99a5182db89c71/QPainleve/AlgebraicGeometry/VectorBundle/ProjectionFormula.lean)
  and
  [restriction of a line bundle to a closed subscheme](https://github.com/q-painleve-lean/QPainleve/blob/fbf24d0498f093cb364f38006b99a5182db89c71/QPainleve/AlgebraicGeometry/IdealSheaf/Tensor/Restriction.lean)
  (Apache-2.0).
-/

public noncomputable section

open CategoryTheory MonoidalCategory Functor.OplaxMonoidal Functor.LaxMonoidal
open TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Hom

open Scheme.Modules

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

/-- The canonical projection morphism `M ⊗ f_* N ⟶ f_* (f^* M ⊗ N)`: the adjunction unit
`M ⟶ f_* f^* M` tensored with `f_* N`, followed by the tensor comparison of `f_*`. -/
def tensorPushforwardHom (M : Y.Modules) (N : X.Modules) :
    M ⊗ (pushforward f).obj N ⟶ (pushforward f).obj ((pullback f).obj M ⊗ N) :=
  (pullbackPushforwardAdjunction f).unit.app M ▷ (pushforward f).obj N ≫
    μ (pushforward f) ((pullback f).obj M) N

/-- The canonical projection morphism is the adjunction unit followed by the tensor comparison of
direct image. -/
theorem tensorPushforwardHom_def (M : Y.Modules) (N : X.Modules) :
    f.tensorPushforwardHom M N =
      (pullbackPushforwardAdjunction f).unit.app M ▷ (pushforward f).obj N ≫
        μ (pushforward f) ((pullback f).obj M) N := (rfl)

/-- Under the pullback–pushforward adjunction, the canonical projection morphism is the tensor
comparison of pullback followed by the counit on `N`. -/
@[simp]
theorem tensorPushforwardHom_transpose (M : Y.Modules) (N : X.Modules) :
    ((pullbackPushforwardAdjunction f).homEquiv _ _).symm (f.tensorPushforwardHom M N) =
      δ (pullback f) M ((pushforward f).obj N) ≫
        (pullback f).obj M ◁ (pullbackPushforwardAdjunction f).counit.app N := by
  let adj := pullbackPushforwardAdjunction f
  rw [tensorPushforwardHom, Adjunction.homEquiv_naturality_left_symm,
    Adjunction.homEquiv_counit, Adjunction.map_μ_comp_counit_app_tensor]
  refine (δ_natural_left_assoc (pullback f) (adj.unit.app M) ((pushforward f).obj N)
    (adj.counit.app ((pullback f).obj M) ⊗ₘ adj.counit.app N)).symm.trans ?_
  rw [tensorHom_def, ← comp_whiskerRight_assoc]
  dsimp only [Functor.id_obj]
  have h := congrArg (fun a : (pullback f).obj M ⟶ (pullback f).obj M ↦
    δ (pullback f) M ((pushforward f).obj N) ≫
      a ▷ (pullback f).obj ((pushforward f).obj N) ≫
        (pullback f).obj M ◁ adj.counit.app N) (adj.left_triangle_components M)
  simpa only [id_whiskerRight, Category.id_comp] using h

/-- Tensoring with a line bundle is an equivalence of categories of sheaves of modules. -/
private lemma isEquivalence_tensorLeft {Z : Scheme.{u}} (M : InvertibleSheaf Z) :
    (tensorLeft M.obj).IsEquivalence := by
  have : (tensorRight M.obj).IsEquivalence := by
    rw [← InvertibleSheaf.tensorRightDualEquivalence_inverse]
    infer_instance
  exact Functor.isEquivalence_of_iso (BraidedCategory.tensorLeftIsoTensorRight M.obj).symm

/-- **The projection formula for a line bundle.** For an invertible sheaf `M` on `Y`, the canonical
projection morphism `M ⊗ f_* N ⟶ f_* (f^* M ⊗ N)` is an isomorphism. -/
theorem isIso_tensorPushforwardHom (M : InvertibleSheaf Y) (N : X.Modules) :
    IsIso (f.tensorPushforwardHom M.obj N) := by
  let F := pullback f
  let G := pushforward f
  let adj := pullbackPushforwardAdjunction f
  let L := tensorLeft M.obj
  let K := tensorLeft (F.obj M.obj)
  -- Tensoring with `M` on `Y` and with `f^* M` on `X` are equivalences of categories.
  have : L.IsEquivalence := isEquivalence_tensorLeft M
  have : K.IsEquivalence := by
    have := isEquivalence_tensorLeft ((InvertibleSheaf.pullback f).obj M)
    rwa [InvertibleSheaf.pullback_obj_obj] at this
  let e (A : Y.Modules) := (Functor.Monoidal.μIso F M.obj A).symm
  -- By Yoneda, it suffices that composing with the projection morphism is bijective on morphisms
  -- out of every `T ≅ M ⊗ A`; both sides are then identified with morphisms `A ⟶ f_* N`.
  apply isIso_of_yoneda_map_bijective
  intro T
  let A := L.objPreimage T
  let i := L.objObjPreimageIso T
  let P : (A ⟶ G.obj N) ≃ (T ⟶ L.obj (G.obj N)) :=
    (Functor.FullyFaithful.ofFullyFaithful L).homEquiv.trans (i.homCongr (Iso.refl _))
  let Q : (A ⟶ G.obj N) ≃ (T ⟶ G.obj (K.obj N)) :=
    ((adj.homEquiv _ _).symm.trans
      ((Functor.FullyFaithful.ofFullyFaithful K).homEquiv.trans
        ((e A).symm.homCongr (Iso.refl _)))).trans
      ((adj.homEquiv _ _).trans (i.homCongr (Iso.refl _)))
  have h (g : A ⟶ G.obj N) : P g ≫ f.tensorPushforwardHom M.obj N = Q g := by
    simp only [P, Q, Equiv.trans_apply, Functor.FullyFaithful.homEquiv_apply,
      Iso.homCongr, Equiv.coe_fn_mk, Iso.refl_hom, Category.comp_id]
    rw [Category.assoc]
    congr 1
    apply (adj.homEquiv _ _).symm.injective
    rw [Adjunction.homEquiv_naturality_left_symm]
    -- Expose the source and target of both adjunction equivalences so that cancellation
    -- uses the same objects, independently of the tensor functor wrappers.
    change F.map (M.obj ◁ g) ≫ (adj.homEquiv _ _).symm (f.tensorPushforwardHom M.obj N) =
      (adj.homEquiv (L.obj A) (K.obj N)).symm ((adj.homEquiv (L.obj A) (K.obj N))
        ((e A).hom ≫ F.obj M.obj ◁ (adj.homEquiv A N).symm g))
    rw [Equiv.symm_apply_apply]
    simp only [e, Iso.symm_hom, Functor.Monoidal.μIso_inv]
    rw [tensorPushforwardHom_transpose f M.obj N]
    exact (δ_natural_right_assoc F M.obj g _).symm.trans
      (congrArg (δ F M.obj A ≫ ·) ((whiskerLeft_comp _ _ _).symm.trans
        (congrArg (F.obj M.obj ◁ ·) (Adjunction.homEquiv_counit adj A N g).symm)))
  have hcomp : (fun x : T ⟶ L.obj (G.obj N) ↦ x ≫ f.tensorPushforwardHom M.obj N) =
      Q ∘ P.symm := by
    funext x
    simpa only [Equiv.apply_symm_apply, Function.comp_apply] using h (P.symm x)
  exact hcomp.symm ▸ (Q.bijective.comp P.symm.bijective)

end AlgebraicGeometry.Scheme.Hom

namespace AlgebraicGeometry.Scheme.IdealSheafData

open Scheme.Modules

variable {X : Scheme.{u}} (I : X.IdealSheafData)

/-- The restriction `M ⊗ ι_* 𝒪_Z` of a line bundle `M` to the closed subscheme `ι : Z ⟶ X` cut
out by `I`, compared with the direct image `ι_* (ι^* M)` of its pullback by the canonical
projection morphism. It is an isomorphism (`IdealSheafData.isIso_tensorRestrictionHom`). -/
def tensorRestrictionHom (M : InvertibleSheaf X) :
    M.obj ⊗ I.pushforwardSubscheme ⟶
      (pushforward I.subschemeι).obj ((pullback I.subschemeι).obj M.obj) :=
  I.subschemeι.tensorPushforwardHom M.obj (𝟙_ I.subscheme.Modules) ≫
    (pushforward I.subschemeι).map (ρ_ ((pullback I.subschemeι).obj M.obj)).hom

/-- The comparison of the restriction of a line bundle with the direct image of its pullback is
the canonical projection morphism followed by the right unitor. -/
theorem tensorRestrictionHom_def (M : InvertibleSheaf X) :
    I.tensorRestrictionHom M =
      I.subschemeι.tensorPushforwardHom M.obj (𝟙_ I.subscheme.Modules) ≫
        (pushforward I.subschemeι).map (ρ_ ((pullback I.subschemeι).obj M.obj)).hom := (rfl)

/-- The restriction `M ⊗ ι_* 𝒪_Z` of a line bundle is isomorphic to `ι_* (ι^* M)` through the
canonical comparison. -/
instance isIso_tensorRestrictionHom (M : InvertibleSheaf X) :
    IsIso (I.tensorRestrictionHom M) := by
  have := I.subschemeι.isIso_tensorPushforwardHom M (𝟙_ I.subscheme.Modules)
  rw [tensorRestrictionHom_def]
  infer_instance

/-- Under the comparison of `M ⊗ ι_* 𝒪_Z` with `ι_* (ι^* M)`, the quotient map
`M ⟶ M ⊗ ι_* 𝒪_Z` is the adjunction unit `M ⟶ ι_* ι^* M`: restricting to `Z` is pulling back. -/
@[reassoc]
theorem tensorRestrictionHom_unit (M : InvertibleSheaf X) :
    (ρ_ M.obj).inv ≫ M.obj ◁ I.toPushforwardSubscheme ≫ I.tensorRestrictionHom M =
      (pullbackPushforwardAdjunction I.subschemeι).unit.app M.obj := by
  have hε : I.toPushforwardSubscheme = ε (pushforward I.subschemeι) :=
    I.toPushforwardSubscheme_def.trans (pushforward_ε I.subschemeι).symm
  simp only [hε, tensorRestrictionHom_def, Scheme.Hom.tensorPushforwardHom_def, Category.assoc]
  let u : M.obj ⟶ (pushforward I.subschemeι).obj ((pullback I.subschemeι).obj M.obj) :=
    (pullbackPushforwardAdjunction I.subschemeι).unit.app M.obj
  have h := whisker_exchange_assoc u (ε (pushforward I.subschemeι))
    (μ (pushforward I.subschemeι) ((pullback I.subschemeι).obj M.obj)
        (𝟙_ I.subscheme.Modules) ≫
      (pushforward I.subschemeι).map (ρ_ ((pullback I.subschemeι).obj M.obj)).hom)
  refine (congrArg ((ρ_ M.obj).inv ≫ ·) h).trans ?_
  rw [← Functor.LaxMonoidal.right_unitality (pushforward I.subschemeι)
      ((pullback I.subschemeι).obj M.obj),
    rightUnitor_naturality u, Iso.inv_hom_id_assoc]

/-- **Lifting sections from a closed subscheme.** If restricting global sections of a line bundle
`M` to the closed subscheme `ι : Z ⟶ X` is surjective onto `Γ(X, M ⊗ ι_* 𝒪_Z)`, then every global
section of the pullback `ι^* M` is the pullback of a global section of `M`. -/
theorem surjective_pullbackSectionsLE_of_surjective_tensorRestriction (M : InvertibleSheaf X)
    (hquot : Function.Surjective
      (((ρ_ M.obj).inv ≫ M.obj ◁ I.toPushforwardSubscheme).app ⊤)) :
    Function.Surjective
      (I.subschemeι.pullbackSectionsLE M.obj ⊤ ⊤ I.subschemeι.preimage_top.ge) := by
  have hcompare :=
    (ConcreteCategory.bijective_of_isIso ((I.tensorRestrictionHom M).app ⊤)).2
  -- The sections of `ι^* M` over the inverse image of `⊤` and over `⊤` are the same.
  let htop : (⊤ : I.subscheme.Opens) ≤ I.subschemeι ⁻¹ᵁ (⊤ : X.Opens) :=
    I.subschemeι.preimage_top.ge
  have : IsIso (homOfLE htop).op := by
    have := homOfLE_isIso_of_eq htop I.subschemeι.preimage_top.symm
    infer_instance
  have hre : Function.Surjective
      (((pullback I.subschemeι).obj M.obj).presheaf.map (homOfLE htop).op) :=
    (ConcreteCategory.bijective_of_isIso _).2
  intro y
  obtain ⟨v, hv⟩ := hre y
  obtain ⟨x, hx⟩ := hcompare.comp hquot v
  have he := congrArg (fun φ ↦ φ.app ⊤ x) (I.tensorRestrictionHom_unit M)
  simp only [Scheme.Modules.Hom.comp_app] at he
  have hu : I.subschemeι.pullbackSections M.obj ⊤ x = v := by
    rw [Scheme.Hom.pullbackSections_apply]
    exact he.symm.trans hx
  refine ⟨x, ?_⟩
  rw [Scheme.Hom.pullbackSectionsLE_apply, hu, hv]

/-- **Lifting sections from a closed subscheme.** If `H¹(X, M ⊗ I) = 0` for a line bundle `M` and
the ideal sheaf `I` of the closed subscheme `ι : Z ⟶ X`, every global section of the pullback
`ι^* M` is the pullback of a global section of `M`. -/
theorem surjective_pullbackSectionsLE_of_subsingleton_cohomology_one (M : InvertibleSheaf X)
    (h : Subsingleton (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology (M.obj ⊗ I.sheaf) 1)) :
    Function.Surjective
      (I.subschemeι.pullbackSectionsLE M.obj ⊤ ⊤ I.subschemeι.preimage_top.ge) :=
  I.surjective_pullbackSectionsLE_of_surjective_tensorRestriction M
    (I.surjective_tensorRestriction_of_subsingleton_cohomology_one M.obj h)

end AlgebraicGeometry.Scheme.IdealSheafData
