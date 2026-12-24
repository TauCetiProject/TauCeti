/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Sites.BigZariski
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mon
public import Mathlib.CategoryTheory.Sites.Over
public import Mathlib.CategoryTheory.Sites.SubcanonicalOver
public import TauCeti.Algebra.AlgebraicGroup.ConstantGroup.Sections
public import TauCeti.AlgebraicGeometry.GroupScheme.BaseChange
public import TauCeti.AlgebraicGeometry.GroupScheme.Constant.Basic
public import TauCeti.AlgebraicGeometry.Morphisms.Unramified.Basic
public import TauCeti.CategoryTheory.Monoidal.Cartesian.Mon
import TauCeti.AlgebraicGeometry.RationalPoint.Basic
import TauCeti.CategoryTheory.Monoidal.Cartesian.Over

/-!
# Sections of constant group schemes, and monoid schemes which are disjoint unions of sections

## Sections of a constant group scheme

Let `G` be a finite group and `S` a scheme. The constant group scheme `G_S` has a section at each
element of `G` (`TauCeti.GroupScheme.constantSection`). Every point of `G_S` over `T` is Zariski
locally on `T` one of these sections (`TauCeti.GroupScheme.exists_sieve_constantSection`), and the
sections at two different elements agree only over the empty scheme
(`TauCeti.GroupScheme.isEmpty_of_toUnit_comp_constantSection_eq`). In other words, a point of `G_S`
over `T` is a decomposition of `T` into open and closed subschemes indexed by `G`. Consequently a
morphism out of `G_S` is determined by its values on the sections
(`TauCeti.GroupScheme.constant_hom_ext`).

The section at `g` is characterized by its projection to `Spec (G → ℤ)`
(`TauCeti.GroupScheme.baseChangeSectionMulEquiv_constantSection`), is natural in `G`
(`TauCeti.GroupScheme.constantSection_comp_constantMap`) and is compatible with base change
(`TauCeti.GroupScheme.constantSection_baseChange`).

## Monoid schemes which are disjoint unions of sections

Let `G` be a monoid scheme over `S`, for instance a group scheme, and `φ : A →* G(S)` a homomorphism
from an abstract monoid `A` to the monoid of sections of `G`. We say that `G` is **split by** `φ`
when the sections `φ a` identify `G`, as a scheme over `S`, with the disjoint union of copies of `S`
indexed by `A` (`TauCeti.GroupScheme.IsSplitBy`).

If `A` is a group, an unramified monoid scheme `G` is split by `φ` as soon as `φ a` meets the
identity section only for `a = 1` and every point of `G` lies on some section `φ a`
(`TauCeti.GroupScheme.isSplitBy_of_unramified`): sections of an unramified morphism are open
immersions, and two sections `φ a`, `φ b` which meet at a point of `S` agree over its residue field,
so that `φ (a / b)` meets the identity section there.

When `G` is split by `φ`, a morphism from `G` to a scheme `H` over `S` is the same as a family of
sections of `H` indexed by `A` (`TauCeti.GroupScheme.IsSplitBy.desc`, `IsSplitBy.eq_desc_iff`). If
`H` is a monoid scheme, the homomorphisms `G ⟶ H` are the families which are homomorphisms
`A →* H(S)` (`TauCeti.GroupScheme.IsSplitBy.isMonHom_iff`). If moreover `A` is a group and `H` is
unramified, a homomorphism `G ⟶ H` is an open immersion when the resulting homomorphism
`A →* H(S)` is injective on every fibre
(`TauCeti.GroupScheme.IsSplitBy.isOpenImmersion_left_of_unramified`).

The laws on sections are written multiplicatively, and `G(S)` is the monoid of morphisms
`𝟙_ (Over S) ⟶ G`.

## Main definitions

* `TauCeti.GroupScheme.constantSection`: the sections of the constant group scheme `G_S`.
* `TauCeti.GroupScheme.IsSplitBy φ`: the monoid scheme `G` is the disjoint union of the sections
  `φ a`.
* `TauCeti.GroupScheme.IsSplitBy.desc`: the morphism out of a split monoid scheme with prescribed
  values on the sections `φ a`.

## Main results

* `TauCeti.GroupScheme.exists_sieve_constantSection`: every point of `G_S` is Zariski locally one
  of the sections at the elements of `G`.
* `TauCeti.GroupScheme.constant_hom_ext`: morphisms out of `G_S` are determined by their values on
  the sections.
* `TauCeti.GroupScheme.constantSection_comp_constantMap`,
  `TauCeti.GroupScheme.constantSection_baseChange`: the sections are natural in `G` and compatible
  with base change.
* `TauCeti.GroupScheme.left_apply_injective_of_forall_eq_one`: if `A` is a group and `φ a` meets the
  identity section only for `a = 1`, the sections `φ a` are distinct at every point of `S`.
* `TauCeti.GroupScheme.isSplitBy_of_unramified`: the criterion for unramified monoid schemes.
* `TauCeti.GroupScheme.IsSplitBy.isMonHom_iff`: homomorphisms are detected on the sections `φ a`.
* `TauCeti.GroupScheme.IsSplitBy.isOpenImmersion_left_of_unramified`: homomorphisms to unramified
  monoid schemes which are injective on the fibres of the sections are open immersions.

## References

* M. Demazure, A. Grothendieck et al., *Schémas en groupes* (SGA 3), Exp. I, 4.1: constant group
  schemes over a base.
-/

public section

universe u

section ConstantSections

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped MonObj Obj

namespace TauCeti.GroupScheme

open ConstantGroup

variable (S : Scheme.{u}) (G : Type u) [Group G] [Finite G]

/-- The section of the constant group scheme `G_S` at an element of `G`, as a group homomorphism
from `G` to the global sections. -/
noncomputable def constantSection : G →* (𝟙_ (Over S) ⟶ (constant S G).X) :=
  ((Over.pullback (specULiftZIsTerminal.from S)).mapSection (groupScheme (ULift.{u} ℤ) G).X).comp
    (groupSchemeSection _ G)

/-- The section of `G_S` at `g` is the base change of the section over `Spec ℤ`. -/
theorem constantSection_apply (g : G) :
    constantSection S G g = Functor.LaxMonoidal.ε (Over.pullback (specULiftZIsTerminal.from S)) ≫
      (Over.pullback (specULiftZIsTerminal.from S)).map (groupSchemeSection _ G g) :=
  Functor.mapSection_apply _ _ _

variable {S G}

/-- The morphism from `T` to `Spec (G → ℤ)` underlying a `T`-point of the constant group scheme. -/
noncomputable def constantPoint {T : Over S} (p : T ⟶ (constant S G).X) :
    T.left ⟶ Spec (.of (coordinateRing (ULift.{u} ℤ) G)) :=
  p.left ≫ pullback.fst _ _ ≫ eqToHom (groupScheme_X_left _ G)

/-- `constantPoint p` is the first component of `p` in the fibre product `G_S`, which is the base
change of `Spec (G → ℤ)` to `S`. -/
theorem constantPoint_def {T : Over S} (p : T ⟶ (constant S G).X) :
    constantPoint p = p.left ≫ pullback.fst _ _ ≫ eqToHom (groupScheme_X_left _ G) :=
  (rfl)

/-- The morphism underlying a point is natural in the point. -/
@[simp]
theorem comp_constantPoint {T T' : Over S} (k : T' ⟶ T) (p : T ⟶ (constant S G).X) :
    constantPoint (k ≫ p) = k.left ≫ constantPoint p := by
  simp [constantPoint]

/-- A point of `G_S` is determined by its underlying morphism to `Spec (G → ℤ)`. -/
theorem constantPoint_injective {T : Over S} :
    Function.Injective (constantPoint : (T ⟶ (constant S G).X) → _) := by
  intro p p' h
  ext
  refine pullback.hom_ext ?_ ((Over.w p).trans (Over.w p').symm)
  rw [← cancel_mono (eqToHom (groupScheme_X_left _ G))]
  exact (Category.assoc _ _ _).trans (h.trans (Category.assoc _ _ _).symm)

/-- The section `g_S` followed by the projection `G_S ⟶ Spec (G → ℤ)` is the evaluation point at
`g` over `Spec ℤ`, restricted to `S`. -/
@[simp]
theorem constantSection_left_fst (g : G) :
    (constantSection S G g).left ≫ pullback.fst (groupScheme (ULift.{u} ℤ) G).X.hom
        (specULiftZIsTerminal.from S) =
      specULiftZIsTerminal.from S ≫ (groupSchemePointMulEquiv (ULift.{u} ℤ) G
        (ULift.{u} ℤ) (toPoints (ULift.{u} ℤ) G g)).left := by
  -- The source of `pullback.fst` is `(constant S G).X.left` on the left but the base change of
  -- `Spec (G → ℤ)` in `constantSection_apply`; these agree only up to unfolding, so `rw` cannot
  -- rewrite, and the typed lambda retypes the section as a morphism into the base change.
  refine (congrArg (fun s : 𝟙_ (Over S) ⟶ (Over.pullback (specULiftZIsTerminal.from S)).obj
      (groupScheme (ULift.{u} ℤ) G).X ↦ s.left ≫ pullback.fst _ _)
        (constantSection_apply S G g)).trans
    ((Over.baseChange_section_left_fst _ _).trans (congrArg (_ ≫ ·) ?_))
  -- Both are the spectrum of evaluation at `g`.
  refine (cancel_mono (eqToHom (groupScheme_X_left _ G))).mp
    ((groupSchemeSection_left _ G g).trans (.symm ?_))
  refine (congrArg (· ≫ eqToHom (groupScheme_X_left _ G))
    (groupSchemePointMulEquiv_apply_left _ G _ _)).trans ?_
  simp only [toPoints_apply]
  exact (Category.assoc _ _ _).trans (by rw [eqToHom_trans, eqToHom_refl]; exact Category.comp_id _)

/-- The morphism underlying the section at `g` is evaluation at `g`. -/
theorem constantPoint_toUnit_comp_constantSection (T : Over S) (g : G) :
    constantPoint (toUnit T ≫ constantSection S G g) = specULiftZIsTerminal.from T.left ≫
      Spec.map (CommRingCat.ofHom (eval (ULift.{u} ℤ) G g).toRingHom) := by
  have h : (constantSection S G g).left ≫ pullback.fst _ _ ≫ eqToHom (groupScheme_X_left _ G) =
      specULiftZIsTerminal.from S ≫
        Spec.map (CommRingCat.ofHom (eval (ULift.{u} ℤ) G g).toRingHom) :=
    (Category.assoc _ _ _).symm.trans <| (constantSection_left_fst g =≫ _).trans <| by
      simp [groupSchemePointMulEquiv_apply_left]
  rw [constantPoint, Over.comp_left, Category.assoc, h, ← Category.assoc]
  congr 1
  exact specULiftZIsTerminal.hom_ext _ _

/-- A point of `G_S` landing in the open of `g` is the section at `g`. -/
theorem eq_toUnit_comp_constantSection {T : Over S} (p : T ⟶ (constant S G).X) {g : G}
    (h : constantPoint p ⁻¹ᵁ deltaOpen (ULift.{u} ℤ) G g = ⊤) :
    p = toUnit T ≫ constantSection S G g := by
  apply constantPoint_injective
  rw [constantPoint_toUnit_comp_constantSection,
    eq_comp_Spec_map_eval_of_preimage_deltaOpen_eq_top _ h]
  congr 1
  exact specULiftZIsTerminal.hom_ext _ _

/-- The sections of `G_S` at distinct elements of `G` agree only over the empty scheme. -/
theorem isEmpty_of_toUnit_comp_constantSection_eq {T : Over S} {g h : G} (hgh : g ≠ h)
    (H : toUnit T ≫ constantSection S G g = toUnit T ≫ constantSection S G h) : IsEmpty T.left := by
  refine isEmpty_of_comp_Spec_eval_eq (specULiftZIsTerminal.from T.left) hgh ?_
  rw [← constantPoint_toUnit_comp_constantSection, H, constantPoint_toUnit_comp_constantSection]

/-- The opens where a point of `G_S` is the section at `g`, for `g` in `G`, cover. -/
theorem iSup_constantPoint_preimage {T : Over S} (p : T ⟶ (constant S G).X) :
    ⨆ g, constantPoint p ⁻¹ᵁ deltaOpen (ULift.{u} ℤ) G g = ⊤ := by
  rw [← Scheme.Hom.preimage_iSup, iSup_deltaOpen, Scheme.Hom.preimage_top]

/-- Every point of `G_S` is Zariski locally one of the sections at the elements of `G`. -/
theorem exists_sieve_constantSection {T : Over S} (p : T ⟶ (constant S G).X) :
    ∃ R ∈ (Scheme.zariskiTopology.over S) T, ∀ ⦃V : Over S⦄ (k : V ⟶ T), R k →
      ∃ g, k ≫ p = toUnit V ≫ constantSection S G g := by
  let U (g : G) : T.left.Opens := constantPoint p ⁻¹ᵁ deltaOpen (ULift.{u} ℤ) G g
  let 𝒰 := T.left.openCoverOfIsOpenCover U (iSup_constantPoint_preimage p)
  refine ⟨(Sieve.overEquiv T).symm (Sieve.ofArrows 𝒰.X 𝒰.f),
    Scheme.zariskiTopology.overEquiv_symm_mem_over T _ 𝒰.mem_grothendieckTopology, ?_⟩
  intro V k hk
  rw [Sieve.overEquiv_symm_iff] at hk
  obtain ⟨W, a, _, ⟨g⟩, hg⟩ := hk
  refine ⟨g, eq_toUnit_comp_constantSection _ ?_⟩
  rw [comp_constantPoint, ← hg, Category.assoc, Scheme.Hom.comp_preimage]
  have : (𝒰.f g ≫ constantPoint p) ⁻¹ᵁ deltaOpen (ULift.{u} ℤ) G g = ⊤ :=
    (Scheme.Hom.comp_preimage _ _ _).trans (U g).ι_preimage_self
  rw [this, Scheme.Hom.preimage_top]

/-- Two morphisms out of `G_S` are equal once they agree on every section `g_S`: each point of
`G_S` is Zariski locally a section, and the Zariski topology is subcanonical. -/
theorem constant_hom_ext {Y : Over S} {f₁ f₂ : (constant S G).X ⟶ Y}
    (h : ∀ g, constantSection S G g ≫ f₁ = constantSection S G g ≫ f₂) : f₁ = f₂ := by
  obtain ⟨R, hR, hk⟩ := exists_sieve_constantSection (𝟙 (constant S G).X)
  refine ((GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable (yoneda.obj Y)) R
    hR).isSeparatedFor.ext fun V k hkR ↦ ?_
  obtain ⟨g, hg⟩ := hk k hkR
  rw [Category.comp_id] at hg
  simp only [yoneda_obj_map, Quiver.Hom.unop_op, ConcreteCategory.hom_ofHom, TypeCat.Fun.coe_mk]
  rw [hg, Category.assoc, Category.assoc, h]

/-- The section `g_S` corresponds, under the identification `baseChangeSectionMulEquiv` of sections
of `G_S` with points of `Spec (G → ℤ)` over `S`, to the evaluation point at `g` over `Spec ℤ`
restricted to `S`. This characterizes `g_S`. -/
theorem baseChangeSectionMulEquiv_constantSection (g : G) :
    baseChangeSectionMulEquiv (specULiftZIsTerminal.from S)
        (groupScheme (ULift.{u} ℤ) G) (constantSection S G g) =
      (Over.homMk (specULiftZIsTerminal.from S) (specULiftZIsTerminal.hom_ext _ _) :
          Over.mk (specULiftZIsTerminal.from S) ⟶ (Spec (CommRingCat.of (ULift.{u} ℤ))).asOver
            (Spec (CommRingCat.of (ULift.{u} ℤ)))) ≫
        groupSchemePointMulEquiv (ULift.{u} ℤ) G (ULift.{u} ℤ) (toPoints (ULift.{u} ℤ) G g) := by
  ext1
  rw [baseChangeSectionMulEquiv_apply_left, constantSection_left_fst, Over.comp_left]
  -- This is `Over.homMk_left`. The left side types the point's `left` with source `Spec ℤ`
  -- only up to unfolding `asOver`, so `rw` cannot build the motive; `congrArg` applies it.
  exact congrArg (· ≫ _) (Over.homMk_left (U := Over.mk (specULiftZIsTerminal.from S))
    (V := (Spec (CommRingCat.of (ULift.{u} ℤ))).asOver (Spec (CommRingCat.of (ULift.{u} ℤ))))
    _ (specULiftZIsTerminal.hom_ext _ _)).symm

variable {H : Type u} [Group H] [Finite H]

/-- The sections `g_S` are natural in `G`: `φ_S` sends the section of `g` to the section of
`φ g`. -/
@[reassoc (attr := simp)]
theorem constantSection_comp_constantMap (φ : G →* H) (g : G) :
    constantSection S G g ≫ (constantMap S φ).hom.hom = constantSection S H (φ g) := by
  apply (baseChangeSectionMulEquiv (specULiftZIsTerminal.from S)
      (groupScheme (ULift.{u} ℤ) H)).injective
  -- `φ_S` is the base change of `φ` over `Spec ℤ`.
  rw [constantMap_def]
  refine (baseChangeSectionMulEquiv_comp_map _
    (groupSchemeMap (ULift.{u} ℤ) φ).hom.hom _).trans ?_
  rw [baseChangeSectionMulEquiv_constantSection, baseChangeSectionMulEquiv_constantSection,
    Category.assoc, groupSchemePointMulEquiv_toPoints_comp_groupSchemeMap]

variable {S' : Scheme.{u}} (f : S' ⟶ S) in
/-- The sections `g_S` are compatible with base change: under the identification
`constantBaseChangeIso` of `G_{S'}` with the base change of `G_S` along `f : S' ⟶ S`, the section
`g_{S'}` corresponds, through `baseChangeSectionMulEquiv`, to `g_S` restricted along `f`. -/
theorem constantSection_baseChange (g : G) :
    baseChangeSectionMulEquiv f (constant S G)
        (constantSection S' G g ≫ (constantBaseChangeIso G f).inv.hom.hom) =
      toUnit (Over.mk f) ≫ constantSection S G g := by
  have hd : f ≫ specULiftZIsTerminal.from S = specULiftZIsTerminal.from S' :=
    specULiftZIsTerminal.hom_ext _ _
  have hu : (toUnit (Over.mk f)).left = f := by simp
  ext1
  apply pullback.hom_ext
  · -- Both sides project to the evaluation point at `g` over `Spec ℤ`, restricted to `S'`.
    rw [baseChangeSectionMulEquiv_apply_left, Over.comp_left, Over.comp_left, hu]
    -- The carriers are pullbacks only up to unfolding, so `rw` cannot reassociate the
    -- composites; chain the projection laws by unification instead.
    refine ((Category.assoc _ _ _).trans (Category.assoc _ _ _)).trans
      ((((constantSection S' G g).left ≫= ofSpecZBaseChangeIso_inv_app_left_fst_fst f _).trans
        (constantSection_left_fst g)).trans ?_)
    exact ((hd =≫ _).symm.trans (Category.assoc _ _ _)).trans
      ((f ≫= (constantSection_left_fst g).symm).trans (Category.assoc _ _ _).symm)
  · -- Both are morphisms over `S` from `Over.mk f`.
    exact (Over.w _).trans (Over.w _).symm

end TauCeti.GroupScheme

end ConstantSections

section SplitBy

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry MonObj

namespace TauCeti.GroupScheme

variable {S : Scheme.{u}} {G H : Over S}

/-! ### Disjoint sections of an unramified monoid scheme -/

/-- If the homomorphism `φ : A →* G(S)` from a group `A` to the sections of a monoid scheme `G` is
such that `φ a` meets the identity section only for `a = 1`, then the sections `φ a` take distinct
values at every point of `S`. -/
theorem left_apply_injective_of_forall_eq_one {A : Type*} [Group A] [MonObj G]
    {φ : A →* (𝟙_ (Over S) ⟶ G)}
    (hφ : ∀ (a : A) (s : S), (φ a).left s = (1 : 𝟙_ (Over S) ⟶ G).left s → a = 1) (s : S) :
    Function.Injective fun a ↦ (φ a).left s := by
  intro a b (hab : (φ a).left s = (φ b).left s)
  refine div_eq_one.mp (hφ (a / b) s ?_)
  rw [AlgebraicGeometry.left_apply_eq_iff_comp_eq] at hab ⊢
  rw [div_eq_mul_inv, map_mul, MonObj.comp_mul, hab, ← MonObj.comp_mul, ← map_mul,
    mul_inv_cancel, map_one]

/-- **Disjoint sections of an unramified monoid scheme.** If the monoid scheme `G` is unramified
over `S` and the homomorphism `φ : A →* G(S)` from a group `A` is injective on every fibre, that is,
`φ a` meets the identity section only for `a = 1`, then the sections `φ a` embed the disjoint union
of copies of `S` indexed by `A` as an open subscheme of `G`. -/
theorem isOpenImmersion_sigmaDesc_left {A : Type*} [Group A] [Small.{u} A] [MonObj G]
    [AlgebraicGeometry.Unramified G.hom] {φ : A →* (𝟙_ (Over S) ⟶ G)}
    (hφ : ∀ (a : A) (s : S), (φ a).left s = (1 : 𝟙_ (Over S) ⟶ G).left s → a = 1) :
    IsOpenImmersion (Sigma.desc fun a ↦ (φ a).left) := by
  have (a : A) : IsOpenImmersion (φ a).left :=
    (φ a).left.isOpenImmersion_of_comp_eq_id (Over.w (φ a))
  exact isOpenImmersion_sigmaDesc _ _ fun a b hab ↦
    (AlgebraicGeometry.disjoint_range_left_iff _ _).mpr fun s hs ↦
      hab (left_apply_injective_of_forall_eq_one hφ s hs)

/-! ### Monoid schemes split by sections -/

variable [MonObj G]

section Monoid

variable {A : Type*} [Monoid A] [Small.{u} A] {φ : A →* (𝟙_ (Over S) ⟶ G)}

/-- **`G` is split by `φ : A →* G(S)`** when the sections `φ a` exhibit `G` as the disjoint union of
copies of `S` indexed by `A`. -/
def IsSplitBy (φ : A →* (𝟙_ (Over S) ⟶ G)) : Prop :=
  IsIso (Sigma.desc fun a ↦ (φ a).left)

/-- The defining condition of `IsSplitBy`. -/
theorem isSplitBy_iff : IsSplitBy φ ↔ IsIso (Sigma.desc fun a ↦ (φ a).left) := Iff.rfl

namespace IsSplitBy

variable (h : IsSplitBy φ)
include h

/-- If `G` is split by `φ`, the morphism from the disjoint union of the sections `φ a` to `G` is an
isomorphism. -/
theorem isIso : IsIso (Sigma.desc fun a ↦ (φ a).left) :=
  isSplitBy_iff.mp h

/-- Morphisms out of a monoid scheme split by `φ` agree if they agree on the sections `φ a`. -/
theorem hom_ext {f g : G ⟶ H} (hfg : ∀ a, φ a ≫ f = φ a ≫ g) : f = g := by
  have := h.isIso
  ext1
  rw [← cancel_epi (Sigma.desc fun a ↦ (φ a).left)]
  exact Sigma.hom_ext _ _ fun a ↦ by
    simpa only [Sigma.ι_comp_desc_assoc, Over.comp_left] using congrArg (·.left) (hfg a)

/-- Morphisms out of the square of a monoid scheme split by `φ` agree if they agree on the pairs of
sections `(φ a, φ b)`. -/
theorem tensor_hom_ext {f g : G ⊗ G ⟶ H}
    (hfg : ∀ a b, lift (φ a) (φ b) ≫ f = lift (φ a) (φ b) ≫ g) : f = g := by
  have := h.isIso
  -- the sections `φ a` form an open cover of `G`, so the pairs `(φ a, φ b)` cover `G ×_S G`
  let 𝒰 : G.left.OpenCover := ((sigmaOpenCover fun _ : A ↦ (𝟙_ (Over S)).left).pushforwardIso
    (Sigma.desc fun a ↦ (φ a).left)).copy A (fun _ ↦ (𝟙_ (Over S)).left) (fun a ↦ (φ a).left)
      (Equiv.refl _) (fun _ ↦ Iso.refl _) fun a ↦
        ((Category.id_comp _).trans (Sigma.ι_comp_desc (fun a ↦ (φ a).left) a)).symm
  ext1
  refine Scheme.Cover.hom_ext (Scheme.Pullback.openCoverOfLeftRight 𝒰 𝒰 G.hom G.hom) _ _
    fun ⟨a, b⟩ ↦ ?_
  have key (h : G ⊗ G ⟶ H) :
      (Scheme.Pullback.openCoverOfLeftRight 𝒰 𝒰 G.hom G.hom).f (a, b) ≫ h.left =
        pullback.fst _ _ ≫ (lift (φ a) (φ b) ≫ h).left := by
    rw [Over.comp_left]
    -- by definition of `𝒰`, the chart at `(a, b)` is the map of pullbacks given by `φ a` and `φ b`
    exact Over.pullback_map_eq_fst_comp_lift_left_assoc (φ a) (φ b) h.left
  rw [key, key, hfg a b]

/-- The morphism out of a monoid scheme split by `φ` which takes the value `y a` on the section
`φ a`. -/
noncomputable def desc (y : A → (𝟙_ (Over S) ⟶ H)) : G ⟶ H :=
  have := h.isIso
  Over.homMk (inv (Sigma.desc fun a ↦ (φ a).left) ≫ Sigma.desc fun a ↦ (y a).left) <| by
    rw [Category.assoc, IsIso.inv_comp_eq]
    exact Sigma.hom_ext _ _ fun a ↦ by simp

/-- The value of `h.desc y` on the section `φ a` is `y a`. -/
@[reassoc (attr := simp)]
theorem comp_desc (y : A → (𝟙_ (Over S) ⟶ H)) (a : A) : φ a ≫ h.desc y = y a := by
  have := h.isIso
  ext1
  have ha : (φ a).left = Sigma.ι (fun _ : A ↦ (𝟙_ (Over S)).left) a ≫
      Sigma.desc fun a ↦ (φ a).left := (Sigma.ι_comp_desc (fun a ↦ (φ a).left) a).symm
  have hd : (Sigma.desc fun a ↦ (φ a).left) ≫ (h.desc y).left = Sigma.desc fun a ↦ (y a).left :=
    IsIso.hom_inv_id_assoc _ _
  rw [Over.comp_left, ha, Category.assoc, hd, Sigma.ι_comp_desc]

/-- `h.desc y` is the only morphism with value `y a` on the section `φ a` for every `a`. -/
theorem eq_desc_iff {f : G ⟶ H} {y : A → (𝟙_ (Over S) ⟶ H)} :
    f = h.desc y ↔ ∀ a, φ a ≫ f = y a :=
  ⟨fun hf a ↦ by rw [hf, comp_desc], fun hf ↦ h.hom_ext fun a ↦ by rw [hf, comp_desc]⟩

/-- **Homomorphisms out of a split monoid scheme.** A morphism `f` from a monoid scheme split by `φ`
to a monoid scheme is a homomorphism exactly when `a ↦ φ a ≫ f` is one. -/
theorem isMonHom_iff [MonObj H] {f : G ⟶ H} :
    IsMonHom f ↔ φ 1 ≫ f = 1 ∧ ∀ a b, φ (a * b) ≫ f = (φ a ≫ f) * (φ b ≫ f) := by
  refine ⟨fun _ ↦ ⟨by rw [map_one, MonObj.one_comp], fun a b ↦ by rw [map_mul, MonObj.mul_comp]⟩,
    fun ⟨h1, hf⟩ ↦ ⟨?_, h.tensor_hom_ext fun a b ↦ ?_⟩⟩
  · rw [MonObj.one_eq_one, ← map_one φ, h1, MonObj.one_eq_one]
  · rw [← Category.assoc, ← Hom.mul_def, ← map_mul, hf, Hom.mul_def, lift_map_assoc]

/-- The morphism out of a split monoid scheme given by a homomorphism `ψ : A →* H(S)` is a
homomorphism. -/
theorem isMonHom_desc [MonObj H] (ψ : A →* (𝟙_ (Over S) ⟶ H)) : IsMonHom (h.desc ψ) :=
  h.isMonHom_iff.mpr ⟨by rw [comp_desc, map_one],
    fun a b ↦ by rw [comp_desc, comp_desc, comp_desc, map_mul]⟩

end IsSplitBy

end Monoid

section Group

variable {A : Type*} [Group A] [Small.{u} A] {φ : A →* (𝟙_ (Over S) ⟶ G)}

/-- **An unramified monoid scheme covered by its sections is split.** If `G` is unramified over `S`,
the homomorphism `φ : A →* G(S)` from a group `A` is injective on every fibre and every point of `G`
lies on some section `φ a`, then `G` is split by `φ`. -/
theorem isSplitBy_of_unramified [AlgebraicGeometry.Unramified G.hom]
    (hφ : ∀ (a : A) (s : S), (φ a).left s = (1 : 𝟙_ (Over S) ⟶ G).left s → a = 1)
    (hs : ∀ z : G.left, ∃ (a : A) (s : S), (φ a).left s = z) : IsSplitBy φ := by
  refine isSplitBy_iff.mpr <| (isIso_iff_isOpenImmersion_and_surjective _).2
    ⟨isOpenImmersion_sigmaDesc_left hφ, ⟨fun z ↦ ?_⟩⟩
  obtain ⟨a, s, rfl⟩ := hs z
  exact ⟨Sigma.ι (fun _ : A ↦ (𝟙_ (Over S)).left) a s, by
    rw [← Scheme.Hom.comp_apply, Sigma.ι_comp_desc]⟩

/-- **Homomorphisms from a split monoid scheme to an unramified monoid scheme.** Let `G` be split
by `φ : A →* G(S)`, where `A` is a group, and let the monoid scheme `H` be unramified over `S`. A
homomorphism `f : G ⟶ H` for which `a ↦ φ a ≫ f` is injective on every fibre is an open
immersion. -/
theorem IsSplitBy.isOpenImmersion_left_of_unramified (h : IsSplitBy φ) [MonObj H]
    [AlgebraicGeometry.Unramified H.hom] (f : G ⟶ H) [IsMonHom f]
    (hf : ∀ (a : A) (s : S), (φ a ≫ f).left s = (1 : 𝟙_ (Over S) ⟶ H).left s → a = 1) :
    IsOpenImmersion f.left := by
  have := h.isIso
  let ψ : A →* (𝟙_ (Over S) ⟶ H) :=
    { toFun a := φ a ≫ f
      map_one' := by rw [map_one, MonObj.one_comp]
      map_mul' a b := by rw [map_mul, MonObj.mul_comp] }
  have hψ : IsOpenImmersion (Sigma.desc fun a ↦ (ψ a).left) := isOpenImmersion_sigmaDesc_left hf
  have hd : (Sigma.desc fun a ↦ (φ a).left) ≫ f.left = Sigma.desc fun a ↦ (ψ a).left :=
    Sigma.hom_ext _ _ fun a ↦ by simp [ψ]
  rwa [← hd, MorphismProperty.cancel_left_of_respectsIso @IsOpenImmersion] at hψ

end Group

end TauCeti.GroupScheme

end SplitBy
