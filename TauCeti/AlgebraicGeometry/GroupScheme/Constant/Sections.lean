/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Sites.BigZariski
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mon
public import Mathlib.CategoryTheory.Sites.Over
public import TauCeti.Algebra.AlgebraicGroup.ConstantGroup.Sections
public import TauCeti.AlgebraicGeometry.GroupScheme.Constant.Basic
public import TauCeti.AlgebraicGeometry.Morphisms.Unramified.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Unramified.Section
public import TauCeti.CategoryTheory.Monoidal.Cartesian.Mon
public import TauCeti.CategoryTheory.Monoidal.Cartesian.SectionAction
import TauCeti.AlgebraicGeometry.Limits.Coproduct.Basic
import TauCeti.AlgebraicGeometry.RationalPoint.Basic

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
(`TauCeti.GroupScheme.constant_hom_ext`), and the homomorphism `φ_S : G_S ⟶ H_S` induced by
`φ : G →* H` carries the section at `g` to the section at `φ g`
(`TauCeti.GroupScheme.constantSection_comp_constantMap`).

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
(`TauCeti.GroupScheme.IsSplitBy.isOpenImmersion_left_of_unramified`). For every scheme `T` over `S`,
morphisms out of `G ×_S T` are likewise the families of morphisms out of `T` indexed by `A`
(`TauCeti.GroupScheme.IsSplitBy.sectionsCover`).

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
* `TauCeti.GroupScheme.constant_hom_ext`: morphisms out of `G_S` agreeing on the sections agree.
* `TauCeti.GroupScheme.constantSection_comp_constantMap`: the sections are natural in `G`.
* `TauCeti.GroupScheme.left_apply_injective_of_forall_eq_one`: if `A` is a group and `φ a` meets the
  identity section only for `a = 1`, the sections `φ a` are distinct at every point of `S`.
* `TauCeti.GroupScheme.isSplitBy_of_unramified`: the criterion for unramified monoid schemes.
* `TauCeti.GroupScheme.IsSplitBy.isMonHom_iff`: homomorphisms are detected on the sections `φ a`.
* `TauCeti.GroupScheme.IsSplitBy.sectionsCover`: morphisms `G ×_S T ⟶ X` are families of morphisms
  `T ⟶ X` indexed by `A`.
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

/-- The morphism underlying the section at `g` is evaluation at `g`. -/
theorem constantPoint_toUnit_comp_constantSection (T : Over S) (g : G) :
    constantPoint (toUnit T ≫ constantSection S G g) = specULiftZIsTerminal.from T.left ≫
      Spec.map (CommRingCat.ofHom (eval (ULift.{u} ℤ) G g).toRingHom) := by
  -- The projection of the section to `Spec (G → ℤ)`, computed in the base change of `Spec (G → ℤ)`.
  have h : (constantSection S G g).left ≫ pullback.fst _ _ ≫ eqToHom (groupScheme_X_left _ G) =
      specULiftZIsTerminal.from S ≫
        Spec.map (CommRingCat.ofHom (eval (ULift.{u} ℤ) G g).toRingHom) :=
    (congrArg (fun s : 𝟙_ (Over S) ⟶ (Over.pullback (specULiftZIsTerminal.from S)).obj
      (groupScheme (ULift.{u} ℤ) G).X ↦ s.left ≫ pullback.fst _ _ ≫
        eqToHom (groupScheme_X_left _ G)) (constantSection_apply S G g)).trans
      ((Over.baseChange_section_left_fst_assoc _ _ _).trans
        (congrArg (_ ≫ ·) (groupSchemeSection_left _ G g)))
  rw [constantPoint, Over.comp_left, Category.assoc, h, ← Category.assoc]
  congr 1
  exact specULiftZIsTerminal.hom_ext _ _

variable {H : Type u} [Group H] [Finite H] in
/-- The morphism underlying the image of a point under `φ_S : G_S ⟶ H_S` is the morphism underlying
the point followed by the spectrum of the coordinate map of `φ`. -/
theorem constantPoint_comp_constantMap {T : Over S} (p : T ⟶ (constant S G).X) (φ : G →* H) :
    constantPoint (p ≫ (constantMap S φ).hom.hom) =
      constantPoint p ≫ Spec.map (CommRingCat.ofHom (coordinateMap _ G H φ).toRingHom) := by
  -- `φ_S` is the base change of `φ_ℤ` (`constantMap_def`, `Functor.mapGrp_map_hom_hom`), so it
  -- commutes with the first projections to `Spec (G → ℤ)` and `Spec (H → ℤ)`
  have w : (constantMap S φ).hom.hom.left ≫ pullback.fst _ _ =
      pullback.fst _ _ ≫ (groupSchemeMap (ULift.{u} ℤ) φ).hom.hom.left := by
    rw [constantMap_def, Functor.mapGrp_map_hom_hom]
    exact (Over.isPullback_pullback_map_left _ _).w
  -- `key` is stated for any `c` between the fibre products `pullback _ _`: the source of
  -- `(constantMap S φ).hom.hom.left` is `((Over.pullback _).obj _).left`, which is
  -- `pullback _ _` only up to unfolding `Over.pullback`, so the composites with the projections
  -- below do not elaborate when stated for `(constantMap S φ).hom.hom.left` directly; applying
  -- `key` to it, as `key _ w`, is accepted by definitional unfolding
  have key : ∀ c : pullback (groupScheme (ULift.{u} ℤ) G).X.hom (specULiftZIsTerminal.from S) ⟶
      pullback (groupScheme (ULift.{u} ℤ) H).X.hom (specULiftZIsTerminal.from S),
      c ≫ pullback.fst _ _ = pullback.fst _ _ ≫ (groupSchemeMap (ULift.{u} ℤ) φ).hom.hom.left →
      c ≫ pullback.fst _ _ ≫ eqToHom (groupScheme_X_left _ H) = pullback.fst _ _ ≫
        eqToHom (groupScheme_X_left _ G) ≫
          Spec.map (CommRingCat.ofHom (coordinateMap _ G H φ).toRingHom) := by
    intro c hc
    rw [reassoc_of% hc, groupSchemeMap_hom_left]
    simp
  rw [constantPoint, constantPoint, Over.comp_left, Category.assoc]
  exact (congrArg (Over.Hom.left p ≫ ·) (key _ w)).trans (Category.assoc _ _ _).symm

variable {H : Type u} [Group H] [Finite H] in
/-- **The sections of constant group schemes are natural**: `φ_S : G_S ⟶ H_S` carries the section
at `g` to the section at `φ g`. -/
@[reassoc (attr := simp)]
theorem constantSection_comp_constantMap (φ : G →* H) (g : G) :
    constantSection S G g ≫ (constantMap S φ).hom.hom = constantSection S H (φ g) := by
  have key : toUnit (𝟙_ (Over S)) ≫ constantSection S G g ≫ (constantMap S φ).hom.hom =
      toUnit (𝟙_ (Over S)) ≫ constantSection S H (φ g) := by
    apply constantPoint_injective
    rw [← Category.assoc, constantPoint_comp_constantMap, constantPoint_toUnit_comp_constantSection,
      constantPoint_toUnit_comp_constantSection, Category.assoc, ← Spec.map_comp,
      ← CommRingCat.ofHom_comp, ← eval_comp_coordinateMap]
    simp only [AlgHom.toRingHom_eq_coe, AlgHom.comp_toRingHom]
  simpa using key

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

/-- **Morphisms out of a constant group scheme are determined by the sections.** Two morphisms
`G_S ⟶ Y` over `S` agree if they agree on the section of `G_S` at every element of `G`. -/
theorem constant_hom_ext {Y : Over S} {f f' : (constant S G).X ⟶ Y}
    (h : ∀ g, constantSection S G g ≫ f = constantSection S G g ≫ f') : f = f' := by
  let X := (constant S G).X
  -- the identity point of `G_S` is the section at `g` on the open `U g`
  let U (g : G) : X.left.Opens := constantPoint (𝟙 X) ⁻¹ᵁ deltaOpen (ULift.{u} ℤ) G g
  ext1
  refine Scheme.hom_ext_of_forall _ _ fun x ↦ ?_
  obtain ⟨g, hg⟩ : ∃ g, x ∈ U g := by
    simpa [U] using (iSup_constantPoint_preimage (𝟙 X)).ge (Set.mem_univ x)
  refine ⟨U g, hg, ?_⟩
  let k : Over.mk ((U g).ι ≫ X.hom) ⟶ X := Over.homMk (U g).ι
  have hk : k ≫ 𝟙 X = toUnit _ ≫ constantSection S G g := by
    refine eq_toUnit_comp_constantSection _ ?_
    rw [comp_constantPoint, Scheme.Hom.comp_preimage]
    exact (U g).ι_preimage_self
  rw [Category.comp_id] at hk
  have := congrArg (·.left) (congrArg (toUnit (Over.mk ((U g).ι ≫ X.hom)) ≫ ·) (h g))
  simp only [Over.comp_left, ← Category.assoc, ← hk] at this
  -- `k` is `(U g).ι` on underlying schemes, by `Over.homMk_left`
  exact this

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

/-- The sections splitting a monoid scheme take distinct values at every base point. -/
theorem left_apply_injective (s : S) : Function.Injective fun a ↦ (φ a).left s := by
  have := h.isIso
  intro a b hab
  have hab' : Sigma.ι (fun _ : A ↦ S) a s = Sigma.ι (fun _ : A ↦ S) b s := by
    apply (Sigma.desc fun a ↦ (φ a).left).isOpenEmbedding.injective
    simpa only [← Scheme.Hom.comp_apply, Sigma.ι_comp_desc] using hab
  exact congrArg Sigma.fst ((AlgebraicGeometry.sigmaι_eq_iff _ _ _ _ _).mp hab')

/-- Every point of a monoid scheme split by `φ` lies on one of the sections `φ a`. -/
theorem exists_left_apply_eq (z : G.left) : ∃ (a : A) (s : S), (φ a).left s = z := by
  have := h.isIso
  obtain ⟨y, rfl⟩ := (Sigma.desc fun a ↦ (φ a).left).surjective z
  obtain ⟨a, s, rfl⟩ := AlgebraicGeometry.sigmaι_jointly_surjective _ y
  exact ⟨a, s, by rw [← Scheme.Hom.comp_apply, Sigma.ι_comp_desc]⟩

/-- **The sections of a split monoid scheme cover it as seen from every scheme `X`**: a morphism
`G ×_S T ⟶ X` over `S` is the same as a family of morphisms `T ⟶ X` indexed by `A`. If `G` is a
group scheme, its actions on `X` are therefore the homomorphisms `A →* Aut X`, by
`TauCeti.ModObj.equivMonoidHomAut`. -/
theorem sectionsCover (X : Over S) : ModObj.SectionsCover φ X := by
  refine ModObj.sectionsCover_iff.mpr fun T ↦ ?_
  have := h.isIso
  -- `G ×_S T` is the disjoint union of the copies of `T` at the sections `φ a`.
  obtain ⟨hc⟩ := nonempty_isColimit_cofanMk_of_isPullback (f := fun a ↦ (φ a).left) fun a ↦
    (ModObj.isPullback_constLift (φ a) T).map (Over.forget S)
  have hT : IsColimit (Cofan.mk (G ⊗ T) fun a ↦ ModObj.constLift (φ a) T) :=
    isColimitOfReflects (Over.forget S) ((isColimitMapCoconeCofanMkEquiv _ _ _).symm hc)
  exact ⟨fun _ _ hfg ↦ Cofan.IsColimit.hom_ext hT _ _ (congrFun hfg),
    fun y ↦ ⟨Cofan.IsColimit.desc hT y, funext (Cofan.IsColimit.fac hT y)⟩⟩

/-- Morphisms out of the square of a monoid scheme split by `φ` agree if they agree on the pairs of
sections `(φ a, φ b)`. -/
theorem tensor_hom_ext {f g : G ⊗ G ⟶ H}
    (hfg : ∀ a b, lift (φ a) (φ b) ≫ f = lift (φ a) (φ b) ≫ g) : f = g := by
  refine (h.sectionsCover H).hom_ext fun a ↦ h.hom_ext fun b ↦ ?_
  have hab : φ b ≫ ModObj.constLift (φ a) G = lift (φ a) (φ b) := by ext <;> simp
  rw [← Category.assoc, ← Category.assoc, hab, hfg]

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

/-- A morphism defined by sections out of a split monoid scheme is an isomorphism exactly
when its target is split by the prescribed sections. -/
theorem isIso_desc_iff [MonObj H] (ψ : A →* (𝟙_ (Over S) ⟶ H)) :
    IsIso (h.desc ψ) ↔ IsSplitBy ψ := by
  have := h.isIso
  have hd : (Sigma.desc fun a ↦ (φ a).left) ≫ (h.desc ψ).left =
      Sigma.desc fun a ↦ (ψ a).left := by
    apply Sigma.hom_ext
    intro a
    simpa only [Sigma.ι_comp_desc_assoc, Sigma.ι_comp_desc, Over.comp_left] using
      congrArg Over.Hom.left (h.comp_desc ψ a)
  rw [isSplitBy_iff, ← hd]
  constructor
  · intro hdesc
    infer_instance
  · intro hcomp
    have : IsIso (h.desc ψ).left := IsIso.of_isIso_comp_left
      (Sigma.desc fun a ↦ (φ a).left) (h.desc ψ).left
    have : IsIso ((Over.forget S).map (h.desc ψ)) := by rwa [Over.forget_map]
    exact isIso_of_reflects_iso (h.desc ψ) (Over.forget S)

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
  refine isSplitBy_iff.mpr <| (G.hom.isIso_sigmaDesc_iff_existsUnique_section
    (fun a ↦ (φ a).left) (fun a ↦ Over.w (φ a))).mpr fun z ↦ ?_
  obtain ⟨a, s, rfl⟩ := hs z
  rw [TauCeti.AlgebraicGeometry.section_apply (Over.w (φ a)) s]
  exact ⟨a, rfl, fun b hb ↦ left_apply_injective_of_forall_eq_one hφ s hb⟩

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
