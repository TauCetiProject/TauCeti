/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Sites.BigZariski
public import Mathlib.CategoryTheory.Sites.Over
public import Mathlib.CategoryTheory.Sites.SubcanonicalOver
public import TauCeti.Algebra.AlgebraicGroup.ConstantGroup.Sections
public import TauCeti.AlgebraicGeometry.GroupScheme.BaseChange
public import TauCeti.AlgebraicGeometry.GroupScheme.Constant.Basic
public import TauCeti.CategoryTheory.Monoidal.Cartesian.Mon

/-!
# Sections of a constant group scheme over a base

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
-/

public section

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped MonObj Obj

namespace TauCeti.GroupScheme

universe u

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
