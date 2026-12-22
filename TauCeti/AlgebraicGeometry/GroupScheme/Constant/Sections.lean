/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Sites.BigZariski
public import Mathlib.CategoryTheory.Sites.Over
public import TauCeti.Algebra.AlgebraicGroup.ConstantGroup.Sections
public import TauCeti.AlgebraicGeometry.GroupScheme.Constant.Basic
public import TauCeti.CategoryTheory.Monoidal.Cartesian.Mon

/-!
# Sections of a constant group scheme over a base

Let `G` be a finite group and `S` a scheme. The constant group scheme `G_S` has a section at each
element of `G` (`TauCeti.GroupScheme.constantSection`). Every point of `G_S` over `T` is Zariski
locally on `T` one of these sections (`TauCeti.GroupScheme.exists_sieve_constantSection`), and the
sections at two different elements agree only over the empty scheme
(`TauCeti.GroupScheme.isEmpty_of_toUnit_comp_constantSection_eq`). In other words, a point of `G_S`
over `T` is a decomposition of `T` into open and closed subschemes indexed by `G`.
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

/-- The morphism underlying the section at `g` is evaluation at `g`. -/
theorem constantPoint_toUnit_comp_constantSection (T : Over S) (g : G) :
    constantPoint (toUnit T ≫ constantSection S G g) = specULiftZIsTerminal.from T.left ≫
      Spec.map (CommRingCat.ofHom (eval (ULift.{u} ℤ) G g).toRingHom) := by
  -- The projection of the section to `Spec (G → ℤ)`, computed in the base change of `Spec (G → ℤ)`.
  have h : (constantSection S G g).left ≫ pullback.fst _ _ ≫ eqToHom (groupScheme_X_left _ G) =
      ((Functor.LaxMonoidal.ε (Over.pullback (specULiftZIsTerminal.from S))).left ≫
        pullback.fst _ _) ≫ Spec.map (CommRingCat.ofHom (eval (ULift.{u} ℤ) G g).toRingHom) := by
    refine (congrArg (fun s : 𝟙_ (Over S) ⟶ (Over.pullback (specULiftZIsTerminal.from S)).obj
      (groupScheme (ULift.{u} ℤ) G).X ↦ s.left ≫ pullback.fst _ _ ≫
        eqToHom (groupScheme_X_left _ G)) (constantSection_apply S G g)).trans ?_
    simp only [Over.comp_left, Category.assoc, Over.pullback_map_left, pullback.lift_fst_assoc,
      groupSchemeSection_left]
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

end TauCeti.GroupScheme
