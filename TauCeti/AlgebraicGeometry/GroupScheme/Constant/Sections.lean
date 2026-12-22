/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Group.Abelian
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
import TauCeti.AlgebraicGeometry.Morphisms.Etale.Basic
import TauCeti.AlgebraicGeometry.RationalPoint.Basic
import TauCeti.CategoryTheory.Monoidal.Cartesian.Over

/-!
# Group schemes which are disjoint unions of sections

Let `G` be a group scheme over `S` and `φ : A →* G(S)` a homomorphism from an abstract group `A` to
the group of sections of `G`. We say that `G` is **split by** `φ` when the sections `φ a` identify
`G` with the disjoint union of copies of `S` indexed by `A` (`TauCeti.GroupScheme.IsSplitBy`); then
`G` is the constant group scheme on `A`, with `φ` giving its tautological sections.

An étale group scheme `G` is split by `φ` as soon as `φ` is injective on every fibre and every point
of `G` lies on some section `φ a` (`TauCeti.GroupScheme.isSplitBy_of_etale`): sections of an étale
morphism are open immersions, and two sections `φ a`, `φ b` which meet at a point of `S` agree over
its residue field, so that `φ (a / b)` meets the identity section there.

When `G` is split by `φ`, a morphism from `G` to a scheme `H` over `S` is the same as a family of
sections of `H` indexed by `A` (`TauCeti.GroupScheme.IsSplitBy.desc`, `IsSplitBy.eq_desc_iff`). If
`H` is a group scheme, the homomorphisms `G ⟶ H` are the families which are homomorphisms
`A →* H(S)` (`TauCeti.GroupScheme.IsSplitBy.isMonHom_iff`). For étale `H`, a homomorphism `G ⟶ H`
is an open immersion if the resulting homomorphism `A →* H(S)` is injective on every fibre
(`TauCeti.GroupScheme.IsSplitBy.isOpenImmersion_left_of_etale`).

The group laws on sections are written multiplicatively, and `G(S)` is the group of morphisms
`𝟙_ (Over S) ⟶ G`.

## Main definitions

* `TauCeti.GroupScheme.IsSplitBy φ`: the group scheme `G` is the disjoint union of the sections
  `φ a`.
* `TauCeti.GroupScheme.IsSplitBy.desc`: the morphism out of a split group scheme with prescribed
  values on the sections `φ a`.

## Main results

* `TauCeti.GroupScheme.isSplitBy_of_etale`: the criterion for étale group schemes.
* `TauCeti.GroupScheme.IsSplitBy.isMonHom_iff`: homomorphisms are detected on the sections `φ a`.
* `TauCeti.GroupScheme.IsSplitBy.isOpenImmersion_left_of_etale`: homomorphisms to étale group
  schemes which are injective on the fibres of the sections are open immersions.

## References

* M. Demazure, A. Grothendieck et al., *Schémas en groupes* (SGA 3), Exp. I, 4.1: constant group
  schemes over a base.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry MonObj

universe u

namespace TauCeti.GroupScheme

variable {S : Scheme.{u}} {G H : Over S}

/-! ### Sections meeting at a point -/

/-- Two sections of a scheme over `S` meet at `s` exactly when they have the same restriction to
the spectrum of the residue field of `s`. -/
private theorem left_apply_eq_iff_comp_eq (x y : 𝟙_ (Over S) ⟶ G) (s : S) :
    x.left s = y.left s ↔
      (Over.homMk (S.fromSpecResidueField s) : Over.mk (S.fromSpecResidueField s) ⟶ 𝟙_ (Over S)) ≫
          x =
        (Over.homMk (S.fromSpecResidueField s) :
          Over.mk (S.fromSpecResidueField s) ⟶ 𝟙_ (Over S)) ≫ y := by
  obtain ⟨p⟩ : Nonempty (Spec (S.residueField s)) := inferInstance
  have hp : S.fromSpecResidueField s p = s := Scheme.fromSpecResidueField_apply s p
  have h : S.fromSpecResidueField s ≫ x.left = S.fromSpecResidueField s ≫ y.left ↔
      x.left s = y.left s := by
    have h := AlgebraicGeometry.comp_eq_comp_iff_of_section (f := G.hom) (Over.w x) (Over.w y)
      (S.fromSpecResidueField s) p
    -- `x.left` starts at `(𝟙_ (Over S)).left`, which is `S` by definition of the slice category
    exact h.trans (iff_of_eq (congrArg₂ (· = ·) (congrArg x.left hp) (congrArg y.left hp)))
  exact h.symm.trans ⟨fun h ↦ Over.OverMorphism.ext h, fun h ↦ congrArg (·.left) h⟩

/-- Two sections meet at `s` exactly when their images under a monomorphism over `S` do. -/
theorem comp_left_apply_eq_iff_of_mono (f : G ⟶ H) [Mono f] (x y : 𝟙_ (Over S) ⟶ G) (s : S) :
    (x ≫ f).left s = (y ≫ f).left s ↔ x.left s = y.left s := by
  simp only [left_apply_eq_iff_comp_eq, ← Category.assoc, cancel_mono]

/-- Two sections of a group scheme meet at `s` exactly when their quotient meets the identity
section at `s`. -/
theorem div_left_apply_eq_one_iff [GrpObj G] (x y : 𝟙_ (Over S) ⟶ G) (s : S) :
    (x / y).left s = (1 : 𝟙_ (Over S) ⟶ G).left s ↔ x.left s = y.left s := by
  simp only [left_apply_eq_iff_comp_eq, GrpObj.comp_div, MonObj.comp_one, div_eq_one]

/-- Over a field, two sections which meet are equal. -/
theorem left_apply_eq_iff_eq {K : Type u} [Field K] {G : Over (Spec (.of K))}
    (x y : 𝟙_ (Over (Spec (.of K))) ⟶ G) (s : Spec (.of K)) :
    x.left s = y.left s ↔ x = y := by
  have h := AlgebraicGeometry.comp_eq_comp_iff_of_section (f := G.hom) (Over.w x) (Over.w y)
    (𝟙 (Spec (.of K))) s
  exact h.symm.trans ⟨fun h ↦ Over.OverMorphism.ext
    ((Category.id_comp _).symm.trans (h.trans (Category.id_comp _))), fun h ↦ h ▸ rfl⟩

/-! ### Disjoint sections of an étale group scheme -/

variable {A : Type*} [Group A] [GrpObj G] {φ : A →* (𝟙_ (Over S) ⟶ G)}

/-- **Disjoint sections of an étale group scheme.** If `G` is étale over `S` and `φ : A →* G(S)` is
injective on every fibre, that is, `φ a` meets the identity section only for `a = 1`, then the
sections `φ a` embed the disjoint union of copies of `S` indexed by `A` as an open subscheme of
`G`. -/
theorem isOpenImmersion_sigmaDesc_left [Small.{u} A] [Etale G.hom]
    (hφ : ∀ (a : A) (s : S), (φ a).left s = (1 : 𝟙_ (Over S) ⟶ G).left s → a = 1) :
    IsOpenImmersion (Sigma.desc fun a ↦ (φ a).left) := by
  have hw (a : A) : (φ a).left ≫ G.hom = 𝟙 S := Over.w (φ a)
  have (a : A) : IsOpenImmersion (φ a).left := by
    have : IsSplitMono (φ a).left := ⟨⟨⟨G.hom, hw a⟩⟩⟩
    have : Etale ((φ a).left ≫ G.hom) := by rw [hw]; exact (inferInstance : Etale (𝟙 S))
    have : Etale (φ a).left := Etale.of_comp _ G.hom
    exact IsOpenImmersion.of_etale_of_universallyInjective _
  refine isOpenImmersion_sigmaDesc _ _ fun a b hab ↦ Set.disjoint_left.2 ?_
  rintro _ ⟨s, rfl⟩ ⟨t, ht⟩
  obtain rfl : t = s := by
    have h := congrArg G.hom ht
    rwa [AlgebraicGeometry.section_apply (hw a), AlgebraicGeometry.section_apply (hw b)] at h
  refine hab (div_eq_one.mp (hφ (a / b) t ?_))
  rw [map_div, div_left_apply_eq_one_iff, ht]

variable [Small.{u} A]

/-- **`G` is split by `φ : A →* G(S)`** when the sections `φ a` exhibit `G` as the disjoint union of
copies of `S` indexed by `A`. Then `G` is the constant group scheme on `A`. -/
def IsSplitBy (φ : A →* (𝟙_ (Over S) ⟶ G)) : Prop :=
  IsIso (Sigma.desc fun a ↦ (φ a).left)

/-- The defining condition of `IsSplitBy`. -/
theorem isSplitBy_iff : IsSplitBy φ ↔ IsIso (Sigma.desc fun a ↦ (φ a).left) := Iff.rfl

/-- **An étale group scheme covered by its sections is split.** If `G` is étale over `S`, the
homomorphism `φ : A →* G(S)` is injective on every fibre and every point of `G` lies on some section
`φ a`, then `G` is split by `φ`. -/
theorem isSplitBy_of_etale [Etale G.hom]
    (hφ : ∀ (a : A) (s : S), (φ a).left s = (1 : 𝟙_ (Over S) ⟶ G).left s → a = 1)
    (hs : ∀ z : G.left, ∃ (a : A) (s : S), (φ a).left s = z) : IsSplitBy φ := by
  refine (isIso_iff_isOpenImmersion_and_surjective _).2
    ⟨isOpenImmersion_sigmaDesc_left hφ, ⟨fun z ↦ ?_⟩⟩
  obtain ⟨a, s, rfl⟩ := hs z
  exact ⟨Sigma.ι (fun _ : A ↦ (𝟙_ (Over S)).left) a s, by
    rw [← Scheme.Hom.comp_apply, Sigma.ι_comp_desc]⟩

namespace IsSplitBy

variable (h : IsSplitBy φ)
include h

/-- Morphisms out of a group scheme split by `φ` agree if they agree on the sections `φ a`. -/
theorem hom_ext {f g : G ⟶ H} (hfg : ∀ a, φ a ≫ f = φ a ≫ g) : f = g := by
  have : IsIso (Sigma.desc fun a ↦ (φ a).left) := h
  ext1
  rw [← cancel_epi (Sigma.desc fun a ↦ (φ a).left)]
  exact Sigma.hom_ext _ _ fun a ↦ by
    simpa only [Sigma.ι_comp_desc_assoc, Over.comp_left] using congrArg (·.left) (hfg a)

/-- Morphisms out of the square of a group scheme split by `φ` agree if they agree on the pairs of
sections `(φ a, φ b)`. -/
theorem tensor_hom_ext {f g : G ⊗ G ⟶ H}
    (hfg : ∀ a b, lift (φ a) (φ b) ≫ f = lift (φ a) (φ b) ≫ g) : f = g := by
  have : IsIso (Sigma.desc fun a ↦ (φ a).left) := h
  -- the sections `φ a` form an open cover of `G`, so the pairs `(φ a, φ b)` cover `G ×_S G`
  let 𝒰 : G.left.OpenCover := ((sigmaOpenCover fun _ : A ↦ (𝟙_ (Over S)).left).pushforwardIso
    (Sigma.desc fun a ↦ (φ a).left)).copy A (fun _ ↦ (𝟙_ (Over S)).left) (fun a ↦ (φ a).left)
      (Equiv.refl _) (fun _ ↦ Iso.refl _) fun a ↦
        ((Category.id_comp _).trans (Sigma.ι_comp_desc (fun a ↦ (φ a).left) a)).symm
  ext1
  refine Scheme.Cover.hom_ext (Scheme.Pullback.openCoverOfLeftRight 𝒰 𝒰 G.hom G.hom) _ _
    fun ⟨a, b⟩ ↦ ?_
  have hab : (Scheme.Pullback.openCoverOfLeftRight 𝒰 𝒰 G.hom G.hom).f (a, b) =
      pullback.fst _ _ ≫ (lift (φ a) (φ b)).left :=
    Over.pullback_map_eq_fst_comp_lift_left (φ a) (φ b)
  rw [hab]
  exact (Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·.left) (hfg a b)).trans (Category.assoc _ _ _).symm)

/-- The morphism out of a group scheme split by `φ` which takes the value `y a` on the section
`φ a`. -/
noncomputable def desc (y : A → (𝟙_ (Over S) ⟶ H)) : G ⟶ H :=
  have : IsIso (Sigma.desc fun a ↦ (φ a).left) := h
  Over.homMk (inv (Sigma.desc fun a ↦ (φ a).left) ≫ Sigma.desc fun a ↦ (y a).left) <| by
    rw [Category.assoc, IsIso.inv_comp_eq]
    exact Sigma.hom_ext _ _ fun a ↦ by simp

/-- The value of `h.desc y` on the section `φ a` is `y a`. -/
@[reassoc (attr := simp)]
theorem comp_desc (y : A → (𝟙_ (Over S) ⟶ H)) (a : A) : φ a ≫ h.desc y = y a := by
  have : IsIso (Sigma.desc fun a ↦ (φ a).left) := h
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

/-- **Homomorphisms out of a split group scheme.** A morphism `f` from a group scheme split by `φ`
to a monoid scheme is a homomorphism exactly when `a ↦ φ a ≫ f` is one. -/
theorem isMonHom_iff [MonObj H] {f : G ⟶ H} :
    IsMonHom f ↔ φ 1 ≫ f = 1 ∧ ∀ a b, φ (a * b) ≫ f = (φ a ≫ f) * (φ b ≫ f) := by
  refine ⟨fun _ ↦ ⟨by rw [map_one, MonObj.one_comp], fun a b ↦ by rw [map_mul, MonObj.mul_comp]⟩,
    fun ⟨h1, hf⟩ ↦ ⟨?_, h.tensor_hom_ext fun a b ↦ ?_⟩⟩
  · rw [MonObj.one_eq_one, ← map_one φ, h1, MonObj.one_eq_one]
  · rw [← Category.assoc, ← Hom.mul_def, ← map_mul, hf, Hom.mul_def, lift_map_assoc]

/-- The morphism out of a split group scheme given by a homomorphism `ψ : A →* H(S)` is a
homomorphism. -/
theorem isMonHom_desc [MonObj H] (ψ : A →* (𝟙_ (Over S) ⟶ H)) : IsMonHom (h.desc ψ) :=
  h.isMonHom_iff.mpr ⟨by rw [comp_desc, map_one],
    fun a b ↦ by rw [comp_desc, comp_desc, comp_desc, map_mul]⟩

/-- **Homomorphisms from a split to an étale group scheme.** Let `G` be split by `φ` and `H` étale
over `S`. A homomorphism `f : G ⟶ H` for which `a ↦ φ a ≫ f` is injective on every fibre is an open
immersion. -/
theorem isOpenImmersion_left_of_etale [GrpObj H] [Etale H.hom] (f : G ⟶ H) [IsMonHom f]
    (hf : ∀ (a : A) (s : S), (φ a ≫ f).left s = (1 : 𝟙_ (Over S) ⟶ H).left s → a = 1) :
    IsOpenImmersion f.left := by
  have : IsIso (Sigma.desc fun a ↦ (φ a).left) := h
  let ψ : A →* (𝟙_ (Over S) ⟶ H) := .mk' (φ · ≫ f) fun a b ↦ by rw [map_mul, MonObj.mul_comp]
  have hψ : IsOpenImmersion (Sigma.desc fun a ↦ (ψ a).left) := isOpenImmersion_sigmaDesc_left hf
  have hd : (Sigma.desc fun a ↦ (φ a).left) ≫ f.left = Sigma.desc fun a ↦ (ψ a).left :=
    Sigma.hom_ext _ _ fun a ↦ by simp [ψ]
  rwa [← hd, MorphismProperty.cancel_left_of_respectsIso @IsOpenImmersion] at hψ

end IsSplitBy

end TauCeti.GroupScheme
