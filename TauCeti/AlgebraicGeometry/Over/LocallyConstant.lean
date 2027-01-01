/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Scheme.LocallyConstant
import Mathlib.AlgebraicGeometry.Sites.BigZariski
import TauCeti.AlgebraicGeometry.Cover.Open
import TauCeti.CategoryTheory.Comma.Over.Pullback
import TauCeti.CategoryTheory.Functor.Basic
import TauCeti.CategoryTheory.Sites.Hypercover.Zero.IsMonHom

/-!
# Morphisms over a base which vary with a locally constant function

Let `φ : S → α` be a locally constant function on a scheme `S`, and `f a : X ⟶ Y` a family of
morphisms over `S` indexed by `α`. Since `S` is the disjoint union of the open and closed fibres
`φ⁻¹(a)`, there is a unique morphism `φ.overDesc f : X ⟶ Y` over `S` which agrees with `f a` after
base change to `φ⁻¹(a)`, for every `a` (`LocallyConstant.pullback_map_overDesc`,
`LocallyConstant.eq_overDesc_iff`). More generally it agrees with `f a` after every base change
`T ⟶ S` along which `φ` is constant with value `a`
(`LocallyConstant.pullback_map_overDesc_of_forall_eq`), and its formation commutes with every base
change (`LocallyConstant.pullback_map_overDesc_eq_overDesc_comap`).

Properties of the morphisms `f a` which can be checked on an open cover of `S` pass to
`φ.overDesc f`, and only the values `a` of `φ` matter. If these `f a` are homomorphisms of monoid
schemes, so is `φ.overDesc f` (`LocallyConstant.isMonHom_overDesc`). If their underlying morphisms
have a property which is local at the target, such as being affine, so has that of `φ.overDesc f`
(`LocallyConstant.property_overDesc_left`).

For instance, multiplication by an integer on a commutative group scheme over `S` has a variant in
which the integer is a locally constant function on `S`.
-/

public section

universe u v

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace LocallyConstant

variable {S : Scheme.{u}} {α : Type v} (φ : LocallyConstant S α) {X Y : Over S}

/-- The function `φ`, pulled back to `X` and with values in its range, which is a small type. -/
private def overIndex (X : Over S) : LocallyConstant X.left (Set.range φ) :=
  LocallyConstant.comap X.hom.base.hom
    ⟨Set.rangeFactorization φ, (IsLocallyConstant.iff_eventually_eq _).mpr fun s ↦
      (φ.isLocallyConstant.eventually_eq s).mono fun _ h ↦ Subtype.ext h⟩

/-- The morphism `X ⟶ Y` over `S` which is `f a` over the fibre of the locally constant function
`φ : S → α` over `a`, for every `a : α`. -/
noncomputable def overDesc (f : α → (X ⟶ Y)) : X ⟶ Y :=
  Over.homMk ((φ.overIndex X).toSigma (𝟙 X.left) ≫ Sigma.desc fun a ↦ (f a).left) <| by
    have h : (Sigma.desc fun a : Set.range φ ↦ (f a).left) ≫ Y.hom =
        Sigma.desc (fun _ ↦ 𝟙 X.left) ≫ X.hom := by
      ext a : 1
      simp
    rw [Category.assoc, h, toSigma_sigmaDesc_assoc, Category.id_comp]

private theorem overDesc_left_eq (f : α → (X ⟶ Y)) :
    (φ.overDesc f).left = (φ.overIndex X).toSigma (𝟙 X.left) ≫ Sigma.desc fun a ↦ (f a).left :=
  (rfl)

/-- The fibres of `φ` over its values cover `S`. -/
private theorem isOpenCover_values :
    TopologicalSpace.IsOpenCover fun s ↦ (φ.fiberClopens (φ s)).toOpens :=
  .mk <| top_le_iff.mp fun s _ ↦ TopologicalSpace.Opens.mem_iSup.mpr
    ⟨s, TopologicalSpace.Clopens.mem_toOpens_iff.mpr (mem_fiberClopens.mpr rfl)⟩

/-- After base change along a morphism `t : T ⟶ S` on whose image `φ` takes the constant value `a`,
the morphism `φ.overDesc f` is `f a`. -/
theorem pullback_map_overDesc_of_forall_eq (f : α → (X ⟶ Y)) {T : Scheme.{u}} (t : T ⟶ S) {a : α}
    (h : ∀ x, φ (t x) = a) :
    (Over.pullback t).map (φ.overDesc f) = (Over.pullback t).map (f a) := by
  rw [Over.pullback_map_eq_map_iff]
  -- if `T` is empty, both sides have empty source, and otherwise `a` is a value of `φ`
  cases isEmpty_or_nonempty T with
  | inl hT =>
    have := Function.isEmpty (pullback.snd X.hom t)
    exact (isInitialOfIsEmpty (X := pullback X.hom t)).hom_ext _ _
  | inr hT =>
    obtain ⟨x₀⟩ := hT
    have ha : a ∈ Set.range φ := ⟨t x₀, h x₀⟩
    -- the projection `X ×_S T ⟶ X` factors through the fibre over `a` of `φ` pulled back to `X`
    have hr : Set.range (pullback.fst X.hom t) ⊆
        Set.range (Scheme.Opens.ι ((φ.overIndex X).fiberClopens ⟨a, ha⟩).toOpens) := by
      rintro _ ⟨x, rfl⟩
      rw [mem_range_ι_fiberClopens]
      -- the value at `x` is that of `φ` at the image of `x` in `S`
      refine Subtype.ext (?_ : φ (X.hom (pullback.fst X.hom t x)) = a)
      rw [← Scheme.Hom.comp_apply, pullback.condition, Scheme.Hom.comp_apply]
      exact h _
    rw [← IsOpenImmersion.lift_fac _ _ hr]
    simp only [Category.assoc, overDesc_left_eq, ι_toSigma_assoc, Category.id_comp,
      Sigma.ι_comp_desc]

/-- After base change to the fibre of `φ` over `a`, the morphism `φ.overDesc f` is `f a`. -/
@[simp]
theorem pullback_map_overDesc (f : α → (X ⟶ Y)) (a : α) :
    (Over.pullback (Scheme.Opens.ι (φ.fiberClopens a).toOpens)).map (φ.overDesc f) =
      (Over.pullback (Scheme.Opens.ι (φ.fiberClopens a).toOpens)).map (f a) :=
  φ.pullback_map_overDesc_of_forall_eq f _ (φ.apply_ι_fiberClopens a)

/-- Two morphisms over `S` are equal if they agree after base change to every fibre of a locally
constant function on `S`. -/
theorem over_hom_ext {g g' : X ⟶ Y}
    (h : ∀ a, (Over.pullback (Scheme.Opens.ι (φ.fiberClopens a).toOpens)).map g =
      (Over.pullback (Scheme.Opens.ι (φ.fiberClopens a).toOpens)).map g') : g = g' :=
  -- the members of the cover are the inclusions of the fibres of `φ`
  (S.openCoverOfIsOpenCover _ (.mk φ.iSup_toOpens_fiberClopens)).over_hom_ext h

/-- The morphism `φ.overDesc f` is the only one which agrees with `f a` after base change to the
fibre of `φ` over `a`, for every `a`. -/
theorem eq_overDesc_iff {f : α → (X ⟶ Y)} {g : X ⟶ Y} :
    g = φ.overDesc f ↔ ∀ a, (Over.pullback (Scheme.Opens.ι (φ.fiberClopens a).toOpens)).map g =
      (Over.pullback (Scheme.Opens.ι (φ.fiberClopens a).toOpens)).map (f a) := by
  simp only [← φ.pullback_map_overDesc f]
  exact ⟨fun h _ ↦ h ▸ rfl, φ.over_hom_ext⟩

/-- The morphism `φ.overDesc f` depends only on the `f a` for the values `a` of `φ`. -/
theorem overDesc_congr {f g : α → (X ⟶ Y)} (h : ∀ s, f (φ s) = g (φ s)) :
    φ.overDesc f = φ.overDesc g := by
  have h' (s : S) : (Over.pullback (Scheme.Opens.ι (φ.fiberClopens (φ s)).toOpens)).map
      (φ.overDesc f) = (Over.pullback (Scheme.Opens.ι (φ.fiberClopens (φ s)).toOpens)).map
        (φ.overDesc g) := by
    rw [pullback_map_overDesc, pullback_map_overDesc, h]
  -- the members of the cover are the inclusions of the fibres of `φ`
  exact (S.openCoverOfIsOpenCover _ φ.isOpenCover_values).over_hom_ext h'

/-- **The formation of `φ.overDesc f` commutes with base change**: its base change along
`t : T ⟶ S` is the morphism given by `φ ∘ t` and the base changes of the `f a`. -/
theorem pullback_map_overDesc_eq_overDesc_comap (f : α → (X ⟶ Y)) {T : Scheme.{u}} (t : T ⟶ S) :
    (Over.pullback t).map (φ.overDesc f) =
      (φ.comap t.base.hom).overDesc fun a ↦ (Over.pullback t).map (f a) := by
  refine (eq_overDesc_iff _).mpr fun a ↦
    (Functor.map_eq_map_iff_of_iso (Over.pullbackComp _ t)).mp
      (φ.pullback_map_overDesc_of_forall_eq f _ fun x ↦ ?_)
  -- `φ` is constant with value `a` along `t` restricted to the fibre of `φ ∘ t` over `a`
  rw [Scheme.Hom.comp_apply, ← coe_comap_apply]
  exact (φ.comap t.base.hom).apply_ι_fiberClopens a x

@[simp]
theorem overDesc_const (g : X ⟶ Y) : φ.overDesc (fun _ ↦ g) = g :=
  (φ.eq_overDesc_iff.mpr fun _ ↦ rfl).symm

@[simp, reassoc]
theorem comp_overDesc {W : Over S} (k : W ⟶ X) (f : α → (X ⟶ Y)) :
    k ≫ φ.overDesc f = φ.overDesc fun a ↦ k ≫ f a :=
  φ.eq_overDesc_iff.mpr fun a ↦ by simp only [Functor.map_comp, pullback_map_overDesc]

@[simp, reassoc]
theorem overDesc_comp {Z : Over S} (f : α → (X ⟶ Y)) (k : Y ⟶ Z) :
    φ.overDesc f ≫ k = φ.overDesc fun a ↦ f a ≫ k :=
  φ.eq_overDesc_iff.mpr fun a ↦ by simp only [Functor.map_comp, pullback_map_overDesc]

@[simp]
theorem overDesc_overDesc (f : α → α → (X ⟶ Y)) :
    φ.overDesc (fun a ↦ φ.overDesc (f a)) = φ.overDesc fun a ↦ f a a :=
  φ.eq_overDesc_iff.mpr fun a ↦ by simp only [pullback_map_overDesc]

open scoped CategoryTheory.Obj in
/-- If `f a` is a homomorphism of monoid schemes for every value `a` of `φ`, so is
`φ.overDesc f`. -/
instance isMonHom_overDesc [MonObj X] [MonObj Y] (f : α → (X ⟶ Y))
    [∀ s, IsMonHom (f (φ s))] :
    IsMonHom (φ.overDesc f) := by
  -- the members of the cover are the inclusions of the fibres of `φ`
  have h (s : S) : IsMonHom ((Over.pullback (Scheme.Opens.ι (φ.fiberClopens (φ s)).toOpens)).map
      (φ.overDesc f)) := by
    rw [pullback_map_overDesc]
    infer_instance
  exact (S.openCoverOfIsOpenCover _ φ.isOpenCover_values).isMonHom_of_pullback _ h

/-- If a property of morphisms of schemes is local at the target, and the underlying morphism of
`f a` has it for every value `a` of `φ`, so has the underlying morphism of `φ.overDesc f`. -/
theorem property_overDesc_left {P : MorphismProperty Scheme.{u}} [IsZariskiLocalAtTarget P]
    {f : α → (X ⟶ Y)} (h : ∀ s, P (f (φ s)).left) : P (φ.overDesc f).left :=
  -- over the fibre of `φ` over `φ s`, the morphism is the base change of `f (φ s)`
  Scheme.OpenCover.of_forall_isPullback
    ((S.openCoverOfIsOpenCover _ φ.isOpenCover_values).pullback₁ Y.hom) P fun s ↦
    ⟨_, _, _, (Over.isPullback_pullback_map_left
      (Scheme.Opens.ι (φ.fiberClopens (φ s)).toOpens) (φ.overDesc f)).flip, by
        rw [pullback_map_overDesc]
        exact IsZariskiLocalAtTarget.of_isPullback
          (Over.isPullback_pullback_map_left _ (f (φ s))).flip (h s)⟩

end LocallyConstant
