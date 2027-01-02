/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.OpenImmersion
public import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Section
import Mathlib.AlgebraicGeometry.Pullbacks

/-!
# Open immersions: ranges, stalks, and sections

In a cartesian square of schemes, the preimage of an open immersion's range is the
range of the base-changed immersion.

An open immersion `j : U ⟶ X` identifies the stalk of `U` at `u` with the stalk of `X` at `j u`,
so the former is factorial whenever the latter is
(`AlgebraicGeometry.Scheme.Hom.uniqueFactorizationMonoid_stalk_of_isOpenImmersion`).

For an open immersion `j : U ⟶ X`, a function on an open `W` of `X` pulls back to zero along `j`
exactly when it restricts to zero on the image `j ''ᵁ (j ⁻¹ᵁ W)`
(`AlgebraicGeometry.Scheme.Hom.app_eq_zero_iff`).

An open immersion out of an empty scheme has empty range
(`AlgebraicGeometry.Scheme.Hom.opensRange_eq_bot_of_isEmpty`).

If `g : X ⟶ T` sends a point `x` into the range of an open immersion `j : U ⟶ T`, then `g`
restricted to some affine neighbourhood of `x` factors through `j`
(`AlgebraicGeometry.Scheme.Hom.exists_affineOpens_lift`).

Composing an open immersion with a further morphism gives an isomorphism exactly when the
inclusion of its image gives an isomorphism with the same morphism
(`AlgebraicGeometry.Scheme.Hom.isIso_opensRange_ι_comp_iff`).

The range of a composite `g ≫ x` lies in the range of `x`
(`AlgebraicGeometry.Scheme.Hom.range_comp_subset_range`). Points of `X` that land in the range of
an open immersion `f` and are dense in it lift to points of the source that are dense there
(`AlgebraicGeometry.Scheme.Hom.dense_iUnion_range_lift`). A morphism with the same image as an
open immersion `i` factors through `i` by a surjective morphism
(`AlgebraicGeometry.IsOpenImmersion.surjective_lift`).

The base change of a morphism `f` along an open immersion `g` is an isomorphism on functions over an
open `V` when `f` is one over the image of `V` under `g`
(`CategoryTheory.IsPullback.isIso_app_of_isOpenImmersion`).

Changing the second factor of a fibre product by an open immersion induces an open immersion
(`AlgebraicGeometry.isOpenImmersion_pullback_mapSnd`).

For an open immersion `f : Y ⟶ X` of schemes over `S`, the morphisms `T ⟶ Y` over `S` are the
morphisms `T ⟶ X` over `S` landing in the range of `f`
(`TauCeti.AlgebraicGeometry.overHomEquivOfIsOpenImmersion`). Hence a morphism over `S` from an open
`V` of a scheme `T` over `S` factors through an open immersion `W ⟶ R` over `S` on an open
neighbourhood of every point it sends into the range of `W`
(`TauCeti.AlgebraicGeometry.exists_opens_comp_eq_of_isOpenImmersion`).

An open `W` of `X` maps to `Y` by an open immersion whenever it is covered by the preimages of
opens of `Y` over which `g : X ⟶ Y` restricts to an open immersion
(`AlgebraicGeometry.Scheme.Hom.isOpenImmersion_ι_comp_of_le_iSup`).

A monomorphism over a base is an open immersion when factoring through it is equivalent to
having range in a fixed open subset (`CategoryTheory.Over.Hom.isOpenImmersion_of_factorsThrough`).
-/

public section

open CategoryTheory Limits

namespace AlgebraicGeometry

/-- Changing the second factor of a fibre product by an open immersion gives an
open immersion of the fibre products. -/
instance isOpenImmersion_pullback_mapSnd {X Y S T : Scheme} (π : T ⟶ S) (f : Y ⟶ S)
    (g : X ⟶ S) (i : X ⟶ Y) (hi : i ≫ f = g) [IsOpenImmersion i] :
    IsOpenImmersion (pullback.mapSnd π f g i hi) := by
  rw [pullback.mapSnd_def]
  infer_instance

end AlgebraicGeometry

namespace AlgebraicGeometry.Scheme

/-- In a cartesian square, the preimage of an open immersion's range is the range of its
base change. -/
lemma preimage_opensRange_of_isPullback {P X Y S : Scheme.{u}}
    {c : P ⟶ X} {g' : P ⟶ Y} {g : X ⟶ S} {b : Y ⟶ S}
    [IsOpenImmersion g] [IsOpenImmersion g'] (h : IsPullback c g' g b) :
    b ⁻¹ᵁ g.opensRange = g'.opensRange := by
  simpa using (IsOpenImmersion.image_preimage_eq_preimage_image_of_isPullback h ⊤).symm

/-- The base change `π` of `f` along an open immersion `g` is an isomorphism on functions over an
open `V` when `f` is one over the image of `V` under `g`. No finiteness condition on `f` is
needed. -/
theorem _root_.CategoryTheory.IsPullback.isIso_app_of_isOpenImmersion {P X Y Z : Scheme.{u}}
    {p : P ⟶ X} {π : P ⟶ Z} {f : X ⟶ Y} {g : Z ⟶ Y} (H : IsPullback p π f g) [IsOpenImmersion g]
    (V : Z.Opens) (h : IsIso (f.app (g ''ᵁ V))) : IsIso (π.app V) := by
  have : IsOpenImmersion p := MorphismProperty.of_isPullback H.flip ‹_›
  rw [← g.preimage_image_eq V]
  have hV : IsIso ((π ≫ g).app (g ''ᵁ V)) := by
    rw [← H.w, Hom.comp_app]
    exact h.comp_isIso' (p.isIso_app _ (by
      rw [← preimage_opensRange_of_isPullback H.flip]
      exact f.preimage_mono (g.image_le_opensRange V)))
  rw [Hom.comp_app] at hV
  exact (isIso_comp_left_iff _ _).mp hV

/-- For an open immersion `j : U ⟶ X`, the stalk of `U` at `u` is a unique factorization monoid
whenever the stalk of `X` at `j u` is. -/
theorem Hom.uniqueFactorizationMonoid_stalk_of_isOpenImmersion {U X : Scheme.{u}} (j : U ⟶ X)
    [IsOpenImmersion j] (u : U) [UniqueFactorizationMonoid (X.presheaf.stalk (j u))] :
    UniqueFactorizationMonoid (U.presheaf.stalk u) :=
  (asIso (j.stalkMap u)).commRingCatIsoToRingEquiv.toMulEquiv.uniqueFactorizationMonoid
    inferInstance

/-- For an open immersion `j : U ⟶ X`, a function on an open `W` of `X` pulls back to zero on
`j ⁻¹ᵁ W` exactly when it restricts to zero on the image `j ''ᵁ (j ⁻¹ᵁ W)`. -/
theorem Hom.app_eq_zero_iff {U X : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j] (W : X.Opens)
    (s : Γ(X, W)) :
    j.app W s = 0 ↔ X.presheaf.map (homOfLE (j.image_preimage_le W)).op s = 0 := by
  rw [← (ConcreteCategory.bijective_of_isIso (j.appIso (j ⁻¹ᵁ W)).inv).injective.eq_iff,
    map_zero, ← ConcreteCategory.comp_apply, Scheme.Hom.app_appIso_inv]
  -- both sides restrict along the inclusion `j ''ᵁ (j ⁻¹ᵁ W) ≤ W`, with different proofs
  rfl

/-- The section isomorphisms of an open immersion commute with restriction of sections.
Adapted from [jizhi-de-jichi's formalization](https://github.com/TauCetiProject/TauCeti/pull/46534).
-/
@[simp]
theorem Hom.appIso_hom_naturality_apply {X Y : Scheme.{u}} (f : X ⟶ Y) [IsOpenImmersion f]
    {U V : X.Opens} (i : V ⟶ U) (s : Γ(Y, f ''ᵁ U)) :
    (f.appIso V).hom (Y.presheaf.map (f.opensFunctor.map i).op s) =
      X.presheaf.map i.op ((f.appIso U).hom s) := by
  simpa only [CommRingCat.comp_apply, Quiver.Hom.unop_op] using
    congrArg (fun g : Γ(Y, f ''ᵁ U) ⟶ Γ(X, V) ↦ g s) (f.appIso_hom_naturality i.op)

/-- An open immersion out of an empty scheme has empty range. -/
@[simp]
lemma Hom.opensRange_eq_bot_of_isEmpty {U X : Scheme.{u}} [IsEmpty U] (j : U ⟶ X)
    [IsOpenImmersion j] : j.opensRange = ⊥ := by
  ext
  simp [Scheme.Hom.coe_opensRange]

/-- Composing with the inclusion of an open immersion's image gives an isomorphism exactly
when composing with the open immersion does. -/
theorem Hom.isIso_opensRange_ι_comp_iff {U X S : Scheme.{u}} (s : U ⟶ X)
    [IsOpenImmersion s] (f : X ⟶ S) : IsIso (s.opensRange.ι ≫ f) ↔ IsIso (s ≫ f) := by
  rw [← s.isoOpensRange_inv_comp, Category.assoc, isIso_comp_left_iff]

/-- If `g : X ⟶ T` sends `x` into the range of an open immersion `j : U ⟶ T`, then there are an
affine open neighbourhood `V` of `x` and a morphism `h : V ⟶ U` with `h ≫ j` equal to the
restriction of `g` to `V`. -/
theorem Hom.exists_affineOpens_lift {X T U : Scheme.{u}} (g : X ⟶ T) (j : U ⟶ T)
    [IsOpenImmersion j] {x : X} (hx : g x ∈ Set.range j) :
    ∃ (V : X.affineOpens) (h : V.val.toScheme ⟶ U), x ∈ V.val ∧ h ≫ j = V.val.ι ≫ g := by
  obtain ⟨V, hV, hxV, hVU⟩ :=
    exists_isAffineOpen_mem_and_subset (U := g ⁻¹ᵁ j.opensRange) (x := x) hx
  have hr : Set.range (V.ι ≫ g) ⊆ Set.range j := by
    rintro _ ⟨y, rfl⟩
    rw [Scheme.Hom.comp_apply]
    exact hVU y.property
  exact ⟨⟨V, hV⟩, IsOpenImmersion.lift j (V.ι ≫ g) hr, hxV, IsOpenImmersion.lift_fac _ _ _⟩

/-- The range of a composite of scheme morphisms lies in the range of the second morphism. -/
theorem Hom.range_comp_subset_range {T Y X : Scheme.{u}} (g : T ⟶ Y) (x : Y ⟶ X) :
    Set.range (g ≫ x) ⊆ Set.range x := by
  rw [Scheme.Hom.comp_base, TopCat.coe_comp]
  exact Set.range_comp_subset_range _ _

/-- **Lifts of dense points through an open immersion are dense.** For an open immersion
`f : U ⟶ X` and points `x j : T j ⟶ X` that land in the range of `f` and are dense in it, the
lifts of the `x j` to `U` are dense in `U`. -/
theorem Hom.dense_iUnion_range_lift {U X : Scheme.{u}} (f : U ⟶ X) [IsOpenImmersion f]
    {J : Type*} {T : J → Scheme.{u}} {x : ∀ j, T j ⟶ X}
    (hx : ∀ j, Set.range (x j) ⊆ Set.range f)
    (hd : Set.range f ⊆ closure (⋃ j, Set.range (x j))) :
    Dense (⋃ j, Set.range (IsOpenImmersion.lift f (x j) (hx j))) := by
  rw [f.isOpenEmbedding.isInducing.dense_iff, Set.image_iUnion]
  simp_rw [← Set.range_comp, ← TopCat.coe_comp, ← Scheme.Hom.comp_base, IsOpenImmersion.lift_fac]
  exact fun z ↦ hd (Set.mem_range_self z)

/-- Let `i` be an open immersion and `g` a morphism with the same image. Then the morphism through
which `g` factors, from its source to the source of `i`, is surjective. -/
theorem _root_.AlgebraicGeometry.IsOpenImmersion.surjective_lift {Z V Y : Scheme.{u}} (i : V ⟶ Y)
    [IsOpenImmersion i] (g : Z ⟶ Y) (hg : Set.range g ⊆ Set.range i)
    (hi : Set.range i ⊆ Set.range g) :
    Surjective (IsOpenImmersion.lift i g hg) := by
  refine ⟨fun y ↦ ?_⟩
  obtain ⟨z, hz⟩ := hi ⟨y, rfl⟩
  exact ⟨z, i.isOpenEmbedding.injective
    (by rw [← Scheme.Hom.comp_apply, IsOpenImmersion.lift_fac, hz])⟩

/-- If an open `W` of `X` is covered by the preimages of opens `U k` of `Y` over which
`g : X ⟶ Y` restricts to an open immersion, then `W → X → Y` is an open immersion. -/
theorem Hom.isOpenImmersion_ι_comp_of_le_iSup {X Y : Scheme.{u}} (g : X ⟶ Y) {ι : Type*}
    (U : ι → Y.Opens) (W : X.Opens) (hW : W ≤ ⨆ k, g ⁻¹ᵁ U k)
    (h : ∀ k, IsOpenImmersion (g ∣_ U k)) :
    IsOpenImmersion (W.ι ≫ g) := by
  apply IsZariskiLocalAtTarget.of_range_subset_iSup (P := @IsOpenImmersion) U
  · rintro _ ⟨x, rfl⟩
    obtain ⟨k, hk⟩ := TopologicalSpace.Opens.mem_iSup.mp (hW x.property)
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨k, hk⟩
  · intro k
    have := h k
    have : IsOpenImmersion ((W.ι ∣_ (g ⁻¹ᵁ U k)) ≫ (g ∣_ U k)) := inferInstance
    exact morphismRestrict_comp W.ι g (U k) ▸ this

end AlgebraicGeometry.Scheme

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry

/-- Morphisms over `S` into the source of an open immersion `f : Y ⟶ X` are the morphisms into `X`
landing in its image. -/
noncomputable def overHomEquivOfIsOpenImmersion
    {S : Scheme.{u}} {T Y X : Over S} (f : Y ⟶ X) [IsOpenImmersion f.left] :
    (T ⟶ Y) ≃ { x : T ⟶ X // Set.range x.left ⊆ Set.range f.left } where
  toFun y := ⟨y ≫ f, Scheme.Hom.range_comp_subset_range y.left f.left⟩
  invFun x := Over.homMk (IsOpenImmersion.lift f.left x.val.left x.property) (by
    rw [← Over.w f, IsOpenImmersion.lift_fac_assoc]
    exact Over.w x.val)
  left_inv y := by
    ext1
    exact (IsOpenImmersion.lift_uniq f.left _ _ y.left rfl).symm
  right_inv x := Subtype.ext (Over.OverMorphism.ext (IsOpenImmersion.lift_fac _ _ _))

@[simp]
theorem overHomEquivOfIsOpenImmersion_apply_coe
    {S : Scheme.{u}} {T Y X : Over S} (f : Y ⟶ X) [IsOpenImmersion f.left] (y : T ⟶ Y) :
    (overHomEquivOfIsOpenImmersion f y).val = y ≫ f :=
  (rfl)

@[reassoc (attr := simp)]
theorem overHomEquivOfIsOpenImmersion_symm_comp
    {S : Scheme.{u}} {T Y X : Over S} (f : Y ⟶ X) [IsOpenImmersion f.left]
    (x : { x : T ⟶ X // Set.range x.left ⊆ Set.range f.left }) :
    (overHomEquivOfIsOpenImmersion f).symm x ≫ f = x.val :=
  congrArg Subtype.val ((overHomEquivOfIsOpenImmersion f).apply_symm_apply x)

/-- Let `j : V ⟶ T` be an open immersion into a scheme `T` over `S`, and `a` a morphism over `S`
from `V` to a scheme `R` over `S`. Near every point `j v` such that `a v` lies in the range of an
open immersion `c : W ⟶ R` over `S`, the morphism `a` factors through `c`: there are an open `U` of
`T` containing `j v`, a morphism `m` from `U` to `V` over `T`, and a morphism `c'` from `U` to `W`
over `S` with `c' ≫ c = m ≫ a`. -/
theorem exists_opens_comp_eq_of_isOpenImmersion {S : Scheme.{u}} {T R W : Over S}
    {V : Scheme.{u}} (j : V ⟶ T.left) [IsOpenImmersion j] (a : Over.mk (j ≫ T.hom) ⟶ R)
    (c : W ⟶ R) [IsOpenImmersion c.left] {v : V} (hv : a.left v ∈ Set.range c.left) :
    ∃ (U : T.left.Opens) (m : Over.mk (U.ι ≫ T.hom) ⟶ Over.mk (j ≫ T.hom))
      (c' : Over.mk (U.ι ≫ T.hom) ⟶ W), j v ∈ U ∧ c' ≫ c = m ≫ a ∧
        m ≫ Over.homMk j = (Over.homMk U.ι : Over.mk (U.ι ≫ T.hom) ⟶ T) := by
  let U₁ : V.Opens := a.left ⁻¹ᵁ c.left.opensRange
  let U : T.left.Opens := j ''ᵁ U₁
  let m : Over.mk (U.ι ≫ T.hom) ⟶ Over.mk (j ≫ T.hom) :=
    Over.homMk ((j.isoImage U₁).inv ≫ U₁.ι) (by simp [U])
  have hmc : Set.range (m ≫ a).left ⊆ Set.range c.left := by
    rintro _ ⟨z, rfl⟩
    exact ((j.isoImage U₁).inv z).property
  refine ⟨U, m, (overHomEquivOfIsOpenImmersion c).symm ⟨m ≫ a, hmc⟩, ⟨v, hv, rfl⟩,
    overHomEquivOfIsOpenImmersion_symm_comp c _, ?_⟩
  ext1
  simp [m, U]

end TauCeti.AlgebraicGeometry

namespace CategoryTheory.Over

open AlgebraicGeometry TauCeti.AlgebraicGeometry

/-- A monomorphism over `S` is an open immersion if its factorization functor is given by
the condition that the range lies in a fixed open `U` of the target. -/
theorem Hom.isOpenImmersion_of_factorsThrough {S : Scheme.{u}} {A Y : Over S}
    (ψ : A ⟶ Y) [Mono ψ] (U : Y.left.Opens)
    (hfactor : ∀ {W : Over S} (a : W ⟶ Y),
      (∃ c : W ⟶ A, c ≫ ψ = a) ↔ Set.range a.left ⊆ U) : IsOpenImmersion ψ.left := by
  let Uo : Over S := Over.mk (U.ι ≫ Y.hom)
  let ιU : Uo ⟶ Y := Over.homMk U.ι rfl
  have hιU : Set.range ιU.left ⊆ U := U.range_ι.le
  obtain ⟨c, hc⟩ := (hfactor ιU).mpr hιU
  have hψU : Set.range ψ.left ⊆ Set.range U.ι := by
    rw [U.range_ι]
    exact (hfactor ψ).mp ⟨𝟙 _, Category.id_comp _⟩
  have : IsOpenImmersion ιU.left := (inferInstance : IsOpenImmersion U.ι)
  let d : A ⟶ Uo := (overHomEquivOfIsOpenImmersion ιU).symm ⟨ψ, hψU⟩
  have hd : d ≫ ιU = ψ := overHomEquivOfIsOpenImmersion_symm_comp ιU ⟨ψ, hψU⟩
  have hdc : d ≫ c = 𝟙 A := (cancel_mono ψ).1
    (by rw [Category.assoc, hc, hd, Category.id_comp])
  have hcd : c ≫ d = 𝟙 Uo := (cancel_mono ιU).1
    (by rw [Category.assoc, hd, hc, Category.id_comp])
  have : IsIso d := ⟨c, hdc, hcd⟩
  have : IsIso d.left := (Over.forget _).map_isIso d
  simp only [← hd, Over.comp_left, ιU, Over.homMk_left]
  infer_instance

end CategoryTheory.Over
