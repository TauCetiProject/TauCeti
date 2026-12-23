/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import TauCeti.RingTheory.Localization.AlgHom
import TauCeti.Algebra.Category.ModuleCat.FilteredColimits

/-!
# Localizations as directed colimits of localizations

Let `A` be a commutative ring and `(Tⱼ)` a family of multiplicative subsets of `A`, indexed by a
preorder, such that for `i ≤ j` every element of `Tᵢ` divides an element of `Tⱼ`. In terms of
Mathlib's `Submonoid.saturation`, this says that `j ↦ Tⱼ.saturation` is monotone. The subsets
themselves need not be nested: for example, the powers of `fⱼ` form such a family as soon as `fᵢ`
divides `fⱼ` for `i ≤ j`. The localizations `Tⱼ⁻¹A` then form a diagram of `A`-modules
(`TauCeti.localizationDiagram`), with transitions the canonical maps of `A`-algebras
(`TauCeti.localizationLift`).

If the index order is directed and `S` is a multiplicative subset whose saturation is the union of
the saturations of the `Tⱼ`, that is, every element of a `Tⱼ` divides an element of `S` and every
element of `S` divides an element of some `Tⱼ`, then `S⁻¹A` is the colimit of the `Tⱼ⁻¹A`
(`TauCeti.localizationDiagramCoconeIsColimit`). For a presentation of `S⁻¹A` as a colimit of
copies of `A` along multiplications, see `TauCeti.Algebra.Module.LocalizedModule.Sequential`.
-/

public section

noncomputable section

open CategoryTheory Limits Submonoid

universe v u

namespace TauCeti

variable {A : Type u} [CommRing A] {J : Type v} [Preorder J] (T : J → Submonoid A)
  (hT : Monotone fun j ↦ (T j).saturation)

/-- The diagram of the localizations `Tⱼ⁻¹A`, as `A`-modules, for a family of multiplicative subsets
whose saturations increase with `j`. The transitions are the canonical maps of `A`-algebras. -/
@[expose, simps]
def localizationDiagram : J ⥤ ModuleCat.{u} A where
  obj j := .of A (Localization (T j))
  map h := ModuleCat.ofHom
    (localizationLift (Localization (T _)) (saturation_le_iff_le.1 (hT (leOfHom h)))).toLinearMap
  -- The functor laws hold for maps of algebras, because those out of a localization of `A` are
  -- unique. Identities and composites have the expected underlying linear maps by definition.
  map_id j := ModuleCat.hom_ext <| congrArg AlgHom.toLinearMap <|
    (IsLocalization.algHom_subsingleton (T j)).elim _ (AlgHom.id A _)
  map_comp {i _ _} _ _ := ModuleCat.hom_ext <| congrArg AlgHom.toLinearMap <|
    (IsLocalization.algHom_subsingleton (T i)).elim _ (AlgHom.comp _ _)

/-- On elements, the transitions of the diagram of localizations are the canonical maps
`Tᵢ⁻¹A → Tⱼ⁻¹A`. -/
theorem localizationDiagram_map_apply {i j : J} (h : i ⟶ j) (x : Localization (T i)) :
    (localizationDiagram T hT).map h x =
      localizationLift (Localization (T j)) (saturation_le_iff_le.1 (hT (leOfHom h))) x :=
  rfl

variable {S : Submonoid A} (hS : ∀ j, T j ≤ S.saturation.toSubmonoid)
  (L : Type u) [CommRing L] [Algebra A L] [IsLocalization S L]

/-- The canonical maps `Tⱼ⁻¹A → S⁻¹A`, as a cocone over the diagram of the `Tⱼ⁻¹A`, for a
multiplicative subset `S` such that every element of every `Tⱼ` divides an element of `S`. -/
@[expose, simps]
def localizationDiagramCocone : Cocone (localizationDiagram T hT) where
  pt := .of A L
  ι :=
    { app j := ModuleCat.ofHom (localizationLift L (hS j)).toLinearMap
      naturality i _ _ := ModuleCat.hom_ext <| congrArg AlgHom.toLinearMap <|
        (IsLocalization.algHom_subsingleton (T i)).elim
          (AlgHom.comp (localizationLift L (hS _)) (localizationLift _ _))
          (AlgHom.comp (AlgHom.id A L) (localizationLift L (hS i))) }

/-- On elements, the legs of the cocone are the canonical maps `Tⱼ⁻¹A → S⁻¹A`. -/
theorem localizationDiagramCocone_ι_app_apply (j : J) (x : Localization (T j)) :
    (localizationDiagramCocone T hT hS L).ι.app j x = localizationLift L (hS j) x :=
  rfl

omit [Preorder J] in
/-- If every element of `S` divides an element of some `Tⱼ`, then every element of `S⁻¹A` comes from
some `Tⱼ⁻¹A`. -/
private theorem exists_localizationLift_eq (h : ∀ s ∈ S, ∃ j, s ∈ (T j).saturation) (x : L) :
    ∃ j, ∃ y : Localization (T j), localizationLift L (hS j) y = x := by
  obtain ⟨a, s, rfl⟩ := IsLocalization.exists_mk'_eq S x
  obtain ⟨j, hj⟩ := h s s.property
  obtain ⟨u, hu⟩ := (IsLocalization.mem_saturation_iff_isUnit_algebraMap (T j)
    (Localization (T j))).1 hj
  refine ⟨j, a • (↑u⁻¹ : Localization (T j)), ?_⟩
  rw [IsLocalization.eq_mk'_iff_mul_eq, map_smul, smul_mul_assoc,
    ← (localizationLift L (hS j)).commutes, ← map_mul, ← hu, Units.inv_mul, map_one,
    Algebra.smul_def, mul_one]

/-- If the index order is directed and every element of `S` divides an element of some `Tⱼ`, then an
element of `Tᵢ⁻¹A` that vanishes in `S⁻¹A` vanishes in some `Tₖ⁻¹A` with `i ≤ k`. -/
private theorem exists_localizationLift_eq_zero [IsDirectedOrder J]
    (h : ∀ s ∈ S, ∃ j, s ∈ (T j).saturation) {i : J} {x : Localization (T i)}
    (hx : localizationLift L (hS i) x = 0) :
    ∃ k, ∃ hik : i ≤ k,
      localizationLift (Localization (T k)) (saturation_le_iff_le.1 (hT hik)) x = 0 := by
  obtain ⟨a, t, rfl⟩ := IsLocalization.exists_mk'_eq (T i) x
  have mk'_mul {B : Type u} [CommRing B] [Algebra A B] (g : Localization (T i) →ₐ[A] B) :
      g (IsLocalization.mk' _ a t) * algebraMap A B t = algebraMap A B a := by
    rw [← g.commutes, ← map_mul, IsLocalization.mk'_spec, g.commutes]
  obtain ⟨s, hs⟩ := (IsLocalization.map_eq_zero_iff S L a).1 <| by
    rw [← mk'_mul (localizationLift L (hS i)), hx, zero_mul]
  obtain ⟨j, hj⟩ := h s s.property
  obtain ⟨k, hik, hjk⟩ := exists_ge_ge i j
  refine ⟨k, hik, ?_⟩
  -- both `s` and `t` are units in the localization at `T k`
  have hsk : IsUnit (algebraMap A (Localization (T k)) s) :=
    (IsLocalization.mem_saturation_iff_isUnit_algebraMap (T k) _).1 (hT hjk hj)
  have htk : IsUnit (algebraMap A (Localization (T k)) t) :=
    (IsLocalization.mem_saturation_iff_isUnit_algebraMap (T k) _).1
      (saturation_le_iff_le.1 (hT hik) t.property)
  rw [← htk.mul_left_eq_zero, mk'_mul, ← hsk.mul_right_eq_zero, ← map_mul, hs, map_zero]

/-- **A localization as a directed colimit of localizations.** If the index order is directed, every
element of every `Tⱼ` divides an element of `S`, and every element of `S` divides an element of some
`Tⱼ`, then `S⁻¹A` is the colimit of the `Tⱼ⁻¹A`. -/
def localizationDiagramCoconeIsColimit [IsDirectedOrder J]
    (h : ∀ s ∈ S, ∃ j, s ∈ (T j).saturation) :
    IsColimit (localizationDiagramCocone T hT hS L) :=
  ModuleCat.isColimitOfJointlySurjectiveOfMapEqZero _
    (fun x ↦
      have ⟨j, y, hy⟩ := exists_localizationLift_eq T hS L h x
      ⟨j, y, (localizationDiagramCocone_ι_app_apply T hT hS L j y).trans hy⟩)
    fun i x hx ↦
      have ⟨k, hik, hk⟩ := exists_localizationLift_eq_zero T hT hS L h
        ((localizationDiagramCocone_ι_app_apply T hT hS L i x).symm.trans hx)
      ⟨k, hik, (localizationDiagram_map_apply T hT (homOfLE hik) x).trans hk⟩

end TauCeti
