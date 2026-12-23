/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.RingTheory.Localization.Saturation
import TauCeti.Algebra.Category.ModuleCat.FilteredColimits

/-!
# Localizations as directed colimits of localizations

Let `A` be a commutative ring and `(Tⱼ)` a family of multiplicative subsets of `A`, indexed by a
preorder, such that for `i ≤ j` every element of `Tᵢ` divides an element of `Tⱼ`. In terms of
Mathlib's `Submonoid.saturation`, this says that `j ↦ Tⱼ.saturation` is monotone. The subsets
themselves need not be nested: for example, the powers of `fⱼ` form such a family as soon as `fᵢ`
divides `fⱼ` for `i ≤ j`. The localizations `Tⱼ⁻¹A` then form a diagram of `A`-modules
(`Submonoid.localizationDiagram`), with transitions the canonical maps of `A`-algebras
(`Submonoid.localizationLift`).

If the index order is directed and `S` is a multiplicative subset whose saturation is the union of
the saturations of the `Tⱼ`, that is, every element of a `Tⱼ` divides an element of `S` and every
element of `S` divides an element of some `Tⱼ`, then `S⁻¹A` is the colimit of the `Tⱼ⁻¹A`
(`Submonoid.localizationDiagramCoconeIsColimit`). For a presentation of `S⁻¹A` as a colimit of
copies of `A` along multiplications, see `TauCeti.Algebra.Module.LocalizedModule.Sequential`.
-/

public section

noncomputable section

open CategoryTheory Limits

universe v u

namespace Submonoid

variable {A : Type u} [CommRing A]

section Lift

variable {S T : Submonoid A} (L : Type*) [CommRing L] [Algebra A L] [IsLocalization T L]

/-- If every element of `S` divides an element of `T`, the canonical map `S⁻¹A → L` of `A`-algebras
to a localization `L` of `A` at `T`. -/
def localizationLift (h : S ≤ T.saturation.toSubmonoid) : Localization S →ₐ[A] L :=
  IsLocalization.liftAlgHom (M := S) (f := Algebra.ofId A L) fun s ↦
    (IsLocalization.mem_saturation_iff_isUnit_algebraMap T L).1 (h s.property)

end Lift

variable {J : Type v} [Preorder J] (T : J → Submonoid A)
  (hT : Monotone fun j ↦ (T j).saturation)

include hT in
/-- If the saturations of the `Tⱼ` increase with `j`, then every element of `Tᵢ` divides an element
of `Tⱼ` for `i ≤ j`. -/
theorem le_saturation_of_monotone {i j : J} (hij : i ≤ j) : T i ≤ (T j).saturation.toSubmonoid :=
  saturation_le_iff_le.1 (hT hij)

/-- The diagram of the localizations `Tⱼ⁻¹A`, as `A`-modules, for a family of multiplicative subsets
whose saturations increase with `j`. The transitions are the canonical maps of `A`-algebras. -/
@[expose, simps]
def localizationDiagram : J ⥤ ModuleCat.{u} A where
  obj j := .of A (Localization (T j))
  map h := ModuleCat.ofHom
    (localizationLift (Localization (T _)) (le_saturation_of_monotone T hT (leOfHom h))).toLinearMap
  map_id j := ModuleCat.hom_ext <| congrArg AlgHom.toLinearMap <|
    (IsLocalization.algHom_subsingleton (T j)).elim _ (AlgHom.id A _)
  map_comp {i _ _} _ _ := ModuleCat.hom_ext <| congrArg AlgHom.toLinearMap <|
    (IsLocalization.algHom_subsingleton (T i)).elim _ (AlgHom.comp _ _)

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

/-- **A localization as a directed colimit of localizations.** If the index order is directed, every
element of every `Tⱼ` divides an element of `S`, and every element of `S` divides an element of some
`Tⱼ`, then `S⁻¹A` is the colimit of the `Tⱼ⁻¹A`. -/
def localizationDiagramCoconeIsColimit [IsDirectedOrder J]
    (h : ∀ s ∈ S, ∃ j, s ∈ (T j).saturation) :
    IsColimit (localizationDiagramCocone T hT hS L) :=
  TauCeti.ModuleCat.isColimitOfJointlySurjectiveOfMapEqZero _
    (fun (x : L) ↦ by
      obtain ⟨a, s, rfl⟩ := IsLocalization.exists_mk'_eq S x
      obtain ⟨j, hj⟩ := h s s.property
      obtain ⟨u, hu⟩ := (IsLocalization.mem_saturation_iff_isUnit_algebraMap (T j)
        (Localization (T j))).1 hj
      refine ⟨j, a • (↑u⁻¹ : Localization (T j)), ?_⟩
      change localizationLift L (hS j) (a • (↑u⁻¹ : Localization (T j))) = _
      rw [IsLocalization.eq_mk'_iff_mul_eq, map_smul, smul_mul_assoc,
        ← (localizationLift L (hS j)).commutes, ← map_mul, ← hu, Units.inv_mul, map_one,
        Algebra.smul_def, mul_one])
    fun i (x : Localization (T i)) hx ↦ by
      obtain ⟨a, t, rfl⟩ := IsLocalization.exists_mk'_eq (T i) x
      replace hx : localizationLift L (hS i) (IsLocalization.mk' _ a t) = 0 := hx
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
          (le_saturation_of_monotone T hT hik t.property)
      change localizationLift (Localization (T k)) (le_saturation_of_monotone T hT hik)
        (IsLocalization.mk' _ a t) = 0
      rw [← htk.mul_left_eq_zero, mk'_mul, ← hsk.mul_right_eq_zero, ← map_mul, hs, map_zero]

end Submonoid
