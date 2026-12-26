/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
public import TauCeti.AlgebraicGeometry.Modules.Derived.DQCoh.Basic
public import TauCeti.AlgebraicGeometry.Modules.Derived.OpenImmersion
import TauCeti.AlgebraicGeometry.Modules.Derived.DQCoh.DirectImage
import TauCeti.CategoryTheory.ObjectProperty.Orthogonal
import TauCeti.CategoryTheory.Retract.Basic
import TauCeti.CategoryTheory.Shift.Adjunction

/-!
# Gluing generators of the derived category of quasi-coherent complexes

An object `K` of `D(𝒪_X)` *generates* `D_QCoh(𝒪_X)` if every `E ∈ D_QCoh(𝒪_X)` with
`Hom(K⟦n⟧, E) = 0` for all integers `n` is zero. This file restricts such generators to opens and
glues them along a cover of `X` by two opens `U` and `V`.

* `Scheme.Hom.isIso_derivedRestrictAdjunction_unit_app_iff_forall_shift_hom_eq_zero`: let
  `j : U ⟶ X` be a quasi-compact open immersion, and let `K` be an object that vanishes on `U` and
  detects zero among the objects of `D_QCoh(𝒪_X)` that vanish on `U`. Then `E ∈ D_QCoh(𝒪_X)` is the
  total direct image of its restriction to `U` if and only if it receives no nonzero morphism from a
  shift of `K`.
* `Scheme.Hom.isZero_of_forall_shift_derivedRestrict_hom_eq_zero`: the restriction of a generator of
  `D_QCoh(𝒪_X)` along a quasi-compact open immersion `U ⟶ X` generates `D_QCoh(𝒪_U)`.
* `Scheme.Hom.isZero_of_forall_shift_derivedRestrict_hom_eq_zero_of_isIso`: an object detecting zero
  among the objects that vanish on an open `W` is transported along an isomorphism `e` of schemes to
  an object detecting zero among the objects that vanish on `e⁻¹ W`.
* `Scheme.isZero_of_forall_shift_totalDirectImage_hom_eq_zero`: if `K ∈ D(𝒪_V)` detects zero among
  the objects of `D_QCoh(𝒪_V)` that vanish on `V ⊓ U`, then its total direct image to `X` detects
  zero among the objects of `D_QCoh(𝒪_X)` that vanish on `U`.
* `Scheme.isZero_of_forall_shift_totalDirectImage_biprod_hom_eq_zero`: if moreover `U ⟶ X` is
  quasi-compact, `K` vanishes on `V ⊓ U`, and the restriction of `Q ∈ D(𝒪_X)` to `U` has a direct
  summand that generates `D_QCoh(𝒪_U)`, then the sum of `Q` and the total direct image of `K`
  generates `D_QCoh(𝒪_X)`.

The last statement is the inductive step in the construction of a perfect generator on a
quasi-compact quasi-separated scheme, where `V` is affine and `K` is the Koszul object of
`TauCeti.AlgebraicGeometry.Modules.Derived.DQCoh.Koszul`. The perfectness of the total direct
image of `K` is `Scheme.Modules.isPerfect_totalDirectImage_obj_iff`.

## References

* [Stacks Project, Theorem 36.15.3](https://stacks.math.columbia.edu/tag/09IS)
-/

public section

open CategoryTheory Limits Pretriangulated DerivedCategory TauCeti.AlgebraicGeometry.Coherent

universe w₁ w₂ w₃ w₄ u

namespace AlgebraicGeometry.Scheme

variable {X : Scheme.{u}} [HasDerivedCategory.{w₁} X.Modules]

/-- Let `j : U ⟶ X` be a quasi-compact open immersion, and let `K ∈ D(𝒪_X)` vanish on `U` and
detect zero among the objects of `D_QCoh(𝒪_X)` that vanish on `U`. Then the unit from
`E ∈ D_QCoh(𝒪_X)` to the total direct image of its restriction to `U` is an isomorphism if and only
if every morphism from a shift of `K` to `E` is zero. -/
theorem Hom.isIso_derivedRestrictAdjunction_unit_app_iff_forall_shift_hom_eq_zero
    {U : Scheme.{u}} [HasDerivedCategory.{w₂} U.Modules] (j : U ⟶ X) [IsOpenImmersion j]
    [QuasiCompact j] {K : DerivedCategory X.Modules} (hK : IsZero (j.derivedRestrict.obj K))
    (hgen : ∀ N, DQCoh X N → IsZero (j.derivedRestrict.obj N) →
      (∀ (n : ℤ) (a : K⟦n⟧ ⟶ N), a = 0) → IsZero N)
    {E : DerivedCategory X.Modules} (hE : DQCoh X E) :
    IsIso (j.derivedRestrictAdjunction.unit.app E) ↔ ∀ (n : ℤ) (a : K⟦n⟧ ⟶ E), a = 0 := by
  let R := ((ObjectProperty.singleton K).shiftClosure ℤ).rightOrthogonal
  -- Total direct images from `U` receive no nonzero morphism from a shift of `K`.
  have hR : R (j.totalDirectImage.obj (j.derivedRestrict.obj E)) :=
    (ObjectProperty.rightOrthogonal_shiftClosure_singleton_iff _ _).2 fun n ↦
      (j.derivedRestrictAdjunction.forall_shift_hom_eq_zero_iff K _ n).2
        fun _ ↦ ((shiftFunctor _ n).map_isZero hK).eq_of_src _ _
  rw [← ObjectProperty.rightOrthogonal_shiftClosure_singleton_iff]
  refine ⟨fun _ ↦ R.prop_of_iso (asIso (j.derivedRestrictAdjunction.unit.app E)).symm hR,
    fun h ↦ ?_⟩
  obtain ⟨C, g, δ, hT⟩ := distinguished_cocone_triangle (j.derivedRestrictAdjunction.unit.app E)
  refine (Triangle.isZero₃_iff_isIso₁ _ hT).1 (hgen C ?_ ?_ ?_)
  · exact (DQCoh X).ext_of_isTriangulatedClosed₃ _ hT hE
      (j.totalDirectImage_mem_DQCoh (DQCoh.restrict j hE))
  · exact (Triangle.isZero₃_iff_isIso₁ _ (j.derivedRestrict.map_distinguished _ hT)).2
      (j.isIso_derivedRestrict_map_unit E)
  · exact (ObjectProperty.rightOrthogonal_shiftClosure_singleton_iff _ _).1
      (R.ext_of_isTriangulatedClosed₃ _ hT h hR)

/-- **Restrictions of generators.** If `G` generates `D_QCoh(𝒪_X)`, then for a quasi-compact open
immersion `j : U ⟶ X` its restriction `G|_U` generates `D_QCoh(𝒪_U)`: an object of `D_QCoh(𝒪_U)`
receiving no nonzero morphism from a shift of `G|_U` is zero. -/
theorem Hom.isZero_of_forall_shift_derivedRestrict_hom_eq_zero {U : Scheme.{u}}
    [HasDerivedCategory.{w₂} U.Modules] (j : U ⟶ X) [IsOpenImmersion j] [QuasiCompact j]
    {G : DerivedCategory X.Modules}
    (hG : ∀ N, DQCoh X N → (∀ (n : ℤ) (a : G⟦n⟧ ⟶ N), a = 0) → IsZero N)
    {N : DerivedCategory U.Modules} (hN : DQCoh U N)
    (h : ∀ (n : ℤ) (a : (j.derivedRestrict.obj G)⟦n⟧ ⟶ N), a = 0) : IsZero N := by
  -- `N` is the restriction of `Rj_* N`, which is zero by adjunction.
  have hz := hG _ (j.totalDirectImage_mem_DQCoh hN) fun n ↦
    (j.derivedRestrictAdjunction.forall_shift_hom_eq_zero_iff G N n).2 (h n)
  exact (j.derivedRestrict.map_isZero hz).of_iso
    (asIso (j.derivedRestrictAdjunction.counit.app N)).symm

/-- **Detecting objects along an isomorphism.** Let `e : X ⟶ Y` be an isomorphism of schemes and
`W` an open of `Y`. If `K ∈ D(𝒪_Y)` detects zero among the objects of `D_QCoh(𝒪_Y)` that vanish on
`W`, then `e^* K` detects zero among the objects of `D_QCoh(𝒪_X)` that vanish on `e⁻¹ W`. -/
theorem Hom.isZero_of_forall_shift_derivedRestrict_hom_eq_zero_of_isIso {Y : Scheme.{u}}
    [HasDerivedCategory.{w₂} Y.Modules] (e : X ⟶ Y) [IsIso e] (W : Y.Opens)
    [HasDerivedCategory.{w₃} W.toScheme.Modules]
    [HasDerivedCategory.{w₄} (e ⁻¹ᵁ W).toScheme.Modules] {K : DerivedCategory Y.Modules}
    (hgen : ∀ N, DQCoh Y N → IsZero (W.ι.derivedRestrict.obj N) →
      (∀ (n : ℤ) (a : K⟦n⟧ ⟶ N), a = 0) → IsZero N)
    {N : DerivedCategory X.Modules} (hN : DQCoh X N)
    (hNW : IsZero ((e ⁻¹ᵁ W).ι.derivedRestrict.obj N))
    (h : ∀ (n : ℤ) (a : (e.derivedRestrict.obj K)⟦n⟧ ⟶ N), a = 0) : IsZero N := by
  -- `N` is the restriction of its total direct image `M`, which vanishes on `W` because the
  -- restriction of `e` to `e⁻¹ W ⟶ W` is an isomorphism.
  let M := e.totalDirectImage.obj N
  let c := e.totalDirectImageCompDerivedRestrictIso.app N
  have hMW : IsZero (W.ι.derivedRestrict.obj M) :=
    IsZero.of_full_of_faithful_of_isZero (e ∣_ W).derivedRestrict _ (hNW.of_iso
      ((Scheme.Hom.derivedRestrictComp (e ∣_ W) W.ι _ (morphismRestrict_ι e W)).app M ≪≫
        ((Scheme.Hom.derivedRestrictComp (e ⁻¹ᵁ W).ι e _ rfl).app M).symm ≪≫
          (e ⁻¹ᵁ W).ι.derivedRestrict.mapIso c))
  have hM := hgen M (e.totalDirectImage_mem_DQCoh hN) hMW fun n ↦
    (e.derivedRestrictAdjunction.forall_shift_hom_eq_zero_iff K N n).2 (h n)
  exact (e.derivedRestrict.map_isZero hM).of_iso c.symm

variable {U V : X.Opens} [HasDerivedCategory.{w₂} U.toScheme.Modules]
  [HasDerivedCategory.{w₂} V.toScheme.Modules] [HasDerivedCategory.{w₃} (V ⊓ U).toScheme.Modules]

/-- Let `U` and `V` cover `X`, and let `K ∈ D(𝒪_V)` detect zero among the objects of `D_QCoh(𝒪_V)`
that vanish on `V ⊓ U`. Then the total direct image of `K` to `X` detects zero among the objects of
`D_QCoh(𝒪_X)` that vanish on `U`. -/
theorem isZero_of_forall_shift_totalDirectImage_hom_eq_zero (hUV : U ⊔ V = ⊤)
    {K : DerivedCategory V.toScheme.Modules}
    (hgen : ∀ N, DQCoh V N →
      IsZero ((X.homOfLE (inf_le_left : V ⊓ U ≤ V)).derivedRestrict.obj N) →
      (∀ (n : ℤ) (a : K⟦n⟧ ⟶ N), a = 0) → IsZero N)
    {N : DerivedCategory X.Modules} (hN : DQCoh X N) (hNU : IsZero (U.ι.derivedRestrict.obj N))
    (h : ∀ (n : ℤ) (a : (V.ι.totalDirectImage.obj K)⟦n⟧ ⟶ N), a = 0) : IsZero N := by
  -- `N` is the total direct image of its restriction to `V`.
  have := isIso_derivedRestrictAdjunction_unit_app_of_isZero hUV hNU
  exact (V.ι.totalDirectImage.map_isZero (hgen _ (DQCoh.restrict V.ι hN)
    (V.isZero_derivedRestrict_derivedRestrict_of_isZero hNU) fun n ↦
      ((Retract.ofIso (V.ι.totalDirectImageCompDerivedRestrictIso.app K).symm).map
        (shiftFunctor _ n)).hom_eq_zero
          ((V.ι.derivedRestrictAdjunction.forall_shift_hom_eq_zero_iff_of_isIso_unit_app _ _ n).1
            (h n)))).of_iso
    (asIso (V.ι.derivedRestrictAdjunction.unit.app N))

/-- **Gluing generators along two opens.** Let `U` and `V` cover `X`, with `U ⟶ X` quasi-compact.
Let `K ∈ D(𝒪_V)` vanish on `V ⊓ U` and detect zero among the objects of `D_QCoh(𝒪_V)` that vanish on
`V ⊓ U`, and let `Q ∈ D(𝒪_X)` be such that a direct summand `P₀` of its restriction to `U` generates
`D_QCoh(𝒪_U)`. Then the sum of `Q` and the total direct image of `K` generates `D_QCoh(𝒪_X)`. -/
theorem isZero_of_forall_shift_totalDirectImage_biprod_hom_eq_zero (hUV : U ⊔ V = ⊤)
    [QuasiCompact U.ι] {K : DerivedCategory V.toScheme.Modules}
    (hK : IsZero ((X.homOfLE (inf_le_left : V ⊓ U ≤ V)).derivedRestrict.obj K))
    (hKgen : ∀ N, DQCoh V N →
      IsZero ((X.homOfLE (inf_le_left : V ⊓ U ≤ V)).derivedRestrict.obj N) →
      (∀ (n : ℤ) (a : K⟦n⟧ ⟶ N), a = 0) → IsZero N)
    {Q : DerivedCategory X.Modules} {P₀ : DerivedCategory U.toScheme.Modules}
    (r : Retract P₀ (U.ι.derivedRestrict.obj Q))
    (hP₀ : ∀ N, DQCoh U N → (∀ (n : ℤ) (a : P₀⟦n⟧ ⟶ N), a = 0) → IsZero N)
    {E : DerivedCategory X.Modules} (hE : DQCoh X E)
    (h : ∀ (n : ℤ) (a : (V.ι.totalDirectImage.obj K ⊞ Q)⟦n⟧ ⟶ E), a = 0) : IsZero E := by
  have hKE (n : ℤ) : ∀ a : (V.ι.totalDirectImage.obj K)⟦n⟧ ⟶ E, a = 0 :=
    ((BinaryBiproduct.bicone _ Q).retract_left.map (shiftFunctor _ n)).hom_eq_zero (h n)
  have hQE (n : ℤ) : ∀ a : Q⟦n⟧ ⟶ E, a = 0 :=
    ((BinaryBiproduct.bicone (V.ι.totalDirectImage.obj K) Q).retract_right.map
      (shiftFunctor _ n)).hom_eq_zero (h n)
  -- `E` is the total direct image of its restriction to `U`.
  have := (U.ι.isIso_derivedRestrictAdjunction_unit_app_iff_forall_shift_hom_eq_zero
    ((V.isZero_derivedRestrict_totalDirectImage_obj_iff U K).2 hK)
    (fun _ ↦ isZero_of_forall_shift_totalDirectImage_hom_eq_zero hUV hKgen) hE).2 hKE
  exact (U.ι.totalDirectImage.map_isZero (hP₀ _ (DQCoh.restrict U.ι hE) fun n ↦
    (r.map (shiftFunctor _ n)).hom_eq_zero
      ((U.ι.derivedRestrictAdjunction.forall_shift_hom_eq_zero_iff_of_isIso_unit_app _ _ n).1
        (hQE n)))).of_iso
    (asIso (U.ι.derivedRestrictAdjunction.unit.app E))

end AlgebraicGeometry.Scheme
