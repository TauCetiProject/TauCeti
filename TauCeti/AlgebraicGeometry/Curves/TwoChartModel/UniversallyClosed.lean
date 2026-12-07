/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.ValuativeCriterion
public import TauCeti.AlgebraicGeometry.Curves.TwoChartModel.Basic
import TauCeti.FieldTheory.FunctionField.AffineModel.IntegralClosure

/-!
# The two-chart model of a function field is universally closed

Let `F / k` be an algebraic function field and `x ∈ F` nonzero. The scheme
`TauCeti.AlgebraicGeometry.twoChartModel hF hx` is glued from `Spec 𝒪_x` and `Spec 𝒪_{x⁻¹}`, where
`𝒪_x` and `𝒪_{x⁻¹}` are the functions regular wherever `x`, respectively `x⁻¹`, is regular. This
file proves that its structure morphism to `Spec k` is universally closed.

Universal closedness is what properness over `k` adds to separatedness and local finite type. It
is also, through the existence part of the valuative criterion, the hypothesis under which every
place of the function field is centred at a point of the scheme
(`TauCeti.AlgebraicGeometry.CodimensionOnePoint.toPlace_surjective`).

## Main results

* `TauCeti.AlgebraicGeometry.twoChartModel.valuativeCriterion_existence`: the structure morphism
  of `twoChartModel` to `Spec k` satisfies the existence part of the valuative criterion.
* the instance `UniversallyClosed (twoChartModel hF hx ↘ Spec (.of k))`.

## Implementation notes

This is the argument showing that the projective line is universally closed, carried out on the
normalizations of its two charts. Let `R` be a valuation ring with fraction field `K`. A
`K`-point of the scheme lies in one of the charts, so it is a ring map `φ : 𝒪_x → K` or
`𝒪_{x⁻¹} → K`. The functions of `𝒪_x` are integral over `k[x]` and `R` is integrally closed, so
`φ` takes values in `R` as soon as `φ x` does, and then the `K`-point extends to an `R`-point. If
`φ x ∉ R`, then `φ x` is nonzero and `(φ x)⁻¹ ∈ R`, because `R` is a valuation ring; the point lies
on the overlap of the two charts, where `x` is a unit, and the same argument applies on the chart
at infinity to `x⁻¹`. This case split is
`AlgebraicGeometry.ValuativeCommSq.hasLift_of_twoCharts`.

## References

* R. Hartshorne, *Algebraic Geometry*, GTM 52, Springer, 1977, Theorems II.4.7 and II.4.9.
* The Stacks Project, Tag 01KF, the valuative criterion for universal closedness.
-/

public section

open CategoryTheory _root_.AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry.twoChartModel

universe u

variable {k F : Type u} [Field k] [Field F] [Algebra k F]

/-- A `K`-point of a scheme over `k` that factors through `Spec 𝒪_t`, by a ring map sending `t`
into the valuation ring `R`, extends to an `R`-point: `𝒪_t` is integral over `k[t]`, and `R` is
integrally closed and contains the image of `k`. -/
private theorem hasLift_of_mem_range (hF : IsFunctionField k F) {X : Scheme.{u}}
    [X.Over (Spec (.of k))] (S : ValuativeCommSq (X ↘ Spec (.of k))) {t : F}
    (c : Spec (.of (holomorphyRing {P : Place k F | t ∈ P.integers})) ⟶ X)
    (hc : c ≫ (X ↘ Spec (.of k)) = Spec.map (CommRingCat.ofHom (algebraMap k _)))
    (φ : CommRingCat.of (holomorphyRing {P : Place k F | t ∈ P.integers}) ⟶ .of S.K)
    (hφ : Spec.map φ ≫ c = S.i₁)
    (ht : IsLocalization.IsInteger S.R (φ ⟨t, mem_holomorphyRing_iff.mpr fun _ hP ↦ hP⟩)) :
    S.commSq.HasLift := by
  have := (ValuationRing.integers S.R S.K).isIntegrallyClosed
  -- The constants go to `R`, through the given `R`-point of `Spec k`.
  obtain ⟨κ, hκ⟩ := Spec.map_surjective S.i₂
  have hk : CommRingCat.ofHom (algebraMap k _) ≫ φ =
      κ ≫ CommRingCat.ofHom (algebraMap S.R S.K) := by
    -- Both sides induce the composite `Spec K ⟶ Spec k` around the valuative square.
    have h : Spec.map φ ≫ c ≫ (X ↘ Spec (.of k)) = S.i₁ ≫ (X ↘ Spec (.of k)) := by
      rw [reassoc_of% hφ]
    rw [← Spec.map_inj]
    simpa [hκ, ← hc, h] using S.commSq.w
  refine S.hasLift_of_specMap_comp c φ hφ fun a ↦ IsIntegrallyClosed.isIntegral_iff.mp <|
    isIntegral_map_holomorphyRing_setOf_mem hF φ.hom (fun c ↦ ?_) ?_ a
  · exact IsIntegrallyClosed.isIntegral_iff.mpr ⟨κ c, congr($hk c).symm⟩
  · obtain ⟨r, hr⟩ := ht
    exact IsIntegrallyClosed.isIntegral_iff.mpr ⟨r, hr⟩

variable {hF : IsFunctionField k F} {x : F} {hx : x ≠ 0}

variable (hF hx) in
/-- **The two-chart model satisfies the existence part of the valuative criterion** over `Spec k`:
for a valuation ring `R` with fraction field `K`, every `K`-point of `twoChartModel hF hx` over an
`R`-point of `Spec k` extends to an `R`-point. -/
theorem valuativeCriterion_existence :
    ValuativeCriterion.Existence (twoChartModel hF hx ↘ Spec (.of k)) := fun S ↦ by
  -- `x` and `x⁻¹` as functions on the finite chart and on the chart at infinity.
  let xf : holomorphyRing {P : Place k F | x ∈ P.integers} :=
    ⟨x, mem_holomorphyRing_iff.mpr fun _ hP ↦ hP⟩
  let xi : holomorphyRing {P : Place k F | x⁻¹ ∈ P.integers} :=
    ⟨x⁻¹, mem_holomorphyRing_iff.mpr fun _ hP ↦ hP⟩
  -- The overlap is the localization of either chart away from `x`, respectively `x⁻¹`.
  have hloc (S₁ : Set (Place k F)) (h : {P : Place k F | x ∈ P.integers} ∩
      {P : Place k F | x⁻¹ ∈ P.integers} ⊆ S₁) (s : holomorphyRing S₁) (hs : (s : F) ≠ 0)
      (hT : {P : Place k F | x ∈ P.integers} ∩ {P : Place k F | x⁻¹ ∈ P.integers} =
        S₁ ∩ {P : Place k F | (s : F)⁻¹ ∈ P.integers}) :
      letI := (Subalgebra.inclusion (holomorphyRing_antitone h)).toRingHom.toAlgebra
      IsLocalization.Away s (holomorphyRing
        ({P : Place k F | x ∈ P.integers} ∩ {P : Place k F | x⁻¹ ∈ P.integers})) := by
    let := (Subalgebra.inclusion (holomorphyRing_antitone h)).toRingHom.toAlgebra
    have : IsScalarTower (holomorphyRing S₁) (holomorphyRing
        ({P : Place k F | x ∈ P.integers} ∩ {P : Place k F | x⁻¹ ∈ P.integers})) F :=
      .of_algebraMap_eq fun a ↦ (Subalgebra.coe_inclusion (holomorphyRing_antitone h) a).symm
    exact isLocalization_away_holomorphyRing_inter hF s hs hT
  exact S.hasLift_of_twoCharts _ _ _ _ (condition hF hx) (range_ιFinite_union_range_ιInfinity hF hx)
    xf xi (hloc _ Set.inter_subset_left xf hx rfl)
    (hloc _ Set.inter_subset_right xi (inv_ne_zero hx) (by rw [inv_inv, Set.inter_comm]))
    (Subtype.ext (mul_inv_cancel₀ hx))
    (fun φ hφ hR ↦ hasLift_of_mem_range hF S _ (ιFinite_over hF hx) φ hφ hR)
    (fun ψ hψ hR ↦ hasLift_of_mem_range hF S _ (ιInfinity_over hF hx) ψ hψ hR)

/-- **The two-chart model is universally closed over `Spec k`**, by the valuative criterion: it
is quasi-compact, being covered by two affine charts. -/
instance universallyClosed : UniversallyClosed (twoChartModel hF hx ↘ Spec (.of k)) :=
  UniversallyClosed.of_valuativeCriterion _ (valuativeCriterion_existence hF hx)

end TauCeti.AlgebraicGeometry.twoChartModel
