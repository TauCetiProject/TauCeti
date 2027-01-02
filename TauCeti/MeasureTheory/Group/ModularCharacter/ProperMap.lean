/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Group.ModularCharacter
import TauCeti.MeasureTheory.Group.MapRestrict
import TauCeti.Topology.Algebra.Group.Cocompact

/-!
# Unimodularity under proper quotients

Let `f : G →* H` be a continuous, surjective and proper homomorphism of locally compact groups, for
instance the quotient of `G` by a compact normal subgroup. Then `Δ_H (f g) = Δ_G g`
(`MonoidHom.modularCharacter_apply_of_isProperMap`): the modular character of `G` is the pullback of
that of `H`. So `G` is unimodular if and only if `H` is.

If `f` is proper only on a subset `C` of `G` with nonempty interior, and the elements of `H` have
lifts whose left translations preserve `C`, then `Δ_H (f g) = Δ_G g` still holds for those `g` whose
right translation preserves `C`. For instance `f` may be the projection onto a direct factor, and
`C` the preimage of a compact neighbourhood in the other factor.

## Main results

* `MonoidHom.modularCharacter_apply_of_isCompact_preimage_inter`: `Δ_H (f g) = Δ_G g` if `f` is
  proper on a set `C` which is stable as above.
* `MonoidHom.modularCharacter_eq_one_iff_of_isProperMap`: `G` is unimodular if and only if `H` is.
* `QuotientGroup.modularCharacter_mk_of_isCompact`: `Δ_{G ⧸ N} [g] = Δ_G g` for a compact normal
  subgroup `N`.
* `QuotientGroup.modularCharacter_eq_one_iff_of_isCompact`: `G ⧸ N` is unimodular if and only if
  `G` is.
-/

public section

open MeasureTheory MeasureTheory.Measure Set
open scoped NNReal

namespace MonoidHom

variable {G H : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [LocallyCompactSpace H]

/-- For a surjective proper homomorphism `f : G →* H` of locally compact groups, `G` is unimodular
if and only if `H` is. -/
theorem modularCharacter_eq_one_iff_of_isProperMap (f : G →* H) (hf : IsProperMap f)
    (hsurj : Function.Surjective f) :
    (modularCharacter : G →* ℝ≥0) = 1 ↔ (modularCharacter : H →* ℝ≥0) = 1 := by
  simp only [MonoidHom.ext_iff, hsurj.forall, f.modularCharacter_apply_of_isProperMap hf hsurj,
    one_apply]

/-- **The modular character along a homomorphism that is proper on a subset.** Let `f : G →* H` be a
continuous homomorphism of locally compact groups, and let `C` be a subset of `G` with nonempty
interior on which `f` is proper. Suppose that every `b : H` has a lift to `G` whose left translation
preserves `C`. Then `Δ_H (f g) = Δ_G g` for every `g : G` whose right translation preserves `C`. -/
theorem modularCharacter_apply_of_isCompact_preimage_inter (f : G →* H) (hf : Continuous f)
    {C : Set G} (hint : (interior C).Nonempty)
    (hproper : ∀ K : Set H, IsCompact K → IsCompact (f ⁻¹' K ∩ C))
    (hleft : ∀ b, ∃ g, f g = b ∧ ∀ x, g * x ∈ C ↔ x ∈ C) {g : G}
    (hright : ∀ x, x * g ∈ C ↔ x ∈ C) :
    modularCharacter (f g) = modularCharacter g := by
  borelize G
  borelize H
  -- The interior `U` of `C` is measurable, and stable under the same translations.
  let U := interior C
  have hU : MeasurableSet U := isOpen_interior.measurableSet
  have hstable (e : G ≃ₜ G) (he : ∀ x, e x ∈ C ↔ x ∈ C) (x : G) : e x ∈ U ↔ x ∈ U := by
    rw [← mem_preimage, e.preimage_interior, show e ⁻¹' C = C from Set.ext he]
  let μ : Measure G := haar
  let ν : Measure H := (μ.restrict U).map f
  -- The image `ν` of Haar measure on `U` is left invariant and finite on compact sets.
  have : ν.IsMulLeftInvariant := isMulLeftInvariant_map_restrict μ hf.measurable fun b ↦
    (hleft b).imp fun a ha ↦ ⟨ha.1, hstable (.mulLeft a) ha.2, map_mul_left_eq_self μ a⟩
  have : IsFiniteMeasureOnCompacts ν := ⟨fun K hK ↦ by
    refine (measure_mono subset_closure).trans_lt ?_
    rw [map_apply hf.measurable isClosed_closure.measurableSet,
      Measure.restrict_apply (hf.measurable isClosed_closure.measurableSet)]
    exact (measure_mono (inter_subset_inter_right _ interior_subset)).trans_lt
      (hproper _ hK.closure).measure_lt_top⟩
  -- Compare the effect of the two right translations on the integral of a test function.
  obtain ⟨x₀, hx₀⟩ := hint
  obtain ⟨φ, hφc, hφn, hφ⟩ := exists_continuous_nonneg_pos (f x₀)
  have hν : 0 < ∫ y, φ y ∂ν := by
    rw [integral_pos_iff_support_of_nonneg hφn (φ.continuous.integrable_of_hasCompactSupport hφc),
      map_apply hf.measurable φ.continuous.isOpen_support.measurableSet,
      Measure.restrict_apply (hf.measurable φ.continuous.isOpen_support.measurableSet)]
    exact ((φ.continuous.isOpen_support.preimage hf).inter isOpen_interior).measure_pos μ
      ⟨x₀, hφ, hx₀⟩
  have hmap (ψ : H → ℝ) (hψ : Continuous ψ) :
      ∫ y, ψ y ∂ν = ∫ x, U.indicator (fun x ↦ ψ (f x)) x ∂μ := by
    rw [integral_map hf.aemeasurable hψ.aestronglyMeasurable, integral_indicator hU]
  have hshift (x : G) :
      U.indicator (fun x ↦ φ (f x)) (x * g) = U.indicator (fun x ↦ φ (f x * f g)) x := by
    have hx' : x * g ∈ U ↔ x ∈ U := hstable (.mulRight g) hright x
    by_cases hx : x ∈ U <;> simp [hx, hx']
  have h := TauCeti.integral_mul_right_eq_modularCharacter_smul (μ := ν) φ.continuous hφc (f g)
  have h' := TauCeti.integral_mul_right_eq_modularCharacter_smul_of_regular (μ := μ)
    (U.indicator fun x ↦ φ (f x)) g
  rw [funext hshift, ← hmap (fun y ↦ φ (y * f g)) (by fun_prop), ← hmap _ φ.continuous, h,
    smul_eq_mul, smul_eq_mul] at h'
  exact NNReal.coe_injective (mul_right_cancel₀ hν.ne' h')

end MonoidHom

namespace QuotientGroup

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] {N : Subgroup G} [N.Normal]

/-- The modular character of the quotient of a locally compact group by a compact normal subgroup
is that of the group: `Δ_{G ⧸ N} [g] = Δ_G g`. -/
theorem modularCharacter_mk_of_isCompact (hN : IsCompact (N : Set G)) (g : G) :
    modularCharacter (g : G ⧸ N) = modularCharacter g :=
  (mk' N).modularCharacter_apply_of_isProperMap (isProperMap_mk_of_isCompact hN)
    (mk'_surjective N) g

/-- The quotient of a locally compact group by a compact normal subgroup is unimodular if and only
if the group is. -/
theorem modularCharacter_eq_one_iff_of_isCompact (hN : IsCompact (N : Set G)) :
    (modularCharacter : G ⧸ N →* ℝ≥0) = 1 ↔ (modularCharacter : G →* ℝ≥0) = 1 :=
  ((mk' N).modularCharacter_eq_one_iff_of_isProperMap (isProperMap_mk_of_isCompact hN)
    (mk'_surjective N)).symm

end QuotientGroup
