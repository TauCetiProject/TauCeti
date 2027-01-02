/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AdicSpace.ResidueField.Valued
public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.Analytic
import TauCeti.RingTheory.Huber.ValuedField

/-!
# Residue fields along a ring map

Let `f : B →+* C` be a ring map and `z` a continuous point of `Spv C`. The map `f` induces a map
from the residue field of the image of `z` in `Spv B` to the residue field of `z`. If the fractions
`f b / f s`, with `f s` a unit of `C`, are dense in `C`, then this map has dense image for the
valuation topology.

If `f` is continuous, `B` is a Huber ring, `z` is continuous and the image of `z` in `Spv B` is
analytic, then the map of residue fields is continuous, so it extends to a map of the completed
residue fields. This is `TauCeti.ValuationSpectrum.residueFieldCompletionComap`; it is continuous
and compatible with `f`. If `B` is a Tate ring, every point of `Spv B` is analytic, by
`TauCeti.ValuationSpectrum.isAnalyticPoint_of_isTateRing`.

## References

* R. Huber, *Étale cohomology of rigid analytic varieties and adic spaces*, (1.2.4).
-/

public section

namespace TauCeti.ValuationSpectrum

variable {B C : Type*} [CommRing B] [CommRing C] [TopologicalSpace C] [IsSemitopologicalRing C]

omit [TopologicalSpace C] [IsSemitopologicalRing C] in
/-- The map of residue fields along a ring map is the ring map on elements of the rings. -/
theorem withValMap_residueFieldMap_algebraMap (f : B →+* C) (y : Spv C) (b : B) :
    WithVal.map (residueFieldValuation (comap f y)) (residueFieldValuation y)
        (Ideal.ResidueField.map _ _ f (supp_comap f y)) (algebraMap B _ b) =
      algebraMap C (WithVal (residueFieldValuation y)) (f b) := by
  simp only [WithVal.map_apply, WithVal.algebraMap_right_apply, Ideal.ResidueField.map_algebraMap]

/-- **The residue field of the image point is dense in the residue field of the point.** Let
`f : B →+* C` be a ring map such that the fractions `f b / f s`, with `f s` a unit, are dense in
`C`. For a continuous point `z` of `Spv C`, the residue field of the image of `z` in `Spv B` has
dense image in the residue field of `z`, for the topologies of their valuations. -/
theorem denseRange_withValMap_residueFieldMap (f : B →+* C) {z : Spv C} (hz : z.IsContinuous)
    (hf : Dense {c : C | ∃ b s : B, IsUnit (f s) ∧ c * f s = f b}) :
    DenseRange (WithVal.map (residueFieldValuation (comap f z)) (residueFieldValuation z)
      (Ideal.ResidueField.map _ _ f (supp_comap f z))) := by
  set φ := WithVal.map (residueFieldValuation (comap f z)) (residueFieldValuation z)
    (Ideal.ResidueField.map _ _ f (supp_comap f z))
  set g := algebraMap C (WithVal (residueFieldValuation z))
  have hφ (b : B) : φ (algebraMap B _ b) = g (f b) := withValMap_residueFieldMap_algebraMap f z b
  -- `Subfield.coe_topologicalClosure` and `RingHom.coe_fieldRange` hold by `rfl`, but `rw` does not
  -- find their patterns here. So `hg` and the last step unfold `Subfield.topologicalClosure`.
  have hg (c : C) : g c ∈ φ.fieldRange.topologicalClosure := by
    refine map_mem_closure (continuous_algebraMap_residueFieldValuation hz) (hf c) ?_
    rintro d ⟨b, s, hs, h⟩
    refine ⟨algebraMap B _ b / algebraMap B _ s, ?_⟩
    rw [map_div₀, hφ, hφ, div_eq_iff (hs.map g).ne_zero, ← map_mul, h]
  intro y
  obtain ⟨c, d, -, rfl⟩ := exists_eq_algebraMap_div_algebraMap z y
  exact Subfield.div_mem _ (hg c) (hg d)

omit [TopologicalSpace C] [IsSemitopologicalRing C] in
/-- An element of the residue field of the image point lies in the valuation ring if and only if
its image under the map of residue fields lies in the valuation ring. -/
-- Not a `simp` lemma: `simp` rewrites the left-hand side with `WithVal.map_apply` first.
theorem valued_withValMap_residueFieldMap_le_one_iff (f : B →+* C) (y : Spv C)
    (w : WithVal (residueFieldValuation (comap f y))) :
    Valued.v (WithVal.map (residueFieldValuation (comap f y)) (residueFieldValuation y)
      (Ideal.ResidueField.map _ _ f (supp_comap f y)) w) ≤ 1 ↔ Valued.v w ≤ 1 := by
  set φ := WithVal.map (residueFieldValuation (comap f y)) (residueFieldValuation y)
    (Ideal.ResidueField.map _ _ f (supp_comap f y))
  have hφ (a : B) : φ (algebraMap B _ a) = algebraMap C _ (f a) :=
    withValMap_residueFieldMap_algebraMap f y a
  obtain ⟨a, s, hs, rfl⟩ := exists_eq_algebraMap_div_algebraMap _ w
  have hs' : φ (algebraMap B _ s) ≠ 0 := (map_ne_zero φ).mpr hs
  rw [map_div₀ φ, map_div₀, map_div₀,
    div_le_one₀ (pos_iff_ne_zero.mpr ((Valuation.ne_zero_iff _).mpr hs')),
    div_le_one₀ (pos_iff_ne_zero.mpr ((Valuation.ne_zero_iff _).mpr hs))]
  simp only [hφ, valued_algebraMap_residueFieldValuation, valuation_le_iff, comap_vle]

section Continuity

open Filter Topology TauCeti.Huber UniformSpace

variable [TopologicalSpace B] [IsTopologicalRing B] [IsHuberRing B]

/-- The map of residue fields along a continuous homomorphism from a Huber ring is continuous for
the topologies of the valuations, at every continuous point whose image is analytic. -/
theorem continuous_withValMap_residueFieldMap {f : B →+* C} (hf : Continuous f) {y : Spv C}
    (hy : y.IsContinuous) (ha : (comap f y).IsAnalyticPoint) :
    Continuous (WithVal.map (residueFieldValuation (comap f y)) (residueFieldValuation y)
      (Ideal.ResidueField.map _ _ f (supp_comap f y))) := by
  set φ := WithVal.map (residueFieldValuation (comap f y)) (residueFieldValuation y)
    (Ideal.ResidueField.map _ _ f (supp_comap f y))
  have hφ (a : B) : φ (algebraMap B _ a) = algebraMap C _ (f a) :=
    withValMap_residueFieldMap_algebraMap f y a
  obtain ⟨ϖ, hϖn, hϖs⟩ :=
    (isAnalyticPoint_iff_exists_isTopologicallyNilpotent_notMem_supp _).mp ha
  have hϖ : algebraMap B (WithVal (residueFieldValuation (comap f y))) ϖ ≠ 0 := by
    refine fun h ↦ hϖs ?_
    rw [← ker_residueFieldCompletionMap, RingHom.mem_ker, residueFieldCompletionMap_apply, h,
      Completion.coe_zero]
  refine continuous_of_continuousAt_zero φ ?_
  rw [ContinuousAt, map_zero]
  intro U hU
  -- the valuation ring of `κ(y)` is bounded, so a power of `ϖ` carries it into `U`
  obtain ⟨n, hn⟩ := (isBounded_valuationSubring _).exists_pow_mul_subset
    ((hϖn.map hf).map (continuous_algebraMap_residueFieldValuation hy)) hU
  rw [← hφ, ← map_pow] at hn
  set c := algebraMap B (WithVal (residueFieldValuation (comap f y))) ϖ ^ n
  have hc : c ≠ 0 := pow_ne_zero n hϖ
  have hnhds : {t | c⁻¹ * t ∈ (Valued.v (R := WithVal (residueFieldValuation
      (comap f y)))).valuationSubring} ∈ 𝓝 0 :=
    (continuous_const_mul c⁻¹).continuousAt.preimage_mem_nhds
      ((Valued.isOpen_valuationSubring _).mem_nhds (by simp))
  refine mem_map.mpr (mem_of_superset hnhds fun t ht ↦ ?_)
  have ht' : φ (c⁻¹ * t) ∈ Valued.v.valuationSubring :=
    (Valuation.mem_valuationSubring_iff _ _).mpr <|
      (valued_withValMap_residueFieldMap_le_one_iff f y _).mpr <|
        (Valuation.mem_valuationSubring_iff _ _).mp ht
  have hmem := hn (Set.mul_mem_mul (Set.mem_singleton _) ht')
  rwa [← map_mul, mul_inv_cancel_left₀ hc] at hmem

/-- The map of completed residue fields along a continuous homomorphism from a Huber ring, at a
continuous point whose image is analytic. -/
noncomputable def residueFieldCompletionComap {f : B →+* C} (hf : Continuous f) {y : Spv C}
    (hy : y.IsContinuous) (ha : (comap f y).IsAnalyticPoint) :
    (residueFieldValuation (comap f y)).Completion →+* (residueFieldValuation y).Completion :=
  Completion.mapRingHom _ (continuous_withValMap_residueFieldMap hf hy ha)

/-- The map of completed residue fields is the completion of the map of residue fields. -/
theorem residueFieldCompletionComap_def {f : B →+* C} (hf : Continuous f) {y : Spv C}
    (hy : y.IsContinuous) (ha : (comap f y).IsAnalyticPoint) :
    residueFieldCompletionComap hf hy ha =
      Completion.mapRingHom _ (continuous_withValMap_residueFieldMap hf hy ha) := (rfl)

/-- The map of completed residue fields is continuous. -/
theorem continuous_residueFieldCompletionComap {f : B →+* C} (hf : Continuous f) {y : Spv C}
    (hy : y.IsContinuous) (ha : (comap f y).IsAnalyticPoint) :
    Continuous (residueFieldCompletionComap hf hy ha) := by
  rw [residueFieldCompletionComap_def, Completion.coe_mapRingHom]
  exact Completion.continuous_map

/-- On the residue field before completion, the map of completed residue fields is the map of
residue fields. -/
@[simp]
theorem residueFieldCompletionComap_coe {f : B →+* C} (hf : Continuous f) {y : Spv C}
    (hy : y.IsContinuous) (ha : (comap f y).IsAnalyticPoint)
    (a : WithVal (residueFieldValuation (comap f y))) :
    residueFieldCompletionComap hf hy ha (a : (residueFieldValuation (comap f y)).Completion) =
      (WithVal.map (residueFieldValuation (comap f y)) (residueFieldValuation y)
        (Ideal.ResidueField.map _ _ f (supp_comap f y)) a :
          (residueFieldValuation y).Completion) := by
  rw [residueFieldCompletionComap_def, Completion.mapRingHom_coe]

/-- On the image of an element of the source ring, the map of completed residue fields is given by
the ring map. -/
@[simp]
theorem residueFieldCompletionComap_residueFieldCompletionMap {f : B →+* C} (hf : Continuous f)
    {y : Spv C} (hy : y.IsContinuous) (ha : (comap f y).IsAnalyticPoint) (b : B) :
    residueFieldCompletionComap hf hy ha (residueFieldCompletionMap (comap f y) b) =
      residueFieldCompletionMap y (f b) := by
  rw [residueFieldCompletionMap_apply, residueFieldCompletionMap_apply,
    residueFieldCompletionComap_coe, withValMap_residueFieldMap_algebraMap]

/-- The map of completed residue fields is compatible with the maps from the rings. -/
@[simp]
theorem residueFieldCompletionComap_comp_residueFieldCompletionMap {f : B →+* C}
    (hf : Continuous f) {y : Spv C} (hy : y.IsContinuous) (ha : (comap f y).IsAnalyticPoint) :
    (residueFieldCompletionComap hf hy ha).comp (residueFieldCompletionMap (comap f y)) =
      (residueFieldCompletionMap y).comp f :=
  RingHom.ext (residueFieldCompletionComap_residueFieldCompletionMap hf hy ha)

end Continuity

end TauCeti.ValuationSpectrum

end
