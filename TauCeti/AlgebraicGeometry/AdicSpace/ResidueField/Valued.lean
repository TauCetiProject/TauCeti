/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AdicSpace.Cont.Basic
public import TauCeti.AlgebraicGeometry.AdicSpace.ResidueField.Basic
public import Mathlib.Topology.Algebra.Valued.WithVal
import TauCeti.RingTheory.LocalRing.ResidueField.Ideal

/-!
# The valued residue field of a point and its completion

`residueFieldValuation v` topologises the residue field `κ(v)` of a point `v : Spv A`, through
Mathlib's type synonym `WithVal`. This file describes the canonical map `A → κ(v)` for that
topology: the valuation it computes, and its continuity when `v` is a continuous point.

The algebraic content of `κ(v)` — the residue ring, the three valuations and their characteristic
equations — is in `TauCeti.AlgebraicGeometry.AdicSpace.ResidueField.Basic`, which carries no
topology. This file is where the topology enters, so that a consumer of `κ(v)` as a field need not
depend on the continuous-valuation API.

## Main results

* `TauCeti.ValuationSpectrum.valued_algebraMap_residueFieldValuation`: the valuation topologising
  `κ(v)` takes the image of `a : A` to `v.valuation a`.
* `TauCeti.ValuationSpectrum.exists_notMem_supp_algebraMap_mul_eq`: every element of `κ(v)` is a
  fraction of images of elements of `A`, with denominator outside the support.
* `TauCeti.ValuationSpectrum.continuous_algebraMap_residueFieldValuation`: for a continuous point
  of a ring with separately continuous operations, `A → κ(v)` is continuous.
* `TauCeti.ValuationSpectrum.valued_residueFieldCompletionMap` and
  `TauCeti.ValuationSpectrum.valued_comap_residueFieldCompletionMap`: the canonical map to the
  completed residue field still computes the original valuation, pointwise and as a valuation.
* `TauCeti.ValuationSpectrum.exists_eq_algebraMap_div_algebraMap`: every element of `κ(v)` is a
  fraction of images of elements of `A`.
* `TauCeti.ValuationSpectrum.dense_setOf_mul_residueFieldCompletionMap_eq`: these fractions are
  dense in the completed residue field.
* `TauCeti.ValuationSpectrum.exists_valued_sub_div_le`: every element of the completed residue
  field is a fraction of images of elements of `A` up to an error of value at most `|c|`, for any
  nonzero `c`.
* `TauCeti.ValuationSpectrum.valued_div_sub_div_le`: the error made in a fraction by approximating
  its numerator and its denominator.

## References

* [T. Wedhorn, *Adic Spaces*][wedhorn_adic] (arXiv:1910.05934v1), §2.4 for the residue field and
  Definition 7.7 for continuity of a valuation.
-/

public section

namespace TauCeti

namespace ValuationSpectrum

variable {A : Type*} [CommRing A]

/-- **The valuation topologising `κ(v)` takes the image of `a : A` to `v.valuation a`.** The
residue field carries the topology of `residueFieldValuation v` through Mathlib's type synonym
`WithVal`, and `Valued.v` is that valuation.

This is the characteristic equation of `residueFieldValuation` at the level of `A` itself,
rather than of the residue ring `A ⧸ supp v`. -/
@[simp]
theorem valued_algebraMap_residueFieldValuation (v : Spv A) (a : A) :
    Valued.v (algebraMap A (WithVal (residueFieldValuation v)) a) = v.valuation a := by
  rw [WithVal.algebraMap_right_apply, WithVal.valued_toVal]
  exact (residueFieldValuation_algebraMap v (Ideal.Quotient.mk _ a)).trans <|
    DFunLike.congr_fun (quotientValuation_comap_quotientMk v) a

/-- Every element of the valued residue field is a fraction of images of elements of `A`, with a
denominator outside the support of the point. -/
theorem exists_notMem_supp_algebraMap_mul_eq (v : Spv A)
    (k : WithVal (residueFieldValuation v)) :
    ∃ s ∉ v.supp, ∃ a : A, algebraMap A (WithVal (residueFieldValuation v)) s * k =
      algebraMap A (WithVal (residueFieldValuation v)) a := by
  obtain ⟨a, s, hs, h⟩ := Ideal.ResidueField.exists_mul_algebraMap_eq v.supp k.ofVal
  refine ⟨s, hs, a, ?_⟩
  apply (WithVal.equiv (residueFieldValuation v)).injective
  rw [map_mul, mul_comm]
  simpa only [WithVal.equiv_apply, WithVal.algebraMap_right_apply] using h

/-- Every element of the residue field `κ(v)`, with the topology of its valuation, is a fraction
`a / s` of images of elements of `A`, with `s` nonzero in `κ(v)`. -/
theorem exists_eq_algebraMap_div_algebraMap (v : Spv A)
    (w : WithVal (residueFieldValuation v)) :
    ∃ a s : A, algebraMap A (WithVal (residueFieldValuation v)) s ≠ 0 ∧
      w = algebraMap A _ a / algebraMap A _ s := by
  obtain ⟨s, hs, a, h⟩ := exists_notMem_supp_algebraMap_mul_eq v w
  have hs' : algebraMap A (WithVal (residueFieldValuation v)) s ≠ 0 := by
    rwa [← (Valued.v : Valuation (WithVal (residueFieldValuation v)) _).ne_zero_iff,
      valued_algebraMap_residueFieldValuation, Ne, ← mem_supp_iff_valuation_eq_zero]
  exact ⟨a, s, hs', by rw [← h, mul_div_cancel_left₀ _ hs']⟩

/-- **A continuous point maps continuously to its residue field.** If `v : Spv A` is continuous
then the canonical map `A → WithVal (residueFieldValuation v)` is continuous, `κ(v)` carrying
the topology of `residueFieldValuation v`.

Separate continuity of the ring operations is enough: the topology and the ring structure of `A`
are related only through translations and multiplication by a constant. Continuity is what lets
the map be extended along a completion of `A`. -/
theorem continuous_algebraMap_residueFieldValuation [TopologicalSpace A]
    [IsSemitopologicalRing A] {v : Spv A} (hv : v.IsContinuous) :
    Continuous (algebraMap A (WithVal (residueFieldValuation v))) := by
  refine continuous_of_continuousAt_zero _ ?_
  rw [ContinuousAt, map_zero, (Valued.hasBasis_nhds_zero _ _).tendsto_right_iff]
  intro γ _
  let _ : ValuativeRel A := v.toValuativeRel
  -- the radius embeds to a nonzero element of the value group of `v`, so it is a ratio
  -- `v a / v b` of values of `v` itself, and continuity opens the ball of that radius
  have hγ : MonoidWithZeroHom.ValueGroup₀.embedding γ.val ≠ 0 := by simp [γ.ne_zero]
  obtain ⟨a, b, -, hb, hab⟩ := (ValuativeRel.valuation A).exists_div_eq_of_unit
    (Units.mk0 (ValuativeRel.ValueGroupWithZero.orderMonoidIso (ValuativeRel.valuation A)
      (MonoidWithZeroHom.ValueGroup₀.embedding γ.val)) (by simp [hγ]))
  simp only [Units.val_mk0] at hab
  have hb' : v.valuation b ≠ 0 := by rw [valuation_def]; exact hb.ne'
  have hemb : MonoidWithZeroHom.ValueGroup₀.embedding γ.val = v.valuation a / v.valuation b := by
    rw [valuation_def, ← ValuativeRel.ValueGroupWithZero.embedding_orderMonoidIso_valuation_eq
      (MonoidWithZeroHom.ValueGroup₀.embedding γ.val), ← hab, map_div₀,
      Valuation.embedding_restrict, Valuation.embedding_restrict]
  filter_upwards [(((isContinuous_def v).mp hv).isOpen_lt_div a hb').mem_nhds
    (by simp [← hemb, pos_iff_ne_zero])] with z hz
  rwa [Valuation.restrict_lt_iff_lt_embedding, valued_algebraMap_residueFieldValuation, hemb]

/-- The canonical ring map from `A` to the completed valued residue field at `v`. -/
noncomputable def residueFieldCompletionMap (v : Spv A) :
    A →+* (residueFieldValuation v).Completion :=
  UniformSpace.Completion.coeRingHom.comp (algebraMap A (WithVal (residueFieldValuation v)))

/-- The map to the completed residue field first takes the image in the residue field. -/
theorem residueFieldCompletionMap_apply (v : Spv A) (a : A) :
    residueFieldCompletionMap v a =
      (algebraMap A (WithVal (residueFieldValuation v)) a :
        (residueFieldValuation v).Completion) := (rfl)

/-- The canonical map to the completed residue field computes the valuation of the point. -/
@[simp]
theorem valued_residueFieldCompletionMap (v : Spv A) (a : A) :
    Valued.v (residueFieldCompletionMap v a) = v.valuation a := by
  rw [residueFieldCompletionMap_apply, Valued.valuedCompletion_apply,
    valued_algebraMap_residueFieldValuation]

/-- Pulling back the completed residue field valuation along its canonical map recovers the
valuation of the original point. -/
@[simp]
theorem valued_comap_residueFieldCompletionMap (v : Spv A) :
    Valued.v.comap (residueFieldCompletionMap v) = v.valuation :=
  Valuation.ext (valued_residueFieldCompletionMap v)

/-- The canonical map to the completed residue field has kernel the support prime. -/
@[simp]
theorem ker_residueFieldCompletionMap (v : Spv A) :
    RingHom.ker (residueFieldCompletionMap v) = v.supp := by
  ext a
  rw [RingHom.mem_ker, mem_supp_iff, ← valuation_le_iff, map_zero, nonpos_iff_eq_zero,
    ← valued_residueFieldCompletionMap v]
  exact (Valuation.zero_iff _).symm

/-- Fractions `a / s` of elements of `A` are dense in the completed residue field of a point. -/
theorem dense_setOf_mul_residueFieldCompletionMap_eq (v : Spv A) :
    Dense {k : (residueFieldValuation v).Completion |
      ∃ a s : A, IsUnit (residueFieldCompletionMap v s) ∧
        k * residueFieldCompletionMap v s = residueFieldCompletionMap v a} := by
  refine UniformSpace.Completion.denseRange_coe.mono ?_
  rintro _ ⟨w, rfl⟩
  obtain ⟨s, hs, a, h⟩ := exists_notMem_supp_algebraMap_mul_eq v w
  refine ⟨a, s, isUnit_iff_ne_zero.mpr fun h0 ↦ hs ?_, ?_⟩
  · rwa [← ker_residueFieldCompletionMap, RingHom.mem_ker]
  · rw [residueFieldCompletionMap_apply, residueFieldCompletionMap_apply,
      ← UniformSpace.Completion.coe_mul, mul_comm, h]

/-- Every element of the completed residue field of a point is approximated by fractions `a / s` of
elements of `A`, up to an error of value at most the value of a given nonzero element `c`. -/
theorem exists_valued_sub_div_le (v : Spv A) (z : (residueFieldValuation v).Completion)
    {c : (residueFieldValuation v).Completion} (hc : c ≠ 0) :
    ∃ a s : A, v.valuation s ≠ 0 ∧
      Valued.v (z - residueFieldCompletionMap v a / residueFieldCompletionMap v s) ≤
        Valued.v c := by
  have hopen : IsOpen {k : (residueFieldValuation v).Completion | Valued.v ((z - k) / c) ≤ 1} :=
    (Valued.isOpen_valuationSubring (residueFieldValuation v).Completion).preimage
      (f := fun k ↦ (z - k) / c) (by fun_prop)
  obtain ⟨k, hk, a, s, hs, hks⟩ :=
    (dense_setOf_mul_residueFieldCompletionMap_eq v).inter_open_nonempty _ hopen ⟨z, by simp⟩
  refine ⟨a, s, ?_, ?_⟩
  · rw [← valued_residueFieldCompletionMap]
    exact (Valuation.ne_zero_iff _).mpr hs.ne_zero
  · rw [← hks, mul_div_cancel_right₀ _ hs.ne_zero]
    rwa [Set.mem_ofPred_eq, map_div₀,
      div_le_one₀ (pos_iff_ne_zero.mpr ((Valuation.ne_zero_iff _).mpr hc))] at hk

/-- If `a₀` and `s₀` approximate `a` and `s` up to an error of value at most `|c| |s|`, where
`|a₀| ≤ |s| = |s₀|`, then `a₀ / s₀` approximates `a / s` in the completed residue field up to an
error of value at most `|c|`. -/
theorem valued_div_sub_div_le (v : Spv A) {a s a₀ s₀ c : A}
    (hs₀ : v.valuation s₀ = v.valuation s) (ha₀ : v.valuation a₀ ≤ v.valuation s)
    (ha : v.valuation (a - a₀) ≤ v.valuation c * v.valuation s)
    (hs' : v.valuation (s - s₀) ≤ v.valuation c * v.valuation s) :
    Valued.v (residueFieldCompletionMap v a / residueFieldCompletionMap v s -
      residueFieldCompletionMap v a₀ / residueFieldCompletionMap v s₀) ≤ v.valuation c := by
  set φ := residueFieldCompletionMap v
  have hv (b : A) : Valued.v (φ b) = v.valuation b := valued_residueFieldCompletionMap _ _
  have h0 {b : A} : φ b = 0 ↔ v.valuation b = 0 := by rw [← hv, Valuation.zero_iff]
  by_cases hs : v.valuation s = 0
  · simp [h0.2 hs, h0.2 (hs₀.trans hs)]
  have hfrac : φ a / φ s - φ a₀ / φ s₀ = φ ((a - a₀) * s₀ - a₀ * (s - s₀)) / φ (s * s₀) := by
    have : φ s ≠ 0 := h0.not.2 hs
    have : φ s₀ ≠ 0 := h0.not.2 (hs₀ ▸ hs)
    simp only [map_sub, map_mul]
    field_simp
    ring
  have hnum : v.valuation ((a - a₀) * s₀ - a₀ * (s - s₀)) ≤
      v.valuation c * (v.valuation s * v.valuation s) := by
    refine v.valuation.map_sub_le ?_ ?_
    · rw [map_mul, hs₀, ← mul_assoc]
      gcongr
    · rw [map_mul, mul_left_comm]
      gcongr
  rw [hfrac]
  simpa only [map_div₀, hv, map_mul, hs₀] using div_le_of_le_mul₀ zero_le zero_le hnum

/-- The canonical map to the completed residue field of a continuous point is continuous. -/
theorem continuous_residueFieldCompletionMap [TopologicalSpace A] [IsSemitopologicalRing A]
    {v : Spv A} (hv : v.IsContinuous) : Continuous (residueFieldCompletionMap v) :=
  UniformSpace.Completion.continuous_coeRingHom.comp
    (continuous_algebraMap_residueFieldValuation hv)

end ValuationSpectrum

end TauCeti
