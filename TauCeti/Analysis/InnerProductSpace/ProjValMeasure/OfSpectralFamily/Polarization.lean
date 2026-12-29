/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.ProjValMeasure.OfSpectralFamily.Basic
public import TauCeti.Analysis.InnerProductSpace.PolarizedMeasure
import TauCeti.Analysis.InnerProductSpace.OperatorIdentities
import TauCeti.MeasureTheory.Constructions.BorelSpace.Order

/-!
# The polarized measures of a spectral family

Let `E` be a spectral family on a complex Hilbert space `H` (`TauCeti.SpectralFamily`), with
diagonal Lebesgue–Stieltjes measures `μ_ξ` (`TauCeti.SpectralFamily.diag`), so that
`μ_ξ((-∞, t]) = ‖E(t) ξ‖²`. This file continues the inverse construction from `E` to a
projection-valued measure with the off-diagonal measures. Complex polarization of the diagonal
measures (`TauCeti.polarizedMeasure`) gives, for every pair of vectors, a complex measure

`μ_(ψ,ξ) = ¼ (μ_(ξ+ψ) + i μ_(ξ+iψ) - μ_(ξ-ψ) - i μ_(ξ-iψ))`

(`TauCeti.SpectralFamily.polarizedComplexMeasure`) with `μ_(ψ,ξ)((-∞, t]) = ⟪ψ, E(t) ξ⟫` and total
mass `⟪ψ, ξ⟫` (`TauCeti.SpectralFamily.polarizedComplexMeasure_Iic`,
`TauCeti.SpectralFamily.polarizedComplexMeasure_univ`). A complex measure on `ℝ` is determined by
its values on the half-lines `(-∞, t]` and on `ℝ` (`MeasureTheory.VectorMeasure.ext_of_Iic`), so
these identities give the algebraic laws of `μ_(ψ,ξ)`: it is conjugate-linear in `ψ` and linear in
`ξ`, and `μ_(ξ,ξ) = μ_ξ`. The general bound on polarized measures
(`TauCeti.variation_polarizedMeasure_univ_le`) then gives `|μ_(ψ,ξ)(B)| ≤ 2 ‖ψ‖ ‖ξ‖`, so for every
Borel set `B` the sesquilinear form `(ψ, ξ) ↦ μ_(ψ,ξ)(B)` is bounded. Its operator is the
candidate projection `P(B)` (`TauCeti.SpectralFamily.proj`), with

* `⟪ψ, P(B) ξ⟫ = μ_(ψ,ξ)(B)` and `⟪ξ, P(B) ξ⟫ = μ_ξ(B)` (`TauCeti.SpectralFamily.inner_proj`,
  `TauCeti.SpectralFamily.inner_proj_self`);
* `P((-∞, t]) = E(t)`, `P(ℝ) = 1`, `P(∅) = 0` and `P((a, b]) = E(b) - E(a)`
  (`TauCeti.SpectralFamily.proj_Iic`, `TauCeti.SpectralFamily.proj_univ`,
  `TauCeti.SpectralFamily.proj_empty`, `TauCeti.SpectralFamily.proj_Ioc`);
* `P(B ∪ C) = P(B) + P(C)` for disjoint `B`, `C` (`TauCeti.SpectralFamily.proj_union`).

The operator of the bounded form is built as in `TauCeti.StarAlgHom.representationBorelOperator`
(`ProjValMeasure/Representation/BorelOperator.lean`), as the adjoint of Mathlib's
`InnerProductSpace.continuousLinearMapOfBilin`.

## References

* G. Teschl, *Mathematical Methods in Quantum Mechanics*, 2009, §3.1, equation (3.14) and the
  inverse construction on p. 89.
-/

public section

open Complex MeasureTheory Set
open scoped InnerProductSpace ENNReal

namespace TauCeti

namespace SpectralFamily

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (E : SpectralFamily H)

/-! ### The polarized measures -/

/-- The **polarized measure** `μ_(ψ,ξ) = ¼ (μ_(ξ+ψ) + i μ_(ξ+iψ) - μ_(ξ-ψ) - i μ_(ξ-iψ))` of a
spectral family: the polarization `TauCeti.polarizedMeasure` of its diagonal measures. -/
noncomputable def polarizedComplexMeasure (ψ ξ : H) : ComplexMeasure ℝ :=
  polarizedMeasure E.diag ψ ξ

/-- The values of the polarized measure. -/
theorem polarizedComplexMeasure_apply (ψ ξ : H) {B : Set ℝ} (hB : MeasurableSet B) :
    E.polarizedComplexMeasure ψ ξ B = (1 / 4 : ℂ) *
      ((E.diag (ξ + ψ)).real B + I * (E.diag (ξ + I • ψ)).real B -
        (E.diag (ξ - ψ)).real B - I * (E.diag (ξ - I • ψ)).real B) :=
  polarizedMeasure_apply _ ψ ξ hB

/-- `μ_(ψ,ξ)((-∞, t]) = ⟪ψ, E(t) ξ⟫`. -/
@[simp]
theorem polarizedComplexMeasure_Iic (ψ ξ : H) (t : ℝ) :
    E.polarizedComplexMeasure ψ ξ (Iic t) = ⟪ψ, E t ξ⟫_ℂ := by
  have h := LinearMap.inner_polarization (E t : H →ₗ[ℂ] H) ψ ξ
  simp only [ContinuousLinearMap.coe_coe, inner_apply_self] at h
  rw [E.polarizedComplexMeasure_apply ψ ξ measurableSet_Iic, ← h]
  simp only [diag_real_Iic]

/-- The total mass of the polarized measure is `⟪ψ, ξ⟫`. -/
@[simp]
theorem polarizedComplexMeasure_univ (ψ ξ : H) : E.polarizedComplexMeasure ψ ξ univ = ⟪ψ, ξ⟫_ℂ := by
  have h := LinearMap.inner_polarization (LinearMap.id : H →ₗ[ℂ] H) ψ ξ
  simp only [LinearMap.id_apply, inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal] at h
  rw [E.polarizedComplexMeasure_apply ψ ξ MeasurableSet.univ, ← h]
  simp only [diag_real_univ, Complex.ofReal_pow]

/-- On the diagonal the polarized measure is the diagonal measure regarded as a complex measure:
`μ_(ξ,ξ) = μ_ξ`. -/
@[simp]
theorem polarizedComplexMeasure_self (ξ : H) :
    E.polarizedComplexMeasure ξ ξ = (E.diag ξ).withDensityᵥ fun _ ↦ (1 : ℂ) := by
  refine VectorMeasure.ext_of_Iic (fun t ↦ ?_) ?_
  · simp [inner_apply_self, withDensityᵥ_one_apply measurableSet_Iic, diag_real_Iic]
  · rw [polarizedComplexMeasure_univ, withDensityᵥ_one_apply MeasurableSet.univ, diag_real_univ,
      inner_self_eq_norm_sq_to_K]
    norm_cast

/-- The values of the polarized measure on the diagonal: `μ_(ξ,ξ)(B) = μ_ξ(B)`. -/
theorem polarizedComplexMeasure_self_apply (ξ : H) {B : Set ℝ} (hB : MeasurableSet B) :
    E.polarizedComplexMeasure ξ ξ B = ((E.diag ξ).real B : ℂ) := by
  simp [withDensityᵥ_one_apply hB]

/-- The polarized measure is additive in its first argument. -/
theorem polarizedComplexMeasure_add_left (ψ ψ' ξ : H) :
    E.polarizedComplexMeasure (ψ + ψ') ξ =
      E.polarizedComplexMeasure ψ ξ + E.polarizedComplexMeasure ψ' ξ := by
  refine VectorMeasure.ext_of_Iic (fun t ↦ ?_) ?_ <;>
    simp only [_root_.add_apply, polarizedComplexMeasure_Iic, polarizedComplexMeasure_univ,
      inner_add_left]

/-- The polarized measure is additive in its second argument. -/
theorem polarizedComplexMeasure_add_right (ψ ξ ξ' : H) :
    E.polarizedComplexMeasure ψ (ξ + ξ') =
      E.polarizedComplexMeasure ψ ξ + E.polarizedComplexMeasure ψ ξ' := by
  refine VectorMeasure.ext_of_Iic (fun t ↦ ?_) ?_ <;>
    simp only [_root_.add_apply, polarizedComplexMeasure_Iic, polarizedComplexMeasure_univ,
      map_add, inner_add_right]

/-- The polarized measure is conjugate-homogeneous in its first argument. -/
theorem polarizedComplexMeasure_smul_left (c : ℂ) (ψ ξ : H) :
    E.polarizedComplexMeasure (c • ψ) ξ = star c • E.polarizedComplexMeasure ψ ξ := by
  refine VectorMeasure.ext_of_Iic (fun t ↦ ?_) ?_ <;>
    simp only [_root_.smul_apply, polarizedComplexMeasure_Iic, polarizedComplexMeasure_univ,
      inner_smul_left, starRingEnd_apply, smul_eq_mul]

/-- The polarized measure is homogeneous in its second argument. -/
theorem polarizedComplexMeasure_smul_right (c : ℂ) (ψ ξ : H) :
    E.polarizedComplexMeasure ψ (c • ξ) = c • E.polarizedComplexMeasure ψ ξ := by
  refine VectorMeasure.ext_of_Iic (fun t ↦ ?_) ?_ <;>
    simp only [_root_.smul_apply, polarizedComplexMeasure_Iic, polarizedComplexMeasure_univ,
      map_smul, inner_smul_right, smul_eq_mul]

/-- Swapping the vectors conjugates the values of the polarized measure. -/
theorem polarizedComplexMeasure_swap_apply (ψ ξ : H) (B : Set ℝ) :
    E.polarizedComplexMeasure ξ ψ B = starRingEnd ℂ (E.polarizedComplexMeasure ψ ξ B) :=
  polarizedMeasure_swap_apply _ (fun _ v hc ↦ E.diag_smul_of_norm_eq_one hc v) ψ ξ B

/-- The polarized measure of `ψ` and `0` vanishes. -/
@[simp]
theorem polarizedComplexMeasure_zero_right (ψ : H) : E.polarizedComplexMeasure ψ 0 = 0 := by
  rw [← zero_smul ℂ (0 : H), polarizedComplexMeasure_smul_right]
  ext B _
  simp

/-- The polarized measure of `0` and `ξ` vanishes. -/
@[simp]
theorem polarizedComplexMeasure_zero_left (ξ : H) : E.polarizedComplexMeasure 0 ξ = 0 := by
  rw [← zero_smul ℂ (0 : H), polarizedComplexMeasure_smul_left]
  ext B _
  simp

/-- **The bound on the polarized measures**: `|μ_(ψ,ξ)(B)| ≤ 2 ‖ψ‖ ‖ξ‖`. -/
theorem norm_polarizedComplexMeasure_apply_le (ψ ξ : H) (B : Set ℝ) :
    ‖E.polarizedComplexMeasure ψ ξ B‖ ≤ 2 * ‖ψ‖ * ‖ξ‖ := by
  have h := variation_polarizedMeasure_univ_le E.diag E.diag_real_univ
    E.polarizedComplexMeasure_smul_left E.polarizedComplexMeasure_smul_right ψ ξ
  have hfin : (E.polarizedComplexMeasure ψ ξ).variation univ ≠ ∞ := ne_top_of_le_ne_top
    ENNReal.ofReal_ne_top h
  refine (VectorMeasure.norm_measure_le_variation (ne_top_of_le_ne_top hfin
    (measure_mono (subset_univ B)))).trans ?_
  exact (measureReal_mono (subset_univ B) hfin).trans
    (ENNReal.toReal_le_of_le_ofReal (by positivity) h)

/-! ### The projections -/

/-- The bounded sesquilinear form `(ψ, ξ) ↦ μ_(ψ,ξ)(B)`. -/
private noncomputable def form (B : Set ℝ) : H →L⋆[ℂ] H →L[ℂ] ℂ :=
  (LinearMap.mk₂'ₛₗ (starRingEnd ℂ) (RingHom.id ℂ) (fun ψ ξ ↦ E.polarizedComplexMeasure ψ ξ B)
    (fun ψ ψ' ξ ↦ by rw [polarizedComplexMeasure_add_left, _root_.add_apply])
    (fun c ψ ξ ↦ by
      rw [polarizedComplexMeasure_smul_left, _root_.smul_apply, starRingEnd_apply, smul_eq_mul])
    (fun ψ ξ ξ' ↦ by rw [polarizedComplexMeasure_add_right, _root_.add_apply])
    (fun c ψ ξ ↦ by
      rw [polarizedComplexMeasure_smul_right, _root_.smul_apply, smul_eq_mul, RingHom.id_apply,
        smul_eq_mul])
    ).mkContinuous₂ 2 fun ψ ξ ↦ by
      simpa [mul_assoc] using E.norm_polarizedComplexMeasure_apply_le ψ ξ B

private theorem form_apply (B : Set ℝ) (ψ ξ : H) :
    form E B ψ ξ = E.polarizedComplexMeasure ψ ξ B :=
  (rfl)

/-- The operator `P(B)` of a Borel set `B`, with `⟪ψ, P(B) ξ⟫ = μ_(ψ,ξ)(B)`
(`TauCeti.SpectralFamily.inner_proj`). It is `0` when `B` is not measurable. -/
noncomputable def proj (B : Set ℝ) : H →L[ℂ] H :=
  (InnerProductSpace.continuousLinearMapOfBilin (form E B)).adjoint

/-- The matrix elements of `P(B)` are the values of the polarized measures:
`⟪ψ, P(B) ξ⟫ = μ_(ψ,ξ)(B)`. -/
@[simp]
theorem inner_proj (B : Set ℝ) (ψ ξ : H) :
    ⟪ψ, E.proj B ξ⟫_ℂ = E.polarizedComplexMeasure ψ ξ B := by
  rw [proj, ContinuousLinearMap.adjoint_inner_right,
    InnerProductSpace.continuousLinearMapOfBilin_apply, form_apply]

/-- `⟪ξ, P(B) ξ⟫ = μ_ξ(B)`. -/
theorem inner_proj_self {B : Set ℝ} (hB : MeasurableSet B) (ξ : H) :
    ⟪ξ, E.proj B ξ⟫_ℂ = ((E.diag ξ).real B : ℂ) := by
  rw [inner_proj, polarizedComplexMeasure_self_apply _ _ hB]

/-- Two operators with the same matrix elements as `P(B)` are `P(B)`. -/
theorem eq_proj_iff (B : Set ℝ) (T : H →L[ℂ] H) :
    T = E.proj B ↔ ∀ ψ ξ, ⟪ψ, T ξ⟫_ℂ = E.polarizedComplexMeasure ψ ξ B :=
  ⟨fun h ↦ h ▸ E.inner_proj B, fun h ↦ ContinuousLinearMap.ext fun ξ ↦
    ext_inner_left ℂ fun ψ ↦ by rw [h, inner_proj]⟩

/-- `P((-∞, t]) = E(t)`. -/
@[simp]
theorem proj_Iic (t : ℝ) : E.proj (Iic t) = E t :=
  ((E.eq_proj_iff _ _).2 fun ψ ξ ↦ (E.polarizedComplexMeasure_Iic ψ ξ t).symm).symm

/-- `P(ℝ) = 1`. -/
@[simp]
theorem proj_univ : E.proj univ = ContinuousLinearMap.id ℂ H :=
  ((E.eq_proj_iff _ _).2 fun ψ ξ ↦ (E.polarizedComplexMeasure_univ ψ ξ).symm).symm

/-- `P(∅) = 0`. -/
@[simp]
theorem proj_empty : E.proj ∅ = 0 :=
  ((E.eq_proj_iff _ _).2 fun ψ ξ ↦ by simp).symm

/-- **Finite additivity**: `P(B ∪ C) = P(B) + P(C)` for disjoint Borel sets `B` and `C`. -/
theorem proj_union {B C : Set ℝ} (hB : MeasurableSet B) (hC : MeasurableSet C)
    (hBC : Disjoint B C) : E.proj (B ∪ C) = E.proj B + E.proj C :=
  ((E.eq_proj_iff _ _).2 fun ψ ξ ↦ by
    rw [_root_.add_apply, inner_add_right, inner_proj, inner_proj,
      VectorMeasure.of_union hBC hB hC]).symm

/-- `P((a, b]) = E(b) - E(a)` for `a ≤ b`. -/
theorem proj_Ioc {a b : ℝ} (hab : a ≤ b) : E.proj (Ioc a b) = E b - E a := by
  rw [eq_sub_iff_add_eq', ← proj_Iic, ← proj_Iic, ← E.proj_union measurableSet_Iic measurableSet_Ioc
    (Iic_disjoint_Ioc le_rfl), Iic_union_Ioc_eq_Iic hab]

/-- Each `P(B)` is self-adjoint. -/
theorem isSelfAdjoint_proj (B : Set ℝ) : IsSelfAdjoint (E.proj B) := by
  refine (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric).2 fun ξ ψ ↦ ?_
  simp only [ContinuousLinearMap.coe_coe]
  rw [← inner_conj_symm, inner_proj, inner_proj, polarizedComplexMeasure_swap_apply,
    Complex.conj_conj]

end SpectralFamily

end TauCeti
