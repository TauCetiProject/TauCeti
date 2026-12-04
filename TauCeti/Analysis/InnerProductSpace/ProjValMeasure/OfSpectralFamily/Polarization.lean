/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.ProjValMeasure.OfSpectralFamily
public import Mathlib.MeasureTheory.Measure.Complex
import TauCeti.Analysis.InnerProductSpace.OperatorIdentities

/-!
# The polarized measures of a spectral family

Let `E` be a spectral family on a complex Hilbert space `H` (`TauCeti.SpectralFamily`), with
diagonal Lebesgue–Stieltjes measures `μ_ξ` (`TauCeti.SpectralFamily.diag`), so that
`μ_ξ((-∞, t]) = ‖E(t) ξ‖²`. This file continues the inverse construction from `E` to a
projection-valued measure with the off-diagonal measures. Complex polarization of the diagonal
measures gives, for every pair of vectors, a complex measure

`μ_(ψ,ξ) = ¼ (μ_(ξ+ψ) + i μ_(ξ+iψ) - μ_(ξ-ψ) - i μ_(ξ-iψ))`

(`TauCeti.SpectralFamily.polarized`) with `μ_(ψ,ξ)((-∞, t]) = ⟪ψ, E(t) ξ⟫` and total mass
`⟪ψ, ξ⟫` (`TauCeti.SpectralFamily.polarized_Iic`, `TauCeti.SpectralFamily.polarized_univ`). A
complex measure on `ℝ` is determined by its values on the half-lines `(-∞, t]` and on `ℝ`
(`TauCeti.complexMeasure_ext_of_Iic`), so these identities give the algebraic laws
of `μ_(ψ,ξ)`: it is conjugate-linear in `ψ` and linear in `ξ`, and `μ_(ξ,ξ) = μ_ξ`. Since
`|μ_(ψ,ξ)(B)| ≤ ‖ψ‖² + ‖ξ‖²`, rescaling gives `|μ_(ψ,ξ)(B)| ≤ 2 ‖ψ‖ ‖ξ‖`, so for every Borel set
`B` the sesquilinear form `(ψ, ξ) ↦ μ_(ψ,ξ)(B)` is bounded. Its operator is the candidate
projection `P(B)` (`TauCeti.SpectralFamily.proj`), with

* `⟪ψ, P(B) ξ⟫ = μ_(ψ,ξ)(B)` and `⟪ξ, P(B) ξ⟫ = μ_ξ(B)` (`TauCeti.SpectralFamily.inner_proj`,
  `TauCeti.SpectralFamily.inner_proj_self`);
* `P((-∞, t]) = E(t)`, `P(ℝ) = 1`, `P(∅) = 0` and `P((a, b]) = E(b) - E(a)`
  (`TauCeti.SpectralFamily.proj_Iic`, `TauCeti.SpectralFamily.proj_univ`,
  `TauCeti.SpectralFamily.proj_empty`, `TauCeti.SpectralFamily.proj_Ioc`);
* `P(B ∪ C) = P(B) + P(C)` for disjoint `B`, `C` (`TauCeti.SpectralFamily.proj_union`).

## References

* G. Teschl, *Mathematical Methods in Quantum Mechanics*, 2009, §3.1, equation (3.14) and the
  inverse construction on p. 89.
-/

public section

open Complex MeasureTheory Set
open scoped InnerProductSpace ENNReal

namespace TauCeti

/-! ### Complex measures on the real line -/

/-- A complex measure on `ℝ` is determined by its values on the half-lines `(-∞, t]` and on `ℝ`. -/
theorem complexMeasure_ext_of_Iic {μ ν : ComplexMeasure ℝ} (h : ∀ t, μ (Iic t) = ν (Iic t))
    (huniv : μ univ = ν univ) : μ = ν :=
  VectorMeasure.ext_of_generateFrom (range Iic) (forall_mem_range.2 h)
    (borel_eq_generateFrom_Iic ℝ ▸ (BorelSpace.measurable_eq (α := ℝ))) isPiSystem_Iic huniv

namespace SpectralFamily

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (E : SpectralFamily H)

/-! ### The diagonal measures -/

/-- `⟪ξ, E(t) ξ⟫ = ‖E(t) ξ‖²`. -/
theorem inner_apply_self (t : ℝ) (ξ : H) : ⟪ξ, E t ξ⟫_ℂ = ((‖E t ξ‖ ^ 2 : ℝ) : ℂ) := by
  have hp := E.isStarProjection t
  have h : ⟪ξ, E t ξ⟫_ℂ = ⟪E t ξ, E t ξ⟫_ℂ := by
    conv_lhs => rw [← hp.isIdempotentElem.eq, mul_apply_eq_comp]
    rw [← ContinuousLinearMap.adjoint_inner_left, hp.isSelfAdjoint.adjoint_eq]
  rw [h, inner_self_eq_norm_sq_to_K]
  norm_cast

/-- The diagonal measure at `t` as a real number: `μ_ξ((-∞, t]) = ‖E(t) ξ‖²`. -/
theorem diag_real_Iic (ξ : H) (t : ℝ) : (E.diag ξ).real (Iic t) = ‖E t ξ‖ ^ 2 := by
  rw [measureReal_def, diag_Iic, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
    ENNReal.toReal_ofReal (sq_nonneg _)]

/-- `μ_(c ξ) = |c|² μ_ξ`. -/
theorem diag_smul (c : ℂ) (ξ : H) : E.diag (c • ξ) = (‖c‖ₑ ^ 2) • E.diag ξ := by
  refine Measure.ext_of_Iic _ _ fun t ↦ ?_
  rw [_root_.smul_apply, diag_Iic, diag_Iic, map_smul, eNorm_smul, mul_pow, smul_eq_mul]

/-- `μ_(-ξ) = μ_ξ`. -/
@[simp]
theorem diag_neg (ξ : H) : E.diag (-ξ) = E.diag ξ := by
  rw [← neg_one_smul ℂ ξ, diag_smul]
  simp

/-- The diagonal measure `μ_ξ` of a spectral family as a complex measure. -/
noncomputable def diagComplex (ξ : H) : ComplexMeasure ℝ :=
  (E.diag ξ).toSignedMeasure.toComplexMeasure 0

/-- The values of `TauCeti.SpectralFamily.diagComplex` are those of `μ_ξ`. -/
theorem diagComplex_apply (ξ : H) {B : Set ℝ} (hB : MeasurableSet B) :
    E.diagComplex ξ B = ((E.diag ξ).real B : ℂ) := by
  rw [diagComplex, SignedMeasure.toComplexMeasure_apply,
    Measure.toSignedMeasure_apply_measurable hB, measureReal_def]
  rfl

/-! ### The polarized measures -/

/-- The **polarized measure** `μ_(ψ,ξ) = ¼ (μ_(ξ+ψ) + i μ_(ξ+iψ) - μ_(ξ-ψ) - i μ_(ξ-iψ))` of a
spectral family. -/
noncomputable def polarized (ψ ξ : H) : ComplexMeasure ℝ :=
  (1 / 4 : ℂ) •
    (E.diagComplex (ξ + ψ) + I • E.diagComplex (ξ + I • ψ) -
      E.diagComplex (ξ - ψ) - I • E.diagComplex (ξ - I • ψ))

/-- The values of the polarized measure. -/
theorem polarized_apply (ψ ξ : H) {B : Set ℝ} (hB : MeasurableSet B) :
    E.polarized ψ ξ B = (1 / 4 : ℂ) *
      ((E.diag (ξ + ψ)).real B + I * (E.diag (ξ + I • ψ)).real B -
        (E.diag (ξ - ψ)).real B - I * (E.diag (ξ - I • ψ)).real B) := by
  simp only [polarized, _root_.smul_apply, _root_.add_apply,
    _root_.sub_apply, E.diagComplex_apply _ hB, smul_eq_mul]

/-- `μ_(ψ,ξ)((-∞, t]) = ⟪ψ, E(t) ξ⟫`. -/
theorem polarized_Iic (ψ ξ : H) (t : ℝ) : E.polarized ψ ξ (Iic t) = ⟪ψ, E t ξ⟫_ℂ := by
  have h := LinearMap.inner_polarization (E t : H →ₗ[ℂ] H) ψ ξ
  simp only [ContinuousLinearMap.coe_coe, inner_apply_self] at h
  rw [E.polarized_apply ψ ξ measurableSet_Iic, ← h]
  simp only [diag_real_Iic]

/-- The total mass of the polarized measure is `⟪ψ, ξ⟫`. -/
theorem polarized_univ (ψ ξ : H) : E.polarized ψ ξ univ = ⟪ψ, ξ⟫_ℂ := by
  have h := LinearMap.inner_polarization (LinearMap.id : H →ₗ[ℂ] H) ψ ξ
  simp only [LinearMap.id_apply, inner_self_eq_norm_sq_to_K] at h
  rw [E.polarized_apply ψ ξ MeasurableSet.univ, ← h]
  simp only [diag_real_univ, Complex.ofReal_pow]
  rfl

/-- On the diagonal the polarized measure is the diagonal measure: `μ_(ξ,ξ) = μ_ξ`. -/
theorem polarized_self (ξ : H) : E.polarized ξ ξ = E.diagComplex ξ := by
  refine complexMeasure_ext_of_Iic (fun t ↦ ?_) ?_
  · rw [polarized_Iic, inner_apply_self, diagComplex_apply _ _ measurableSet_Iic, diag_real_Iic]
  · rw [polarized_univ, diagComplex_apply _ _ MeasurableSet.univ, diag_real_univ,
      inner_self_eq_norm_sq_to_K]
    norm_cast

/-- The values of the polarized measure on the diagonal: `μ_(ξ,ξ)(B) = μ_ξ(B)`. -/
theorem polarized_self_apply (ξ : H) {B : Set ℝ} (hB : MeasurableSet B) :
    E.polarized ξ ξ B = ((E.diag ξ).real B : ℂ) := by
  rw [polarized_self, diagComplex_apply _ _ hB]

/-- The polarized measure is additive in its first argument. -/
theorem polarized_add_left (ψ ψ' ξ : H) :
    E.polarized (ψ + ψ') ξ = E.polarized ψ ξ + E.polarized ψ' ξ := by
  refine complexMeasure_ext_of_Iic (fun t ↦ ?_) ?_ <;>
    simp only [_root_.add_apply, polarized_Iic, polarized_univ, inner_add_left]

/-- The polarized measure is additive in its second argument. -/
theorem polarized_add_right (ψ ξ ξ' : H) :
    E.polarized ψ (ξ + ξ') = E.polarized ψ ξ + E.polarized ψ ξ' := by
  refine complexMeasure_ext_of_Iic (fun t ↦ ?_) ?_ <;>
    simp only [_root_.add_apply, polarized_Iic, polarized_univ, map_add, inner_add_right]

/-- The polarized measure is conjugate-homogeneous in its first argument. -/
theorem polarized_smul_left (c : ℂ) (ψ ξ : H) :
    E.polarized (c • ψ) ξ = starRingEnd ℂ c • E.polarized ψ ξ := by
  refine complexMeasure_ext_of_Iic (fun t ↦ ?_) ?_ <;>
    simp only [_root_.smul_apply, polarized_Iic, polarized_univ, inner_smul_left,
      smul_eq_mul]

/-- The polarized measure is homogeneous in its second argument. -/
theorem polarized_smul_right (c : ℂ) (ψ ξ : H) :
    E.polarized ψ (c • ξ) = c • E.polarized ψ ξ := by
  refine complexMeasure_ext_of_Iic (fun t ↦ ?_) ?_ <;>
    simp only [_root_.smul_apply, polarized_Iic, polarized_univ, map_smul,
      inner_smul_right, smul_eq_mul]

/-- Swapping the vectors conjugates the values of the polarized measure. -/
theorem polarized_swap_apply (ψ ξ : H) {B : Set ℝ} (hB : MeasurableSet B) :
    E.polarized ξ ψ B = starRingEnd ℂ (E.polarized ψ ξ B) := by
  have h₁ : ψ + I • ξ = I • (ξ - I • ψ) := by
    rw [smul_sub, smul_smul, I_mul_I, neg_one_smul, sub_neg_eq_add, add_comm]
  have h₂ : ψ - I • ξ = (-I) • (ξ + I • ψ) := by
    rw [smul_add, smul_smul, neg_mul, I_mul_I, neg_neg, one_smul, neg_smul, sub_eq_neg_add]
  have h₃ : ψ - ξ = -(ξ - ψ) := (neg_sub ξ ψ).symm
  have hI : ‖I‖ₑ = 1 := by rw [← ofReal_norm, norm_I, ENNReal.ofReal_one]
  rw [E.polarized_apply ξ ψ hB, E.polarized_apply ψ ξ hB, h₁, h₂, h₃, add_comm ψ ξ, diag_neg,
    diag_smul, diag_smul, eNorm_neg, hI]
  simp only [one_pow, one_smul, map_mul, map_sub, map_add, conj_ofReal, conj_I, map_div₀, map_one,
    map_ofNat]
  ring

/-- The polarized measure of `ψ` and `0` vanishes. -/
@[simp]
theorem polarized_zero_right (ψ : H) : E.polarized ψ 0 = 0 := by
  rw [← zero_smul ℂ (0 : H), polarized_smul_right]
  ext B _
  simp

/-- The polarized measure of `0` and `ξ` vanishes. -/
@[simp]
theorem polarized_zero_left (ξ : H) : E.polarized 0 ξ = 0 := by
  rw [← zero_smul ℂ (0 : H), polarized_smul_left]
  ext B _
  simp

/-! ### The bound on the polarized measures -/

/-- The diagonal measures are at most the total mass: `μ_ξ(B) ≤ ‖ξ‖²`. -/
theorem diag_real_le (ξ : H) (B : Set ℝ) : (E.diag ξ).real B ≤ ‖ξ‖ ^ 2 :=
  (measureReal_mono (subset_univ B)).trans_eq (E.diag_real_univ ξ)

/-- `|μ_(ψ,ξ)(B)| ≤ ‖ψ‖² + ‖ξ‖²`. -/
theorem norm_polarized_apply_le_add (ψ ξ : H) {B : Set ℝ} (hB : MeasurableSet B) :
    ‖E.polarized ψ ξ B‖ ≤ ‖ψ‖ ^ 2 + ‖ξ‖ ^ 2 := by
  rw [E.polarized_apply ψ ξ hB]
  set a := (E.diag (ξ + ψ)).real B
  set b := (E.diag (ξ + I • ψ)).real B
  set c := (E.diag (ξ - ψ)).real B
  set d := (E.diag (ξ - I • ψ)).real B
  have ha : 0 ≤ a := measureReal_nonneg
  have hb : 0 ≤ b := measureReal_nonneg
  have hc : 0 ≤ c := measureReal_nonneg
  have hd : 0 ≤ d := measureReal_nonneg
  have hsum : a + b + c + d ≤ 4 * (‖ψ‖ ^ 2 + ‖ξ‖ ^ 2) := by
    have h1 := E.diag_real_le (ξ + ψ) B
    have h2 := E.diag_real_le (ξ + I • ψ) B
    have h3 := E.diag_real_le (ξ - ψ) B
    have h4 := E.diag_real_le (ξ - I • ψ) B
    have hp1 := parallelogram_law_with_norm ℂ ξ ψ
    have hp2 := parallelogram_law_with_norm ℂ ξ (I • ψ)
    rw [norm_smul, norm_I, one_mul] at hp2
    nlinarith
  calc ‖(1 / 4 : ℂ) * (a + I * b - c - I * d)‖
      ≤ (1 / 4) * (a + b + c + d) := by
        rw [norm_mul, show ‖(1 / 4 : ℂ)‖ = 1 / 4 by norm_num]
        gcongr
        calc ‖(a : ℂ) + I * b - c - I * d‖
            ≤ ‖(a : ℂ) + I * b - c‖ + ‖I * (d : ℂ)‖ := norm_sub_le _ _
          _ ≤ ‖(a : ℂ) + I * b‖ + ‖(c : ℂ)‖ + ‖I * (d : ℂ)‖ := by
              gcongr
              exact norm_sub_le _ _
          _ ≤ ‖(a : ℂ)‖ + ‖I * (b : ℂ)‖ + ‖(c : ℂ)‖ + ‖I * (d : ℂ)‖ := by
              gcongr
              exact norm_add_le _ _
          _ = a + b + c + d := by
              simp only [norm_mul, norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
                abs_of_nonneg ha, abs_of_nonneg hb, abs_of_nonneg hc, abs_of_nonneg hd]
    _ ≤ ‖ψ‖ ^ 2 + ‖ξ‖ ^ 2 := by linarith

/-- **The bound on the polarized measures**: `|μ_(ψ,ξ)(B)| ≤ 2 ‖ψ‖ ‖ξ‖`. -/
theorem norm_polarized_apply_le (ψ ξ : H) {B : Set ℝ} (hB : MeasurableSet B) :
    ‖E.polarized ψ ξ B‖ ≤ 2 * ‖ψ‖ * ‖ξ‖ := by
  rcases eq_or_ne ψ 0 with rfl | hψ
  · simp
  rcases eq_or_ne ξ 0 with rfl | hξ
  · simp
  have hψ' : 0 < ‖ψ‖ := norm_pos_iff.2 hψ
  have hξ' : 0 < ‖ξ‖ := norm_pos_iff.2 hξ
  -- Rescale to `r ψ` and `r⁻¹ ξ` with `r² = ‖ξ‖ / ‖ψ‖`.
  set r : ℝ := Real.sqrt (‖ξ‖ / ‖ψ‖)
  have hr : 0 < r := Real.sqrt_pos.2 (div_pos hξ' hψ')
  have hr2 : r ^ 2 = ‖ξ‖ / ‖ψ‖ := Real.sq_sqrt (div_pos hξ' hψ').le
  have hscale : E.polarized ((r : ℂ) • ψ) ((r⁻¹ : ℂ) • ξ) = E.polarized ψ ξ := by
    rw [polarized_smul_left, polarized_smul_right, smul_smul, conj_ofReal,
      mul_inv_cancel₀ (ofReal_ne_zero.2 hr.ne'), one_smul]
  have h := E.norm_polarized_apply_le_add ((r : ℂ) • ψ) ((r⁻¹ : ℂ) • ξ) hB
  rw [hscale, norm_smul, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hr, mul_pow, mul_pow, inv_pow, hr2] at h
  refine h.trans_eq ?_
  field_simp
  norm_num

/-! ### The projections -/

/-- The bounded sesquilinear form `(ψ, ξ) ↦ μ_(ψ,ξ)(B)`. -/
private noncomputable def form (B : Set ℝ) (hB : MeasurableSet B) : H →L⋆[ℂ] H →L[ℂ] ℂ :=
  (LinearMap.mk₂'ₛₗ (starRingEnd ℂ) (RingHom.id ℂ) (fun ψ ξ ↦ E.polarized ψ ξ B)
    (fun ψ ψ' ξ ↦ by rw [polarized_add_left, _root_.add_apply])
    (fun c ψ ξ ↦ by rw [polarized_smul_left, _root_.smul_apply, smul_eq_mul])
    (fun ψ ξ ξ' ↦ by rw [polarized_add_right, _root_.add_apply])
    (fun c ψ ξ ↦ by
      rw [polarized_smul_right, _root_.smul_apply, smul_eq_mul, RingHom.id_apply, smul_eq_mul])
    ).mkContinuous₂ 2 fun ψ ξ ↦ by
      simpa [mul_assoc] using E.norm_polarized_apply_le ψ ξ hB

private theorem form_apply (B : Set ℝ) (hB : MeasurableSet B) (ψ ξ : H) :
    form E B hB ψ ξ = E.polarized ψ ξ B :=
  (rfl)

/-- The operator `P(B)` of a Borel set `B`, with `⟪ψ, P(B) ξ⟫ = μ_(ψ,ξ)(B)`
(`TauCeti.SpectralFamily.inner_proj`). -/
noncomputable def proj (B : Set ℝ) (hB : MeasurableSet B) : H →L[ℂ] H :=
  (InnerProductSpace.continuousLinearMapOfBilin (form E B hB)).adjoint

/-- The matrix elements of `P(B)` are the values of the polarized measures:
`⟪ψ, P(B) ξ⟫ = μ_(ψ,ξ)(B)`. -/
theorem inner_proj (B : Set ℝ) (hB : MeasurableSet B) (ψ ξ : H) :
    ⟪ψ, E.proj B hB ξ⟫_ℂ = E.polarized ψ ξ B := by
  rw [proj, ContinuousLinearMap.adjoint_inner_right,
    InnerProductSpace.continuousLinearMapOfBilin_apply, form_apply]

/-- `⟪ξ, P(B) ξ⟫ = μ_ξ(B)`. -/
theorem inner_proj_self (B : Set ℝ) (hB : MeasurableSet B) (ξ : H) :
    ⟪ξ, E.proj B hB ξ⟫_ℂ = ((E.diag ξ).real B : ℂ) := by
  rw [inner_proj, polarized_self_apply _ _ hB]

/-- Two operators with the same matrix elements as `P(B)` are `P(B)`. -/
theorem eq_proj_iff {B : Set ℝ} (hB : MeasurableSet B) (T : H →L[ℂ] H) :
    T = E.proj B hB ↔ ∀ ψ ξ, ⟪ψ, T ξ⟫_ℂ = E.polarized ψ ξ B :=
  ⟨fun h ↦ h ▸ E.inner_proj B hB, fun h ↦ ContinuousLinearMap.ext fun ξ ↦
    ext_inner_left ℂ fun ψ ↦ by rw [h, inner_proj]⟩

/-- `P((-∞, t]) = E(t)`. -/
@[simp]
theorem proj_Iic (t : ℝ) : E.proj (Iic t) measurableSet_Iic = E t :=
  ((E.eq_proj_iff measurableSet_Iic _).2 fun ψ ξ ↦ (E.polarized_Iic ψ ξ t).symm).symm

/-- `P(ℝ) = 1`. -/
@[simp]
theorem proj_univ : E.proj univ MeasurableSet.univ = ContinuousLinearMap.id ℂ H :=
  ((E.eq_proj_iff MeasurableSet.univ _).2 fun ψ ξ ↦ (E.polarized_univ ψ ξ).symm).symm

/-- `P(∅) = 0`. -/
@[simp]
theorem proj_empty : E.proj ∅ MeasurableSet.empty = 0 :=
  ((E.eq_proj_iff MeasurableSet.empty _).2 fun ψ ξ ↦ by simp).symm

/-- **Finite additivity**: `P(B ∪ C) = P(B) + P(C)` for disjoint Borel sets `B` and `C`. -/
theorem proj_union {B C : Set ℝ} (hB : MeasurableSet B) (hC : MeasurableSet C)
    (hBC : Disjoint B C) : E.proj (B ∪ C) (hB.union hC) = E.proj B hB + E.proj C hC :=
  ((E.eq_proj_iff (hB.union hC) _).2 fun ψ ξ ↦ by
    rw [_root_.add_apply, inner_add_right, inner_proj, inner_proj,
      VectorMeasure.of_union hBC hB hC]).symm

/-- `P((a, b]) = E(b) - E(a)` for `a ≤ b`. -/
theorem proj_Ioc {a b : ℝ} (hab : a ≤ b) : E.proj (Ioc a b) measurableSet_Ioc = E b - E a := by
  rw [eq_sub_iff_add_eq', ← proj_Iic, ← proj_Iic, ← E.proj_union measurableSet_Iic measurableSet_Ioc
    (Iic_disjoint_Ioc le_rfl)]
  simp_rw [Iic_union_Ioc_eq_Iic hab]

/-- Each `P(B)` is self-adjoint. -/
theorem isSelfAdjoint_proj (B : Set ℝ) (hB : MeasurableSet B) : IsSelfAdjoint (E.proj B hB) := by
  refine (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric).2 fun ξ ψ ↦ ?_
  simp only [ContinuousLinearMap.coe_coe]
  rw [← inner_conj_symm, inner_proj, inner_proj, polarized_swap_apply _ _ _ hB, Complex.conj_conj]

end SpectralFamily

end TauCeti
