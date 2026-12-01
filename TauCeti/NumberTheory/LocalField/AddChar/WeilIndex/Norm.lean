/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LocalField.AddChar.WeilIndex
import TauCeti.MeasureTheory.Group.CosetAverage
import TauCeti.NumberTheory.LocalField.AddChar.Conductor
import TauCeti.NumberTheory.LocalField.AddChar.SelfDualMeasure
import TauCeti.NumberTheory.LocalField.Haar.Module
import TauCeti.NumberTheory.LocalField.Topology
import TauCeti.Topology.Algebra.AddChar
import TauCeti.Topology.Algebra.QuadraticForm.Continuity

/-!
# The Weil index has absolute value one

Let `K` be a nonarchimedean local field, `ψ` a nontrivial continuous additive character of `K` and
`Q` a quadratic form on `K^ι` with nondegenerate polar form `B_Q`, with Gram matrix `A`. Write
`L = (P ^ m)^ι` for a coordinate box and `G = ∫_L ψ (Q x) dx` for the quadratic Gauss integral,
with `dx` the product of the self-dual measures of `ψ`.

Substituting `x = y + z` in `G · conj G = ∫_L ∫_L ψ (Q x) conj ψ (Q y) dx dy` gives
`ψ (Q (y + z) - Q y) = ψ (Q z) ψ (B_Q (y, z))`, and the character `y ↦ ψ (B_Q (y, z))` of `L`
integrates to `vol L` when `z` lies in the annihilator `L^⊥` of `L` and to zero otherwise. So
`|G|² = vol L · ∫_{L^⊥} ψ (Q z) dz`, which is `vol L · vol L^⊥` once `L` is so large that `L^⊥`
lies in `L` and `ψ ∘ Q` is trivial on `L^⊥` (`AddChar.exists_normSq_quadraticGaussIntegral_eq`).

The annihilator `L^⊥` is the preimage of the box `(P ^ (-ν(ψ) - m))^ι` under `A`
(`AddChar.coe_characterAnnihilator_valuationBox`), whose volume is `|det A|⁻¹` times that of the
box, and the boxes `(P ^ m)^ι` and `(P ^ (-ν(ψ) - m))^ι` have reciprocal volumes. Hence
`|G|² = |det A|⁻¹`, and the Weil index `γ_ψ(Q) = |det A|^{1/2} G` has absolute value one
(`AddChar.norm_weilIndex`).

## Main results

* `AddChar.exists_normSq_quadraticGaussIntegral_eq`: `|G_m|² = |det B_Q|⁻¹` for all small enough
  `m`.
* `AddChar.norm_weilIndex`: `|γ_ψ(Q)| = 1`.

## References

* A. Weil, *Sur certains groupes d'opérateurs unitaires*, Acta Math. 111 (1964), 143–211,
  I.§14, Théorème 2.
-/

public section

open MeasureTheory Measure Filter Topology ValuativeRel TauCeti Function Set LinearMap Matrix
open scoped ENNReal NNReal ComplexConjugate

namespace AddChar

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] {ι : Type*}

variable [MeasurableSpace K] [BorelSpace K] {ψ : AddChar K Circle} [Fintype ι]
  {Q : QuadraticForm K (ι → K)}

omit [MeasurableSpace K] [BorelSpace K] in
/-- **The annihilator of a coordinate box.** For a continuous nontrivial `ψ` and a bilinear form
`B` on `K^ι`, the annihilator of `(P ^ m)^ι` for the character pairing `ψ (B (u, w))` is the
preimage of `(P ^ (-ν(ψ) - m))^ι` under the Gram matrix of `B`. -/
theorem coe_characterAnnihilator_valuationBox [DecidableEq ι] (hψ : Continuous ψ) (h1 : ψ ≠ 1)
    {B : LinearMap.BilinForm K (ι → K)} (m : ℤ) :
    ((valuationBox K ι m).characterAnnihilator ψ B : Set (ι → K)) =
      Matrix.toLin' (LinearMap.BilinForm.toMatrix' B) ⁻¹'
        (valuationBox K ι (-ψ.conductorExponent - m) : Set (ι → K)) := by
  classical
  set A := LinearMap.BilinForm.toMatrix' B
  have hB : ∀ u w, B u w = u ⬝ᵥ A *ᵥ w := fun u w ↦ by
    rw [← Matrix.toBilin'_apply', Matrix.toBilin'_toMatrix']
  ext w
  simp only [SetLike.mem_coe, AddSubgroup.mem_characterAnnihilator, mem_preimage,
    Matrix.toLin'_apply, mem_valuationBox, hB]
  exact forall_dotProduct_eq_one_iff_forall_valuation_le (setOf_eq_one_mem_nhds_zero hψ) h1 m _

/-- **The squared Gauss integral as a double integral.** For a subgroup `L` of finite measure,
`|∫_L ψ (Q x) dx|² = ∫_L ψ (Q z) ∫_L ψ (B_Q (z, y)) dy dz`. -/
private theorem normSq_setIntegral_char_eq_setIntegral (hψ : Continuous ψ)
    {L : AddSubgroup (ι → K)} (hL : MeasurableSet (L : Set (ι → K)))
    (hLfin : Measure.pi (fun _ : ι ↦ ψ.selfDualMeasure) L ≠ ∞) :
    Complex.normSq (∫ x in (L : Set (ι → K)), (ψ (Q x) : ℂ)
        ∂Measure.pi fun _ : ι ↦ ψ.selfDualMeasure) =
      (∫ z in (L : Set (ι → K)), (ψ (Q z) : ℂ) * ∫ y in (L : Set (ι → K)),
        (ψ (QuadraticMap.polar Q z y) : ℂ) ∂Measure.pi (fun _ : ι ↦ ψ.selfDualMeasure)
          ∂Measure.pi fun _ : ι ↦ ψ.selfDualMeasure).re := by
  set μ := Measure.pi fun _ : ι ↦ ψ.selfDualMeasure
  set S : Set (ι → K) := (L : Set (ι → K))
  set f : (ι → K) → ℂ := fun x ↦ (ψ (Q x) : ℂ)
  set G := ∫ x in S, f x ∂μ
  have hfc : Continuous f := continuous_subtypeVal.comp (hψ.comp (QuadraticMap.continuous Q))
  have hpc : Continuous fun p : (ι → K) × (ι → K) ↦ (ψ (QuadraticMap.polar Q p.2 p.1) : ℂ) := by
    refine continuous_subtypeVal.comp (hψ.comp ?_)
    simp only [QuadraticMap.polar]
    fun_prop
  have : IsFiniteMeasure (μ.restrict S) := ⟨by simpa using hLfin.lt_top⟩
  have hint : Integrable (uncurry fun y z ↦ f z * ψ (QuadraticMap.polar Q z y))
      ((μ.restrict S).prod (μ.restrict S)) := by
    refine Integrable.of_bound (C := 1)
      ((hfc.comp continuous_snd).mul hpc).aestronglyMeasurable (Eventually.of_forall fun p ↦ ?_)
    simp [f, Function.uncurry]
  calc Complex.normSq G = (conj G * G).re := by
        rw [mul_comm, Complex.mul_conj, Complex.ofReal_re]
    _ = (∫ y in S, conj (f y) * G ∂μ).re := by rw [← integral_conj, integral_mul_const]
    _ = (∫ y in S, ∫ z in S, f z * ψ (QuadraticMap.polar Q z y) ∂μ ∂μ).re := by
        congr 1
        refine setIntegral_congr_fun hL fun y hy ↦ ?_
        rw [show G = _ from (setIntegral_add_left_of_mem hL f hy).symm, ← integral_const_mul]
        congr 1 with z
        have hy1 : conj (f y) * f y = 1 := by
          rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
          simp [f]
        simp only [f, QuadraticMap.char_apply_add, QuadraticMap.polar_comm Q y z]
        linear_combination (f z * ψ (QuadraticMap.polar Q z y)) * hy1
    _ = _ := by
        rw [integral_integral_swap hint]
        simp_rw [integral_const_mul]
        simp only [f, S, μ]

/-- **The squared Gauss integral over a large subgroup.** Let `L` be a measurable subgroup of `K^ι`
of finite measure whose annihilator `L^⊥` for `ψ ∘ B_Q` lies in `L`, with `ψ ∘ Q` trivial on
`L^⊥`. Then `|∫_L ψ (Q x) dx|² = vol L · vol L^⊥`. -/
private theorem normSq_setIntegral_char_eq (hψ : Continuous ψ) {L : AddSubgroup (ι → K)}
    (hL : MeasurableSet (L : Set (ι → K)))
    (hLfin : Measure.pi (fun _ : ι ↦ ψ.selfDualMeasure) L ≠ ∞)
    (hann : L.characterAnnihilator ψ (QuadraticMap.polarBilin Q) ≤ L)
    (hQ : ∀ z ∈ L.characterAnnihilator ψ (QuadraticMap.polarBilin Q), ψ (Q z) = 1) :
    Complex.normSq (∫ x in (L : Set (ι → K)), (ψ (Q x) : ℂ)
        ∂Measure.pi fun _ : ι ↦ ψ.selfDualMeasure) =
      (Measure.pi (fun _ : ι ↦ ψ.selfDualMeasure)).real L *
        (Measure.pi (fun _ : ι ↦ ψ.selfDualMeasure)).real
          (L.characterAnnihilator ψ (QuadraticMap.polarBilin Q)) := by
  set μ := Measure.pi fun _ : ι ↦ ψ.selfDualMeasure
  set S : Set (ι → K) := (L : Set (ι → K))
  set N := L.characterAnnihilator ψ (QuadraticMap.polarBilin Q)
  have hNm : MeasurableSet (N : Set (ι → K)) := (L.isClosed_characterAnnihilator fun u _ ↦
    hψ.comp (IsModuleTopology.continuous_of_linearMap (R := K) (QuadraticMap.polarBilin Q u))
    ).measurableSet
  rw [normSq_setIntegral_char_eq_setIntegral hψ hL hLfin]
  simp_rw [QuadraticMap.setIntegral_char_polar_eq_indicator ψ Q _ hL]
  calc (∫ z in S, (ψ (Q z) : ℂ) * (N : Set (ι → K)).indicator
          (fun _ ↦ ((μ.real S : ℝ) : ℂ)) z ∂μ).re =
        (∫ _ in (N : Set (ι → K)), ((μ.real S : ℝ) : ℂ) ∂μ).re := by
        congr 1
        rw [← integral_indicator hL, ← integral_indicator hNm]
        congr 1 with z
        by_cases hz : z ∈ (N : Set (ι → K))
        · rw [indicator_of_mem (hann hz), indicator_of_mem hz, hQ z hz, Circle.coe_one, one_mul]
        · rw [indicator_of_notMem hz]
          by_cases hzS : z ∈ S
          · rw [indicator_of_mem hzS, indicator_of_notMem hz, mul_zero]
          · rw [indicator_of_notMem hzS]
    _ = μ.real S * μ.real N := by
        rw [setIntegral_const, Complex.real_smul, ← Complex.ofReal_mul, Complex.ofReal_re,
          mul_comm]

variable [DecidableEq ι]

/-- **The squared Gauss integrals.** For a continuous nontrivial `ψ` and a quadratic form with
nondegenerate polar form `B_Q`, `|∫_{(P ^ m)^ι} ψ (Q x) dx|² = |det B_Q|⁻¹` for all small enough
`m`. -/
theorem exists_normSq_quadraticGaussIntegral_eq (hψ : Continuous ψ) (h1 : ψ ≠ 1)
    (hQ : (QuadraticMap.polarBilin Q).Nondegenerate) :
    ∃ m₀ : ℤ, ∀ m ≤ m₀, Complex.normSq (ψ.quadraticGaussIntegral Q m) =
      ((normalizedAbsoluteValue K
        (LinearMap.BilinForm.toMatrix' (QuadraticMap.polarBilin Q)).det : ℝ))⁻¹ := by
  set A := LinearMap.BilinForm.toMatrix' (QuadraticMap.polarBilin Q)
  set ν := ψ.conductorExponent
  set μ := Measure.pi fun _ : ι ↦ ψ.selfDualMeasure
  have hA : A.det ≠ 0 := (LinearMap.BilinForm.Nondegenerate.toMatrix' hQ).det_ne_zero
  -- `ψ ∘ Q` is trivial on a small box `(P ^ k)^ι`.
  obtain ⟨k, -, hk⟩ := (hasBasis_nhds_zero_valuationBox K ι).mem_iff.mp
    ((QuadraticMap.continuous Q).continuousAt.preimage_mem_nhds
      (by rw [QuadraticMap.map_zero]; exact setOf_eq_one_mem_nhds_zero hψ) :
      Q ⁻¹' {a | ψ a = 1} ∈ 𝓝 (0 : ι → K))
  -- `A⁻¹` carries a small box `(P ^ n)^ι` into `(P ^ k)^ι`.
  obtain ⟨n, -, hn⟩ := (hasBasis_nhds_zero_valuationBox K ι).mem_iff.mp
    (((continuous_const (y := A⁻¹)).matrix_mulVec continuous_id).continuousAt.preimage_mem_nhds
      (by simpa using (hasBasis_nhds_zero_valuationBox K ι).mem_of_mem (i := k) trivial) :
      (fun y ↦ A⁻¹ *ᵥ y) ⁻¹' (valuationBox K ι k : Set (ι → K)) ∈ 𝓝 (0 : ι → K))
  refine ⟨min k (-ν - n), fun m hm ↦ ?_⟩
  set L := valuationBox K ι m
  have hN : ∀ z ∈ L.characterAnnihilator ψ (QuadraticMap.polarBilin Q),
      z ∈ valuationBox K ι k := fun z hz ↦ by
    have hz' : A *ᵥ z ∈ valuationBox K ι n := by
      have hz' := (coe_characterAnnihilator_valuationBox hψ h1
        (B := QuadraticMap.polarBilin Q) m).subset hz
      simp only [mem_preimage, Matrix.toLin'_apply, SetLike.mem_coe] at hz'
      have := min_le_right k (-ν - n)
      exact valuationBox_anti (show n ≤ -ν - m by omega) hz'
    simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hA)] using hn hz'
  have hNL : L.characterAnnihilator ψ (QuadraticMap.polarBilin Q) ≤ L := fun z hz ↦
    valuationBox_anti (le_trans hm (min_le_left _ _)) (hN z hz)
  have hLfin : μ L ≠ ∞ := (isCompact_valuationBox m).measure_ne_top
  have h := normSq_setIntegral_char_eq hψ (isOpen_valuationBox m).measurableSet hLfin hNL
    fun z hz ↦ hk (hN z hz)
  -- The volumes of `L` and `L^⊥`.
  have hvol : μ L * μ (L.characterAnnihilator ψ (QuadraticMap.polarBilin Q)) =
      ((normalizedAbsoluteValue K A.det : ℝ≥0) : ℝ≥0∞)⁻¹ := by
    rw [coe_characterAnnihilator_valuationBox hψ h1 (B := QuadraticMap.polarBilin Q) m,
      addHaar_preimage_linearMap_of_isNonarchimedeanLocalField μ
        (by rwa [LinearMap.det_toLin']), LinearMap.det_toLin', mul_left_comm,
      pi_selfDualMeasure_valuationBox, pi_selfDualMeasure_valuationBox, ← mul_pow,
      selfDualMeasure_mul_selfDualMeasure, one_pow, mul_one]
  rw [quadraticGaussIntegral_def, ← coe_valuationBox, h, measureReal_def, measureReal_def,
    ← ENNReal.toReal_mul, hvol, ENNReal.toReal_inv, ENNReal.coe_toReal]
  norm_cast

/-- **The Weil index has absolute value one.** For a continuous nontrivial `ψ` and a quadratic
form `Q` on `K^ι` with nondegenerate polar form, `|γ_ψ(Q)| = 1`. -/
theorem norm_weilIndex (hψ : Continuous ψ) (h1 : ψ ≠ 1)
    (hQ : (QuadraticMap.polarBilin Q).Nondegenerate) : ‖ψ.weilIndex Q‖ = 1 := by
  set d := (normalizedAbsoluteValue K
    (LinearMap.BilinForm.toMatrix' (QuadraticMap.polarBilin Q)).det : ℝ)
  have hd : 0 < d := NNRat.cast_pos.mpr
    ((normalizedAbsoluteValue K).pos (LinearMap.BilinForm.Nondegenerate.toMatrix' hQ).det_ne_zero)
  obtain ⟨m₀, hm₀⟩ := exists_weilIndex_eq hψ h1 hQ
  obtain ⟨m₁, hm₁⟩ := exists_normSq_quadraticGaussIntegral_eq hψ h1 hQ
  have hγ := hm₀ (min m₀ m₁) (min_le_left _ _)
  have hG := hm₁ (min m₀ m₁) (min_le_right _ _)
  rw [← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero, ← Complex.normSq_eq_norm_sq, hγ,
    Complex.normSq_mul, hG, Complex.normSq_ofReal, Real.mul_self_sqrt hd.le,
    mul_inv_cancel₀ hd.ne']

end AddChar
