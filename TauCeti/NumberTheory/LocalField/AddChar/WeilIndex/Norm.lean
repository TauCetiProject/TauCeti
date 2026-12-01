/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LocalField.AddChar.WeilIndex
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
lies in `L` and `ψ ∘ Q` is trivial on `L^⊥` (`AddChar.normSq_quadraticGaussIntegral`).

The annihilator `L^⊥` is the preimage of the box `(P ^ (-ν(ψ) - m))^ι` under `A`
(`AddChar.coe_characterAnnihilator_valuationBox`), whose volume is `|det A|⁻¹` times that of the
box, and the boxes `(P ^ m)^ι` and `(P ^ (-ν(ψ) - m))^ι` have reciprocal volumes. Hence
`|G|² = |det A|⁻¹`, and the Weil index `γ_ψ(Q) = |det A|^{1/2} G` has absolute value one
(`AddChar.norm_weilIndex`).

## Main results

* `AddChar.normSq_quadraticGaussIntegral`: `|G_m|² = |det B_Q|⁻¹` for all small enough `m`.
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
/-- **The annihilator of a coordinate box.** For a continuous nontrivial `ψ`, the annihilator of
`(P ^ m)^ι` for the character pairing `ψ (B_Q (u, w))` is the preimage of `(P ^ (-ν(ψ) - m))^ι`
under the Gram matrix of `B_Q`. -/
theorem coe_characterAnnihilator_valuationBox [DecidableEq ι] (hψ : Continuous ψ) (h1 : ψ ≠ 1)
    (m : ℤ) :
    ((valuationBox K ι m).characterAnnihilator ψ (QuadraticMap.polarBilin Q) : Set (ι → K)) =
      Matrix.toLin' (LinearMap.BilinForm.toMatrix' (QuadraticMap.polarBilin Q)) ⁻¹'
        (valuationBox K ι (-ψ.conductorExponent - m) : Set (ι → K)) := by
  classical
  set A := LinearMap.BilinForm.toMatrix' (QuadraticMap.polarBilin Q)
  have hpolar : ∀ u w, QuadraticMap.polarBilin Q u w = u ⬝ᵥ A *ᵥ w := fun u w ↦ by
    rw [← Matrix.toBilin'_apply', Matrix.toBilin'_toMatrix']
  ext w
  simp only [SetLike.mem_coe, AddSubgroup.mem_characterAnnihilator, mem_preimage,
    Matrix.toLin'_apply, mem_valuationBox, hpolar]
  exact forall_dotProduct_eq_one_iff_forall_valuation_le (setOf_eq_one_mem_nhds_zero hψ) h1 m _

omit [Fintype ι] [MeasurableSpace K] [BorelSpace K] in
/-- For a continuous `ψ`, the annihilator of any subgroup for `ψ ∘ B_Q` is closed. -/
private theorem isClosed_characterAnnihilator [Finite ι] (hψ : Continuous ψ)
    (L : AddSubgroup (ι → K)) :
    IsClosed (L.characterAnnihilator ψ (QuadraticMap.polarBilin Q) : Set (ι → K)) := by
  rw [AddSubgroup.coe_characterAnnihilator]
  simp only [ofPred_forall]
  refine isClosed_iInter fun u ↦ isClosed_iInter fun _ ↦ isClosed_eq ?_ continuous_const
  exact hψ.comp (IsModuleTopology.continuous_of_linearMap (R := K) (QuadraticMap.polarBilin Q u))

omit [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] [Fintype ι]
  [BorelSpace K] in
/-- Translating by an element `y` of a subgroup `L` does not change an integral over `L` for a
left-invariant measure. -/
private theorem setIntegral_add_left_of_mem [MeasurableAdd (ι → K)] {μ : Measure (ι → K)}
    [μ.IsAddLeftInvariant] {L : AddSubgroup (ι → K)} (hL : MeasurableSet (L : Set (ι → K)))
    (g : (ι → K) → ℂ) {y : ι → K} (hy : y ∈ L) :
    ∫ z in (L : Set (ι → K)), g (y + z) ∂μ = ∫ x in (L : Set (ι → K)), g x ∂μ := by
  rw [← integral_indicator hL, ← integral_indicator hL]
  conv_rhs => rw [← integral_add_left_eq_self (μ := μ) _ y]
  congr 1 with z
  have hz : y + z ∈ (L : Set (ι → K)) ↔ z ∈ (L : Set (ι → K)) := L.add_mem_cancel_left hy
  by_cases h : z ∈ (L : Set (ι → K))
  · rw [indicator_of_mem (hz.mpr h), indicator_of_mem h]
  · rw [indicator_of_notMem (fun h' ↦ h (hz.mp h')), indicator_of_notMem h]

omit [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] [Fintype ι]
  [BorelSpace K] in
/-- The character `y ↦ ψ (B_Q (y, z))` integrates over `L` to `vol L` when `z` lies in the
annihilator of `L`, and to zero otherwise. -/
private theorem setIntegral_char_polar_left [MeasurableAdd (ι → K)] {μ : Measure (ι → K)}
    [μ.IsAddRightInvariant] {L : AddSubgroup (ι → K)} (hL : MeasurableSet (L : Set (ι → K)))
    (z : ι → K) :
    ∫ y in (L : Set (ι → K)), (ψ (QuadraticMap.polar Q y z) : ℂ) ∂μ =
      (L.characterAnnihilator ψ (QuadraticMap.polarBilin Q) : Set (ι → K)).indicator
        (fun _ ↦ ((μ.real L : ℝ) : ℂ)) z := by
  by_cases hz : z ∈ (L.characterAnnihilator ψ (QuadraticMap.polarBilin Q) : Set (ι → K))
  · rw [indicator_of_mem hz, setIntegral_congr_fun hL (g := fun _ ↦ (1 : ℂ)) fun y hy ↦ by
      have h := AddSubgroup.mem_characterAnnihilator.mp hz y hy
      rw [QuadraticMap.polarBilin_apply_apply] at h
      simp [h], setIntegral_const, Complex.real_smul, mul_one]
  · rw [indicator_of_notMem hz]
    simp_rw [QuadraticMap.polar_comm Q _ z]
    exact QuadraticMap.setIntegral_char_polar_eq_zero ψ Q μ hL hz

/-- **The squared Gauss integral as a double integral.** For a subgroup `L` of finite measure,
`|∫_L ψ (Q x) dx|² = ∫_L ψ (Q z) ∫_L ψ (B_Q (y, z)) dy dz`. -/
private theorem normSq_setIntegral_char_eq_setIntegral (hψ : Continuous ψ)
    {L : AddSubgroup (ι → K)} (hL : MeasurableSet (L : Set (ι → K)))
    (hLfin : Measure.pi (fun _ : ι ↦ ψ.selfDualMeasure) L ≠ ∞) :
    Complex.normSq (∫ x in (L : Set (ι → K)), (ψ (Q x) : ℂ)
        ∂Measure.pi fun _ : ι ↦ ψ.selfDualMeasure) =
      (∫ z in (L : Set (ι → K)), (ψ (Q z) : ℂ) * ∫ y in (L : Set (ι → K)),
        (ψ (QuadraticMap.polar Q y z) : ℂ) ∂Measure.pi (fun _ : ι ↦ ψ.selfDualMeasure)
          ∂Measure.pi fun _ : ι ↦ ψ.selfDualMeasure).re := by
  set μ := Measure.pi fun _ : ι ↦ ψ.selfDualMeasure
  set S : Set (ι → K) := (L : Set (ι → K))
  set f : (ι → K) → ℂ := fun x ↦ (ψ (Q x) : ℂ)
  set G := ∫ x in S, f x ∂μ
  have hfc : Continuous f := continuous_subtypeVal.comp (hψ.comp (QuadraticMap.continuous Q))
  have hpc : Continuous fun p : (ι → K) × (ι → K) ↦ (ψ (QuadraticMap.polar Q p.1 p.2) : ℂ) := by
    refine continuous_subtypeVal.comp (hψ.comp ?_)
    simp only [QuadraticMap.polar]
    fun_prop
  have : IsFiniteMeasure (μ.restrict S) := ⟨by simpa using hLfin.lt_top⟩
  have hint : Integrable (uncurry fun y z ↦ f z * ψ (QuadraticMap.polar Q y z))
      ((μ.restrict S).prod (μ.restrict S)) := by
    refine Integrable.of_bound (C := 1)
      ((hfc.comp continuous_snd).mul hpc).aestronglyMeasurable (Eventually.of_forall fun p ↦ ?_)
    simp [f, Function.uncurry]
  calc Complex.normSq G = (conj G * G).re := by
        rw [mul_comm, Complex.mul_conj, Complex.ofReal_re]
    _ = (∫ y in S, conj (f y) * G ∂μ).re := by rw [← integral_conj, integral_mul_const]
    _ = (∫ y in S, ∫ z in S, f z * ψ (QuadraticMap.polar Q y z) ∂μ ∂μ).re := by
        congr 1
        refine setIntegral_congr_fun hL fun y hy ↦ ?_
        rw [show G = _ from (setIntegral_add_left_of_mem hL f hy).symm, ← integral_const_mul]
        congr 1 with z
        have hy1 : conj (f y) * f y = 1 := by
          rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
          simp [f]
        simp only [f, QuadraticMap.char_apply_add]
        linear_combination (f z * ψ (QuadraticMap.polar Q y z)) * hy1
    _ = _ := by
        rw [integral_integral_swap hint]
        simp_rw [integral_const_mul]
        rfl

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
  have hNm : MeasurableSet (N : Set (ι → K)) := (isClosed_characterAnnihilator hψ L).measurableSet
  rw [normSq_setIntegral_char_eq_setIntegral hψ hL hLfin]
  simp_rw [setIntegral_char_polar_left hL]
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
theorem normSq_quadraticGaussIntegral (hψ : Continuous ψ) (h1 : ψ ≠ 1)
    (hQ : (QuadraticMap.polarBilin Q).Nondegenerate) :
    ∃ m₀ : ℤ, ∀ m ≤ m₀, Complex.normSq (ψ.quadraticGaussIntegral Q m) =
      ((normalizedAbsoluteValue K
        (LinearMap.BilinForm.toMatrix' (QuadraticMap.polarBilin Q)).det : ℝ))⁻¹ := by
  set A := LinearMap.BilinForm.toMatrix' (QuadraticMap.polarBilin Q)
  set ν := ψ.conductorExponent
  set μ := Measure.pi fun _ : ι ↦ ψ.selfDualMeasure
  have hA : A.det ≠ 0 := by
    rwa [← Matrix.nondegenerate_iff_det_ne_zero, LinearMap.BilinForm.nondegenerate_toMatrix'_iff]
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
      have hz' := (coe_characterAnnihilator_valuationBox hψ h1 m).subset hz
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
    rw [coe_characterAnnihilator_valuationBox hψ h1 m,
      addHaar_preimage_linearMap_of_isNonarchimedeanLocalField μ
        (by rwa [LinearMap.det_toLin']), LinearMap.det_toLin', mul_left_comm,
      pi_selfDualMeasure_valuationBox, pi_selfDualMeasure_valuationBox, ← mul_pow,
      selfDualMeasure_mul_selfDualMeasure, one_pow, mul_one]
  rw [quadraticGaussIntegral_def, ← coe_valuationBox, h, measureReal_def, measureReal_def,
    ← ENNReal.toReal_mul, hvol, ENNReal.toReal_inv, ENNReal.coe_toReal]
  rfl

/-- **The Weil index has absolute value one.** For a continuous nontrivial `ψ` and a quadratic
form `Q` on `K^ι` with nondegenerate polar form, `|γ_ψ(Q)| = 1`. -/
theorem norm_weilIndex (hψ : Continuous ψ) (h1 : ψ ≠ 1)
    (hQ : (QuadraticMap.polarBilin Q).Nondegenerate) : ‖ψ.weilIndex Q‖ = 1 := by
  set d := (normalizedAbsoluteValue K
    (LinearMap.BilinForm.toMatrix' (QuadraticMap.polarBilin Q)).det : ℝ)
  have hd : 0 < d := by
    have hA : (LinearMap.BilinForm.toMatrix' (QuadraticMap.polarBilin Q)).det ≠ 0 := by
      rwa [← Matrix.nondegenerate_iff_det_ne_zero,
        LinearMap.BilinForm.nondegenerate_toMatrix'_iff]
    exact NNRat.cast_pos.mpr ((normalizedAbsoluteValue K).pos hA)
  obtain ⟨m₀, hm₀⟩ := exists_weilIndex_eq hψ h1 hQ
  obtain ⟨m₁, hm₁⟩ := normSq_quadraticGaussIntegral hψ h1 hQ
  have hγ := hm₀ (min m₀ m₁) (min_le_left _ _)
  have hG := hm₁ (min m₀ m₁) (min_le_right _ _)
  rw [← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero, ← Complex.normSq_eq_norm_sq, hγ,
    Complex.normSq_mul, hG, Complex.normSq_ofReal, Real.mul_self_sqrt hd.le,
    mul_inv_cancel₀ hd.ne']

end AddChar
