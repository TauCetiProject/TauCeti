/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.TypeCotype.Basic
public import TauCeti.Probability.RandomSums.CoefficientLaw
public import TauCeti.Probability.Distributions.Rademacher.Basic
public import TauCeti.Probability.Distributions.Steinhaus.PhaseLaw
import TauCeti.Analysis.Normed.Module.TypeCotype.FiniteTest
import TauCeti.Analysis.Normed.Module.TypeCotype.NearExtremizer
import TauCeti.Analysis.Normed.Module.TypeCotype.PiLp
import TauCeti.Analysis.Normed.Module.TypeCotype.Transport
import TauCeti.Analysis.SpecialFunctions.Pow.NNReal
import TauCeti.Data.ENNReal.Inv

/-!
# The Maurey–Pisier theorem

Fix a distortion `D > 1`. A normed space `E` has nontrivial type exactly when it does not contain
the spaces `ℓ¹_n` uniformly, that is, when for some `n` there is no bounded linear map
`T : ℓ¹_n → E` and scale `b > 0` with `b ‖a‖ ≤ ‖T a‖ ≤ D b ‖a‖` for all `a`. It has finite
cotype exactly when it does not contain the spaces `ℓ∞_n` uniformly in the same sense. Here
nontrivial type means a finite type constant `TauCeti.TypeCotype.tau E ν p p` at some
`1 < p ≤ 2`, finite cotype means a finite cotype constant `TauCeti.TypeCotype.cot E ν q q` at some
finite `q ≥ 2`, and `ν` is the unit law: real signs on real spaces, uniform phases on complex
spaces. In particular neither property depends on `D`.

Uniform copies of `ℓʳ_n` rule out type above `r` and cotype below `r`. The unit vectors of
`ℓʳ_n` give `‖ξ‖ᵣ n ^ (1/r - 1/p) ≤ τ(p, ℓʳ_n)` and `n ^ (1/q - 1/r) / ‖ξ‖ᵣ ≤ c(q, ℓʳ_n)`, and an
embedding of distortion `D` transports these bounds to `E` at the cost `D`. This holds for any
probability law over any normed field whose `r`-th moment is nonzero, respectively finite.

Conversely, if `ℓ¹_n` does not embed with distortion `D`, then it does not embed with distortion
`1 + ε` for `ε = min (D - 1) 1`. The near-extremizer estimates
(`TauCeti.TypeCotype.exists_continuousLinearMap_l1_of_lt_typeAt` and its cotype counterpart)
then show that the type-two constant at length `n` is strictly below `√n`. The finite tests of
`TypeCotype/FiniteTest.lean` turn this strict gain into nontrivial type, and the same argument
gives finite cotype.

## Main results

* `TauCeti.TypeCotype.tau_eq_top_of_forall_exists_continuousLinearMap_piLp` and
  `TauCeti.TypeCotype.cot_eq_top_of_forall_exists_continuousLinearMap_piLp`: uniform copies of
  `ℓʳ_n` make the type constants above `r` and the cotype constants below `r` infinite.
* `TauCeti.TypeCotype.typeAt_lt_sqrt_of_not_exists_continuousLinearMap_piLp_one` and
  `TauCeti.TypeCotype.cotypeAt_lt_sqrt_of_not_exists_continuousLinearMap_piLp_top`: a missing
  copy of `ℓ¹_n`, respectively `ℓ∞_n`, gives a strict gain at length `n` for every unit law.
* The Maurey–Pisier theorem for real spaces,
  `exists_tau_rademacherMeasure_lt_top_iff_not_forall_exists_continuousLinearMap_piLp_one` and
  `exists_cot_rademacherMeasure_lt_top_iff_not_forall_exists_continuousLinearMap_piLp_top`, and
  for complex spaces,
  `exists_tau_phaseLaw_lt_top_iff_not_forall_exists_continuousLinearMap_piLp_one` and
  `exists_cot_phaseLaw_lt_top_iff_not_forall_exists_continuousLinearMap_piLp_top`, all in the
  namespace `TauCeti.TypeCotype`.

## References

* B. Maurey and G. Pisier, *Séries de variables aléatoires vectorielles indépendantes et
  propriétés géométriques des espaces de Banach*, Studia Math. 58 (1976), 45–90.
* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, Theorem 7.3.8 and Lemmas 7.3.21–7.3.22, pp. 96–97, 103–108.
-/

public section

open MeasureTheory MeasureTheory.Measure TauCeti.Probability
open scoped ENNReal NNReal

namespace TauCeti.TypeCotype

section Blocks

variable {𝕜 E : Type*} [NormedField 𝕜] [MeasurableSpace 𝕜] [OpensMeasurableSpace 𝕜]
  [SecondCountableTopology 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {ν : Measure 𝕜} [IsProbabilityMeasure ν] {p q r s : ℝ≥0∞} [Fact (1 ≤ r)]

omit [MeasurableSpace 𝕜] [OpensMeasurableSpace 𝕜] [SecondCountableTopology 𝕜] [Fact (1 ≤ r)] in
/-- The unit vectors of `ℓʳ_n` span `ℓʳ_n` isometrically. -/
private theorem norm_sum_smul_basisFun (n : ℕ) (c : Fin n → 𝕜) :
    ‖∑ i, c i • PiLp.basisFun r 𝕜 (Fin n) i‖ = ‖WithLp.toLp r c‖ := by
  rw [show ∑ i, c i • PiLp.basisFun r 𝕜 (Fin n) i = WithLp.toLp r c by
    simpa using (PiLp.basisFun r 𝕜 (Fin n)).sum_repr (WithLp.toLp r c)]

/-- **Uniform `ℓʳ` blocks rule out type above `r`.** If every `ℓʳ_n` embeds into `E` with a
common distortion `D`, then the type constant of `E` is infinite at every sequence exponent
`p > r` and every moment `s ≥ r`, for any coefficient law with nonzero `r`-th moment. -/
theorem tau_eq_top_of_forall_exists_continuousLinearMap_piLp (hν : eLpNorm id r ν ≠ 0)
    (hrp : r < p) (hrs : r ≤ s) {D : ℝ}
    (h : ∀ n : ℕ, ∃ (T : PiLp r (fun _ : Fin n ↦ 𝕜) →L[𝕜] E) (b : ℝ), 0 < b ∧
      ∀ a, b * ‖a‖ ≤ ‖T a‖ ∧ ‖T a‖ ≤ D * b * ‖a‖) :
    tau E ν p s = ∞ := by
  have : Fact (1 ≤ p) := ⟨(Fact.out : 1 ≤ r).trans hrp.le⟩
  have hc : 0 < r.toReal⁻¹ - p.toReal⁻¹ :=
    sub_pos.mpr (ENNReal.toReal_inv_lt_toReal_inv (zero_lt_one.trans_le Fact.out).ne' hrp)
  have hD := ENNReal.eq_top_of_forall_mul_natCast_rpow_le hc hν
    (T := (D.toNNReal : ℝ≥0∞) * tau E ν p s) fun n hn ↦ by
      obtain ⟨T, b, hb, hT⟩ := h n
      exact ((eLpNorm_mul_rpow_le_typeAt_of_norm_sum_smul_eq (norm_sum_smul_basisFun n) hn
        hrs).trans (typeAt_le_tau n)).trans ((T : _ →ₗ[𝕜] E).tau_le_of_distortion
          (b := ⟨b, hb.le⟩) hb (fun a ↦ (hT a).1) fun a ↦ (hT a).2.trans
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal D)
              hb.le) (norm_nonneg a)))
  exact ((ENNReal.mul_eq_top.mp hD).resolve_right fun h ↦ ENNReal.coe_ne_top h.1).2

/-- **Uniform `ℓʳ` blocks rule out cotype below `r`.** If every `ℓʳ_n` embeds into `E` with a
common distortion `D`, then the cotype constant of `E` is infinite at every sequence exponent
`1 ≤ q < r` and every moment `s ≤ r`, for any coefficient law with finite `r`-th moment. -/
theorem cot_eq_top_of_forall_exists_continuousLinearMap_piLp [Fact (1 ≤ q)]
    (hν : eLpNorm id r ν ≠ ∞) (hqr : q < r) (hsr : s ≤ r) {D : ℝ}
    (h : ∀ n : ℕ, ∃ (T : PiLp r (fun _ : Fin n ↦ 𝕜) →L[𝕜] E) (b : ℝ), 0 < b ∧
      ∀ a, b * ‖a‖ ≤ ‖T a‖ ∧ ‖T a‖ ≤ D * b * ‖a‖) :
    cot E ν q s = ∞ := by
  have hc : 0 < q.toReal⁻¹ - r.toReal⁻¹ :=
    sub_pos.mpr (ENNReal.toReal_inv_lt_toReal_inv (zero_lt_one.trans_le Fact.out).ne' hqr)
  have hD := ENNReal.eq_top_of_forall_mul_natCast_rpow_le hc (ENNReal.inv_ne_zero.mpr hν)
    (T := (D.toNNReal : ℝ≥0∞) * cot E ν q s) fun n hn ↦ by
      obtain ⟨T, b, hb, hT⟩ := h n
      rw [mul_comm]
      exact ((rpow_mul_inv_eLpNorm_le_cotypeAt_of_norm_sum_smul_eq (norm_sum_smul_basisFun n)
        hn hsr).trans (cotypeAt_le_cot n)).trans ((T : _ →ₗ[𝕜] E).cot_le_of_distortion
          (b := ⟨b, hb.le⟩) hb (fun a ↦ (hT a).1) fun a ↦ (hT a).2.trans
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal D)
              hb.le) (norm_nonneg a)))
  exact ((ENNReal.mul_eq_top.mp hD).resolve_right fun h ↦ ENNReal.coe_ne_top h.1).2

end Blocks

section MissingBlocks

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [MeasurableSpace 𝕜] [BorelSpace 𝕜] {ν : Measure 𝕜} [IsProbabilityMeasure ν] {n : ℕ} {D : ℝ}

/-- The distortion `1 + min (D - 1) 1` used to invoke the near-extremizer estimates lies in
`(1, 2]` and is at most `D`. -/
private theorem one_add_min_le (hD : 1 < D) :
    0 < min (D - 1) 1 ∧ min (D - 1) 1 ≤ 1 ∧ 1 + min (D - 1) 1 ≤ D :=
  ⟨lt_min (by linarith) one_pos, min_le_right _ _, by linarith [min_le_left (D - 1) 1]⟩

omit [MeasurableSpace 𝕜] [BorelSpace 𝕜] in
/-- The zero-dimensional block `ℓʳ_0` embeds into every space with every distortion, so a
missing block has positive length. -/
private theorem pos_of_not_exists_continuousLinearMap {r : ℝ≥0∞} [Fact (1 ≤ r)]
    (h : ¬ ∃ (T : PiLp r (fun _ : Fin n ↦ 𝕜) →L[𝕜] E) (b : ℝ), 0 < b ∧
      ∀ a, b * ‖a‖ ≤ ‖T a‖ ∧ ‖T a‖ ≤ D * b * ‖a‖) : (0 : ℝ) < n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine absurd ⟨0, 1, one_pos, fun a ↦ ?_⟩ h
    rw [Subsingleton.elim a 0]
    simp
  · exact_mod_cast hn

/-- **A missing `ℓ¹_n` block gives a strict type gain at length `n`.** If `ℓ¹_n` does not
embed into `E` with distortion `D > 1`, then the type constant of `E` for a unit law at
sequence exponent and moment two and length `n` is strictly smaller than `√n`. -/
theorem typeAt_lt_sqrt_of_not_exists_continuousLinearMap_piLp_one (hν : IsUnitLaw ν)
    (hD : 1 < D)
    (h : ¬ ∃ (T : PiLp 1 (fun _ : Fin n ↦ 𝕜) →L[𝕜] E) (b : ℝ), 0 < b ∧
      ∀ a, b * ‖a‖ ≤ ‖T a‖ ∧ ‖T a‖ ≤ D * b * ‖a‖) :
    typeAt E ν 2 2 n < ENNReal.ofReal √n := by
  obtain ⟨hε, hε1, hεD⟩ := one_add_min_le hD
  have hn := pos_of_not_exists_continuousLinearMap h
  set ε := min (D - 1) 1
  set δ := (ε / (20 * n)) ^ (n + 1)
  have hδ : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 := pow_le_one₀ (by positivity) ((div_le_one (by positivity)).mpr
    (by nlinarith [show (1 : ℝ) ≤ n by exact_mod_cast hn]))
  by_contra hle
  obtain ⟨T, b, hb, hT⟩ := exists_continuousLinearMap_l1_of_lt_typeAt hν hε hε1 le_rfl
    (((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr
      (Real.sqrt_lt_sqrt (by nlinarith) (by nlinarith))).trans_le (not_lt.mp hle))
  exact h ⟨T, b, hb, fun a ↦ ⟨(hT a).1, (hT a).2.trans (by gcongr)⟩⟩

/-- **A missing `ℓ∞_n` block gives a strict cotype gain at length `n`.** If `ℓ∞_n` does not
embed into `E` with distortion `D > 1`, then the cotype constant of `E` for a unit law at
sequence exponent and moment two and length `n` is strictly smaller than `√n`. -/
theorem cotypeAt_lt_sqrt_of_not_exists_continuousLinearMap_piLp_top (hν : IsUnitLaw ν)
    (hD : 1 < D)
    (h : ¬ ∃ (T : PiLp ∞ (fun _ : Fin n ↦ 𝕜) →L[𝕜] E) (b : ℝ), 0 < b ∧
      ∀ a, b * ‖a‖ ≤ ‖T a‖ ∧ ‖T a‖ ≤ D * b * ‖a‖) :
    cotypeAt E ν 2 2 n < ENNReal.ofReal √n := by
  obtain ⟨hε, hε1, hεD⟩ := one_add_min_le hD
  have hn := pos_of_not_exists_continuousLinearMap h
  set ε := min (D - 1) 1
  set δ := (ε / (20 * n)) ^ (2 * (n + 1))
  have hδ : 0 < δ := by positivity
  by_contra hle
  obtain ⟨T, b, hb, hT⟩ := exists_continuousLinearMap_pi_of_lt_cotypeAt hν hε hε1 hδ.le le_rfl
    (((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr
      (Real.sqrt_lt_sqrt (by positivity)
        (div_lt_self hn (by linarith)))).trans_le (not_lt.mp hle))
  let J := (PiLp.equivₗᵢ (𝕜 := 𝕜) (β := fun _ : Fin n ↦ 𝕜)).toLinearIsometry
  refine h ⟨T.comp J.toContinuousLinearMap, b, hb, fun a ↦ ?_⟩
  rw [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap, ← J.norm_map a]
  exact ⟨(hT _).1, (hT _).2.trans (by gcongr)⟩

end MissingBlocks

section Real

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {D : ℝ}

/-- **The Maurey–Pisier theorem for type, real signs.** For every distortion `D > 1`, a real
normed space has finite real-sign type constant at some exponent `1 < p ≤ 2` exactly when not
every `ℓ¹_n` embeds into it with distortion `D`. -/
theorem exists_tau_rademacherMeasure_lt_top_iff_not_forall_exists_continuousLinearMap_piLp_one
    (hD : 1 < D) :
    (∃ p : ℝ≥0∞, 1 < p ∧ p ≤ 2 ∧ tau E rademacherMeasure p p < ∞) ↔
      ¬ ∀ n : ℕ, ∃ (T : PiLp 1 (fun _ : Fin n ↦ ℝ) →L[ℝ] E) (b : ℝ), 0 < b ∧
        ∀ a, b * ‖a‖ ≤ ‖T a‖ ∧ ‖T a‖ ≤ D * b * ‖a‖ := by
  refine ⟨fun ⟨p, hp, _, hτ⟩ h ↦ hτ.ne (tau_eq_top_of_forall_exists_continuousLinearMap_piLp
    (by simp [isUnitLaw_rademacherMeasure.eLpNorm_id one_ne_zero]) hp hp.le h), fun h ↦ ?_⟩
  obtain ⟨n, hn⟩ := not_forall.mp h
  have hlt :=
    typeAt_lt_sqrt_of_not_exists_continuousLinearMap_piLp_one isUnitLaw_rademacherMeasure hD hn
  exact exists_tau_rademacherMeasure_lt_top_iff_exists_typeAt_lt_sqrt.mpr
    ⟨n, Nat.cast_pos.mp (pos_of_not_exists_continuousLinearMap hn), hlt⟩

/-- **The Maurey–Pisier theorem for cotype, real signs.** For every distortion `D > 1`, a real
normed space has finite real-sign cotype constant at some finite exponent `q ≥ 2` exactly when
not every `ℓ∞_n` embeds into it with distortion `D`. -/
theorem exists_cot_rademacherMeasure_lt_top_iff_not_forall_exists_continuousLinearMap_piLp_top
    (hD : 1 < D) :
    (∃ q : ℝ≥0∞, 2 ≤ q ∧ q < ∞ ∧ cot E rademacherMeasure q q < ∞) ↔
      ¬ ∀ n : ℕ, ∃ (T : PiLp ∞ (fun _ : Fin n ↦ ℝ) →L[ℝ] E) (b : ℝ), 0 < b ∧
        ∀ a, b * ‖a‖ ≤ ‖T a‖ ∧ ‖T a‖ ≤ D * b * ‖a‖ := by
  refine ⟨fun ⟨q, hq, hq', hc⟩ h ↦ ?_, fun h ↦ ?_⟩
  · have : Fact (1 ≤ q) := ⟨one_le_two.trans hq⟩
    exact hc.ne (cot_eq_top_of_forall_exists_continuousLinearMap_piLp
      isUnitLaw_rademacherMeasure.memLp_id_top.eLpNorm_ne_top hq' le_top h)
  obtain ⟨n, hn⟩ := not_forall.mp h
  have hlt :=
    cotypeAt_lt_sqrt_of_not_exists_continuousLinearMap_piLp_top isUnitLaw_rademacherMeasure hD hn
  exact exists_cot_rademacherMeasure_lt_top_iff_exists_cotypeAt_lt_sqrt.mpr
    ⟨n, Nat.cast_pos.mp (pos_of_not_exists_continuousLinearMap hn), hlt⟩

end Real

section Complex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {D : ℝ}

/-- **The Maurey–Pisier theorem for type, complex phases.** For every distortion `D > 1`, a
complex normed space has finite phase type constant at some exponent `1 < p ≤ 2` exactly when
not every complex `ℓ¹_n` embeds into it complex-linearly with distortion `D`. -/
theorem exists_tau_phaseLaw_lt_top_iff_not_forall_exists_continuousLinearMap_piLp_one
    (hD : 1 < D) :
    (∃ p : ℝ≥0∞, 1 < p ∧ p ≤ 2 ∧ tau E phaseLaw p p < ∞) ↔
      ¬ ∀ n : ℕ, ∃ (T : PiLp 1 (fun _ : Fin n ↦ ℂ) →L[ℂ] E) (b : ℝ), 0 < b ∧
        ∀ a, b * ‖a‖ ≤ ‖T a‖ ∧ ‖T a‖ ≤ D * b * ‖a‖ := by
  refine ⟨fun ⟨p, hp, _, hτ⟩ h ↦ hτ.ne (tau_eq_top_of_forall_exists_continuousLinearMap_piLp
    (by simp [isUnitLaw_phaseLaw.eLpNorm_id one_ne_zero]) hp hp.le h), fun h ↦ ?_⟩
  obtain ⟨n, hn⟩ := not_forall.mp h
  have hlt := typeAt_lt_sqrt_of_not_exists_continuousLinearMap_piLp_one isUnitLaw_phaseLaw hD hn
  exact exists_tau_phaseLaw_lt_top_iff_exists_typeAt_lt_sqrt.mpr
    ⟨n, Nat.cast_pos.mp (pos_of_not_exists_continuousLinearMap hn), hlt⟩

/-- **The Maurey–Pisier theorem for cotype, complex phases.** For every distortion `D > 1`, a
complex normed space has finite phase cotype constant at some finite exponent `q ≥ 2` exactly
when not every complex `ℓ∞_n` embeds into it complex-linearly with distortion `D`. -/
theorem exists_cot_phaseLaw_lt_top_iff_not_forall_exists_continuousLinearMap_piLp_top
    (hD : 1 < D) :
    (∃ q : ℝ≥0∞, 2 ≤ q ∧ q < ∞ ∧ cot E phaseLaw q q < ∞) ↔
      ¬ ∀ n : ℕ, ∃ (T : PiLp ∞ (fun _ : Fin n ↦ ℂ) →L[ℂ] E) (b : ℝ), 0 < b ∧
        ∀ a, b * ‖a‖ ≤ ‖T a‖ ∧ ‖T a‖ ≤ D * b * ‖a‖ := by
  refine ⟨fun ⟨q, hq, hq', hc⟩ h ↦ ?_, fun h ↦ ?_⟩
  · have : Fact (1 ≤ q) := ⟨one_le_two.trans hq⟩
    exact hc.ne (cot_eq_top_of_forall_exists_continuousLinearMap_piLp
      isUnitLaw_phaseLaw.memLp_id_top.eLpNorm_ne_top hq' le_top h)
  obtain ⟨n, hn⟩ := not_forall.mp h
  have hlt :=
    cotypeAt_lt_sqrt_of_not_exists_continuousLinearMap_piLp_top isUnitLaw_phaseLaw hD hn
  exact exists_cot_phaseLaw_lt_top_iff_exists_cotypeAt_lt_sqrt.mpr
    ⟨n, Nat.cast_pos.mp (pos_of_not_exists_continuousLinearMap hn), hlt⟩

end Complex

end TauCeti.TypeCotype
