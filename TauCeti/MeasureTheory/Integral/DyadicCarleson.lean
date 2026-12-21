/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Integral.DyadicMaximalFunction
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import TauCeti.Analysis.SpecialFunctions.Pow.Integral
import TauCeti.MeasureTheory.Integral.Lebesgue.Superlevel

/-!
# Strong type bounds for the dyadic maximal function and dyadic Carleson embedding

On `ℝⁿ = ι → ℝ` with Lebesgue measure, `TauCeti.dyadicMaximalFunction` satisfies the sharp
superlevel inequality

`t * volume {x | t < dyadicMaximalFunction f x} ≤ ∫⁻ x in {t < M_d f}, ‖f x‖ₑ`

whenever `∫⁻ ‖f‖ₑ ^ p < ∞` for some `p ≥ 1`. Applying the superlevel layer-cake theorem
(`TauCeti.lintegral_rpow_le_of_mul_meas_ofReal_lt_le_setLIntegral`) yields Doob's strong type
`(p, p)` bound for every `1 < p < ∞`:

`∫⁻ x, dyadicMaximalFunction f x ^ p ≤ ENNReal.ofReal (p / (p - 1)) ^ p * ∫⁻ x, ‖f x‖ₑ ^ p`,

with constant `4` for `p = 2`.

Combining the Calderón–Zygmund decomposition of superlevel sets with the layer-cake formula gives
the **dyadic Carleson embedding theorem**: if nonnegative weights `a : ℤ × (ι → ℤ) → ℝ≥0∞` satisfy
the dyadic Carleson packing condition

`∑' q : {q // q.1 ≤ k ∧ dyadicCube q.1 q.2 ⊆ dyadicCube k m}, a q ≤ A * volume (dyadicCube k m)`

for every dyadic cube `dyadicCube k m`, then for every `1 < p < ∞` and every `g : (ι → ℝ) → ℝ≥0∞`
that is almost everywhere measurable,

`∑' q, a q * (⨍⁻ x in dyadicCube q.1 q.2, g x) ^ p ≤ (p / (p - 1)) ^ p * A * ∫⁻ x, g x ^ p`.

For `p = 2`, this is the `4 A ‖g‖₂²` dyadic Carleson embedding bound used to control adapted
dyadic averages in the accretive `T(b)` theorem.

## Main declarations

* `TauCeti.setOf_lt_dyadicMaximalFunction_eq_of_lintegral_rpow_ne_top`: superlevel set of
  `dyadicMaximalFunction f` as the union of Calderón–Zygmund cubes for `f ∈ Lᵖ` (`1 ≤ p`).
* `TauCeti.mul_volume_setOf_lt_dyadicMaximalFunction_le`: the sharp weak type `(1, 1)` bound on
  the superlevel set for `f ∈ Lᵖ` (`1 ≤ p`).
* `TauCeti.lintegral_dyadicMaximalFunction_rpow_le`: the strong type `(p, p)` bound for `1 < p`.
* `TauCeti.lintegral_dyadicMaximalFunction_sq_le`: the `p = 2` specialization with constant `4`.
* `TauCeti.tsum_mul_setLAverage_rpow_le`: the dyadic Carleson embedding theorem for `1 < p`.
* `TauCeti.tsum_mul_setLAverage_sq_le`: the `p = 2` specialization with constant `4 * A`.

## References

* E. M. Stein, *Harmonic Analysis: Real-Variable Methods, Orthogonality, and Oscillatory Integrals*,
  Princeton University Press, 1993, Chapter I and Chapter IV.
* A. McIntosh and Y. Meyer, *Algèbres d'opérateurs définis par des intégrales singulières*,
  C. R. Acad. Sci. Paris Sér. I Math. **301** (1985), 395–397.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TauCeti

variable {ι : Type*} [Fintype ι] {F : Type*} [ENorm F]

/-- In positive dimension, if `∫⁻ ‖f‖ₑ ^ p < ∞` for some `p ≥ 1`, the strict superlevel set
`{x | t < dyadicMaximalFunction f x}` at a positive height `t` is the union of the
Calderón–Zygmund cubes of `‖f‖ₑ` at height `t`. -/
theorem setOf_lt_dyadicMaximalFunction_eq_of_lintegral_rpow_ne_top [Nonempty ι]
    {f : (ι → ℝ) → F} {p : ℝ} (hp : 1 ≤ p) (hf : ∫⁻ x, ‖f x‖ₑ ^ p ≠ ∞) {t : ℝ≥0∞} (ht : t ≠ 0) :
    {x | t < dyadicMaximalFunction f x} =
      ⋃ q ∈ calderonZygmundCubes (fun y ↦ ‖f y‖ₑ) t, dyadicCube q.1 q.2 := by
  ext x
  simp only [mem_ofPred_eq, mem_iUnion, lt_dyadicMaximalFunction_iff, exists_prop]
  constructor
  · rintro ⟨k, m, hx, hlt⟩
    obtain ⟨q, hq, _, hsub⟩ := exists_mem_calderonZygmundCubes_of_lt_setLAverage hp hf ht hlt
    exact ⟨q, hq, hsub hx⟩
  · rintro ⟨q, hq, hx⟩
    exact ⟨q.1, q.2, hx, lt_setLAverage_of_mem_calderonZygmundCubes hq⟩

/-- **Weak type `(1, 1)` on the superlevel set.** In positive dimension, if `∫⁻ ‖f‖ₑ ^ p < ∞` for
some `p ≥ 1`, then for every `t > 0`,
`t * volume {t < M_d f} ≤ ∫⁻ x in {t < M_d f}, ‖f x‖ₑ`. -/
theorem mul_volume_setOf_lt_dyadicMaximalFunction_le [Nonempty ι] {f : (ι → ℝ) → F} {p : ℝ}
    (hp : 1 ≤ p) (hf : ∫⁻ x, ‖f x‖ₑ ^ p ≠ ∞) {t : ℝ≥0∞} (ht : t ≠ 0) :
    t * volume {x | t < dyadicMaximalFunction f x} ≤
      ∫⁻ x in {x | t < dyadicMaximalFunction f x}, ‖f x‖ₑ := by
  rw [setOf_lt_dyadicMaximalFunction_eq_of_lintegral_rpow_ne_top hp hf ht]
  exact mul_volume_biUnion_calderonZygmundCubes_le

/-- In positive dimension, if `∫⁻ ‖f‖ₑ ^ p < ∞` for some `p ≥ 1`, then every positive strict
superlevel set of `dyadicMaximalFunction f` has finite Lebesgue measure. -/
theorem volume_setOf_lt_dyadicMaximalFunction_ne_top [Nonempty ι] {f : (ι → ℝ) → F} {p : ℝ}
    (hp : 1 ≤ p) (hf : ∫⁻ x, ‖f x‖ₑ ^ p ≠ ∞) {t : ℝ≥0∞} (ht : t ≠ 0) (ht_top : t ≠ ∞) :
    volume {x | t < dyadicMaximalFunction f x} ≠ ∞ := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hbound : t ^ p * volume {x | t < dyadicMaximalFunction f x} ≤ ∫⁻ x, ‖f x‖ₑ ^ p := by
    rw [setOf_lt_dyadicMaximalFunction_eq_of_lintegral_rpow_ne_top hp hf ht]
    have hcount : (calderonZygmundCubes (fun y ↦ ‖f y‖ₑ) t).Countable := Set.to_countable _
    have hdisj := pairwiseDisjoint_calderonZygmundCubes (g := fun y ↦ ‖f y‖ₑ) (t := t)
    rw [measure_biUnion hcount hdisj (fun q _ ↦ measurableSet_dyadicCube q.1 q.2),
      ← ENNReal.tsum_mul_left]
    calc ∑' q : calderonZygmundCubes (fun y ↦ ‖f y‖ₑ) t, t ^ p * volume (dyadicCube q.val.1 q.val.2)
        ≤ ∑' q : calderonZygmundCubes (fun y ↦ ‖f y‖ₑ) t,
            ∫⁻ x in dyadicCube q.val.1 q.val.2, ‖f x‖ₑ ^ p := by
          refine tsum_le_tsum fun q ↦ ?_
          have hq := lt_setLAverage_of_mem_calderonZygmundCubes q.property
          have hrpow : t ^ p ≤ ⨍⁻ x in dyadicCube q.val.1 q.val.2, ‖f x‖ₑ ^ p ∂volume :=
            (ENNReal.rpow_le_rpow hq.le hp0.le).trans (rpow_laverage_le_laverage_rpow hp)
          rw [setLAverage_eq, ENNReal.le_div_iff_mul_le
            (.inl (volume_dyadicCube_pos _ _).ne') (.inl (volume_dyadicCube_ne_top _ _))] at hrpow
          exact hrpow
      _ = ∫⁻ x in ⋃ q ∈ calderonZygmundCubes (fun y ↦ ‖f y‖ₑ) t,
            dyadicCube q.1 q.2, ‖f x‖ₑ ^ p :=
          (lintegral_biUnion hcount (fun q _ ↦ measurableSet_dyadicCube q.1 q.2) hdisj _).symm
      _ ≤ ∫⁻ x, ‖f x‖ₑ ^ p := setLIntegral_le_lintegral _ _
  have htp0 : t ^ p ≠ 0 := (ENNReal.rpow_pos (pos_iff_ne_zero.2 ht) ht_top).ne'
  intro htop
  rw [htop, ENNReal.mul_top htp0] at hbound
  exact hf (top_unique hbound)

/-- Auxiliary helper: `1 ≤ ENNReal.ofReal (p / (p - 1)) ^ p` for `1 < p`. -/
private theorem one_le_ofReal_div_sub_one_rpow {p : ℝ} (hp : 1 < p) :
    (1 : ℝ≥0∞) ≤ ENNReal.ofReal (p / (p - 1)) ^ p := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.2 hp
  have h1 : (1 : ℝ) ≤ p / (p - 1) := (one_le_div hp1).2 (by linarith)
  calc (1 : ℝ≥0∞) = (1 : ℝ≥0∞) ^ p := (ENNReal.one_rpow p).symm
    _ ≤ ENNReal.ofReal (p / (p - 1)) ^ p :=
        ENNReal.rpow_le_rpow (by simpa using ENNReal.ofReal_le_ofReal h1) hp0.le

/-- **Strong type `(p, p)` of the dyadic maximal function.** For every `1 < p < ∞` and every
function `f : (ι → ℝ) → F` with `‖f ·‖ₑ` almost everywhere measurable,
`∫⁻ x, dyadicMaximalFunction f x ^ p ≤ ENNReal.ofReal (p / (p - 1)) ^ p * ∫⁻ x, ‖f x‖ₑ ^ p`. -/
theorem lintegral_dyadicMaximalFunction_rpow_le {f : (ι → ℝ) → F}
    (hf : AEMeasurable (fun x ↦ ‖f x‖ₑ) volume) {p : ℝ} (hp : 1 < p) :
    ∫⁻ x, dyadicMaximalFunction f x ^ p ≤
      ENNReal.ofReal (p / (p - 1)) ^ p * ∫⁻ x, ‖f x‖ₑ ^ p := by
  have hconst_ge_one := one_le_ofReal_div_sub_one_rpow hp
  rcases isEmpty_or_nonempty ι with hι | hι
  · have hvol : volume (univ : Set (ι → ℝ)) = 1 := by
      rw [← dyadicCube_eq_univ 0 0, volume_dyadicCube, Fintype.card_eq_zero, pow_zero,
        ENNReal.ofReal_one]
    have hM (x : ι → ℝ) : dyadicMaximalFunction f x = ∫⁻ y, ‖f y‖ₑ := by
      simp only [dyadicMaximalFunction_def, dyadicCube_eq_univ, Measure.restrict_univ, laverage_eq,
        hvol, div_one, iSup_const]
    simp only [hM, lintegral_const, hvol, mul_one]
    have hjensen : (∫⁻ y, ‖f y‖ₑ) ^ p ≤ ∫⁻ y, ‖f y‖ₑ ^ p := by
      have h := rpow_laverage_le_laverage_rpow (μ := (volume : Measure (ι → ℝ)))
        (u := fun y ↦ ‖f y‖ₑ) hp.le
      simpa only [laverage_eq, hvol, div_one] using h
    exact hjensen.trans (le_mul_of_one_le_left zero_le hconst_ge_one)
  · by_cases htop : ∫⁻ x, ‖f x‖ₑ ^ p = ∞
    · rw [htop, ENNReal.mul_top (zero_lt_one.trans_le hconst_ge_one).ne']
      exact le_top
    · exact lintegral_rpow_le_of_mul_meas_ofReal_lt_le_setLIntegral hp
        (measurable_dyadicMaximalFunction f).aemeasurable hf
        (fun t ht ↦ volume_setOf_lt_dyadicMaximalFunction_ne_top hp.le htop
          (ENNReal.ofReal_pos.2 ht).ne' ENNReal.ofReal_ne_top)
        (fun t ht ↦ mul_volume_setOf_lt_dyadicMaximalFunction_le hp.le htop
          (ENNReal.ofReal_pos.2 ht).ne')

/-- **Strong type `(2, 2)` of the dyadic maximal function.** For every `f : (ι → ℝ) → F` with
`‖f ·‖ₑ` almost everywhere measurable,
`∫⁻ x, dyadicMaximalFunction f x ^ 2 ≤ 4 * ∫⁻ x, ‖f x‖ₑ ^ 2`. -/
theorem lintegral_dyadicMaximalFunction_sq_le {f : (ι → ℝ) → F}
    (hf : AEMeasurable (fun x ↦ ‖f x‖ₑ) volume) :
    ∫⁻ x, dyadicMaximalFunction f x ^ 2 ≤ 4 * ∫⁻ x, ‖f x‖ₑ ^ 2 := by
  have h := lintegral_dyadicMaximalFunction_rpow_le hf (p := 2) (by norm_num)
  have hc : ENNReal.ofReal ((2 : ℝ) / (2 - 1)) ^ (2 : ℝ) = 4 := by
    rw [ENNReal.rpow_two]
    norm_num
  simpa only [hc, ENNReal.rpow_two] using h

/-- Dimension-zero case of the dyadic Carleson embedding theorem. -/
-- Special case when the index type `ι` is empty (`ℝ^0` has a single dyadic cube of measure 1).
private theorem tsum_mul_setLAverage_rpow_le_of_isEmpty [IsEmpty ι] {a : ℤ × (ι → ℤ) → ℝ≥0∞}
    {A : ℝ≥0∞}
    (ha : ∀ (k : ℤ) (m : ι → ℤ),
      ∑' q : {q : ℤ × (ι → ℤ) // q.1 ≤ k ∧ dyadicCube q.1 q.2 ⊆ dyadicCube k m}, a q.val ≤
        A * volume (dyadicCube k m))
    (g : (ι → ℝ) → ℝ≥0∞) {p : ℝ} (hp : 1 < p) :
    ∑' q : ℤ × (ι → ℤ), a q * (⨍⁻ x in dyadicCube q.1 q.2, g x ∂volume) ^ p ≤
      ENNReal.ofReal (p / (p - 1)) ^ p * A * ∫⁻ x, g x ^ p := by
  -- For empty index type there is a single dyadic cube; reduce to a one-term estimate.
  have hvol : volume (univ : Set (ι → ℝ)) = 1 := by
    rw [← dyadicCube_eq_univ 0 0, volume_dyadicCube, Fintype.card_eq_zero, pow_zero,
      ENNReal.ofReal_one]
  have hsum_a : ∑' q : ℤ × (ι → ℤ), a q ≤ A := by
    have hle (N : ℤ) : ∑' q : {q : ℤ × (ι → ℤ) // q.1 ≤ N}, a q.val ≤ A := by
      have hN := ha N 0
      rw [dyadicCube_eq_univ, hvol, mul_one] at hN
      let e : {q : ℤ × (ι → ℤ) // q.1 ≤ N} ≃
          {q : ℤ × (ι → ℤ) // q.1 ≤ N ∧ dyadicCube q.1 q.2 ⊆ univ} :=
        { toFun := fun q ↦ ⟨q.val, q.property, subset_univ _⟩
          invFun := fun q ↦ ⟨q.val, q.property.1⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      exact (e.tsum_eq fun q ↦ a q.val).le.trans hN
    rw [tsum_eq_iSup_sum]
    refine iSup_le fun s ↦ ?_
    by_cases hs : s.Nonempty
    · let N : ℤ := s.sup' hs Prod.fst
      have hmem : ∀ q ∈ s, q.1 ≤ N := fun q hq ↦ Finset.le_sup' Prod.fst hq
      let f : {x // x ∈ s} ↪ {q : ℤ × (ι → ℤ) // q.1 ≤ N} :=
        ⟨fun q ↦ ⟨q.val, hmem q.val q.property⟩, fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)⟩
      calc ∑ q ∈ s, a q = ∑ q ∈ s.attach, a q.val := (Finset.sum_attach s a).symm
        _ = ∑ q ∈ s.attach.map f, a q.val := by rw [Finset.sum_map]; rfl
        _ ≤ ∑' q : {q : ℤ × (ι → ℤ) // q.1 ≤ N}, a q.val := sum_le_tsum _
        _ ≤ A := hle N
    · rw [Finset.not_nonempty_iff_eq_empty.1 hs, Finset.sum_empty]
      exact zero_le
  have havg (q : ℤ × (ι → ℤ)) : ⨍⁻ x in dyadicCube q.1 q.2, g x ∂volume = ∫⁻ x, g x := by
    simp [dyadicCube_eq_univ, laverage_eq, hvol]
  simp_rw [havg]
  rw [ENNReal.tsum_mul_right]
  have hjensen : (∫⁻ y, g y) ^ p ≤ ∫⁻ y, g y ^ p := by
    have h := rpow_laverage_le_laverage_rpow (μ := (volume : Measure (ι → ℝ))) (u := g) hp.le
    simpa only [laverage_eq, hvol, div_one] using h
  calc (∑' q, a q) * (∫⁻ x, g x) ^ p
      ≤ A * ∫⁻ x, g x ^ p := mul_le_mul' hsum_a hjensen
    _ ≤ ENNReal.ofReal (p / (p - 1)) ^ p * (A * ∫⁻ x, g x ^ p) :=
        le_mul_of_one_le_left zero_le (one_le_ofReal_div_sub_one_rpow hp)
    _ = ENNReal.ofReal (p / (p - 1)) ^ p * A * ∫⁻ x, g x ^ p := (mul_assoc _ _ _).symm

/-- Level-set bound for the dyadic Carleson embedding: at every positive height `t`, the weighted
count of cubes with average above `t` is at most `A * volume {t < dyadicMaximalFunction g}`. -/
private theorem withDensity_count_setOf_lt_setLAverage_le [Nonempty ι]
    {a : ℤ × (ι → ℤ) → ℝ≥0∞} {A : ℝ≥0∞}
    (ha : ∀ (k : ℤ) (m : ι → ℤ),
      ∑' q : {q : ℤ × (ι → ℤ) // q.1 ≤ k ∧ dyadicCube q.1 q.2 ⊆ dyadicCube k m}, a q.val ≤
        A * volume (dyadicCube k m))
    {g : (ι → ℝ) → ℝ≥0∞} {p : ℝ} (hp : 1 ≤ p) (htop : ∫⁻ x, g x ^ p ≠ ∞)
    {t : ℝ≥0∞} (ht0 : t ≠ 0) :
    (Measure.count.withDensity a) {q | t < ⨍⁻ x in dyadicCube q.1 q.2, g x ∂volume} ≤
      A * volume {x | t < dyadicMaximalFunction g x} := by
  have hg_enorm : (fun y ↦ ‖g y‖ₑ) = g := funext fun _ ↦ eNorm_eq_self _
  rw [setOf_lt_dyadicMaximalFunction_eq_of_lintegral_rpow_ne_top hp (by simpa [hg_enorm] using htop)
    ht0, hg_enorm]
  have hcount : (calderonZygmundCubes g t).Countable := Set.to_countable _
  have hdisj := pairwiseDisjoint_calderonZygmundCubes (g := g) (t := t)
  rw [measure_biUnion hcount hdisj (fun q _ ↦ measurableSet_dyadicCube q.1 q.2),
    ← ENNReal.tsum_mul_left]
  -- Every cube with average exceeding `t` lies in a Calderón–Zygmund cube at height `t`.
  have hcover : {q : ℤ × (ι → ℤ) | t < ⨍⁻ x in dyadicCube q.1 q.2, g x ∂volume} ⊆
      ⋃ Q ∈ calderonZygmundCubes g t,
        {q : ℤ × (ι → ℤ) | q.1 ≤ Q.1 ∧ dyadicCube q.1 q.2 ⊆ dyadicCube Q.1 Q.2} := by
    intro q hq
    obtain ⟨Q, hQ, hle, hsub⟩ := exists_mem_calderonZygmundCubes_of_lt_setLAverage hp htop ht0 hq
    exact mem_biUnion hQ ⟨hle, hsub⟩
  have hmeas_set (s : Set (ℤ × (ι → ℤ))) :
      (Measure.count.withDensity a) s = ∑' q : s, a q.val := by
    rw [withDensity_apply _ .of_discrete, ← lintegral_indicator .of_discrete, lintegral_count,
      tsum_subtype]
  calc (Measure.count.withDensity a) {q | t < ⨍⁻ x in dyadicCube q.1 q.2, g x ∂volume}
      ≤ (Measure.count.withDensity a) (⋃ Q ∈ calderonZygmundCubes g t,
          {q : ℤ × (ι → ℤ) | q.1 ≤ Q.1 ∧ dyadicCube q.1 q.2 ⊆ dyadicCube Q.1 Q.2}) :=
        measure_mono hcover
    _ ≤ ∑' Q : calderonZygmundCubes g t, (Measure.count.withDensity a)
          {q : ℤ × (ι → ℤ) | q.1 ≤ Q.val.1 ∧ dyadicCube q.1 q.2 ⊆ dyadicCube Q.val.1 Q.val.2} :=
        measure_biUnion_le _ hcount _
    _ = ∑' Q : calderonZygmundCubes g t,
          ∑' q : {q : ℤ × (ι → ℤ) // q.1 ≤ Q.val.1 ∧
            dyadicCube q.1 q.2 ⊆ dyadicCube Q.val.1 Q.val.2}, a q.val := by
        congr 1; ext Q; exact hmeas_set _
    _ ≤ ∑' Q : calderonZygmundCubes g t, A * volume (dyadicCube Q.val.1 Q.val.2) :=
        tsum_le_tsum fun Q ↦ ha Q.val.1 Q.val.2

/-- **The dyadic Carleson embedding theorem.** Let `a : ℤ × (ι → ℤ) → ℝ≥0∞` satisfy the dyadic
Carleson packing condition with constant `A`: for every dyadic cube `Q = dyadicCube k m`, the sum
of `a q` over all dyadic subcubes `q` of `Q` of level at most `k` is at most `A * volume Q`.
Then for every `1 < p < ∞` and every almost everywhere measurable `g : (ι → ℝ) → ℝ≥0∞`,
`∑' q, a q * (⨍⁻ x in dyadicCube q.1 q.2, g x) ^ p ≤ (p / (p - 1)) ^ p * A * ∫⁻ x, g x ^ p`. -/
theorem tsum_mul_setLAverage_rpow_le {a : ℤ × (ι → ℤ) → ℝ≥0∞} {A : ℝ≥0∞}
    (ha : ∀ (k : ℤ) (m : ι → ℤ),
      ∑' q : {q : ℤ × (ι → ℤ) // q.1 ≤ k ∧ dyadicCube q.1 q.2 ⊆ dyadicCube k m}, a q.val ≤
        A * volume (dyadicCube k m))
    {g : (ι → ℝ) → ℝ≥0∞} (hg : AEMeasurable g volume) {p : ℝ} (hp : 1 < p) :
    ∑' q : ℤ × (ι → ℤ), a q * (⨍⁻ x in dyadicCube q.1 q.2, g x ∂volume) ^ p ≤
      ENNReal.ofReal (p / (p - 1)) ^ p * A * ∫⁻ x, g x ^ p := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  rcases eq_or_ne A 0 with rfl | hA0
  · have ha0 : ∀ q, a q = 0 := fun q ↦ by
      have hq := ha q.1 q.2
      simp only [zero_mul, nonpos_iff_eq_zero, tsum_eq_zero_iff] at hq
      exact hq ⟨q, le_rfl, Subset.rfl⟩
    simp [ha0]
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact tsum_mul_setLAverage_rpow_le_of_isEmpty ha g hp
  by_cases htop : ∫⁻ x, g x ^ p = ∞
  · rw [htop, mul_assoc, ENNReal.mul_top hA0,
      ENNReal.mul_top (zero_lt_one.trans_le (one_le_ofReal_div_sub_one_rpow hp)).ne']
    exact le_top
  -- Express the sum as a layer-cake integral for `Measure.count.withDensity a`.
  let μc : Measure (ℤ × (ι → ℤ)) := Measure.count.withDensity a
  let avg : ℤ × (ι → ℤ) → ℝ≥0∞ := fun q ↦ ⨍⁻ x in dyadicCube q.1 q.2, g x ∂volume
  have hsum_eq : ∑' q : ℤ × (ι → ℤ), a q * avg q ^ p = ∫⁻ q, avg q ^ p ∂μc := by
    rw [lintegral_withDensity_eq_lintegral_mul _ .of_discrete .of_discrete, lintegral_count]
    rfl
  have hmeas : Measurable fun t : ℝ ↦
      volume {x | ENNReal.ofReal t < dyadicMaximalFunction g x} * ENNReal.ofReal (t ^ (p - 1)) :=
    (Antitone.measurable fun _ _ h ↦ measure_mono fun _ hx ↦
      (ENNReal.ofReal_le_ofReal h).trans_lt hx).mul
      ((measurable_id.pow measurable_const).ennreal_ofReal)
  calc ∑' q : ℤ × (ι → ℤ), a q * avg q ^ p
      = ∫⁻ q, avg q ^ p ∂μc := hsum_eq
    _ = ENNReal.ofReal p * ∫⁻ t in Ioi (0 : ℝ),
          μc {q | ENNReal.ofReal t < avg q} * ENNReal.ofReal (t ^ (p - 1)) :=
        lintegral_rpow_eq_lintegral_meas_ofReal_lt_mul μc .of_discrete hp0
    _ ≤ ENNReal.ofReal p * ∫⁻ t in Ioi (0 : ℝ),
          A * (volume {x | ENNReal.ofReal t < dyadicMaximalFunction g x} *
            ENNReal.ofReal (t ^ (p - 1))) := by
        refine mul_le_mul_of_nonneg_left
          (setLIntegral_mono' measurableSet_Ioi fun t ht ↦ ?_) zero_le
        rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right
          (withDensity_count_setOf_lt_setLAverage_le ha hp.le htop
            (ENNReal.ofReal_pos.2 ht).ne') zero_le
    _ = A * (ENNReal.ofReal p * ∫⁻ t in Ioi (0 : ℝ),
          volume {x | ENNReal.ofReal t < dyadicMaximalFunction g x} *
            ENNReal.ofReal (t ^ (p - 1))) := by
        rw [lintegral_const_mul _ hmeas]; ring
    _ = A * ∫⁻ x, dyadicMaximalFunction g x ^ p := by
        rw [← lintegral_rpow_eq_lintegral_meas_ofReal_lt_mul volume
          (measurable_dyadicMaximalFunction g).aemeasurable hp0]
    _ ≤ A * (ENNReal.ofReal (p / (p - 1)) ^ p * ∫⁻ x, g x ^ p) := by
        have hM := lintegral_dyadicMaximalFunction_rpow_le (f := g)
          (by simpa only [eNorm_eq_self] using hg) hp
        simp only [eNorm_eq_self] at hM
        exact mul_le_mul_of_nonneg_left hM zero_le
    _ = ENNReal.ofReal (p / (p - 1)) ^ p * A * ∫⁻ x, g x ^ p := by ring

/-- **The `L²` dyadic Carleson embedding theorem.** If nonnegative weights `a : ℤ × (ι → ℤ) → ℝ≥0∞`
satisfy the dyadic Carleson packing condition with constant `A`, then for every almost everywhere
measurable `g : (ι → ℝ) → ℝ≥0∞`,
`∑' q, a q * (⨍⁻ x in dyadicCube q.1 q.2, g x ∂volume) ^ 2 ≤ 4 * A * ∫⁻ x, g x ^ 2`. -/
theorem tsum_mul_setLAverage_sq_le {a : ℤ × (ι → ℤ) → ℝ≥0∞} {A : ℝ≥0∞}
    (ha : ∀ (k : ℤ) (m : ι → ℤ),
      ∑' q : {q : ℤ × (ι → ℤ) // q.1 ≤ k ∧ dyadicCube q.1 q.2 ⊆ dyadicCube k m}, a q.val ≤
        A * volume (dyadicCube k m))
    {g : (ι → ℝ) → ℝ≥0∞} (hg : AEMeasurable g volume) :
    ∑' q : ℤ × (ι → ℤ), a q * (⨍⁻ x in dyadicCube q.1 q.2, g x ∂volume) ^ 2 ≤
      4 * A * ∫⁻ x, g x ^ 2 := by
  have h := tsum_mul_setLAverage_rpow_le ha hg (p := 2) (by norm_num)
  have hc : ENNReal.ofReal ((2 : ℝ) / (2 - 1)) ^ (2 : ℝ) = 4 := by
    rw [ENNReal.rpow_two]
    norm_num
  simpa only [hc, ENNReal.rpow_two] using h

end TauCeti
