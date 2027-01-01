/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.RandomSums.Norm
import Mathlib.Analysis.Normed.Module.RCLike.Basic
import Mathlib.Analysis.RCLike.Lemmas
import TauCeti.Probability.RandomSums.Norm.Index

/-!
# Moment multipliers for random sums

Fix a measure `ν` on `𝕜 = ℝ` or `ℂ`, and give `ι → 𝕜` the product measure
`Measure.pi (fun _ ↦ ν)`. For a finite family `x` in a normed space, the `p`-th moment norm of the
random sum `∑ i, z i • x i` is its extended `Lᵖ` seminorm on this product measure. When `ν` is a
probability measure, the coordinates `z i` are independent random coefficients with law `ν`.

`TauCeti.MomentBound ν E q p K` says that, for every finite family in `E`, the `q`-th moment norm
of this sum is at most `K` times its `p`-th moment norm. The definition quantifies over families
indexed by `Fin n`; `TauCeti.MomentBound.lawNorm_le` and `TauCeti.MomentBound.eLpNorm_sum_smul_le`
apply it to any finite index type. Larger multipliers are admissible as well
(`TauCeti.MomentBound.mono`). For a probability measure `ν` a multiplier stays admissible if `q`
decreases and `p` increases (`TauCeti.MomentBound.mono_exponent`). Hence multipliers between all
positive real exponents give multipliers for all `q ≠ ∞` and `p ≠ 0`
(`TauCeti.exists_momentBound_of_forall_ofReal`).

On a complex space, a real coefficient law and its image in `ℂ` have the same moment multipliers
(`TauCeti.momentBound_map_ofReal_iff`), so comparisons for real signs hold for signs viewed as
complex coefficients.

A nonzero normed space contains an isometric copy of the scalar field, so its admissible
multipliers are admissible for scalar-valued sums, in which the fixed vectors are replaced by
scalars and the coefficient measure stays `ν` (`TauCeti.MomentBound.scalar`). For inner-product
spaces the converse holds as well, see `TauCeti.Probability.RandomSums.MomentBound.InnerProduct`.
In particular an admissible multiplier bounds the moment ratio `‖z‖_q / ‖z‖_p` of a single
coefficient `z` with law `ν` (`TauCeti.MomentBound.eLpNorm_id_le`). Hence a finite `p`-th moment of
the law gives a finite `q`-th moment (`TauCeti.MomentBound.memLp_id`), and the multiplier is nonzero
if the `q`-th moment is (`TauCeti.MomentBound.ne_zero`).

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, Notes to §6.2, pp. 48–49.
-/

public section

open MeasureTheory
open scoped ENNReal NNReal

namespace TauCeti

variable {𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace 𝕜]

variable (ν : Measure 𝕜)

/-- `MomentBound ν E q p K`: for every finite family `x` in `E`, the `q`-th moment norm of the
random sum `∑ i, z i • x i` under the product measure `Measure.pi (fun _ ↦ ν)` is at most `K`
times its `p`-th moment norm. For a probability measure `ν`, the coefficients `z i` are
independent with law `ν`. The moment norms are extended `Lᵖ` seminorms on the product measure,
including the quasi-norms for exponents below one. -/
def MomentBound (E : Type*) [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] (q p : ℝ≥0∞)
    (K : ℝ≥0) : Prop :=
  ∀ (n : ℕ) (x : Fin n → E),
    eLpNorm (fun z : Fin n → 𝕜 ↦ ∑ i, z i • x i) q (Measure.pi fun _ ↦ ν) ≤
      K * eLpNorm (fun z : Fin n → 𝕜 ↦ ∑ i, z i • x i) p (Measure.pi fun _ ↦ ν)

variable {ν}

/-- Unfold `MomentBound` into its defining comparison over families indexed by `Fin n`. -/
theorem momentBound_iff {E : Type*} [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
    {q p : ℝ≥0∞} {K : ℝ≥0} :
    MomentBound ν E q p K ↔ ∀ (n : ℕ) (x : Fin n → E),
      eLpNorm (fun z : Fin n → 𝕜 ↦ ∑ i, z i • x i) q (Measure.pi fun _ ↦ ν) ≤
        K * eLpNorm (fun z : Fin n → 𝕜 ↦ ∑ i, z i • x i) p (Measure.pi fun _ ↦ ν) :=
  Iff.rfl

/-- A moment multiplier compares the random norms `MeasureTheory.Measure.lawNorm` of all families
indexed by `Fin n`. -/
theorem momentBound_iff_forall_lawNorm_le {E : Type*} [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
    {q p : ℝ≥0∞} {K : ℝ≥0} :
    MomentBound ν E q p K ↔ ∀ (n : ℕ) (x : Fin n → E), ν.lawNorm q x ≤ K * ν.lawNorm p x := by
  simp only [momentBound_iff, Measure.lawNorm_def]

/-- Pushing a real coefficient law into `ℂ` does not change its moment multipliers in a complex
seminormed space. -/
@[simp]
theorem momentBound_map_ofReal_iff {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℂ E]
    {ν : Measure ℝ} [SigmaFinite ν] {p q : ℝ≥0∞} {K : ℝ≥0} :
    MomentBound (ν.map Complex.ofReal) E q p K ↔ MomentBound ν E q p K := by
  have h (r : ℝ≥0∞) {n : ℕ} (x : Fin n → E) :
      (ν.map Complex.ofReal).lawNorm r x = ν.lawNorm r x := Measure.lawNorm_map_ofReal ν x
  simp only [Measure.lawNorm_def] at h
  simp only [momentBound_iff, h]

/-- A multiplier larger than an admissible one is admissible. -/
theorem MomentBound.mono {E : Type*} [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
    {q p : ℝ≥0∞} {K L : ℝ≥0} (h : MomentBound ν E q p K) (hKL : K ≤ L) :
    MomentBound ν E q p L :=
  fun n x ↦ (h n x).trans (by gcongr)

/-- For a probability law, an admissible multiplier stays admissible if the moment that is estimated
decreases and the moment that bounds it increases. -/
theorem MomentBound.mono_exponent [IsProbabilityMeasure ν] {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace 𝕜 E] {q q' p p' : ℝ≥0∞} {K : ℝ≥0} (h : MomentBound ν E q p K) (hq : q' ≤ q)
    (hp : p ≤ p') : MomentBound ν E q' p' K :=
  fun n x ↦ (eLpNorm_le_eLpNorm_of_exponent_le hq).trans <|
    (h n x).trans (by gcongr; exact eLpNorm_le_eLpNorm_of_exponent_le hp)

/-- If a probability law has a finite multiplier between the moment norms of any two positive real
orders, then it has one from the moment norms of any order `p ≠ 0`, possibly infinite, to those of
any order `q ≠ ∞`, possibly zero. -/
theorem exists_momentBound_of_forall_ofReal [IsProbabilityMeasure ν] {E : Type*}
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
    (h : ∀ {p q : ℝ}, 0 < p → 0 < q → ∃ K : ℝ≥0, MomentBound ν E (.ofReal q) (.ofReal p) K)
    {p q : ℝ≥0∞} (hp : p ≠ 0) (hq : q ≠ ∞) : ∃ K : ℝ≥0, MomentBound ν E q p K := by
  obtain ⟨p', -, hp', hpp'⟩ := ENNReal.lt_iff_exists_real_btwn.1 (pos_iff_ne_zero.2 hp)
  obtain ⟨K, hK⟩ := h (ENNReal.ofReal_pos.1 hp') (by positivity : 0 < q.toReal + 1)
  exact ⟨K, hK.mono_exponent ((ENNReal.le_ofReal_iff_toReal_le hq (by positivity)).2
    (le_add_of_nonneg_right zero_le_one)) hpp'.le⟩

variable [OpensMeasurableSpace 𝕜]

/-- A moment multiplier on the separation quotient is admissible on the original seminormed
space, since the quotient map preserves the seminorm of every finite random sum. -/
theorem MomentBound.of_separationQuotient {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace 𝕜 E] {q p : ℝ≥0∞} {K : ℝ≥0}
    (h : MomentBound ν (SeparationQuotient E) q p K) : MomentBound ν E q p K := by
  refine momentBound_iff.2 fun n x ↦ ?_
  have heq (r : ℝ≥0∞) : eLpNorm (fun z : Fin n → 𝕜 ↦ ∑ i, z i • x i) r (Measure.pi fun _ ↦ ν) =
      eLpNorm (fun z : Fin n → 𝕜 ↦ ∑ i, z i • SeparationQuotient.mk (x i)) r
        (Measure.pi fun _ ↦ ν) := by
    refine eLpNorm_congr_eNorm_ae ?_ ?_ (ae_of_all _ fun z ↦ ?_)
    · exact Continuous.aestronglyMeasurable (by fun_prop)
    · exact Continuous.aestronglyMeasurable (by fun_prop)
    have hz : SeparationQuotient.mk (∑ i, z i • x i) = ∑ i, z i • SeparationQuotient.mk (x i) :=
      (map_sum (SeparationQuotient.mkCLM 𝕜 E) (fun i ↦ z i • x i) Finset.univ).trans (by simp)
    rw [← hz, ← ofReal_norm, ← ofReal_norm, SeparationQuotient.norm_mk]
  rw [heq, heq]
  exact momentBound_iff.1 h n _

/-- An admissible multiplier compares the random norms of any finite family. The measure `ν` is
arbitrary. -/
theorem MomentBound.lawNorm_le {E : Type*} [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
    {q p : ℝ≥0∞} {K : ℝ≥0} (h : MomentBound ν E q p K) {ι : Type*} [Fintype ι] (x : ι → E) :
    ν.lawNorm q x ≤ K * ν.lawNorm p x := by
  simpa only [Measure.lawNorm_comp_equiv] using
    momentBound_iff_forall_lawNorm_le.1 h _ (x ∘ (Fintype.equivFin ι).symm)

/-- A moment multiplier applies to families indexed by any finite type. -/
theorem MomentBound.eLpNorm_sum_smul_le {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace 𝕜 E] {q p : ℝ≥0∞} {K : ℝ≥0} (h : MomentBound ν E q p K) {ι : Type*}
    [Fintype ι] (x : ι → E) :
    eLpNorm (fun z : ι → 𝕜 ↦ ∑ i, z i • x i) q (Measure.pi fun _ ↦ ν) ≤
      K * eLpNorm (fun z : ι → 𝕜 ↦ ∑ i, z i • x i) p (Measure.pi fun _ ↦ ν) := by
  simpa only [Measure.lawNorm_def] using h.lawNorm_le x

/-- A moment multiplier admissible on a nonzero normed space is admissible for scalar-valued
sums: replacing the fixed vectors by scalars, with the same coefficient measure `ν`, amounts to
testing it on multiples of one unit vector. -/
theorem MomentBound.scalar {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [Nontrivial E]
    {q p : ℝ≥0∞} {K : ℝ≥0} (h : MomentBound ν E q p K) : MomentBound ν 𝕜 q p K := by
  intro n c
  obtain ⟨⟨u, hu⟩⟩ := NormedSpace.sphere_nonempty_rclike 𝕜 (E := E) zero_le_one
  rw [mem_sphere_zero_iff_norm] at hu
  have heq (r : ℝ≥0∞) : eLpNorm (fun z : Fin n → 𝕜 ↦ ∑ i, z i • c i) r (Measure.pi fun _ ↦ ν) =
      eLpNorm (fun z : Fin n → 𝕜 ↦ ∑ i, z i • (c i • u)) r (Measure.pi fun _ ↦ ν) :=
    eLpNorm_congr_norm_ae (by fun_prop : Continuous _).aestronglyMeasurable
      (by fun_prop : Continuous _).aestronglyMeasurable (ae_of_all _ fun z ↦ by
        simp_rw [smul_smul, ← Finset.sum_smul, norm_smul, hu, mul_one, smul_eq_mul])
  rw [heq, heq]
  exact h n fun i ↦ c i • u

/-- A moment multiplier admissible on a nonzero normed space bounds the moment ratio of a single
coefficient: if `z` has law `ν`, then `‖z‖_q ≤ K * ‖z‖_p`. This is the test with one coefficient
and one unit vector. -/
theorem MomentBound.eLpNorm_id_le {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [Nontrivial E] {q p : ℝ≥0∞} {K : ℝ≥0} (h : MomentBound ν E q p K) :
    eLpNorm (id : 𝕜 → 𝕜) q ν ≤ K * eLpNorm (id : 𝕜 → 𝕜) p ν := by
  have h₁ := h.scalar 1 fun _ ↦ 1
  rw [← Measure.lawNorm_def, ← Measure.lawNorm_def,
    aestronglyMeasurable_id.lawNorm_of_subsingleton 0,
    aestronglyMeasurable_id.lawNorm_of_subsingleton 0] at h₁
  simpa using h₁

/-- A law with a finite `p`-th moment has a finite `q`-th moment, for `q ≠ 0`, as soon as the `q`-th
moment norms of its random sums in some nonzero normed space are bounded by a multiple of their
`p`-th moment norms. -/
theorem MomentBound.memLp_id {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [Nontrivial E]
    {q p : ℝ≥0∞} {K : ℝ≥0} (h : MomentBound ν E q p K) (hp : MemLp id p ν) (hq : q ≠ 0) :
    MemLp id q ν :=
  (memLp_iff_eLpNorm_of_ne_zero hq).2
    (h.eLpNorm_id_le.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hp.eLpNorm_lt_top))

/-- A multiplier between the `q`-th and the `p`-th moment norms of random sums in a nonzero normed
space is nonzero if the `q`-th moment of the law is nonzero. -/
theorem MomentBound.ne_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [Nontrivial E]
    {q p : ℝ≥0∞} {K : ℝ≥0} (h : MomentBound ν E q p K) (h0 : eLpNorm (id : 𝕜 → 𝕜) q ν ≠ 0) :
    K ≠ 0 := by
  rintro rfl
  exact h0 (by simpa using h.eLpNorm_id_le)

end TauCeti
