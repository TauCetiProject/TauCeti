/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.WithDensityFinite
import TauCeti.Analysis.SpecialFunctions.Exp.Negative

/-!
# The Komlós lemma for functions with values in `[0, ∞]`

A sequence `X n` of measurable functions with values in `[0, ∞]` need not have a subsequence that
converges almost everywhere, but there are convex combinations `Y n` of `X n, X (n + 1), …` that
do. Nothing else is assumed about the functions: neither integrability, nor boundedness, nor
finiteness. The price is that the limit may take the value `∞`, as for the constants `X n = n`.

This is the compactness principle behind the existence of maximizers of concave functionals on
convex sets of nonnegative functions which are closed under lower limits. For that use the natural
statement is about a decreasing sequence of convex sets `K n`, for instance the sets of functions
which are optimal up to `1 / n`: there are `Y n ∈ K n` which converge almost everywhere. The
statement about sequences is the case of the convex hulls of the tails.

The Komlós lemmas in `L²` and `L¹`, for functions with values in a Hilbert space and with
convergence in norm, are in `TauCeti.MeasureTheory.Function.Lp.Komlos`.

## Main results

* `TauCeti.exists_forall_mem_ae_tendsto_of_antitone_convex`: a decreasing sequence of nonempty
  convex sets of functions with values in `[0, ∞]` has a selection converging almost everywhere.
* `TauCeti.komlos_ennreal`: the Komlós lemma for a sequence of functions with values in `[0, ∞]`.

## References

* F. Delbaen, W. Schachermayer, *A general version of the fundamental theorem of asset pricing*,
  Math. Ann. 300 (1994), 463–520, Lemma A1.1.
* M. Larsson, A. Ramdas, J. Ruf, *The numeraire e-variable and reverse information projection*,
  Ann. Statist. 53 (2025), 1015–1043, Lemma 2.8.
* J. Komlós, *A generalization of a problem of Steinhaus*, Acta Math. Acad. Sci. Hungar. 18
  (1967), 217–229.
-/

public section

open ENNReal Filter MeasureTheory Set Topology
open scoped NNReal RealInnerProductSpace

namespace TauCeti

/-- `e⁻ˣ` at a midpoint has square `e⁻ˣ e⁻ʸ`. This holds also if `x` or `y` is infinite. -/
private lemma expNeg_midpoint_sq (x y : ℝ≥0∞) :
    expNeg (2⁻¹ * x + 2⁻¹ * y) ^ 2 = expNeg x * expNeg y := by
  rw [sq, ← expNeg_add, ← expNeg_add, add_add_add_comm, ← add_mul, ← add_mul, inv_two_add_inv_two,
    one_mul, one_mul]

/-! ### Almost minimal elements in a Hilbert space -/

/-- Let `D n` be a decreasing sequence of nonempty sets in a real inner product space, with `D 0`
bounded, such that any `x, y ∈ D n` have a "midpoint" `z ∈ D n` with `‖z‖ ^ 2 ≤ ⟪x, y⟫`. Then points
`x n ∈ D n` of almost minimal norm form a Cauchy sequence. -/
private lemma exists_forall_mem_cauchySeq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {D : ℕ → Set E} (hD : Antitone D) (hne : ∀ n, (D n).Nonempty)
    (hbdd : BddAbove ((fun x ↦ ‖x‖ ^ 2) '' D 0))
    (hmid : ∀ n, ∀ x ∈ D n, ∀ y ∈ D n, ∃ z ∈ D n, ‖z‖ ^ 2 ≤ ⟪x, y⟫) :
    ∃ x : ℕ → E, (∀ n, x n ∈ D n) ∧ CauchySeq x := by
  let I (n : ℕ) : ℝ := sInf ((fun x ↦ ‖x‖ ^ 2) '' D n)
  have hbelow (n : ℕ) : BddBelow ((fun x ↦ ‖x‖ ^ 2) '' D n) :=
    ⟨0, forall_mem_image.2 fun x _ ↦ sq_nonneg ‖x‖⟩
  have hI_le {n : ℕ} {x : E} (hx : x ∈ D n) : I n ≤ ‖x‖ ^ 2 :=
    csInf_le (hbelow n) (mem_image_of_mem _ hx)
  have hI_mono : Monotone I := fun m n hmn ↦
    csInf_le_csInf (hbelow m) ((hne n).image _) (image_mono (hD hmn))
  have hI_bdd : BddAbove (range I) := by
    obtain ⟨C, hC⟩ := hbdd
    refine ⟨C, forall_mem_range.2 fun n ↦ ?_⟩
    obtain ⟨x, hx⟩ := hne n
    exact (hI_le hx).trans (hC (mem_image_of_mem _ (hD n.zero_le hx)))
  have hI_lim : Tendsto I atTop (𝓝 (⨆ n, I n)) := tendsto_atTop_ciSup hI_mono hI_bdd
  have hx (n : ℕ) : ∃ x ∈ D n, ‖x‖ ^ 2 < I n + 1 / ((n : ℝ) + 1) := by
    simpa using exists_lt_of_csInf_lt ((hne n).image _)
      (lt_add_of_pos_right (I n) (Nat.one_div_pos_of_nat (α := ℝ) (n := n)))
  choose x hxD hxI using hx
  refine ⟨x, hxD, Metric.cauchySeq_iff'.2 fun ε hε ↦ ?_⟩
  -- the bound on `‖x n - x N‖ ^ 2` for `N ≤ n` tends to `0` as `N → ∞`
  have hlim : Tendsto (fun N : ℕ ↦ (⨆ n, I n) - I N + 2 * (1 / ((N : ℝ) + 1))) atTop (𝓝 0) := by
    simpa only [sub_self, mul_zero, add_zero] using (hI_lim.const_sub (⨆ n, I n)).add
      ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 2)
  obtain ⟨N, hN⟩ := (hlim.eventually_lt_const (sq_pos_of_pos hε)).exists
  refine ⟨N, fun n hn ↦ ?_⟩
  obtain ⟨z, hz, hz_le⟩ := hmid N _ (hD hn (hxD n)) _ (hxD N)
  have h1 : 1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := Nat.one_div_le_one_div hn
  have h2 : I n ≤ ⨆ n, I n := le_ciSup hI_bdd n
  rw [dist_eq_norm]
  refine lt_of_pow_lt_pow_left₀ 2 hε.le ?_
  rw [norm_sub_sq_real]
  linarith [hxI n, hxI N, hI_le hz]

/-! ### The Komlós lemma -/

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- The case of a finite measure of `exists_forall_mem_ae_tendsto_of_antitone_convex`, without the
measurability of the limit. -/
private lemma exists_forall_mem_ae_exists_tendsto [IsFiniteMeasure P] {K : ℕ → Set (Ω → ℝ≥0∞)}
    (hK : Antitone K) (hconv : ∀ n, Convex ℝ≥0∞ (K n)) (hne : ∀ n, (K n).Nonempty)
    (hmeas : ∀ Y ∈ K 0, AEMeasurable Y P) :
    ∃ Y : ℕ → Ω → ℝ≥0∞, (∀ n, Y n ∈ K n) ∧
      ∀ᵐ ω ∂P, ∃ z, Tendsto (Y · ω) atTop (𝓝 z) := by
  -- the classes in `L²` of the functions `e^{-Y}` for `Y ∈ K n`
  let D (n : ℕ) : Set (Lp ℝ 2 P) := {f | ∃ Y ∈ K n, f =ᵐ[P] fun ω ↦ (expNeg (Y ω) : ℝ)}
  have hbound (Y : Ω → ℝ≥0∞) : ∀ᵐ ω ∂P, ‖(expNeg (Y ω) : ℝ)‖ ≤ 1 := .of_forall fun ω ↦ by
    simpa using expNeg_le_one (Y ω)
  have hmem {n : ℕ} {Y : Ω → ℝ≥0∞} (hY : Y ∈ K n) :
      ∃ f ∈ D n, f =ᵐ[P] fun ω ↦ (expNeg (Y ω) : ℝ) := by
    have hY_mem : MemLp (fun ω ↦ (expNeg (Y ω) : ℝ)) 2 P := .of_bound
      (measurable_expNeg.comp_aemeasurable
        (hmeas Y (hK n.zero_le hY))).coe_nnreal_real.aestronglyMeasurable 1 (hbound Y)
    exact ⟨hY_mem.toLp _, ⟨Y, hY, hY_mem.coeFn_toLp⟩, hY_mem.coeFn_toLp⟩
  obtain ⟨x, hxD, hx⟩ : ∃ x : ℕ → Lp ℝ 2 P, (∀ n, x n ∈ D n) ∧ CauchySeq x := by
    refine exists_forall_mem_cauchySeq (fun m n hmn f ⟨Y, hY, hf⟩ ↦ ⟨Y, hK hmn hY, hf⟩)
      (fun n ↦ (hmem (hne n).some_mem).imp fun _ h ↦ h.1) ?_ ?_
    · refine ⟨(P.real univ ^ (2 : ℝ≥0∞).toReal⁻¹ * 1) ^ 2, forall_mem_image.2 ?_⟩
      rintro f ⟨Y, -, hf⟩
      gcongr
      refine Lp.norm_le_of_ae_bound zero_le_one ?_
      filter_upwards [hf, hbound Y] with ω h h'
      rwa [h]
    · rintro n f ⟨Y, hY, hf⟩ f' ⟨Y', hY', hf'⟩
      obtain ⟨g, hg, hgZ⟩ := hmem (hconv n hY hY' zero_le zero_le ENNReal.inv_two_add_inv_two)
      refine ⟨g, hg, le_of_eq ?_⟩
      rw [← real_inner_self_eq_norm_sq, L2.inner_def, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hf, hf', hgZ] with ω h h' hZ
      rw [h, h', hZ, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
      simpa [mul_comm] using congrArg NNReal.toReal (expNeg_midpoint_sq (Y ω) (Y' ω))
  choose Y hYK hxY using hxD
  obtain ⟨p, hp⟩ := cauchySeq_tendsto_of_complete hx
  obtain ⟨φ, hφ, hlim⟩ := (tendstoInMeasure_of_tendsto_Lp hp).exists_seq_tendsto_ae
  refine ⟨fun n ↦ Y (φ n), fun n ↦ hK (hφ.le_apply) (hYK (φ n)), ?_⟩
  filter_upwards [hlim, ae_all_iff.2 hxY] with ω hω hY
  simp only [hY] at hω
  have hemb := NNReal.isClosedEmbedding_coe.comp isClosedEmbedding_expNeg
  obtain ⟨z, hz⟩ := hemb.isClosed_range.mem_of_tendsto hω (.of_forall fun n ↦ mem_range_self _)
  exact ⟨z, hemb.tendsto_nhds_iff.2 (hz ▸ hω)⟩

/-- **Komlós lemma for decreasing convex sets.** Let `K n` be a decreasing sequence of nonempty
convex sets of almost everywhere measurable functions with values in `[0, ∞]`, and `P` an s-finite
measure. There are functions `Y n ∈ K n` which converge `P`-almost everywhere. The limit `Z` may
take the value `∞`. -/
theorem exists_forall_mem_ae_tendsto_of_antitone_convex [SFinite P] {K : ℕ → Set (Ω → ℝ≥0∞)}
    (hK : Antitone K) (hconv : ∀ n, Convex ℝ≥0∞ (K n)) (hne : ∀ n, (K n).Nonempty)
    (hmeas : ∀ Y ∈ K 0, AEMeasurable Y P) :
    ∃ (Y : ℕ → Ω → ℝ≥0∞) (Z : Ω → ℝ≥0∞), (∀ n, Y n ∈ K n) ∧ Measurable Z ∧
      ∀ᵐ ω ∂P, Tendsto (Y · ω) atTop (𝓝 (Z ω)) := by
  obtain ⟨Y, hYK, hY⟩ := exists_forall_mem_ae_exists_tendsto (P := P.toFinite) hK hconv hne
    fun Y hY ↦ (hmeas Y hY).mono_ac (toFinite_absolutelyContinuous P)
  obtain ⟨Z, hZ, hlim⟩ := measurable_limit_of_tendsto_metrizable_ae
    (fun n ↦ hmeas _ (hK n.zero_le (hYK n))) ((absolutelyContinuous_toFinite P).ae_le hY)
  exact ⟨Y, Z, hYK, hZ, hlim⟩

/-- **Komlós lemma for functions with values in `[0, ∞]`** (Delbaen–Schachermayer). For every
sequence `X` of almost everywhere measurable functions with values in `[0, ∞]` and every s-finite
measure `P`, there are convex combinations `Y n` of `X n, X (n + 1), …` which converge `P`-almost
everywhere. No integrability or boundedness is assumed, and the limit `Z` may take the value
`∞`. -/
theorem komlos_ennreal [SFinite P] {X : ℕ → Ω → ℝ≥0∞} (hX : ∀ n, AEMeasurable (X n) P) :
    ∃ (Y : ℕ → Ω → ℝ≥0∞) (Z : Ω → ℝ≥0∞),
      (∀ n, Y n ∈ convexHull ℝ≥0∞ (range fun m ↦ X (n + m))) ∧ Measurable Z ∧
      ∀ᵐ ω ∂P, Tendsto (Y · ω) atTop (𝓝 (Z ω)) := by
  have hmeas : Convex ℝ≥0∞ {Y : Ω → ℝ≥0∞ | AEMeasurable Y P} :=
    fun Y hY Y' hY' a b _ _ _ ↦ (hY.const_smul a).add (hY'.const_smul b)
  refine exists_forall_mem_ae_tendsto_of_antitone_convex (fun n n' hn ↦ convexHull_mono ?_)
    (fun n ↦ convex_convexHull ℝ≥0∞ _) (fun n ↦ (range_nonempty _).convexHull)
    fun Y hY ↦ convexHull_min (range_subset_iff.2 fun m ↦ hX _) hmeas hY
  rintro _ ⟨m, rfl⟩
  exact ⟨n' - n + m, by simp [← add_assoc, Nat.add_sub_cancel' hn]⟩

end TauCeti
