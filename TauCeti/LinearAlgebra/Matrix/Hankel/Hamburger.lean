/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Hankel.RepresentingMeasure
import Mathlib.Analysis.Matrix.PosDef
import TauCeti.LinearAlgebra.Matrix.Hankel.Atomic
import TauCeti.LinearAlgebra.Matrix.Hankel.Truncated
import TauCeti.MeasureTheory.Function.PolynomialMemLp
import TauCeti.MeasureTheory.Measure.Prokhorov
import TauCeti.MeasureTheory.Measure.Tight.Moment
import TauCeti.Probability.Moments.WeakConvergence
import TauCeti.Topology.Compactness.Compact

/-!
# Hamburger's moment theorem

A real sequence `m` is the moment sequence of some measure on `ℝ` if and only if its infinite
Hankel matrix `(m (i + j))_{i,j ∈ ℕ}` is positive semidefinite.

Two steps are of independent use. A sequence has a representing measure as soon as it has one up to
every degree, with no compatibility between the truncated solutions: all measures representing `m`
up to degree `2` have mass `m 0` and second moment `m 2`, so they form a tight family, and any weak
cluster point of the truncated solutions represents `m`. And the truncated problem is solvable in
every degree when all Hankel sections are positive definite; when one of them is singular, `m` is
the moment sequence of finitely many atoms.

The representing measure need not be unique: the log-normal law shares its moments with other
measures (`TauCeti.Probability.not_isMomentDeterminate_logNormalMeasure`).

## Main results

* `TauCeti.exists_represents_iff_forall_exists_representsUpTo`: a sequence has a representing
  measure iff it has one up to every degree.
* `TauCeti.posSemidef_hankel_iff_exists_represents`: Hamburger's theorem.
* `TauCeti.exists_represents_of_tendsto`: a pointwise limit of represented sequences is
  represented.

## References

* K. Schmüdgen, *Ten Lectures on the Moment Problem*, arXiv:2008.12698, Theorem 1.12, pp. 14–15.
* J. Stochel, *Solving the truncated moment problem solves the full moment problem*, Glasgow
  Math. J. 43 (2001), 335–341, for
  `TauCeti.exists_represents_iff_forall_exists_representsUpTo`.
-/

public section

open MeasureTheory Filter
open scoped Topology ENNReal

namespace TauCeti

variable {m : ℕ → ℝ}

/-- The finite measures representing `m` up to degree `2` have compact closure in the topology of
weak convergence: they have the same mass and the same second moment. -/
private theorem isCompact_closure_setOf_representsUpTo_two (m : ℕ → ℝ) :
    IsCompact (closure {μ : FiniteMeasure ℝ | RepresentsUpTo μ m 2}) := by
  refine isCompact_closure_of_isTightMeasureSet_of_mass_le (C := (m 0).toNNReal)
    (isTightMeasureSet_of_lintegral_edist_rpow_le 0 two_pos (C := ENNReal.ofReal (m 2))
      ENNReal.ofReal_ne_top ?_) fun μ hμ => ?_
  · rintro _ ⟨μ, hμ, rfl⟩
    rw [← hμ.integral_pow le_rfl, ofReal_integral_eq_lintegral_ofReal (hμ.integrable_pow le_rfl)
      (ae_of_all _ sq_nonneg)]
    refine (lintegral_congr fun x => ?_).le
    rw [edist_dist, dist_zero_right, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg x) zero_le_two,
      Real.rpow_two, Real.norm_eq_abs, sq_abs]
  · have h0 : ((μ.mass : NNReal) : ℝ) = m 0 := by
      simpa [measureReal_def, ← FiniteMeasure.ennreal_mass] using hμ.integral_pow (Nat.zero_le 2)
    rw [← h0, Real.toNNReal_coe]

/-- **Solving the truncated moment problems solves the full moment problem.** A real sequence has a
representing measure as soon as it has one up to every degree. -/
theorem exists_represents_iff_forall_exists_representsUpTo :
    (∃ μ : Measure ℝ, Represents μ m) ↔ ∀ d, ∃ μ : Measure ℝ, RepresentsUpTo μ m d := by
  refine ⟨fun ⟨μ, h⟩ d => ⟨μ, h.representsUpTo d⟩, fun h => ?_⟩
  choose μ hμ using h
  let μs : ℕ → FiniteMeasure ℝ := fun d => ⟨μ d, (hμ d).isFiniteMeasure⟩
  have hμs {k d : ℕ} (hkd : k ≤ d) : RepresentsUpTo (μs d) m k := (hμ d).mono hkd
  -- a weak cluster point `ν` of the truncated solutions, along an ultrafilter
  let U : Ultrafilter ℕ := hyperfilter ℕ
  have hU (k : ℕ) : ∀ᶠ d in U, k ≤ d := Nat.hyperfilter_le_atTop (eventually_ge_atTop k)
  obtain ⟨ν, -, hν⟩ := IsCompact.exists_tendsto_of_eventually_mem
    (isCompact_closure_setOf_representsUpTo_two m)
    ((hU 2).mono fun d hd => subset_closure (hμs hd))
  have hint (k : ℕ) : ∀ᶠ d in U, Integrable (fun x : ℝ => x ^ (2 * k)) (μs d : Measure ℝ) :=
    (hU (2 * k)).mono fun d hd => (hμs hd).integrable_pow le_rfl
  have hle (k : ℕ) : ∀ᶠ d in U, ∫ x, x ^ (2 * k) ∂(μs d : Measure ℝ) ≤ m (2 * k) :=
    (hU (2 * k)).mono fun d hd => ((hμs hd).integral_pow le_rfl).le
  refine ⟨ν, represents_iff.mpr fun k => ⟨integrable_pow_of_integrable_pow_two_mul (k := k)
    (by omega) (FiniteMeasure.integrable_pow_two_mul_of_tendsto hν (hint k) (hle k)), ?_⟩⟩
  exact tendsto_nhds_unique (FiniteMeasure.tendsto_integral_pow_of_tendsto hν (hint (k + 1))
    (hle (k + 1)) (by omega)) (tendsto_const_nhds.congr' ((hU k).mono fun d hd =>
      ((hμs hd).integral_pow le_rfl).symm))

/-- **Hamburger's theorem.** The infinite Hankel matrix `(m (i + j))_{i,j ∈ ℕ}` of a real sequence
`m` is positive semidefinite if and only if some measure on `ℝ` represents `m`. -/
theorem posSemidef_hankel_iff_exists_represents (m : ℕ → ℝ) :
    (Matrix.of fun i j : ℕ => m (i + j)).PosSemidef ↔ ∃ μ : Measure ℝ, Represents μ m := by
  refine ⟨fun hm => ?_, fun ⟨_, h⟩ => h.posSemidef_hankel⟩
  by_cases hpd : ∀ n, (hankelMatrix m n).PosDef
  · refine exists_represents_iff_forall_exists_representsUpTo.mpr fun d => ?_
    obtain ⟨μ, hμ⟩ := exists_representsUpTo_iff.mpr ⟨(hpd (d + 1)).posSemidef, .inl (hpd (d + 1))⟩
    exact ⟨μ, hμ.mono (by omega)⟩
  · push Not at hpd
    obtain ⟨n, hn⟩ := hpd
    obtain ⟨s, w, -, hw, hmk, -⟩ := exists_atomic_of_not_posDef hm hn
    rw [funext hmk]
    exact ⟨_, represents_sum_smul_dirac s fun x hx => (hw x hx).le⟩

/-- **Limits of moment sequences are moment sequences.** If `μ i` represents `m' i` for every `i`
and `m' i n → m n` for every `n`, then some measure represents `m`: positive semidefiniteness of the
Hankel matrices passes to the limit, and Hamburger's theorem applies. -/
theorem exists_represents_of_tendsto {ι : Type*} {l : Filter ι} [l.NeBot] {μ : ι → Measure ℝ}
    {m' : ι → ℕ → ℝ} (h : ∀ i, Represents (μ i) (m' i))
    (hm : ∀ n, Tendsto (fun i => m' i n) l (𝓝 (m n))) : ∃ ρ : Measure ℝ, Represents ρ m :=
  (posSemidef_hankel_iff_exists_represents m).1 <| isClosed_setOfPred_posSemidef.mem_of_tendsto
    (f := fun i => Matrix.of fun j k : ℕ => m' i (j + k))
    (tendsto_pi_nhds.2 fun j => tendsto_pi_nhds.2 fun k => hm (j + k))
    (Eventually.of_forall fun i => (h i).posSemidef_hankel)

/-! ### Checks -/

/-- No measure of mass `1` has first moment `2` and second moment `1`: the Hankel section of size
`2` has determinant `-3`. -/
example (h0 : m 0 = 1) (h1 : m 1 = 2) (h2 : m 2 = 1) : ¬ ∃ μ : Measure ℝ, Represents μ m := by
  rw [← posSemidef_hankel_iff_exists_represents,
    posSemidef_hankel_iff_forall_posSemidef_hankelMatrix]
  intro h
  have := (h 2).det_nonneg
  rw [det_hankelMatrix, hankelDet_two, h0, h1, h2] at this
  norm_num at this

end TauCeti
