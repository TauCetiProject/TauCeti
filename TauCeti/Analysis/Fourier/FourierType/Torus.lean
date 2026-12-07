/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Fourier.AddCircleMulti
public import TauCeti.Analysis.Fourier.FourierType.Basic
public import TauCeti.Analysis.Fourier.PeriodicSinc
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Fourier.FourierType.Duality
import TauCeti.Analysis.Fourier.HausdorffYoung.UnitAddTorus
import TauCeti.Analysis.Fourier.Monomial
import TauCeti.Analysis.Fourier.Torus.FourierCoeff
import TauCeti.Analysis.Fourier.Torus.LatticeCube
import TauCeti.Analysis.Normed.Lp.MeasurableSpace
import TauCeti.MeasureTheory.Function.Lp.BochnerDual
import TauCeti.MeasureTheory.Function.Lp.Duality
import TauCeti.MeasureTheory.Function.LpSeminorm.Count
import TauCeti.MeasureTheory.Integral.Bochner.SumMeasure
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus

/-!
# Fourier type on the torus and on the lattice

Let `X` be a complex Banach space, `d` a finite index type and `1 ≤ p, q ≤ ∞`. On the torus
`𝕋ᵈ = (ℝ / ℤ)ᵈ` with its Haar probability measure, a constant `A` is a *torus bound* for `X` at
`(p, q)` (`TauCeti.TorusBound X d p q A`) if the Fourier coefficients of every `f ∈ Lᵖ(𝕋ᵈ; X)`
satisfy `‖f̂‖_{ℓ^q(ℤᵈ; X)} ≤ A ‖f‖_{Lᵖ(𝕋ᵈ; X)}`. It is a *lattice bound* for `X` at `(p, q)`
(`TauCeti.LatticeBound X d p q A`) if every trigonometric polynomial `P = ∑ₙ eₙ • c n` with
finitely supported coefficients `c : ℤᵈ →₀ X` satisfies `‖P‖_{L^q(𝕋ᵈ; X)} ≤ A ‖c‖_{ℓᵖ(ℤᵈ; X)}`.
For `q = p'` the conjugate exponent, these are the Fourier type bounds of `X` on the compact group
`𝕋ᵈ` and on its dual group `ℤᵈ`. For the scalar field the constant `1` is both a torus and a
lattice bound when `1 ≤ p ≤ 2`, by the Hausdorff–Young inequality on the torus
(`TauCeti.torusBound_complex`, `TauCeti.latticeBound_complex`).

This file compares these bounds with the Fourier bounds `TauCeti.FourierBound X (ℝᵈ) p q A` of the
Euclidean Fourier transform, in both directions.

* `TauCeti.latticeBound_strongDual_iff_torusBound`: for conjugate exponents `p` and `q`, the
  lattice bounds of the dual `X⋆` are exactly the torus bounds of `X`. Pairing the Fourier
  coefficients of `f` with finitely many functionals `c n` is integrating `f` against the
  trigonometric polynomial `∑ₙ e₋ₙ • c n`. The finitely supported sequences norm `ℓ^q(ℤᵈ; X)`, and
  the simple functions norm `L^q(𝕋ᵈ; X⋆)`, so Hölder's inequality on either side gives the bound
  on the other.
* `TauCeti.FourierBound.latticeBound`: for conjugate exponents `1 < p < ∞` and `q`, a Fourier bound
  `A` for `X` on `ℝᵈ` gives the lattice bound `C_q^(-d/q) A`, where `C_q > 0` is the infimum over a
  period of the periodized `q`-th powers of `sinc` (`TauCeti.sincLower`). The function equal to
  `c k` on the lattice cube `[0, 1]ᵈ - k` has `Lᵖ` norm `‖c‖_p`
  (`TauCeti.eLpNorm_finsupp_sum_indicator_Ioc`), and the `L^q` norm of its Fourier transform is at
  least `C_q^(d/q) ‖∑ₙ eₙ • c n‖_q`
  (`TauCeti.sincLower_rpow_mul_eLpNorm_le_eLpNorm_fourier_sum_indicator_cube`).
* `TauCeti.FourierBound.torusBound`: under the same hypotheses, `A` gives the torus bound
  `C_q^(-d/q) A`. The Fourier bound passes to the dual `X⋆` (`TauCeti.FourierBound.strongDual`),
  gives a lattice bound for `X⋆`, and hence a torus bound for `X`.
* `TauCeti.TorusBound.fourierBound`: conversely, for conjugate exponents `p < ∞` and `q`, a torus
  bound `A` is a Fourier bound on `ℝᵈ` with the same constant, so `F_d(X) ≤ F_{𝕋ᵈ}(X)`. For `f` in
  `L¹ ∩ Lᵖ(ℝᵈ; X)` and `R > 0`, rescale the restriction of `f` to the cube `[-R/2, R/2]ᵈ` to a
  function on the unit torus. Its Fourier coefficients are `R⁻ᵈ` times the samples
  `𝓕 f_R (n / R)` of the Fourier transform of the cut-off function `f_R`, and its `Lᵖ` norm is at
  most `R^(-d/p) ‖f‖_p`.
  For conjugate exponents the powers of `R` cancel, so the torus bound bounds the `L^q` norm of the
  step function equal to `𝓕 f_R (n / R)` on the cell `∏ᵢ [nᵢ / R, (nᵢ + 1) / R)` by `A ‖f‖_p`.
  As `R → ∞` these step functions converge pointwise to `𝓕 f`, and Fatou's lemma gives
  `‖𝓕 f‖_q ≤ A ‖f‖_p`.
* `TauCeti.exists_fourierBound_iff_exists_torusBound`: for conjugate exponents `1 < p < ∞` and
  `q`, a complex Banach space has a Fourier bound on `ℝᵈ` exactly when it has a torus bound.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces, Volume I:
  Martingales and Littlewood–Paley Theory*, Section 2.4, on Fourier type and the passage between
  `ℝᵈ`, the torus and the lattice.
-/

public section

noncomputable section

open MeasureTheory Set UnitAddTorus
open scoped ENNReal NNReal FourierTransform

namespace TauCeti

variable {d : Type*} [Fintype d] {X : Type*} [NormedAddCommGroup X]

/-! ### Torus and lattice bounds -/

/-- `A` is a *torus bound* for the complex normed space `X` at the exponents `(p, q)` on the torus
`𝕋ᵈ = (ℝ / ℤ)ᵈ` with its Haar probability measure: the Fourier coefficients of every
`f ∈ Lᵖ(𝕋ᵈ; X)` satisfy `‖f̂‖_{ℓ^q(ℤᵈ; X)} ≤ A ‖f‖_{Lᵖ(𝕋ᵈ; X)}`. For `q = p'` the conjugate exponent
this says that the Fourier coefficient map `Lᵖ(𝕋ᵈ; X) → ℓ^{p'}(ℤᵈ; X)` is bounded with norm at
most `A`.

The notion is meant for Banach spaces. For an incomplete `X` the Bochner integral vanishes, so
every Fourier coefficient is `0` and every `A` (even `0`) is a torus bound. As for
`TauCeti.FourierBound`, the predicate itself does not assume `[CompleteSpace X]` because its body
does not use it; the results below that need the Fourier coefficients to be meaningful assume
it. -/
def TorusBound (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X] (d : Type*) [Fintype d]
    (p q : ℝ≥0∞) (A : ℝ≥0) : Prop :=
  ∀ f : UnitAddTorus d → X, MemLp f p →
    eLpNorm (mFourierCoeff f) q Measure.count ≤ A * eLpNorm f p volume

/-- `A` is a *lattice bound* for the complex normed space `X` at the exponents `(p, q)` on the
lattice `ℤᵈ`: every trigonometric polynomial `P = ∑ₙ eₙ • c n` on the torus `𝕋ᵈ` with finitely
supported coefficients `c : ℤᵈ →₀ X` satisfies `‖P‖_{L^q(𝕋ᵈ; X)} ≤ A ‖c‖_{ℓᵖ(ℤᵈ; X)}`. This is
the bound for the Fourier transform `ℓᵖ(ℤᵈ; X) → L^q(𝕋ᵈ; X)` of the lattice, on finitely
supported sequences. -/
def LatticeBound (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X] (d : Type*) [Fintype d]
    (p q : ℝ≥0∞) (A : ℝ≥0) : Prop :=
  ∀ c : (d → ℤ) →₀ X,
    eLpNorm (fun t : UnitAddTorus d ↦ c.sum fun n x ↦ mFourier n t • x) q volume ≤
      A * eLpNorm c p Measure.count

variable [NormedSpace ℂ X] {p q : ℝ≥0∞} {A B : ℝ≥0}

/-- Unfolding `TauCeti.TorusBound`: `A` is a torus bound exactly when `‖f̂‖_q ≤ A ‖f‖_p` for every
`f ∈ Lᵖ(𝕋ᵈ; X)`. -/
theorem torusBound_iff : TorusBound X d p q A ↔ ∀ f : UnitAddTorus d → X, MemLp f p →
    eLpNorm (mFourierCoeff f) q Measure.count ≤ A * eLpNorm f p volume :=
  Iff.rfl

/-- A torus bound bounds the Fourier coefficients: `‖f̂‖_q ≤ A ‖f‖_p` for `f ∈ Lᵖ(𝕋ᵈ; X)`. -/
theorem TorusBound.eLpNorm_mFourierCoeff_le (h : TorusBound X d p q A) {f : UnitAddTorus d → X}
    (hf : MemLp f p) : eLpNorm (mFourierCoeff f) q Measure.count ≤ A * eLpNorm f p volume :=
  h f hf

/-- A larger constant is again a torus bound. -/
theorem TorusBound.mono (h : TorusBound X d p q A) (hAB : A ≤ B) : TorusBound X d p q B :=
  fun f hf ↦ (h f hf).trans (by gcongr)

/-- Unfolding `TauCeti.LatticeBound`: `A` is a lattice bound exactly when `‖∑ₙ eₙ • c n‖_q ≤
A ‖c‖_p` for every finitely supported `c : ℤᵈ →₀ X`. -/
theorem latticeBound_iff : LatticeBound X d p q A ↔ ∀ c : (d → ℤ) →₀ X,
    eLpNorm (fun t : UnitAddTorus d ↦ c.sum fun n x ↦ mFourier n t • x) q volume ≤
      A * eLpNorm c p Measure.count :=
  Iff.rfl

/-- A lattice bound bounds the trigonometric polynomials: `‖∑ₙ eₙ • c n‖_q ≤ A ‖c‖_p`. -/
theorem LatticeBound.eLpNorm_finsupp_sum_mFourier_smul_le (h : LatticeBound X d p q A)
    (c : (d → ℤ) →₀ X) :
    eLpNorm (fun t : UnitAddTorus d ↦ c.sum fun n x ↦ mFourier n t • x) q volume ≤
      A * eLpNorm c p Measure.count :=
  h c

/-- A larger constant is again a lattice bound. -/
theorem LatticeBound.mono (h : LatticeBound X d p q A) (hAB : A ≤ B) : LatticeBound X d p q B :=
  fun c ↦ (h c).trans (by gcongr)

/-- **Hausdorff–Young on the torus.** For conjugate exponents `1 ≤ p ≤ 2` and `q`, the constant
`1` is a torus bound for the scalar field. -/
theorem torusBound_complex [p.HolderConjugate q] (hp : p ≤ 2) : TorusBound ℂ d p q 1 := by
  refine fun f _ ↦ ?_
  rw [ENNReal.coe_one, one_mul, ← ENNReal.HolderConjugate.conjExponent_eq (p := p) (q := q)]
  exact UnitAddTorus.eLpNorm_mFourierCoeff_le f (ENNReal.HolderConjugate.one_le p q) hp

/-- **Hausdorff–Young on the lattice.** For conjugate exponents `1 ≤ p ≤ 2` and `q`, the constant
`1` is a lattice bound for the scalar field. -/
theorem latticeBound_complex [p.HolderConjugate q] (hp : p ≤ 2) : LatticeBound ℂ d p q 1 := by
  refine fun c ↦ ?_
  rw [ENNReal.coe_one, one_mul, ← ENNReal.HolderConjugate.conjExponent_eq (p := p) (q := q)]
  exact UnitAddTorus.eLpNorm_sum_mFourier_smul_le c.support c
    (ENNReal.HolderConjugate.one_le p q) hp

/-! ### From Euclidean space to the lattice -/

/-- **Euclidean Fourier bounds give lattice bounds.** For conjugate exponents `1 < p < ∞` and `q`,
a Fourier bound `A` for the complex Banach space `X` on `ℝᵈ` gives the lattice bound
`C_q^(-d/q) A` on `ℤᵈ`, where `C_q > 0` is the infimum over a period of the periodized `q`-th
powers of `sinc` (`TauCeti.sincLower`). -/
theorem FourierBound.latticeBound [CompleteSpace X] [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    [p.HolderConjugate q] (hp : 1 < p) (hp_top : p ≠ ∞)
    (h : FourierBound X (EuclideanSpace ℝ d) p q A) :
    LatticeBound X d p q
      (A * (sincLower q.toReal ^ (-(Fintype.card d : ℝ) / q.toReal)).toNNReal) := by
  have hq : 1 < q := (ENNReal.HolderConjugate.lt_top_iff_one_lt p q).1 hp_top.lt_top
  have hq_top : q ≠ ∞ := (ENNReal.HolderConjugate.ne_top_iff_ne_one q p).2 hp.ne'
  have hC : 0 < sincLower q.toReal := sincLower_pos (by
    simpa using ENNReal.toReal_strict_mono hq_top hq)
  refine fun c ↦ ?_
  -- The function `f` equal to `c k` on the cube `[0, 1]ᵈ - k` satisfies
  -- `C_q^(d/q) ‖∑ₙ eₙ • c n‖_q ≤ ‖𝓕 f‖_q ≤ A ‖f‖_p = A ‖c‖_p`.
  have hcube := sincLower_rpow_mul_eLpNorm_le_eLpNorm_fourier_sum_indicator_cube one_pos
    (ENNReal.HolderConjugate.inv_add_inv_eq_one p q) hq hq_top c
  simp only [div_one, Real.one_rpow, one_smul] at hcube
  have hfourier := h.eLpNorm_fourier_le (memLp_one_iff_integrable.1
    (memLp_finsupp_sum_indicator_Icc 1 c)) (memLp_finsupp_sum_indicator_Icc p c)
  rw [eLpNorm_congr_ae (finsupp_sum_indicator_Icc_ae_eq c),
    eLpNorm_finsupp_sum_indicator_Ioc (zero_lt_one.trans hp).ne' hp_top] at hfourier
  -- Divide by `C_q^(d/q)`.
  have hinv : ENNReal.ofReal (sincLower q.toReal ^ (-(Fintype.card d : ℝ) / q.toReal)) *
      ENNReal.ofReal (sincLower q.toReal ^ ((Fintype.card d : ℝ) / q.toReal)) = 1 := by
    rw [← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add hC, neg_div, neg_add_cancel,
      Real.rpow_zero, ENNReal.ofReal_one]
  calc eLpNorm (fun t : UnitAddTorus d ↦ c.sum fun n x ↦ mFourier n t • x) q volume
      = ENNReal.ofReal (sincLower q.toReal ^ (-(Fintype.card d : ℝ) / q.toReal)) *
          (ENNReal.ofReal (sincLower q.toReal ^ ((Fintype.card d : ℝ) / q.toReal)) *
            eLpNorm (fun t : UnitAddTorus d ↦ c.sum fun n x ↦ mFourier n t • x) q volume) := by
        rw [← mul_assoc, hinv, one_mul]
    _ ≤ ENNReal.ofReal (sincLower q.toReal ^ (-(Fintype.card d : ℝ) / q.toReal)) *
          (A * eLpNorm c p Measure.count) :=
        mul_le_mul_of_nonneg_left (hcube.trans hfourier) zero_le
    _ = ↑(A * (sincLower q.toReal ^ (-(Fintype.card d : ℝ) / q.toReal)).toNNReal) *
          eLpNorm c p Measure.count := by
        rw [ENNReal.coe_mul, ENNReal.ofReal]
        ring

/-! ### Duality between the torus and the lattice -/

/-- The trigonometric polynomial with the reflected coefficients `n ↦ c (-n)`. -/
private theorem finsupp_sum_mFourier_neg_smul {E : Type*} [AddCommMonoid E] [Module ℂ E]
    (c : (d → ℤ) →₀ E) (t : UnitAddTorus d) :
    (c.sum fun n x ↦ mFourier (-n) t • x) =
      (c.equivMapDomain (Equiv.neg _)).sum fun n x ↦ mFourier n t • x := by
  simp only [Finsupp.sum_equivMapDomain, Equiv.neg_apply]

variable [CompleteSpace X]

/-- Pairing the Fourier coefficients of an integrable `f` with finitely many functionals `c n` is
integrating `f` against the trigonometric polynomial `∑ₙ e₋ₙ • c n`. -/
private theorem finsupp_sum_apply_mFourierCoeff {f : UnitAddTorus d → X} (hf : Integrable f)
    (c : (d → ℤ) →₀ StrongDual ℂ X) :
    (c.sum fun n φ ↦ φ (mFourierCoeff f n)) =
      ∫ t, (c.sum fun n φ ↦ mFourier (-n) t • φ) (f t) := by
  have hint (n : d → ℤ) : Integrable fun t ↦ mFourier (-n) t • c n (f t) :=
    ((c n).integrable_comp hf).bdd_smul 1 (mFourier (-n)).continuous.aestronglyMeasurable
      (Filter.Eventually.of_forall fun t ↦ (norm_mFourier_apply _ t).le)
  have hpt (t : UnitAddTorus d) : (c.sum fun n φ ↦ mFourier (-n) t • φ) (f t) =
      ∑ n ∈ c.support, mFourier (-n) t • c n (f t) := by
    simp [Finsupp.sum]
  simp_rw [hpt]
  rw [integral_finsetSum _ fun n _ ↦ hint n]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  dsimp only
  rw [(c n).map_mFourierCoeff hf, UnitAddTorus.mFourierCoeff_eq_integral_volume]

/-- **Lattice bounds for the dual give torus bounds.** For conjugate exponents `p` and `q`, a
lattice bound `A` for the dual `X⋆` of a complex Banach space `X` at `(p, q)` is a torus bound
for `X` at `(p, q)`. -/
theorem TorusBound.of_latticeBound_strongDual [p.HolderConjugate q]
    (h : LatticeBound (StrongDual ℂ X) d p q A) : TorusBound X d p q A := by
  intro f hf
  have hfi : Integrable f := hf.integrable (ENNReal.HolderConjugate.one_le p q)
  -- Test the Fourier coefficients against the integrable simple functions `g : ℤᵈ → X⋆`.
  refine StronglyMeasurable.of_discrete.aestronglyMeasurable
    |>.eLpNorm_le_of_forall_enorm_integral_apply_le (Y := (⊤ : Submodule ℂ (StrongDual ℂ X)))
      (fun x r hr ↦ ?_) (q' := p)
      fun g _ hg ↦ ?_
  · obtain ⟨φ, hφ, hφx⟩ := exists_dual_vector'' ℂ x
    exact ⟨φ, Submodule.mem_top, hφ, by simpa [hφx] using hr⟩
  -- Such a test function is finitely supported.
  have hfin : (Function.support g).Finite := Measure.count_apply_lt_top.1
    (g.measure_support_lt_top_of_integrable hg)
  set c : (d → ℤ) →₀ StrongDual ℂ X := Finsupp.ofSupportFinite g hfin
  have hgc : ∫ n, g n (mFourierCoeff f n) ∂Measure.count =
      c.sum fun n φ ↦ φ (mFourierCoeff f n) := by
    rw [Finsupp.sum, ← Finsupp.ofSupportFinite_coe (hf := hfin)]
    exact integral_count_eq_sum fun n hn ↦ by
      rw [Finsupp.notMem_support_iff.1 hn, zero_apply]
  rw [hgc, finsupp_sum_apply_mFourierCoeff hfi]
  simp_rw [finsupp_sum_mFourier_neg_smul]
  calc ‖∫ t, ((c.equivMapDomain (Equiv.neg _)).sum fun n φ ↦ mFourier n t • φ) (f t)‖ₑ
      ≤ eLpNorm (fun t ↦ ((c.equivMapDomain (Equiv.neg _)).sum
          fun n φ ↦ mFourier n t • φ) (f t)) 1 volume :=
        (eNorm_integral_le_lintegral_eNorm _).trans lintegral_eNorm_le_eLpNorm_one
    -- Hölder's inequality for the pairing of `X⋆` with `X`.
    _ ≤ 1 * eLpNorm (fun t ↦ (c.equivMapDomain (Equiv.neg _)).sum
          fun n φ ↦ mFourier n t • φ) q volume * eLpNorm f p volume :=
        eLpNorm_le_eLpNorm_mul_eLpNorm_of_norm_of_pos (fun (φ : StrongDual ℂ X) x ↦ φ x) 1
          isBoundedBilinearMap_apply.continuous
          (ae_of_all _ fun t ↦ by simpa using (_ : StrongDual ℂ X).le_opNorm (f t)) zero_lt_one
    _ ≤ 1 * (A * eLpNorm (c.equivMapDomain (Equiv.neg _)) p Measure.count) *
          eLpNorm f p volume := by
        gcongr
        exact h _
    _ = A * eLpNorm f p volume * eLpNorm g p Measure.count := by
        rw [show ⇑(c.equivMapDomain (Equiv.neg _)) = fun n ↦ c ((Equiv.neg _).symm n) from
          funext (Finsupp.equivMapDomain_apply _ c), eLpNorm_comp_equiv_count,
          Finsupp.ofSupportFinite_coe]
        ring

/-- **Torus bounds give lattice bounds for the dual.** For conjugate exponents `p` and `q`, a torus
bound `A` for a complex Banach space `X` at `(p, q)` is a lattice bound for its dual `X⋆` at
`(p, q)`. -/
theorem TorusBound.latticeBound_strongDual [p.HolderConjugate q] (h : TorusBound X d p q A) :
    LatticeBound (StrongDual ℂ X) d p q A := by
  intro c
  have hcont : Continuous fun t : UnitAddTorus d ↦ c.sum fun n φ ↦ mFourier n t • φ :=
    continuous_finsetSum _ fun n _ ↦ (mFourier n).continuous.smul continuous_const
  -- Test the trigonometric polynomial against the integrable simple functions `g : 𝕋ᵈ → X`.
  refine hcont.aestronglyMeasurable.eLpNorm_le_of_forall_enorm_integral_apply_simpleFunc_le
    (p := p) fun g hg ↦ ?_
  have hpair := finsupp_sum_apply_mFourierCoeff hg (c.equivMapDomain (Equiv.neg _))
  simp only [Finsupp.sum_equivMapDomain, Equiv.neg_apply, neg_neg] at hpair
  rw [← hpair, Finsupp.sum, ← integral_count_eq_sum fun n hn ↦ by
    rw [Finsupp.notMem_support_iff.1 hn, zero_apply]]
  calc ‖∫ n, c n (mFourierCoeff g (-n)) ∂Measure.count‖ₑ
      ≤ eLpNorm (fun n ↦ c n (mFourierCoeff g (-n))) 1 Measure.count :=
        (eNorm_integral_le_lintegral_eNorm _).trans lintegral_eNorm_le_eLpNorm_one
    -- Hölder's inequality on `ℤᵈ` for the pairing of `X⋆` with `X`.
    _ ≤ 1 * eLpNorm c p Measure.count *
          eLpNorm (fun n ↦ mFourierCoeff g (-n)) q Measure.count :=
        eLpNorm_le_eLpNorm_mul_eLpNorm_of_norm_of_pos (fun (φ : StrongDual ℂ X) x ↦ φ x) 1
          isBoundedBilinearMap_apply.continuous
          (ae_of_all _ fun n ↦ by simpa using (c n).le_opNorm (mFourierCoeff g (-n))) zero_lt_one
    _ ≤ 1 * eLpNorm c p Measure.count * (A * eLpNorm g p volume) := by
        rw [eLpNorm_comp_neg_count]
        gcongr
        exact h.eLpNorm_mFourierCoeff_le (g.memLp_of_isFiniteMeasure p volume)
    _ = A * eLpNorm c p Measure.count * eLpNorm g p volume := by ring

/-- **Torus–lattice duality.** For conjugate exponents `p` and `q`, the lattice bounds for the dual
`X⋆` of a complex Banach space `X` at `(p, q)` are exactly its torus bounds at `(p, q)`. -/
theorem latticeBound_strongDual_iff_torusBound [p.HolderConjugate q] :
    LatticeBound (StrongDual ℂ X) d p q A ↔ TorusBound X d p q A :=
  ⟨TorusBound.of_latticeBound_strongDual, TorusBound.latticeBound_strongDual⟩

/-! ### From Euclidean space to the torus -/

/-- **Euclidean Fourier bounds give torus bounds.** For conjugate exponents `1 < p < ∞` and `q`, a
Fourier bound `A` for the complex Banach space `X` on `ℝᵈ` gives the torus bound `C_q^(-d/q) A`
on `𝕋ᵈ`, where `C_q > 0` is the infimum over a period of the periodized `q`-th powers of `sinc`
(`TauCeti.sincLower`). -/
theorem FourierBound.torusBound [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q] (hp : 1 < p)
    (hp_top : p ≠ ∞) (h : FourierBound X (EuclideanSpace ℝ d) p q A) :
    TorusBound X d p q
      (A * (sincLower q.toReal ^ (-(Fintype.card d : ℝ) / q.toReal)).toNNReal) :=
  .of_latticeBound_strongDual ((h.strongDual hp_top).latticeBound hp hp_top)

/-! ### From the torus to Euclidean space -/

section TorusToEuclidean

open Filter Topology
open scoped RealInnerProductSpace

omit [Fintype d] in
/-- The centred representative of a point of the torus in `(-1/2, 1/2]ᵈ`, scaled by `R`. -/
private def cubeRep (R : ℝ) (t : UnitAddTorus d) : EuclideanSpace ℝ d :=
  R • (toEuclideanSpaceIoc t - WithLp.toLp 2 fun _ ↦ (1 / 2 : ℝ))

omit [Fintype d] in
/-- The cube `[-R/2, R/2]ᵈ`. -/
private def cubeSet (R : ℝ) : Set (EuclideanSpace ℝ d) :=
  {y | ∀ i, y i ∈ Icc (-(R / 2)) (R / 2)}

omit [Fintype d] in
/-- The lattice point indexing the cell `∏ᵢ [nᵢ / R, (nᵢ + 1) / R)` containing `ξ`. -/
private def floorIdx (R : ℝ) (ξ : EuclideanSpace ℝ d) : d → ℤ :=
  fun i ↦ ⌊R * ξ i⌋

omit [Fintype d] in
private theorem measurableSet_cubeSet [Finite d] (R : ℝ) : MeasurableSet (cubeSet (d := d) R) :=
  PiLp.measurableSet_setOf_forall_mem fun _ ↦ measurableSet_Icc

private theorem aemeasurable_cubeRep (R : ℝ) :
    AEMeasurable (cubeRep R) (volume : Measure (UnitAddTorus d)) :=
  ((measurable_const_smul R).comp
    (measurableEmbedding_toEuclideanSpaceIoc.measurable.sub_const _)).aemeasurable

omit [Fintype d] in
private theorem measurable_floorIdx [Finite d] (R : ℝ) : Measurable (floorIdx (d := d) R) :=
  .of_eval fun i ↦ Int.measurable_floor.comp
    (measurable_const.mul (PiLp.continuous_apply 2 _ i).measurable)

/-- The scaled centred representatives carry the volume of the torus to `R⁻ᵈ` times Lebesgue
measure on the cube `[-R/2, R/2]ᵈ`. -/
private theorem map_cubeRep_volume {R : ℝ} (hR : 0 < R) :
    (volume : Measure (UnitAddTorus d)).map (cubeRep R) =
      ENNReal.ofReal ((R ^ Fintype.card d)⁻¹) • volume.restrict (cubeSet R) := by
  set c : EuclideanSpace ℝ d := WithLp.toLp 2 fun _ ↦ (1 / 2 : ℝ)
  set ψ : EuclideanSpace ℝ d → EuclideanSpace ℝ d := fun y ↦ R • (y - c)
  have hψ : Measurable ψ := (measurable_const_smul R).comp (measurable_sub_const c)
  have hpre : ψ ⁻¹' cubeSet R = {v : EuclideanSpace ℝ d | ∀ i, v i ∈ Icc (0 : ℝ) 1} := by
    ext y
    simp only [cubeSet, ψ, c, mem_preimage, mem_ofPred_eq, mem_Icc, PiLp.smul_apply,
      PiLp.sub_apply, smul_eq_mul]
    refine forall_congr' fun i ↦ ⟨fun h ↦ ⟨?_, ?_⟩, fun h ↦ ⟨?_, ?_⟩⟩ <;> nlinarith [h.1, h.2]
  have hrep : (volume : Measure (UnitAddTorus d)).map toEuclideanSpaceIoc =
      volume.restrict {v : EuclideanSpace ℝ d | ∀ i, v i ∈ Icc (0 : ℝ) 1} := by
    rw [TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle]
    exact (measurePreserving_toEuclideanSpaceIoc (d := d)).map_eq
  have hmap : (volume : Measure (EuclideanSpace ℝ d)).map ψ =
      ENNReal.ofReal ((R ^ Fintype.card d)⁻¹) • volume := by
    have h₁ : (volume : Measure (EuclideanSpace ℝ d)).map ψ =
        ((volume : Measure (EuclideanSpace ℝ d)).map (· - c)).map (R • ·) :=
      (Measure.map_map (measurable_const_smul R) (measurable_sub_const c)).symm
    rw [h₁, map_sub_right_eq_self, Measure.map_addHaar_smul _ hR.ne', finrank_euclideanSpace,
      abs_of_pos (by positivity)]
  -- By definition, `cubeRep R` is `ψ` after the representative map.
  have hcomp : cubeRep R = ψ ∘ toEuclideanSpaceIoc := rfl
  rw [hcomp, ← Measure.map_map hψ measurableEmbedding_toEuclideanSpaceIoc.measurable, hrep, ← hpre,
    ← Measure.restrict_map hψ (measurableSet_cubeSet R), hmap, Measure.restrict_smul]

private theorem aestronglyMeasurable_map_cubeRep {Y : Type*} [TopologicalSpace Y]
    {f : EuclideanSpace ℝ d → Y} (hf : AEStronglyMeasurable f volume) {R : ℝ} (hR : 0 < R) :
    AEStronglyMeasurable f ((volume : Measure (UnitAddTorus d)).map (cubeRep R)) := by
  rw [map_cubeRep_volume hR]
  exact hf.restrict.smul_measure _

omit [CompleteSpace X] in
/-- The Fourier coefficients of `f` read on the scaled torus are samples of the Fourier transform of
`f` cut off to the cube `[-R/2, R/2]ᵈ`, at the points `R⁻¹ n` of the dilated lattice. -/
private theorem norm_mFourierCoeff_comp_cubeRep
    {f : EuclideanSpace ℝ d → X} (hf : AEStronglyMeasurable f volume) {R : ℝ} (hR : 0 < R)
    (n : d → ℤ) :
    ‖mFourierCoeff (f ∘ cubeRep R) n‖ =
      (R ^ Fintype.card d)⁻¹ * ‖𝓕 ((cubeSet R).indicator f) (R⁻¹ • latticePoint n)‖ := by
  set c : EuclideanSpace ℝ d := WithLp.toLp 2 fun _ ↦ (1 / 2 : ℝ)
  set ξ : EuclideanSpace ℝ d := R⁻¹ • latticePoint n
  set u : ℂ := ((𝐞 (-⟪c, latticePoint n⟫) : Circle) : ℂ)
  set F : EuclideanSpace ℝ d → X := fun y ↦ u • (𝐞 (-⟪y, ξ⟫) • f y)
  -- On the torus, `e₋ₙ (t) = 𝐞 (-⟪c, n⟫) 𝐞 (-⟪y, ξ⟫)` at the scaled representative `y` of `t`.
  have hpt (t : UnitAddTorus d) : mFourier (-n) t • (f ∘ cubeRep R) t = F (cubeRep R t) := by
    have hrep : toEuclideanSpaceIoc t = R⁻¹ • cubeRep R t + c := by
      rw [cubeRep, inv_smul_smul₀ hR.ne', sub_add_cancel]
    have hm : mFourier (-n) t = 𝐞 ⟪R⁻¹ • cubeRep R t + c, latticePoint (-n)⟫ := by
      rw [← hrep, ← TauCeti.UnitAddTorus.mFourier_proj,
        _root_.UnitAddTorus.proj_toEuclideanSpaceIoc]
    simp only [hm, F, u, Function.comp_apply, Circle.smul_def, smul_smul, ← Circle.coe_mul,
      ← AddChar.map_add_eq_mul]
    congr 4
    simp only [ξ, latticePoint_neg, inner_neg_right, inner_add_left, real_inner_smul_left,
      real_inner_smul_right]
    ring
  have hF : AEStronglyMeasurable F (volume.map (cubeRep (d := d) R)) :=
    aestronglyMeasurable_map_cubeRep ((((Real.continuous_fourierChar.comp
      (by fun_prop)).aestronglyMeasurable).smul hf).const_smul u) hR
  rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume, integral_congr_ae (ae_of_all _ hpt),
    ← integral_map (aemeasurable_cubeRep R) hF, map_cubeRep_volume hR, integral_smul_measure,
    integral_smul, ← integral_indicator (measurableSet_cubeSet R), Real.fourier_eq]
  simp_rw [indicator_smul_apply]
  rw [norm_smul, norm_smul, Circle.norm_coe, one_mul, ENNReal.toReal_ofReal (by positivity),
    Real.norm_of_nonneg (by positivity)]

omit [NormedSpace ℂ X] [CompleteSpace X] in
/-- Read on the torus through the scaled representatives, `f` has `Lᵖ` norm `R^(-d/p)` times the
`Lᵖ` norm of `f` on the cube `[-R/2, R/2]ᵈ`. -/
private theorem eLpNorm_comp_cubeRep {f : EuclideanSpace ℝ d → X}
    (hf : AEStronglyMeasurable f volume) {R : ℝ} (hR : 0 < R) (p : ℝ≥0∞) :
    eLpNorm (f ∘ cubeRep R) p volume =
      ENNReal.ofReal ((R ^ Fintype.card d)⁻¹) ^ (1 / p).toReal *
        eLpNorm f p (volume.restrict (cubeSet R)) := by
  rw [← eLpNorm_map_measure (aestronglyMeasurable_map_cubeRep hf hR) (aemeasurable_cubeRep R),
    map_cubeRep_volume hR,
    eLpNorm_smul_measure_of_ne_zero (ENNReal.ofReal_pos.2 (by positivity)).ne', smul_eq_mul]

/-- The cells `∏ᵢ [nᵢ / R, (nᵢ + 1) / R)` all have volume `R⁻ᵈ`. -/
private theorem map_floorIdx_volume {R : ℝ} (hR : 0 < R) :
    (volume : Measure (EuclideanSpace ℝ d)).map (floorIdx R) =
      ENNReal.ofReal ((R ^ Fintype.card d)⁻¹) • Measure.count := by
  refine Measure.ext_of_singleton fun n ↦ ?_
  have hpre : floorIdx R ⁻¹' {n} =
      WithLp.ofLp ⁻¹' univ.pi fun i ↦ Ico ((n i : ℝ) / R) ((n i + 1) / R) := by
    ext ξ
    simp only [floorIdx, mem_preimage, mem_singleton_iff, funext_iff, mem_univ_pi, mem_Ico,
      Int.floor_eq_iff, div_le_iff₀ hR, lt_div_iff₀ hR, mul_comm R]
  rw [Measure.map_apply (measurable_floorIdx R) (measurableSet_singleton n), smul_apply,
    Measure.count_singleton, smul_eq_mul, mul_one, hpre,
    (PiLp.volume_preserving_ofLp d).measure_preimage
      (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico).nullMeasurableSet, Real.volume_pi_Ico]
  have hlen (i : d) : ((n i : ℝ) + 1) / R - n i / R = R⁻¹ := by
    field_simp
    ring
  simp_rw [hlen]
  rw [Finset.prod_const, Finset.card_univ, ← ENNReal.ofReal_pow (by positivity), inv_pow]

omit [Fintype d] in
/-- The lower left corners `R⁻¹ ⌊R ξ⌋` of the cells containing `ξ` tend to `ξ` as `R → ∞`. -/
private theorem tendsto_inv_smul_latticePoint_floorIdx {R : ℕ → ℝ} (hR : Tendsto R atTop atTop)
    (ξ : EuclideanSpace ℝ d) :
    Tendsto (fun k ↦ (R k)⁻¹ • latticePoint (floorIdx (R k) ξ)) atTop (𝓝 ξ) := by
  have hcoord (x : ℝ) : Tendsto (fun k ↦ (R k)⁻¹ * ⌊R k * x⌋) atTop (𝓝 x) := by
    have hinv : Tendsto (fun k ↦ x - (R k)⁻¹) atTop (𝓝 x) := by
      simpa using tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp hR)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hinv tendsto_const_nhds ?_ ?_ <;>
      filter_upwards [hR.eventually_gt_atTop 0] with k hk
    · have hx : x - (R k)⁻¹ = (R k)⁻¹ * (R k * x - 1) := by field_simp
      rw [hx]
      exact mul_le_mul_of_nonneg_left (by linarith [Int.lt_floor_add_one (R k * x)])
        (inv_nonneg.2 hk.le)
    · have hx : x = (R k)⁻¹ * (R k * x) := by field_simp
      conv_rhs => rw [hx]
      exact mul_le_mul_of_nonneg_left (Int.floor_le _) (inv_nonneg.2 hk.le)
  have h := ((PiLp.continuous_toLp 2 _).tendsto (WithLp.ofLp ξ)).comp
    (tendsto_pi_nhds.2 fun i ↦ hcoord (ξ i))
  convert h using 2 with k
  ext i
  simp [floorIdx, latticePoint_apply]

omit [CompleteSpace X] in
/-- As the cube `[-R/2, R/2]ᵈ` exhausts `ℝᵈ` and the frequencies converge, the Fourier transforms
of the cut-off functions converge, by dominated convergence. -/
private theorem tendsto_fourier_indicator_cubeSet
    {f : EuclideanSpace ℝ d → X} (hf : Integrable f) {R : ℕ → ℝ} (hR : Tendsto R atTop atTop)
    {ξ : ℕ → EuclideanSpace ℝ d} {ξ₀ : EuclideanSpace ℝ d} (hξ : Tendsto ξ atTop (𝓝 ξ₀)) :
    Tendsto (fun k ↦ 𝓕 ((cubeSet (R k)).indicator f) (ξ k)) atTop (𝓝 (𝓕 f ξ₀)) := by
  simp only [Real.fourier_eq]
  refine tendsto_integral_of_dominated_convergence (fun y ↦ ‖f y‖)
    (fun k ↦ ((Real.continuous_fourierChar.comp (by fun_prop)).aestronglyMeasurable).smul
      (hf.1.indicator (measurableSet_cubeSet _))) hf.norm
    (fun k ↦ ae_of_all _ fun y ↦ ?_) (ae_of_all _ fun y ↦ ?_)
  · rw [Circle.norm_smul]
    exact norm_indicator_le_norm_self f y
  · have hmem : ∀ᶠ k in atTop, (cubeSet (R k)).indicator f y = f y := by
      filter_upwards [hR.eventually_ge_atTop (2 * ‖y‖)] with k hk
      refine indicator_of_mem (fun i ↦ abs_le.1 ?_) f
      rw [← Real.norm_eq_abs]
      linarith [PiLp.norm_apply_le y i]
    have hlim := (((Real.continuous_fourierChar.comp (by fun_prop :
      Continuous fun w : EuclideanSpace ℝ d ↦ -⟪y, w⟫)).tendsto ξ₀).comp hξ).smul
        (tendsto_const_nhds (x := f y))
    exact hlim.congr' (hmem.mono fun k hk ↦ by simp only [Function.comp_apply, hk])

omit [CompleteSpace X] in
/-- **The Riemann sum step.** For `R > 0`, a torus bound `A` bounds the `L^q` norm of the step
function sampling the Fourier transform of `f` cut off to `[-R/2, R/2]ᵈ` at the corners of the
cells of side `R⁻¹`. -/
private theorem eLpNorm_fourier_indicator_cubeSet_floorIdx_le
    [p.HolderConjugate q] (h : TorusBound X d p q A) {f : EuclideanSpace ℝ d → X}
    (hf : MemLp f p) {R : ℝ} (hR : 0 < R) :
    eLpNorm (fun ξ ↦ 𝓕 ((cubeSet R).indicator f) (R⁻¹ • latticePoint (floorIdx R ξ))) q
      volume ≤ A * eLpNorm f p volume := by
  set c := ENNReal.ofReal ((R ^ Fintype.card d)⁻¹)
  have hc0 : c ≠ 0 := (ENNReal.ofReal_pos.2 (by positivity)).ne'
  have hct : c ≠ ∞ := ENNReal.ofReal_ne_top
  set G : (d → ℤ) → X := fun n ↦ 𝓕 ((cubeSet R).indicator f) (R⁻¹ • latticePoint n)
  -- The step function has the `ℓ^q` norm of the samples `G`, scaled by the cell volume.
  have h₁ : eLpNorm (G ∘ floorIdx R) q volume = c ^ (1 / q).toReal * eLpNorm G q Measure.count := by
    rw [← eLpNorm_map_measure StronglyMeasurable.of_discrete.aestronglyMeasurable
      (measurable_floorIdx R).aemeasurable, map_floorIdx_volume hR,
      eLpNorm_smul_measure_of_ne_zero hc0, smul_eq_mul]
  -- The samples are the Fourier coefficients of the rescaled function on the torus.
  have h₂ : eLpNorm (mFourierCoeff (f ∘ cubeRep R)) q Measure.count =
      c * eLpNorm G q Measure.count := by
    have hc : c = ‖((R ^ Fintype.card d)⁻¹ : ℝ)‖ₑ := (Real.eNorm_of_nonneg (by positivity)).symm
    rw [hc, ← eLpNorm_const_smul]
    exact eLpNorm_congr_norm_ae StronglyMeasurable.of_discrete.aestronglyMeasurable
      StronglyMeasurable.of_discrete.aestronglyMeasurable (ae_of_all _ fun n ↦ by
      rw [Pi.smul_apply, norm_smul, Real.norm_of_nonneg (by positivity),
        norm_mFourierCoeff_comp_cubeRep hf.aestronglyMeasurable hR])
  have h₃ : eLpNorm (f ∘ cubeRep R) p volume ≤ c ^ (1 / p).toReal * eLpNorm f p volume := by
    rw [eLpNorm_comp_cubeRep hf.aestronglyMeasurable hR]
    gcongr
    exact Measure.restrict_le_self
  have hmem : MemLp (f ∘ cubeRep R) p volume := h₃.trans_lt
    (ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg ENNReal.toReal_nonneg hct) hf.eLpNorm_lt_top)
  have hexp : (1 / q).toReal + (1 / p).toReal = 1 := by
    rw [one_div, one_div, ← ENNReal.toReal_add
      (ENNReal.inv_ne_top.2 (zero_lt_one.trans_le (ENNReal.HolderConjugate.one_le q p)).ne')
      (ENNReal.inv_ne_top.2 (zero_lt_one.trans_le (ENNReal.HolderConjugate.one_le p q)).ne'),
      add_comm, ENNReal.HolderConjugate.inv_add_inv_eq_one p q, ENNReal.toReal_one]
  calc eLpNorm (G ∘ floorIdx R) q volume
      = c ^ (1 / q).toReal * c⁻¹ * (c * eLpNorm G q Measure.count) := by
        rw [h₁, mul_assoc, ← mul_assoc c⁻¹, ENNReal.inv_mul_cancel hc0 hct, one_mul]
    _ ≤ c ^ (1 / q).toReal * c⁻¹ * (A * (c ^ (1 / p).toReal * eLpNorm f p volume)) := by
        rw [← h₂]
        gcongr
        exact (h.eLpNorm_mFourierCoeff_le hmem).trans (by gcongr)
    _ = A * eLpNorm f p volume * (c ^ (1 / q).toReal * c ^ (1 / p).toReal * c⁻¹) := by ring
    _ = A * eLpNorm f p volume := by
        rw [← ENNReal.rpow_add _ _ hc0 hct, hexp, ENNReal.rpow_one,
          ENNReal.mul_inv_cancel hc0 hct, mul_one]

/-- **Torus bounds give Euclidean Fourier bounds.** For conjugate exponents `p < ∞` and `q`, a torus
bound `A` for the complex Banach space `X` at `(p, q)` is a Fourier bound for `X` on `ℝᵈ`: the
transference inequality `F_d(X) ≤ F_{𝕋ᵈ}(X)`. -/
theorem TorusBound.fourierBound [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    [p.HolderConjugate q] (hp : p ≠ ∞) (h : TorusBound X d p q A) :
    FourierBound X (EuclideanSpace ℝ d) p q A := by
  refine fourierBound_of_forall_eLpNorm_fourier_le hp fun f hf hfp ↦ ?_
  have hR : Tendsto (fun k : ℕ ↦ (k : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  set H : ℕ → EuclideanSpace ℝ d → X := fun k ξ ↦ 𝓕 ((cubeSet ((k : ℝ) + 1)).indicator f)
    (((k : ℝ) + 1)⁻¹ • latticePoint (floorIdx ((k : ℝ) + 1) ξ))
  have hlim (ξ : EuclideanSpace ℝ d) : Tendsto (fun k ↦ H k ξ) atTop (𝓝 (𝓕 f ξ)) :=
    tendsto_fourier_indicator_cubeSet hf hR (tendsto_inv_smul_latticePoint_floorIdx hR ξ)
  have hH (k : ℕ) : AEStronglyMeasurable (H k) volume :=
    ((StronglyMeasurable.of_discrete (f := fun n : d → ℤ ↦ 𝓕 ((cubeSet ((k : ℝ) + 1)).indicator f)
      (((k : ℝ) + 1)⁻¹ • latticePoint n))).comp_measurable
        (measurable_floorIdx _)).aestronglyMeasurable
  calc eLpNorm (𝓕 f) q volume ≤ atTop.liminf fun k ↦ eLpNorm (H k) q volume :=
        Lp.eLpNorm_lim_le_liminf_eLpNorm hH _
          (aestronglyMeasurable_of_tendsto_ae _ hH (ae_of_all _ hlim)) (ae_of_all _ hlim)
    _ ≤ A * eLpNorm f p volume := liminf_le_of_frequently_le' (Frequently.of_forall fun k ↦
        eLpNorm_fourier_indicator_cubeSet_floorIdx_le h hfp (by positivity))

/-- For conjugate exponents `1 < p < ∞` and `q`, a complex Banach space has a Fourier bound on
`ℝᵈ` at `(p, q)` exactly when it has a torus bound at `(p, q)`. -/
theorem exists_fourierBound_iff_exists_torusBound [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    [p.HolderConjugate q] (hp : 1 < p) (hp_top : p ≠ ∞) :
    (∃ A, FourierBound X (EuclideanSpace ℝ d) p q A) ↔ ∃ A, TorusBound X d p q A :=
  ⟨fun ⟨_, h⟩ ↦ ⟨_, h.torusBound hp hp_top⟩, fun ⟨A, h⟩ ↦ ⟨A, h.fourierBound hp_top⟩⟩

end TorusToEuclidean

end TauCeti
