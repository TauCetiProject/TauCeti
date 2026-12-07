/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Fourier.AddCircleMulti
public import TauCeti.Analysis.Fourier.FourierType.Basic
public import TauCeti.Analysis.Fourier.PeriodicSinc
import TauCeti.Analysis.Fourier.FourierType.Duality
import TauCeti.Analysis.Fourier.HausdorffYoung.UnitAddTorus
import TauCeti.Analysis.Fourier.Monomial
import TauCeti.Analysis.Fourier.Torus.FourierCoeff
import TauCeti.Analysis.Fourier.Torus.LatticeCube
import TauCeti.MeasureTheory.Function.Lp.BochnerDual
import TauCeti.MeasureTheory.Function.Lp.Duality
import TauCeti.MeasureTheory.Function.LpSeminorm.Comp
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
Euclidean Fourier transform.

* `TauCeti.latticeBound_strongDual_iff_torusBound`: for conjugate exponents `p` and `q`, the
  lattice bounds of the dual `X⋆` are exactly the torus bounds of `X`. Pairing the Fourier
  coefficients of `f` with finitely many functionals `c n` is integrating `f` against the
  trigonometric polynomial `∑ₙ e₋ₙ • c n`. The finitely supported sequences norm `ℓ^q(ℤᵈ; X)`, and
  the simple functions norm `L^q(𝕋ᵈ; X⋆)`, so Hölder's inequality on either side gives the bound
  on the other.
* `TauCeti.torusBound_strongDual_iff_latticeBound`: dually, the torus bounds of `X⋆` are exactly
  the lattice bounds of `X`. A lattice bound for `X` gives a torus bound for `X⋆` by the same
  pairing, now tested against finitely supported `X`-valued sequences, which norm
  `ℓ^q(ℤᵈ; X⋆)`. Conversely, a torus bound for `X⋆` is a lattice bound for the bidual `X⋆⋆`, and
  lattice bounds pass to the isometric copy of `X` in `X⋆⋆`
  (`TauCeti.LatticeBound.of_linearIsometry`).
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

/-- **Lattice bounds pass to subspaces.** A lattice bound for a complex normed space `Y` is a
lattice bound for every complex normed space `X` that embeds into `Y` by a linear isometry
`J : X →ₗᵢ[ℂ] Y`. -/
theorem LatticeBound.of_linearIsometry {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    (J : X →ₗᵢ[ℂ] Y) (h : LatticeBound Y d p q A) : LatticeBound X d p q A := by
  intro c
  have hJ (t : UnitAddTorus d) : ((c.mapRange J J.map_zero).sum fun n y ↦ mFourier n t • y) =
      J (c.sum fun n x ↦ mFourier n t • x) := by
    rw [Finsupp.sum_mapRange_index fun n ↦ smul_zero _, map_finsuppSum]
    simp only [map_smul]
  have hc : ⇑(c.mapRange J J.map_zero) = fun n ↦ J (c n) := funext fun n ↦ Finsupp.mapRange_apply
  simpa only [hJ, hc, J.eLpNorm_comp] using h (c.mapRange J J.map_zero)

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

/-- Pairing the Fourier coefficients of an integrable `f` with finitely many vectors `c n` through a
continuous bilinear form `B` is integrating `B (f t)` against the trigonometric polynomial
`∑ₙ e₋ₙ • c n`. -/
private theorem finsupp_sum_apply_mFourierCoeff {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    (B : E →L[ℂ] F →L[ℂ] ℂ) {f : UnitAddTorus d → E} (hf : Integrable f) (c : (d → ℤ) →₀ F) :
    (c.sum fun n y ↦ B (mFourierCoeff f n) y) =
      ∫ t, B (f t) (c.sum fun n y ↦ mFourier (-n) t • y) := by
  have hint (n : d → ℤ) : Integrable fun t ↦ mFourier (-n) t • B (f t) (c n) :=
    ((B.flip (c n)).integrable_comp hf).bdd_smul 1 (mFourier (-n)).continuous.aestronglyMeasurable
      (Filter.Eventually.of_forall fun t ↦ (norm_mFourier_apply _ t).le)
  have hpt (t : UnitAddTorus d) : B (f t) (c.sum fun n y ↦ mFourier (-n) t • y) =
      ∑ n ∈ c.support, mFourier (-n) t • B (f t) (c n) := by
    simp [Finsupp.sum]
  simp_rw [hpt]
  rw [integral_finsetSum _ fun n _ ↦ hint n]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  dsimp only
  rw [← B.flip_apply, (B.flip (c n)).map_mFourierCoeff hf,
    UnitAddTorus.mFourierCoeff_eq_integral_volume]
  simp only [ContinuousLinearMap.flip_apply]

/-- The common estimate behind the passage from lattice bounds to torus bounds. Let `B` be a
contractive bilinear pairing of `E` with `F`, and `A` a lattice bound for `F` at conjugate
exponents `(p, q)`. Then pairing the Fourier coefficients of `f ∈ Lᵖ(𝕋ᵈ; E)` with an integrable
simple function `g : ℤᵈ → F` gives at most `A ‖f‖_p ‖g‖_p`: the pairing is the integral of
`B (f t)` against a trigonometric polynomial with coefficients `g (-n)`, which Hölder's inequality
and the lattice bound estimate. -/
private theorem enorm_integral_count_apply_mFourierCoeff_le {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    [p.HolderConjugate q] (h : LatticeBound F d p q A) (B : E →L[ℂ] F →L[ℂ] ℂ)
    (hB : ∀ x y, ‖B x y‖ ≤ ‖x‖ * ‖y‖) {f : UnitAddTorus d → E} (hf : MemLp f p)
    (g : SimpleFunc (d → ℤ) F) (hg : Integrable g Measure.count) :
    ‖∫ n, B (mFourierCoeff f n) (g n) ∂Measure.count‖ₑ ≤
      A * eLpNorm f p volume * eLpNorm g p Measure.count := by
  have hfi : Integrable f := hf.integrable (ENNReal.HolderConjugate.one_le p q)
  -- The test function `g` is finitely supported.
  have hfin : (Function.support g).Finite := Measure.count_apply_lt_top.1
    (g.measure_support_lt_top_of_integrable hg)
  set c : (d → ℤ) →₀ F := Finsupp.ofSupportFinite g hfin
  have hgc : ∫ n, B (mFourierCoeff f n) (g n) ∂Measure.count =
      c.sum fun n y ↦ B (mFourierCoeff f n) y := by
    rw [Finsupp.sum, ← Finsupp.ofSupportFinite_coe (hf := hfin)]
    exact integral_count_eq_sum fun n hn ↦ by
      rw [Finsupp.notMem_support_iff.1 hn, map_zero]
  rw [hgc, finsupp_sum_apply_mFourierCoeff B hfi c]
  simp_rw [finsupp_sum_mFourier_neg_smul]
  calc ‖∫ t, B (f t) ((c.equivMapDomain (Equiv.neg _)).sum fun n y ↦ mFourier n t • y)‖ₑ
      ≤ eLpNorm (fun t ↦ B (f t) ((c.equivMapDomain (Equiv.neg _)).sum
          fun n y ↦ mFourier n t • y)) 1 volume :=
        (eNorm_integral_le_lintegral_eNorm _).trans lintegral_eNorm_le_eLpNorm_one
    -- Hölder's inequality for the pairing `B`.
    _ ≤ 1 * eLpNorm f p volume * eLpNorm (fun t ↦ (c.equivMapDomain (Equiv.neg _)).sum
          fun n y ↦ mFourier n t • y) q volume :=
        eLpNorm_le_eLpNorm_mul_eLpNorm_of_norm_of_pos (fun x y ↦ B x y) 1 B.continuous₂
          (ae_of_all _ fun t ↦ by simpa using hB _ _) zero_lt_one
    _ ≤ 1 * eLpNorm f p volume *
          (A * eLpNorm (c.equivMapDomain (Equiv.neg _)) p Measure.count) := by
        gcongr
        exact h _
    _ = A * eLpNorm f p volume * eLpNorm g p Measure.count := by
        rw [show ⇑(c.equivMapDomain (Equiv.neg _)) = fun n ↦ c ((Equiv.neg _).symm n) from
          funext (Finsupp.equivMapDomain_apply _ c), eLpNorm_comp_equiv_count,
          Finsupp.ofSupportFinite_coe]
        ring

/-- **Lattice bounds give torus bounds for the dual.** For conjugate exponents `p` and `q`, a
lattice bound `A` for a complex normed space `X` at `(p, q)` is a torus bound for its dual `X⋆` at
`(p, q)`. -/
theorem LatticeBound.torusBound_strongDual [p.HolderConjugate q] (h : LatticeBound X d p q A) :
    TorusBound (StrongDual ℂ X) d p q A := by
  intro f hf
  -- Test the Fourier coefficients against the integrable simple functions `g : ℤᵈ → X`.
  refine StronglyMeasurable.of_discrete.aestronglyMeasurable
    |>.eLpNorm_le_of_forall_enorm_integral_apply_simpleFunc_le (p := p) fun g hg ↦ ?_
  simpa using enorm_integral_count_apply_mFourierCoeff_le h (.id ℂ (StrongDual ℂ X))
    (fun φ x ↦ φ.le_opNorm x) hf g hg

variable [CompleteSpace X]

/-- **Lattice bounds for the dual give torus bounds.** For conjugate exponents `p` and `q`, a
lattice bound `A` for the dual `X⋆` of a complex Banach space `X` at `(p, q)` is a torus bound
for `X` at `(p, q)`. -/
theorem TorusBound.of_latticeBound_strongDual [p.HolderConjugate q]
    (h : LatticeBound (StrongDual ℂ X) d p q A) : TorusBound X d p q A := by
  intro f hf
  -- Test the Fourier coefficients against the integrable simple functions `g : ℤᵈ → X⋆`.
  refine StronglyMeasurable.of_discrete.aestronglyMeasurable
    |>.eLpNorm_le_of_forall_enorm_integral_apply_le (Y := (⊤ : Submodule ℂ (StrongDual ℂ X)))
      (fun x r hr ↦ ?_) (q' := p) fun g _ hg ↦ ?_
  · obtain ⟨φ, hφ, hφx⟩ := exists_dual_vector'' ℂ x
    exact ⟨φ, Submodule.mem_top, hφ, by simpa [hφx] using hr⟩
  calc ‖∫ n, g n (mFourierCoeff f n) ∂Measure.count‖ₑ
      = ‖∫ n, ContinuousLinearMap.apply ℂ ℂ (mFourierCoeff f n) (g n) ∂Measure.count‖ₑ := by
        simp only [ContinuousLinearMap.apply_apply]
    _ ≤ A * eLpNorm f p volume * eLpNorm g p Measure.count :=
        enorm_integral_count_apply_mFourierCoeff_le h _
          (fun x φ ↦ by simpa [mul_comm] using φ.le_opNorm x) hf g hg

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
  have hpair := finsupp_sum_apply_mFourierCoeff (.apply ℂ ℂ) hg (c.equivMapDomain (Equiv.neg _))
  simp only [ContinuousLinearMap.apply_apply, Finsupp.sum_equivMapDomain, Equiv.neg_apply,
    neg_neg] at hpair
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

omit [CompleteSpace X] in
/-- **Torus bounds for the dual give lattice bounds.** For conjugate exponents `p` and `q`, a
torus bound `A` for the dual `X⋆` of a complex normed space `X` at `(p, q)` is a lattice bound for
`X` at `(p, q)`: it is a lattice bound for the bidual `X⋆⋆`, which contains `X` isometrically. -/
theorem LatticeBound.of_torusBound_strongDual [p.HolderConjugate q]
    (h : TorusBound (StrongDual ℂ X) d p q A) : LatticeBound X d p q A :=
  h.latticeBound_strongDual.of_linearIsometry (NormedSpace.inclusionInDoubleDualLi ℂ)

omit [CompleteSpace X] in
/-- **Lattice–torus duality.** For conjugate exponents `p` and `q`, the torus bounds for the dual
`X⋆` of a complex normed space `X` at `(p, q)` are exactly its lattice bounds at `(p, q)`. -/
theorem torusBound_strongDual_iff_latticeBound [p.HolderConjugate q] :
    TorusBound (StrongDual ℂ X) d p q A ↔ LatticeBound X d p q A :=
  ⟨LatticeBound.of_torusBound_strongDual, LatticeBound.torusBound_strongDual⟩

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

end TauCeti
