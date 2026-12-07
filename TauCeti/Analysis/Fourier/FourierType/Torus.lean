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
Euclidean Fourier transform.

* `TauCeti.latticeBound_strongDual_iff_torusBound`: for conjugate exponents `p` and `q`, the
  lattice bounds of the dual `X⋆` are exactly the torus bounds of `X`. Pairing the Fourier
  coefficients of `f` with finitely many functionals `c n` is integrating `f` against the
  trigonometric polynomial `∑ₙ e₋ₙ • c n`. The finitely supported sequences norm `ℓ^q(ℤᵈ; X)`, and
  the simple functions norm `L^q(𝕋ᵈ; X⋆)`, so Hölder's inequality on either side gives the bound
  on the other.
* `TauCeti.FourierBound.latticeBound`: for conjugate exponents `1 < p < ∞` and `q`, a Fourier bound
  `A` for `X` on `ℝᵈ` gives the lattice bound `C_q^(-d/q) A`, where `C_q > 0` is the infimum over a
  period of the periodized `q`-th powers of `sinc` (`TauCeti.sincLower`). The function equal to
  `c k` on the lattice cube `[0, 1]ᵈ - k` has `Lᵖ` norm `‖c‖_p`, and the `L^q` norm of its Fourier
  transform is at least `C_q^(d/q) ‖∑ₙ eₙ • c n‖_q`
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

/-! ### The function constant on the unit lattice cubes -/

omit [Fintype d] in
/-- A point of the half-open unit cube `(0, 1]ᵈ`, translated by the lattice point `n`, lies in
the half-open cube `(0, 1]ᵈ - k` exactly when `k = -n`. -/
private theorem forall_add_latticePoint_add_mem_Ioc_iff {v : EuclideanSpace ℝ d}
    (hv : ∀ j, v j ∈ Ioc (0 : ℝ) 1) (n k : d → ℤ) :
    (∀ j, (v + latticePoint n) j + k j ∈ Ioc (0 : ℝ) 1) ↔ k = -n := by
  simp only [funext_iff, Pi.neg_apply]
  refine forall_congr' fun j ↦ ?_
  obtain ⟨h₁, h₂⟩ := hv j
  simp only [PiLp.add_apply, latticePoint_apply, mem_Ioc]
  constructor
  · rintro ⟨h₃, h₄⟩
    have h₅ : (-1 : ℝ) < ((n j + k j : ℤ) : ℝ) := by push_cast; linarith
    have h₆ : ((n j + k j : ℤ) : ℝ) < 1 := by push_cast; linarith
    have h₇ : -1 < n j + k j := by exact_mod_cast h₅
    have h₈ : n j + k j < 1 := by exact_mod_cast h₆
    omega
  · intro h
    have h' : ((n j : ℤ) : ℝ) + k j = 0 := by exact_mod_cast (by omega : n j + k j = 0)
    constructor <;> linarith

/-- The closed lattice cube `[0, 1]ᵈ - k` agrees almost everywhere with the half-open cube
`(0, 1]ᵈ - k`. -/
private theorem setOf_forall_add_mem_Icc_ae_eq (k : d → ℤ) :
    {u : EuclideanSpace ℝ d | ∀ j, u j + k j ∈ Icc (0 : ℝ) 1} =ᵐ[volume]
      {u : EuclideanSpace ℝ d | ∀ j, u j + k j ∈ Ioc (0 : ℝ) 1} := by
  have h0 : {v : EuclideanSpace ℝ d | ∀ j, v j ∈ Icc (0 : ℝ) 1} =ᵐ[volume]
      {v : EuclideanSpace ℝ d | ∀ j, v j ∈ Ioc (0 : ℝ) 1} := by
    have h := (PiLp.volume_preserving_ofLp d).quasiMeasurePreserving.preimage_ae_eq
      (Measure.pi_Ioc_ae_eq_pi_Icc (s := univ) (f := fun _ ↦ (0 : ℝ)) (g := fun _ ↦ 1)).symm
    convert h using 1 <;> ext v <;> simp only [mem_ofPred_eq, mem_preimage, mem_univ_pi]
  convert (measurePreserving_add_right volume (latticePoint k)).quasiMeasurePreserving
    |>.preimage_ae_eq h0 using 1 <;> ext u <;>
    simp only [mem_ofPred_eq, mem_preimage, PiLp.add_apply, latticePoint_apply]

omit [Fintype d] in
/-- The half-open lattice cube `(0, 1]ᵈ - k` is measurable. -/
private theorem measurableSet_setOf_forall_add_mem_Ioc [Countable d] (k : d → ℤ) :
    MeasurableSet {u : EuclideanSpace ℝ d | ∀ j, u j + k j ∈ Ioc (0 : ℝ) 1} :=
  PiLp.measurableSet_setOf_forall_mem (s := fun j ↦ (· + (k j : ℝ)) ⁻¹' Ioc 0 1) fun _ ↦
    measurable_add_const _ measurableSet_Ioc

/-- The half-open lattice cube `(0, 1]ᵈ - k` has volume one. -/
private theorem volume_setOf_forall_add_mem_Ioc (k : d → ℤ) :
    volume {u : EuclideanSpace ℝ d | ∀ j, u j + k j ∈ Ioc (0 : ℝ) 1} = 1 := by
  -- The unit cube `(0, 1]ᵈ` has the volume of the torus.
  have h := UnitAddTorus.lintegral_eq_setLIntegral_comp_proj (d := d) fun _ ↦ 1
  rw [lintegral_const, measure_univ, one_mul, setLIntegral_const, one_mul,
    ← measure_preimage_add_right volume (latticePoint k)] at h
  simpa only [preimage_ofPred_eq, PiLp.add_apply, latticePoint_apply] using h.symm

omit [Fintype d] in
/-- The function equal to `c k` on the half-open cube `(0, 1]ᵈ - k` takes the value `c (-n)` on
`(0, 1]ᵈ + n`. -/
private theorem finsupp_sum_indicator_Ioc_add_latticePoint (c : (d → ℤ) →₀ X)
    {v : EuclideanSpace ℝ d} (hv : ∀ j, v j ∈ Ioc (0 : ℝ) 1) (n : d → ℤ) :
    (c.sum fun k y ↦ {u : EuclideanSpace ℝ d | ∀ j, u j + k j ∈ Ioc (0 : ℝ) 1}.indicator
      (fun _ ↦ y) (v + latticePoint n)) = c (-n) := by
  rw [Finsupp.sum_eq_single (-n)]
  · exact indicator_of_mem ((forall_add_latticePoint_add_mem_Ioc_iff hv n (-n)).2 rfl) _
  · exact fun k _ hk ↦ indicator_of_notMem
      (fun h ↦ hk ((forall_add_latticePoint_add_mem_Ioc_iff hv n k).1 h)) _
  · simp

/-- The function equal to `c k` on the half-open cube `(0, 1]ᵈ - k` has the `Lᵖ` norm of `c` in
`ℓᵖ(ℤᵈ)`, for `0 < p < ∞`. -/
private theorem eLpNorm_finsupp_sum_indicator_Ioc {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp : p ≠ ∞)
    (c : (d → ℤ) →₀ X) :
    eLpNorm (fun u : EuclideanSpace ℝ d ↦ c.sum fun k y ↦
      {u : EuclideanSpace ℝ d | ∀ j, u j + k j ∈ Ioc (0 : ℝ) 1}.indicator (fun _ ↦ y) u) p volume =
      eLpNorm c p Measure.count := by
  have hcube : MeasurableSet {v : EuclideanSpace ℝ d | ∀ j, v j ∈ Ioc (0 : ℝ) 1} := by
    simpa using measurableSet_setOf_forall_add_mem_Ioc (d := d) 0
  have hmeas : StronglyMeasurable fun u : EuclideanSpace ℝ d ↦ c.sum fun k y ↦
      {u : EuclideanSpace ℝ d | ∀ j, u j + k j ∈ Ioc (0 : ℝ) 1}.indicator (fun _ ↦ y) u := by
    simp only [Finsupp.sum]
    exact Finset.stronglyMeasurable_fun_sum _ fun k _ ↦
      stronglyMeasurable_const.indicator (measurableSet_setOf_forall_add_mem_Ioc k)
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp hmeas.aestronglyMeasurable,
    eLpNorm_count_eq_tsum hp0 hp]
  congr 1
  -- Unfold the integral over `ℝᵈ` to the unit cube, on which the lattice translates take the
  -- values `c (-n)`.
  rw [UnitAddTorus.lintegral_eq_setLIntegral_tsum_add_latticePoint
    (hmeas.eNorm.pow_const _).aemeasurable]
  rw [setLIntegral_congr_fun hcube (g := fun _ ↦ ∑' n : d → ℤ, ‖c (-n)‖ₑ ^ p.toReal)
    fun v hv ↦ by simp only [finsupp_sum_indicator_Ioc_add_latticePoint c hv]]
  rw [setLIntegral_const, show volume {v : EuclideanSpace ℝ d | ∀ j, v j ∈ Ioc (0 : ℝ) 1} = 1 by
    simpa using volume_setOf_forall_add_mem_Ioc (d := d) 0, mul_one]
  exact (Equiv.neg (d → ℤ)).tsum_eq fun n ↦ ‖c n‖ₑ ^ p.toReal

/-- The function equal to `c k` on the closed cube `[0, 1]ᵈ - k` agrees almost everywhere with the
function equal to `c k` on the half-open cube `(0, 1]ᵈ - k`. -/
private theorem finsupp_sum_indicator_Icc_ae_eq (c : (d → ℤ) →₀ X) :
    (fun u : EuclideanSpace ℝ d ↦ c.sum fun k y ↦
      {u : EuclideanSpace ℝ d | ∀ j, u j + k j ∈ Icc (0 : ℝ) 1}.indicator (fun _ ↦ y) u) =ᵐ[volume]
      fun u ↦ c.sum fun k y ↦
        {u : EuclideanSpace ℝ d | ∀ j, u j + k j ∈ Ioc (0 : ℝ) 1}.indicator (fun _ ↦ y) u := by
  have h := (Filter.eventually_all_finset c.support).2 fun k _ ↦
    indicator_ae_eq_of_ae_eq_set (f := fun _ ↦ c k) (setOf_forall_add_mem_Icc_ae_eq k)
  filter_upwards [h] with u hu
  exact Finset.sum_congr rfl hu

/-- The function equal to `c k` on the closed cube `[0, 1]ᵈ - k` lies in every `Lʳ`. -/
private theorem memLp_finsupp_sum_indicator_Icc (r : ℝ≥0∞) (c : (d → ℤ) →₀ X) :
    MemLp (fun u : EuclideanSpace ℝ d ↦ c.sum fun k y ↦
      {u : EuclideanSpace ℝ d | ∀ j, u j + k j ∈ Icc (0 : ℝ) 1}.indicator (fun _ ↦ y) u)
      r volume := by
  refine MemLp.ae_eq (finsupp_sum_indicator_Icc_ae_eq c).symm ?_
  simp only [Finsupp.sum]
  exact memLp_finsetSum _ fun k _ ↦ memLp_indicator_const r
    (measurableSet_setOf_forall_add_mem_Ioc k).nullMeasurableSet (c k)
    (.inr (by rw [volume_setOf_forall_add_mem_Ioc]; exact ENNReal.one_ne_top))

/-! ### Torus and lattice bounds -/

/-- `A` is a *torus bound* for the complex normed space `X` at the exponents `(p, q)` on the torus
`𝕋ᵈ = (ℝ / ℤ)ᵈ` with its Haar probability measure: the Fourier coefficients of every
`f ∈ Lᵖ(𝕋ᵈ; X)` satisfy `‖f̂‖_{ℓ^q(ℤᵈ; X)} ≤ A ‖f‖_{Lᵖ(𝕋ᵈ; X)}`. For `q = p'` the conjugate exponent
this says that the Fourier coefficient map `Lᵖ(𝕋ᵈ; X) → ℓ^{p'}(ℤᵈ; X)` is bounded with norm at
most `A`. -/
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
  have hint (n : d → ℤ) : Integrable fun t ↦ mFourier (-n) t • f t :=
    hf.bdd_smul 1 (mFourier (-n)).continuous.aestronglyMeasurable
      (Filter.Eventually.of_forall fun t ↦ (norm_mFourier_apply _ t).le)
  have hpt (t : UnitAddTorus d) : (c.sum fun n φ ↦ mFourier (-n) t • φ) (f t) =
      ∑ n ∈ c.support, c n (mFourier (-n) t • f t) := by
    simp [Finsupp.sum]
  simp_rw [hpt]
  rw [integral_finsetSum _ fun n _ ↦ (c n).integrable_comp (hint n)]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  dsimp only
  rw [UnitAddTorus.mFourierCoeff_eq_integral_volume, (c n).integral_comp_comm (hint n)]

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

end TauCeti
