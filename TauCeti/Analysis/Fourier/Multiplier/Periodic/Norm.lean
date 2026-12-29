/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.Multiplier.Norm
public import TauCeti.Analysis.Fourier.Multiplier.Periodic
public import TauCeti.Analysis.Fourier.Multiplier.TorusRestriction
import TauCeti.Analysis.Fourier.Torus.FourierCoeff
import TauCeti.Analysis.Fourier.Torus.TrigonometricSeries

/-!
# The periodic multiplier norm

The full torus norm tests an operator-valued lattice symbol on finite trigonometric
polynomials, including constants. It is the infimum of the finite admissible bounds,
as in `TauCeti.fourierMultiplierNorm`. Every finite upper bound is admissible,
by the same infimum argument as in `TauCeti.fourierMultiplierBound_iff_norm_le`.
The norm itself bounds every polynomial test, also when it is infinite, and in one
dimension the same estimate holds on every circle of positive period.

Restriction does not increase the norm when every lattice point is a Lebesgue point
of each orbit of the symbol. In one dimension a finite bound gives a unique multiplier
on Bochner `Lᵖ` of any circle of positive period, with Haar probability measure, for
`1 ≤ p < ∞`.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, Section 5.7.
-/

public noncomputable section

open MeasureTheory AddCircle Filter Metric
open _root_.UnitAddTorus
open scoped ENNReal NNReal Topology

namespace TauCeti

variable {d X Y : Type*} [Fintype d]
  [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  {p : ℝ≥0∞} {a : (d → ℤ) → X →L[ℂ] Y} {C : ℝ≥0}

/-- The optimal bound of a lattice symbol on all trigonometric polynomials in Bochner
`Lᵖ` of the unit torus. It is infinite if no finite bound exists. -/
def periodicMultiplierNorm (p : ℝ≥0∞) (a : (d → ℤ) → X →L[ℂ] Y) : ℝ≥0∞ :=
  ⨅ C : {C : ℝ≥0 // ∀ (s : Finset (d → ℤ)) (c : (d → ℤ) → X),
    eLpNorm (fun t ↦ ∑ k ∈ s, mFourier k t • a k (c k)) p volume ≤
      C * eLpNorm (fun t ↦ ∑ k ∈ s, mFourier k t • c k) p volume}, (C.val : ℝ≥0∞)

/-- Infimum formula for the full torus multiplier norm. -/
theorem periodicMultiplierNorm_def :
    periodicMultiplierNorm p a =
      ⨅ C : {C : ℝ≥0 // ∀ (s : Finset (d → ℤ)) (c : (d → ℤ) → X),
        eLpNorm (fun t ↦ ∑ k ∈ s, mFourier k t • a k (c k)) p volume ≤
          C * eLpNorm (fun t ↦ ∑ k ∈ s, mFourier k t • c k) p volume}, (C.val : ℝ≥0∞) :=
  (rfl)

/-- A lower bound on the periodic multiplier norm can be checked on all finite
constants that bound every trigonometric polynomial test. -/
theorem le_periodicMultiplierNorm_iff {b : ℝ≥0∞} :
    b ≤ periodicMultiplierNorm p a ↔ ∀ C : ℝ≥0,
      (∀ (s : Finset (d → ℤ)) (c : (d → ℤ) → X),
        eLpNorm (fun t ↦ ∑ k ∈ s, mFourier k t • a k (c k)) p volume ≤
          C * eLpNorm (fun t ↦ ∑ k ∈ s, mFourier k t • c k) p volume) → b ≤ C := by
  simp only [periodicMultiplierNorm_def, le_iInf_iff, Subtype.forall]

/-- A finite constant bounds the periodic multiplier norm exactly when it bounds
every polynomial test, with no restriction on the constant coefficient. -/
theorem periodicMultiplierNorm_le_iff :
    periodicMultiplierNorm p a ≤ C ↔ ∀ (s : Finset (d → ℤ)) (c : (d → ℤ) → X),
      eLpNorm (fun t ↦ ∑ k ∈ s, mFourier k t • a k (c k)) p volume ≤
        C * eLpNorm (fun t ↦ ∑ k ∈ s, mFourier k t • c k) p volume := by
  rw [periodicMultiplierNorm_def]
  refine ⟨fun h s c ↦ ?_, fun h ↦ iInf_le_of_le ⟨C, h⟩ le_rfl⟩
  have hc : Continuous fun t ↦ ∑ k ∈ s, mFourier k t • c k := by fun_prop
  have hf := (hc.memLp_of_hasCompactSupport (μ := volume) (p := p)
    (HasCompactSupport.of_compactSpace _)).eLpNorm_ne_top
  have := ENNReal.iInf_coe_lt_top.mp (h.trans_lt ENNReal.coe_lt_top)
  refine le_trans ?_ (mul_le_mul_left h _)
  rw [ENNReal.iInf_mul (by simp [hf])]
  exact le_iInf fun K ↦ K.property s c

/-- The zero symbol has periodic multiplier norm zero at every exponent. -/
@[simp]
theorem periodicMultiplierNorm_zero :
    periodicMultiplierNorm p (0 : (d → ℤ) → X →L[ℂ] Y) = 0 := by
  apply nonpos_iff_eq_zero.mp
  rw [← ENNReal.coe_zero, periodicMultiplierNorm_le_iff]
  simp

variable [CompleteSpace X]

/-- The periodic multiplier norm bounds every polynomial test. When the norm is infinite this
still holds, since a polynomial with zero seminorm at `p ≠ 0` has only zero coefficients. -/
theorem eLpNorm_sum_mFourier_smul_le_periodicMultiplierNorm
    (s : Finset (d → ℤ)) (c : (d → ℤ) → X) :
    eLpNorm (fun t ↦ ∑ k ∈ s, mFourier k t • a k (c k)) p volume ≤
      periodicMultiplierNorm p a * eLpNorm (fun t ↦ ∑ k ∈ s, mFourier k t • c k) p volume := by
  classical
  by_cases h : periodicMultiplierNorm p a = ∞
  · rcases eq_or_ne p 0 with rfl | hp
    · rw [eLpNorm_exponent_zero (by fun_prop)]
      exact zero_le
    by_cases h0 : eLpNorm (fun t ↦ ∑ k ∈ s, mFourier k t • c k) p volume = 0
    · have hf := (Continuous.ae_eq_iff_eq volume (by fun_prop) continuous_zero).mp
        ((eLpNorm_eq_zero_iff hp).mp h0)
      have hc (k) (hk : k ∈ s) : c k = 0 := by
        simpa [UnitAddTorus.mFourierCoeff_sum_mFourier_smul, hk] using
          congrArg (fun f ↦ mFourierCoeff f k) hf
      rw [show (fun t ↦ ∑ k ∈ s, mFourier k t • a k (c k)) = fun _ ↦ 0 from
        funext fun t ↦ Finset.sum_eq_zero fun k hk ↦ by simp [hc k hk]]
      simp
    · simp [h, ENNReal.top_mul h0]
  · simpa only [ENNReal.coe_toNNReal h] using
      periodicMultiplierNorm_le_iff.mp (ENNReal.coe_toNNReal h).ge s c

/-- The one-dimensional periodic multiplier norm bounds polynomial tests on the circle of any
positive period, with Haar probability measure. -/
theorem eLpNorm_sum_fourier_smul_le_periodicMultiplierNorm {m : ℤ → X →L[ℂ] Y}
    {P : ℝ} [Fact (0 < P)] (s : Finset ℤ) (c : ℤ → X) :
    eLpNorm (fun t : AddCircle P ↦ ∑ k ∈ s, AddCircle.fourier k t • m k (c k)) p haarAddCircle ≤
      periodicMultiplierNorm p (fun k : Fin 1 → ℤ ↦ m (k 0)) *
        eLpNorm (fun t : AddCircle P ↦ ∑ k ∈ s, AddCircle.fourier k t • c k) p haarAddCircle :=
  UnitAddTorus.eLpNorm_sum_fourier_smul_le_of_unique (d := Fin 1) (m := fun k ↦ m k)
    (fun s c ↦ by simpa only [Fin.default_eq_zero] using
      eLpNorm_sum_mFourier_smul_le_periodicMultiplierNorm (a := fun k ↦ m (k 0)) s c) s c

variable [CompleteSpace Y]

/-- Restricting a Euclidean symbol to the integer lattice does not increase the
multiplier norm if every lattice point is a Lebesgue point of each orbit `ξ ↦ m ξ x`. -/
theorem periodicMultiplierNorm_le_fourierMultiplierNorm
    (hp : 1 ≤ p) (htop : p ≠ ∞) {m : EuclideanSpace ℝ d → X →L[ℂ] Y}
    (hm : ∀ k x, Tendsto (fun r ↦ ⨍ ξ in ball (latticePoint k) r,
      ‖m ξ x - m (latticePoint k) x‖) (𝓝[>] 0) (𝓝 0)) :
    periodicMultiplierNorm p (fun k ↦ m (latticePoint k)) ≤ fourierMultiplierNorm p m := by
  refine le_fourierMultiplierNorm_iff.mpr fun C hC ↦ periodicMultiplierNorm_le_iff.mpr fun s c ↦ ?_
  exact hC.eLpNorm_sum_mFourier_smul_symbol_latticePoint_le hp htop s c
    fun k _ ↦ hm k (c k)

/-- A bound for the one-dimensional torus norm gives a unique multiplier on every
circle with Haar probability measure. Its symbol acts on every Fourier coefficient. -/
theorem exists_periodicMultiplier_of_norm_le [Fact (1 ≤ p)] (htop : p ≠ ∞)
    {m : ℤ → X →L[ℂ] Y}
    (h : periodicMultiplierNorm p (fun k : Fin 1 → ℤ ↦ m (k 0)) ≤ C)
    (P : ℝ) [Fact (0 < P)] :
    ∃ A : Lp X p (haarAddCircle (T := P)) →L[ℂ] Lp Y p (haarAddCircle (T := P)),
      ‖A‖ ≤ C ∧
      (∀ f n, AddCircle.fourierCoeff (A f) n = m n (AddCircle.fourierCoeff f n)) ∧
      ∀ B : Lp X p (haarAddCircle (T := P)) →L[ℂ] Lp Y p (haarAddCircle (T := P)),
        (∀ f n, AddCircle.fourierCoeff (B f) n = m n (AddCircle.fourierCoeff f n)) → B = A := by
  exact exists_periodicMultiplier_extension htop m C
    ((periodicMultiplier_polynomial_bound_iff _ _).mpr fun s c ↦
      (eLpNorm_sum_fourier_smul_le_periodicMultiplierNorm s c).trans (mul_le_mul_left h _))

end TauCeti
