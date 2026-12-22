/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.FourierType.Torus
public import TauCeti.Analysis.Normed.Module.TypeCotype.Basic
public import TauCeti.Probability.RandomSums.Symmetry
import TauCeti.Analysis.Fourier.Monomial
import TauCeti.Analysis.Fourier.Torus.FourierCoeff
import TauCeti.Analysis.Normed.Lp.PiLp.Basic
import TauCeti.MeasureTheory.Function.Lp.PiLp
import TauCeti.MeasureTheory.Function.LpSeminorm.Count
import TauCeti.Probability.RandomSums.Norm.Symmetric

/-!
# Type and cotype from one-sided Fourier estimates

Let `X` be a complex normed space and `d` a nonempty finite index type. A one-sided Fourier
estimate on the torus `𝕋ᵈ` or on its dual lattice `ℤᵈ` already controls the optimal type or
cotype constant of `X` for every rotation-invariant coefficient law `ν` on `ℂ`, such as the uniform
phase law `TauCeti.Probability.phaseLaw`.

* `TauCeti.LatticeBound.tau_le`: if every trigonometric polynomial satisfies
  `‖∑ₙ eₙ • c n‖_{L^q(𝕋ᵈ; X)} ≤ A ‖c‖_{ℓᵖ(ℤᵈ; X)}` (`TauCeti.LatticeBound X d p q A`) with
  `1 ≤ p`, then `τᵛ(p; s) ≤ A` for every random moment `s ≤ q` and every law `ν` of scalars of
  modulus at most one.
* `TauCeti.TorusBound.cot_le`: if `X` is complete and the Fourier coefficients satisfy
  `‖f̂‖_{ℓ^q(ℤᵈ; X)} ≤ B ‖f‖_{Lᵖ(𝕋ᵈ; X)}` (`TauCeti.TorusBound X d p q B`) with `p ≠ 0` and
  `1 ≤ q`, then `cᵛ(q; s) ≤ B` for every random moment `s ≥ p` and every law `ν` of scalars of
  modulus at least one.

No relation between `p` and `q` is needed. For conjugate exponents `1 ≤ p ≤ 2` and `q = p'`
these say that Fourier type `p` on the lattice gives type `p`, and Fourier type `p` on the torus
gives cotype `p'`, each with the same constant.

Both proofs place the vectors `x k` at distinct frequencies `(k, …, k) ∈ ℤᵈ`, multiply them by
independent coefficients `z k` and average. At each point `t` of the torus the rotated
coefficients `z k • eₖ(t)` have the same joint law as `z`, so the iterated norm over the torus and
the coefficients is the random norm `lawNorm ν s x`
(`MeasureTheory.Measure.lawNorm_eq_eLpNorm_eLpNorm_sum_smul`).

Combined with the transference of Euclidean Fourier bounds to the lattice and to the torus, a
Fourier bound `A` on `ℝᵈ` at conjugate exponents `1 < p < ∞` and `q` gives the type and cotype
constants `C_q^(-d/q) A`, where `C_q > 0` is `TauCeti.sincLower q` (`TauCeti.FourierBound.tau_le`,
`TauCeti.FourierBound.cot_le`); in dimension one the factor is `C_q^(-1/q)`.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, Proposition 7.3.6, pp. 95–96.
-/

public noncomputable section

open MeasureTheory MeasureTheory.Measure UnitAddTorus
open scoped ENNReal NNReal

namespace TauCeti

variable {d X : Type*} {ν : Measure ℂ} {p q s : ℝ≥0∞} {A : ℝ≥0} {n : ℕ}

/-! ### Trigonometric polynomials at diagonal frequencies -/

section Diagonal

variable (d) [Nonempty d]

/-- The frequency `(k, …, k) ∈ ℤᵈ` attached to the index `k`. -/
private def diagFreq (n : ℕ) : Fin n ↪ (d → ℤ) :=
  ⟨fun k _ ↦ (k : ℤ), fun k l h ↦ Fin.ext (by simpa using congrFun h (Classical.arbitrary d))⟩

/-- The coefficients placing `y k` at the frequency `(k, …, k)`. -/
private def diagCoeff [Zero X] (y : Fin n → X) : (d → ℤ) →₀ X :=
  (Finsupp.equivFunOnFinite.symm y).embDomain (diagFreq d n)

variable {d} [NormedAddCommGroup X]

private theorem eLpNorm_diagCoeff [Finite d] (y : Fin n → X) (p : ℝ≥0∞) :
    eLpNorm (diagCoeff d y) p count = eLpNorm y p count := by
  rw [diagCoeff, eLpNorm_embDomain_count]
  simp

variable [Fintype d] [NormedSpace ℂ X]

private theorem diagCoeff_sum_mFourier_smul (y : Fin n → X) (t : UnitAddTorus d) :
    ((diagCoeff d y).sum fun m v ↦ mFourier m t • v) = ∑ k, mFourier (diagFreq d n k) t • y k := by
  rw [diagCoeff, Finsupp.sum_embDomain, Finsupp.sum_fintype _ _ fun _ ↦ smul_zero _]
  simp

/-- The Fourier coefficients of the trigonometric polynomial with coefficients `diagCoeff d y`. -/
private theorem mFourierCoeff_diagCoeff_sum [CompleteSpace X] (y : Fin n → X) :
    mFourierCoeff (fun t : UnitAddTorus d ↦ (diagCoeff d y).sum fun m v ↦ mFourier m t • v) =
      diagCoeff d y := by
  funext m
  simp only [Finsupp.sum]
  rw [UnitAddTorus.mFourierCoeff_sum_mFourier_smul]
  exact ite_eq_left_iff.mpr fun h ↦ (Finsupp.notMem_support_iff.mp h).symm

/-- Rotating the vectors `z k • x k` by the diagonal characters gives the trigonometric polynomial
with coefficients `diagCoeff d (z • x)`. -/
private theorem sum_smul_mFourier_smul_eq (z : Fin n → ℂ) (x : Fin n → X) :
    (fun t : UnitAddTorus d ↦ ∑ k, z k • mFourier (diagFreq d n k) t • x k) =
      fun t ↦ (diagCoeff d (z • x)).sum fun m v ↦ mFourier m t • v := by
  funext t
  simp only [diagCoeff_sum_mFourier_smul, Pi.smul_apply', smul_comm (z _)]

/-- Rotating by the diagonal characters and averaging over the torus returns the random norm. -/
private theorem lawNorm_eq_eLpNorm_eLpNorm_diag [IsProbabilityMeasure ν]
    (hν : SymmetricLaw ℂ id ν) (x : Fin n → X) :
    lawNorm ν s x = eLpNorm (fun z : Fin n → ℂ ↦ eLpNorm (fun t : UnitAddTorus d ↦
      ∑ k, z k • mFourier (diagFreq d n k) t • x k) s volume) s (Measure.pi fun _ ↦ ν) := by
  have := UnitAddTorus.isProbabilityMeasure_volume (d := d)
  exact lawNorm_eq_eLpNorm_eLpNorm_sum_smul hν (μ := volume)
    (a := fun t k ↦ mFourier (diagFreq d n k) t) (fun k ↦ (map_continuous _).measurable)
    (fun t k ↦ norm_mFourier_apply _ t) x

end Diagonal

variable [Fintype d] [NormedAddCommGroup X] [NormedSpace ℂ X]

/-! ### Type from a lattice bound and cotype from a torus bound -/

/-- **Type from a lattice Fourier bound.** If `A` is a lattice bound for `X` at `(p, q)` on a
torus of positive dimension, with `1 ≤ p`, then the optimal type constant of `X` at sequence
exponent `p` and every random moment `s ≤ q` is at most `A`. The coefficient law may be any
rotation-invariant probability law of scalars of modulus at most one, such as the uniform phase
law. -/
theorem LatticeBound.tau_le [Nonempty d] [Fact (1 ≤ p)] [IsProbabilityMeasure ν]
    (hν : SymmetricLaw ℂ id ν) (hν₁ : ∀ᵐ z ∂ν, ‖z‖ ≤ 1) (h : LatticeBound X d p q A)
    (hs : s ≤ q) : TypeCotype.tau X ν p s ≤ A := by
  have := UnitAddTorus.isProbabilityMeasure_volume (d := d)
  refine TypeCotype.tau_le_iff.mpr fun n x ↦ ?_
  rcases eq_or_ne s 0 with rfl | hs₀
  · simp [lawNorm_def, eLpNorm_exponent_zero
      (by fun_prop : Continuous fun z : Fin n → ℂ ↦ ∑ k, z k • x k).aestronglyMeasurable]
  rw [lawNorm_eq_eLpNorm_eLpNorm_diag (d := d) hν x]
  have hmeas : Measurable fun z : Fin n → ℂ ↦ eLpNorm (fun t : UnitAddTorus d ↦
      ∑ k, z k • mFourier (diagFreq d n k) t • x k) s volume := by
    have hF : Measurable fun w : (Fin n → ℂ) × UnitAddTorus d ↦
        ‖∑ k, w.1 k • mFourier (diagFreq d n k) w.2 • x k‖ₑ := by fun_prop
    convert hF.eLpNorm_prod_right (p := s) (ν := volume) using 1
    funext z
    rw [eLpNorm_eNorm _ (by fun_prop)]
  have hz₁ : ∀ᵐ z ∂(Measure.pi fun _ : Fin n ↦ ν), ∀ k, ‖z k‖ ≤ 1 :=
    ae_pi_le_pi (Filter.eventually_pi fun _ ↦ hν₁)
  refine (eLpNorm_mono_eNorm_ae (g := fun _ ↦ (A : ℝ≥0∞) * ENNReal.ofReal ‖WithLp.toLp p x‖)
    hmeas.aestronglyMeasurable (hz₁.mono fun z hz ↦ ?_)).trans ?_
  · -- For fixed coefficients, apply the lattice bound to the rotated polynomial.
    rw [eNorm_eq_self, eNorm_eq_self, sum_smul_mFourier_smul_eq]
    calc _ ≤ eLpNorm (fun t : UnitAddTorus d ↦ (diagCoeff d (z • x)).sum
            fun m v ↦ mFourier m t • v) q volume := eLpNorm_le_eLpNorm_of_exponent_le hs
      _ ≤ A * eLpNorm (diagCoeff d (z • x)) p count := h.eLpNorm_finsupp_sum_mFourier_smul_le _
      _ = A * ENNReal.ofReal ‖WithLp.toLp p (z • x)‖ := by
        rw [eLpNorm_diagCoeff, eLpNorm_count_eq_enorm_toLp, ofReal_norm]
      _ ≤ A * ENNReal.ofReal ‖WithLp.toLp p x‖ := by
        gcongr
        refine PiLp.norm_mono fun k ↦ ?_
        simpa [norm_smul] using mul_le_of_le_one_left (norm_nonneg (x k)) (hz k)
  · rw [eLpNorm_const _ hs₀ (IsProbabilityMeasure.ne_zero _)]
    simp

/-- **Cotype from a torus Fourier bound.** If `B` is a torus bound for the complex Banach space
`X` at `(p, q)` on a torus of positive dimension, with `p ≠ 0` and `1 ≤ q`, then the optimal
cotype constant of `X` at sequence exponent `q` and every random moment `s ≥ p` is at most `B`.
The coefficient law may be any rotation-invariant probability law of scalars of modulus at least
one, such as the uniform phase law. -/
theorem TorusBound.cot_le [Nonempty d] [CompleteSpace X] [Fact (1 ≤ q)] [IsProbabilityMeasure ν]
    (hν : SymmetricLaw ℂ id ν) (hν₁ : ∀ᵐ z ∂ν, 1 ≤ ‖z‖) {B : ℝ≥0} (h : TorusBound X d p q B)
    (hp : p ≠ 0) (hps : p ≤ s) : TypeCotype.cot X ν q s ≤ B := by
  have := UnitAddTorus.isProbabilityMeasure_volume (d := d)
  rw [TypeCotype.cot_def]
  refine iSup_le fun n ↦ ?_
  rw [TypeCotype.cotypeAt_def]
  refine iSup_le fun x ↦ ENNReal.div_le_of_le_mul ?_
  refine le_trans ?_ (mul_le_mul' le_rfl (lawNorm_mono_exponent hps x))
  have hz₁ : ∀ᵐ z ∂(Measure.pi fun _ : Fin n ↦ ν), ∀ k, 1 ≤ ‖z k‖ :=
    ae_pi_le_pi (Filter.eventually_pi fun _ ↦ hν₁)
  rw [lawNorm_eq_eLpNorm_eLpNorm_diag (d := d) hν x,
    ← eLpNorm_const_mul_ennreal_of_pos (pos_iff_ne_zero.mpr hp)]
  calc ENNReal.ofReal ‖WithLp.toLp q x‖
      = eLpNorm (fun _ : Fin n → ℂ ↦ ENNReal.ofReal ‖WithLp.toLp q x‖) p
          (Measure.pi fun _ ↦ ν) := by
        rw [eLpNorm_const _ hp (IsProbabilityMeasure.ne_zero _)]
        simp
    _ ≤ _ := eLpNorm_mono_eNorm_ae aestronglyMeasurable_const (hz₁.mono fun z hz ↦ ?_)
  -- For fixed coefficients, apply the torus bound to the rotated polynomial.
  have hP : MemLp (fun t : UnitAddTorus d ↦ ∑ k, z k • mFourier (diagFreq d n k) t • x k) p
      volume :=
    (by fun_prop : Continuous fun t : UnitAddTorus d ↦
      ∑ k, z k • mFourier (diagFreq d n k) t • x k).memLp_of_hasCompactSupport (.of_compactSpace _)
  rw [sum_smul_mFourier_smul_eq] at hP
  rw [eNorm_eq_self, eNorm_eq_self, sum_smul_mFourier_smul_eq]
  calc ENNReal.ofReal ‖WithLp.toLp q x‖ ≤ ENNReal.ofReal ‖WithLp.toLp q (z • x)‖ := by
        gcongr
        refine PiLp.norm_mono fun k ↦ ?_
        simpa [norm_smul] using le_mul_of_one_le_left (norm_nonneg (x k)) (hz k)
    _ = eLpNorm (mFourierCoeff fun t : UnitAddTorus d ↦ (diagCoeff d (z • x)).sum
          fun m v ↦ mFourier m t • v) q count := by
        rw [mFourierCoeff_diagCoeff_sum, eLpNorm_diagCoeff, eLpNorm_count_eq_enorm_toLp,
          ofReal_norm]
    _ ≤ _ := h.eLpNorm_mFourierCoeff_le hP

/-! ### Euclidean Fourier bounds -/

/-- **Type from Euclidean Fourier type.** For conjugate exponents `1 < p < ∞` and `q`, a Fourier
bound `A` for the complex Banach space `X` on `ℝᵈ`, `d` nonempty, bounds the optimal type
constant at sequence exponent `p` and every random moment `s ≤ q` by `C_q^(-d/q) A`, where
`C_q = TauCeti.sincLower q > 0`. The coefficient law is as in `TauCeti.LatticeBound.tau_le`. -/
theorem FourierBound.tau_le [Nonempty d] [CompleteSpace X] [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    [p.HolderConjugate q] [IsProbabilityMeasure ν] (hν : SymmetricLaw ℂ id ν)
    (hν₁ : ∀ᵐ z ∂ν, ‖z‖ ≤ 1) (hp : 1 < p) (hp_top : p ≠ ∞)
    (h : FourierBound X (EuclideanSpace ℝ d) p q A) (hs : s ≤ q) :
    TypeCotype.tau X ν p s ≤
      A * (sincLower q.toReal ^ (-(Fintype.card d : ℝ) / q.toReal)).toNNReal := by
  exact_mod_cast (h.latticeBound hp hp_top).tau_le hν hν₁ hs

/-- **Cotype from Euclidean Fourier type.** For conjugate exponents `1 < p < ∞` and `q`, a Fourier
bound `A` for the complex Banach space `X` on `ℝᵈ`, `d` nonempty, bounds the optimal cotype
constant at sequence exponent `q` and every random moment `s ≥ p` by `C_q^(-d/q) A`, where
`C_q = TauCeti.sincLower q > 0`. The coefficient law is as in `TauCeti.TorusBound.cot_le`. -/
theorem FourierBound.cot_le [Nonempty d] [CompleteSpace X] [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    [p.HolderConjugate q] [IsProbabilityMeasure ν] (hν : SymmetricLaw ℂ id ν)
    (hν₁ : ∀ᵐ z ∂ν, 1 ≤ ‖z‖) (hp : 1 < p) (hp_top : p ≠ ∞)
    (h : FourierBound X (EuclideanSpace ℝ d) p q A) (hps : p ≤ s) :
    TypeCotype.cot X ν q s ≤
      A * (sincLower q.toReal ^ (-(Fintype.card d : ℝ) / q.toReal)).toNNReal := by
  exact_mod_cast (h.torusBound hp hp_top).cot_le hν hν₁ (zero_lt_one.trans hp).ne' hps

end TauCeti
