/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Asymptotics.ExpGrowth
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import TauCeti.Dynamics.Cocycle.FurstenbergKesten
public import TauCeti.Dynamics.Cocycle.SlowSubspace
import Mathlib.Analysis.Asymptotics.Lemmas
import TauCeti.Analysis.Asymptotics.ExpGrowth
import TauCeti.Analysis.SpecialFunctions.Log.ENNRealLog.Basic
import TauCeti.Analysis.SpecialFunctions.Log.ERealExp

/-!
# Exponents of vectors and the maximal exponent

Let `F = (F n)` be a sequence of continuous linear maps `V → W` between normed spaces. The
*exponent* of a vector `v` is `χ(F, v) = limsup (1 / n) log ‖F n v‖` and the *maximal exponent* is
`χ(F) = limsup (1 / n) log ‖F n‖`, both in `[-∞, ∞]` with `log 0 = -∞`. They are Mathlib's upper
exponential growth rates `ExpGrowth.expGrowthSup` of the sequences `‖F n v‖ₑ` and `‖F n‖ₑ`.
Unlike the Lyapunov exponents of the Furstenberg–Kesten theorem, they are defined at every point,
for every sequence of maps, invertible or not.

For the linear cocycle `A_n(x) = A(T^(n-1) x) ⋯ A(x)` of `TauCeti.cocycle`, the family is
`F n = A_n(x)`, and `χ(x, v)` is the exponent of `v` at `x`.

## Main definitions

* `TauCeti.vectorExponent F v`: the exponent `χ(F, v)` of a vector.
* `TauCeti.maxExponent F`: the maximal exponent `χ(F)`.
* `TauCeti.vectorExponentSublevel F s`: the subspace `{v | χ(F, v) ≤ s}`.

## Main results

* `TauCeti.vectorExponent_smul`, `TauCeti.vectorExponent_add_le`: `χ(F, c v) = χ(F, v)` for
  `c ≠ 0`, and `χ(F, v + w) ≤ max (χ(F, v)) (χ(F, w))`.
* `TauCeti.vectorExponent_le_maxExponent`: `χ(F, v) ≤ χ(F)`.
* `TauCeti.maxExponent_eq_iSup_basis`: in finite dimension, `χ(F)` is the largest exponent of the
  vectors of any basis; `TauCeti.iSup_vectorExponent` and
  `TauCeti.exists_vectorExponent_eq_maxExponent`: it is the largest exponent of a vector.
* `TauCeti.vectorExponent_cocycle_apply`: cocycle invariance `χ(T x, A(x) v) = χ(x, v)`, for
  every generator.
* `TauCeti.slowSubspace_eq_vectorExponentSublevel`: the slow subspace `V_t(x)` is
  `{v | χ(x, v) ≤ t}`.
* `MeasureTheory.MeasurePreserving.ae_maxExponent_cocycle_eq`: under the hypotheses of the
  Furstenberg–Kesten theorem, on a nonzero space, the maximal exponent of the cocycle is almost
  everywhere the top Lyapunov exponent.

## References

* M. Viana, *Lectures on Lyapunov Exponents*, Cambridge Studies in Advanced Mathematics 145,
  Cambridge University Press, 2014, Theorem 3.12, p. 28 (the top exponent as the growth rate of
  `‖A_n‖`), and Theorem 4.1 (a), p. 39 (the subspaces `{v | χ(x, v) ≤ t}`).
* L. Barreira, *Lyapunov Exponents*, Birkhäuser, 2017, Theorem 10.1.8, pp. 207–208.
-/

public section

open Filter Module Topology ExpGrowth
open scoped ENNReal

namespace TauCeti

section Family

variable {𝕜 V W : Type*} [NontriviallyNormedField 𝕜] [SeminormedAddCommGroup V] [NormedSpace 𝕜 V]
  [SeminormedAddCommGroup W] [NormedSpace 𝕜 W]

/-- The exponent `χ(F, v) = limsup (1 / n) log ‖F n v‖` of a vector `v` under a sequence of
linear maps, in `[-∞, ∞]` with `log 0 = -∞`. -/
noncomputable def vectorExponent (F : ℕ → V →L[𝕜] W) (v : V) : EReal :=
  expGrowthSup fun n ↦ ‖F n v‖ₑ

/-- The maximal exponent `χ(F) = limsup (1 / n) log ‖F n‖` of a sequence of linear maps, in
`[-∞, ∞]` with `log 0 = -∞`. -/
noncomputable def maxExponent (F : ℕ → V →L[𝕜] W) : EReal :=
  expGrowthSup fun n ↦ ‖F n‖ₑ

variable {F : ℕ → V →L[𝕜] W}

/-- The exponent of a vector is the upper exponential growth rate of its image norms. -/
theorem vectorExponent_eq_expGrowthSup (F : ℕ → V →L[𝕜] W) (v : V) :
    vectorExponent F v = expGrowthSup fun n ↦ ‖F n v‖ₑ := (rfl)

/-- The maximal exponent is the upper exponential growth rate of the operator norms. -/
theorem maxExponent_eq_expGrowthSup (F : ℕ → V →L[𝕜] W) :
    maxExponent F = expGrowthSup fun n ↦ ‖F n‖ₑ := (rfl)

/-- Unfolds the exponent of a vector as an upper limit. -/
theorem vectorExponent_def (F : ℕ → V →L[𝕜] W) (v : V) :
    vectorExponent F v = limsup (fun n : ℕ ↦ ENNReal.log ‖F n v‖ₑ / n) atTop := by
  rw [vectorExponent, expGrowthSup]

/-- Unfolds the maximal exponent as an upper limit. -/
theorem maxExponent_def (F : ℕ → V →L[𝕜] W) :
    maxExponent F = limsup (fun n : ℕ ↦ ENNReal.log ‖F n‖ₑ / n) atTop := by
  rw [maxExponent, expGrowthSup]

/-- The zero vector has exponent `-∞`. -/
@[simp]
theorem vectorExponent_zero : vectorExponent F 0 = ⊥ := by
  simp only [vectorExponent, map_zero, eNorm_zero]
  exact expGrowthSup_zero

/-- The exponent of a vector does not change under multiplication by a nonzero scalar. -/
@[simp]
theorem vectorExponent_smul {c : 𝕜} (hc : c ≠ 0) (v : V) :
    vectorExponent F (c • v) = vectorExponent F v := by
  simp only [vectorExponent, map_smul, eNorm_smul]
  exact expGrowthSup_const_mul (eNorm_ne_zero.2 hc) eNorm_ne_top _

/-- A vector and its negative have the same exponent. -/
@[simp]
theorem vectorExponent_neg (v : V) : vectorExponent F (-v) = vectorExponent F v := by
  rw [← neg_one_smul 𝕜 v, vectorExponent_smul (neg_ne_zero.2 one_ne_zero)]

/-- The exponent of a sum is at most the larger of the two exponents. -/
theorem vectorExponent_add_le (v w : V) :
    vectorExponent F (v + w) ≤ max (vectorExponent F v) (vectorExponent F w) := by
  rw [vectorExponent, vectorExponent, vectorExponent, ← expGrowthSup_add]
  exact expGrowthSup_monotone fun n ↦ by simpa only [map_add, Pi.add_apply] using eNorm_add_le _ _

variable (F) in
/-- The subspace `{v | χ(F, v) ≤ s}` of the vectors of exponent at most `s`. -/
def vectorExponentSublevel (s : EReal) : Submodule 𝕜 V where
  carrier := {v | vectorExponent F v ≤ s}
  zero_mem' := by simp
  add_mem' {v w} hv hw := (vectorExponent_add_le v w).trans (max_le hv hw)
  smul_mem' c v hv := by
    rcases eq_or_ne c 0 with rfl | hc
    · simp
    · simpa only [Set.mem_ofPred_eq, vectorExponent_smul hc] using hv

/-- Membership in the sublevel subspace of the exponent. -/
@[simp]
theorem mem_vectorExponentSublevel {s : EReal} {v : V} :
    v ∈ vectorExponentSublevel F s ↔ vectorExponent F v ≤ s :=
  Iff.rfl

/-- The sublevel subspaces of the exponent increase with the level. -/
theorem vectorExponentSublevel_mono {s t : EReal} (hst : s ≤ t) :
    vectorExponentSublevel F s ≤ vectorExponentSublevel F t :=
  fun _ hv ↦ (mem_vectorExponentSublevel.1 hv).trans hst

/-- The exponent of a vector is at most the maximal exponent. -/
theorem vectorExponent_le_maxExponent (v : V) : vectorExponent F v ≤ maxExponent F :=
  expGrowthSup_le_of_eventually_le (b := ‖v‖ₑ) eNorm_ne_top
    (.of_forall fun n ↦ ((F n).le_opENorm v).trans_eq (mul_comm _ _))

end Family

section FiniteDimensional

variable {𝕜 V W : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup V] [NormedSpace 𝕜 V]
  [NormedAddCommGroup W] [NormedSpace 𝕜 W] {F : ℕ → V →L[𝕜] W}

/-- In finite dimension, the maximal exponent is the largest exponent of the vectors of a
basis. -/
theorem maxExponent_eq_iSup_basis [CompleteSpace 𝕜] {ι : Type*} [Finite ι] (b : Basis ι 𝕜 V) :
    maxExponent F = ⨆ i, vectorExponent F (b i) := by
  cases nonempty_fintype ι
  refine le_antisymm ?_ (iSup_le fun i ↦ vectorExponent_le_maxExponent _)
  obtain ⟨C, -, hC⟩ := b.exists_opNNNorm_le (F := W)
  have h n : ‖F n‖ₑ ≤ C * ∑ i, ‖F n (b i)‖ₑ := by
    have := hC (u := F n) (∑ i, ‖F n (b i)‖₊)
      fun i ↦ Finset.single_le_sum (f := fun j ↦ ‖F n (b j)‖₊) (fun j _ ↦ by positivity)
        (Finset.mem_univ i)
    simpa [eNorm_eq_nnNorm] using ENNReal.coe_le_coe.2 this
  refine (expGrowthSup_le_of_eventually_le ENNReal.coe_ne_top (.of_forall h)).trans_eq ?_
  have hsum := expGrowthSup_sum (fun i n ↦ ‖F n (b i)‖ₑ) Finset.univ
  simp only [Finset.mem_univ, iSup_pos] at hsum
  have hfun : (fun n ↦ ∑ i, ‖F n (b i)‖ₑ) = ∑ i, fun n ↦ ‖F n (b i)‖ₑ := by
    ext n
    simp
  rw [hfun, hsum]
  simp only [vectorExponent]

/-- In finite dimension, the maximal exponent is the supremum of the exponents of the vectors. -/
theorem iSup_vectorExponent [CompleteSpace 𝕜] [FiniteDimensional 𝕜 V] :
    ⨆ v, vectorExponent F v = maxExponent F :=
  le_antisymm (iSup_le vectorExponent_le_maxExponent)
    ((maxExponent_eq_iSup_basis (Module.finBasis 𝕜 V)).trans_le
      (iSup_le fun _ ↦ le_iSup (vectorExponent F) _))

/-- In finite dimension, the maximal exponent is the exponent of some vector. -/
theorem exists_vectorExponent_eq_maxExponent [CompleteSpace 𝕜] [FiniteDimensional 𝕜 V] :
    ∃ v, vectorExponent F v = maxExponent F := by
  have hb := maxExponent_eq_iSup_basis (F := F) (Module.finBasis 𝕜 V)
  rcases isEmpty_or_nonempty (Fin (finrank 𝕜 V)) with h | h
  · exact ⟨0, by rw [hb, iSup_of_empty, vectorExponent_zero]⟩
  · obtain ⟨i, hi⟩ := exists_eq_ciSup_of_finite (f := fun i ↦ vectorExponent F (finBasis 𝕜 V i))
    exact ⟨_, hi.trans hb.symm⟩

end FiniteDimensional

section Cocycle

variable {Ω 𝕜 V : Type*} [NontriviallyNormedField 𝕜] [SeminormedAddCommGroup V] [NormedSpace 𝕜 V]

/-- **Cocycle invariance of the exponent of a vector**: `χ(T x, A(x) v) = χ(x, v)` for the cocycle
`A_n(x) = A(T^(n-1) x) ⋯ A(x)`, for every generator `A`, invertible or not. -/
theorem vectorExponent_cocycle_apply (A : Ω → V →L[𝕜] V) (T : Ω → Ω) (x : Ω) (v : V) :
    vectorExponent (fun n ↦ cocycle A T n (T x)) (A x v) =
      vectorExponent (fun n ↦ cocycle A T n x) v := by
  rw [vectorExponent, vectorExponent,
    ← expGrowthSup_comp_add (fun n ↦ ‖cocycle A T n x v‖ₑ) 1]
  simp only [cocycle_succ', mul_apply_eq_comp]

/-- The slow subspace `V_t(x)` of the cocycle generated by `A` is the subspace of the vectors `v`
with `χ(x, v) ≤ t`. -/
theorem slowSubspace_eq_vectorExponentSublevel (A : Ω → V →L[𝕜] V) (T : Ω → Ω) (x : Ω)
    (t : ℝ) : slowSubspace A T x t = vectorExponentSublevel (fun n ↦ cocycle A T n x) t := by
  ext v
  rw [mem_slowSubspace_iff, mem_vectorExponentSublevel]
  constructor
  · intro h
    refine EReal.le_of_forall_lt_iff_le.1 fun z hz ↦ ?_
    obtain ⟨C, hC⟩ := h (z - t) (sub_pos.2 (EReal.coe_lt_coe_iff.1 hz))
    refine (expGrowthSup_le_of_eventually_le (b := ENNReal.ofReal C) ENNReal.ofReal_ne_top
      (v := fun n : ℕ ↦ EReal.exp (z * n)) (.of_forall fun n ↦ ?_)).trans_eq expGrowthSup_exp
    rw [EReal.exp_coe_mul_natCast, ← ofReal_norm, ← ENNReal.ofReal_mul' (Real.exp_pos _).le]
    exact ENNReal.ofReal_le_ofReal ((hC n).trans_eq (by rw [add_sub_cancel]))
  · intro h ε hε
    have hlt : (t : EReal) < ((t + ε : ℝ) : EReal) := EReal.coe_lt_coe_iff.2 (by linarith)
    -- The eventual bound `‖A_n(x) v‖ ≤ e^{n (t + ε)}` is a big-O bound at `atTop`; since the
    -- exponential never vanishes, it holds with some constant for every `n`.
    have hO : (fun n : ℕ ↦ ‖cocycle A T n x v‖) =O[atTop] fun n : ℕ ↦ Real.exp (n * (t + ε)) := by
      refine Asymptotics.IsBigO.of_bound 1 ?_
      filter_upwards [eventually_le_exp (h.trans_lt hlt)] with n hn
      rw [EReal.exp_coe_mul_natCast, ← ofReal_norm,
        ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le] at hn
      simpa [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] using hn
    obtain ⟨C, hC⟩ :=
      (Asymptotics.isBigO_nat_atTop_iff fun n hn ↦ absurd hn (Real.exp_pos _).ne').1 hO
    exact ⟨C, fun n ↦ by simpa [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] using hC n⟩

end Cocycle

end TauCeti

namespace MeasureTheory.MeasurePreserving

open TauCeti
open scoped Ring

variable {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {T : Ω → Ω}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {A : Ω → E →L[ℝ] E}

/-- **Agreement with the top Lyapunov exponent.** Under the hypotheses of the Furstenberg–Kesten
theorem, on a nonzero space, the maximal exponent `χ(x)` of the cocycle is almost everywhere the
top Lyapunov exponent `λ_0(x)`. -/
theorem ae_maxExponent_cocycle_eq [Nontrivial E] [IsFiniteMeasure μ]
    (hT : MeasurePreserving T μ μ) (hA : AEStronglyMeasurable A μ)
    (hinv : ∀ᵐ x ∂μ, IsUnit (A x)) (hA₁ : Integrable (fun x ↦ Real.posLog ‖A x‖) μ)
    (hA₂ : Integrable (fun x ↦ Real.posLog ‖(A x)⁻¹ʳ‖) μ) :
    ∀ᵐ x ∂μ, maxExponent (fun n ↦ cocycle A T n x) = lyapunovExponent A T 0 x := by
  filter_upwards [hT.tendsto_log_norm_cocycle hA hinv hA₁ hA₂,
    ae_all_iff.2 (hT.quasiMeasurePreserving.ae_isUnit_cocycle hinv)] with x hx hunit
  rw [maxExponent_def]
  refine Tendsto.limsup_eq ?_
  have hfun : (fun n : ℕ ↦ ENNReal.log ‖cocycle A T n x‖ₑ / n) =
      fun n : ℕ ↦ (((n : ℝ)⁻¹ * Real.log ‖cocycle A T n x‖ : ℝ) : EReal) := by
    funext n
    rw [TauCeti.ENNReal.log_enorm_of_ne_zero (hunit n).ne_zero, mul_comm,
      ← div_eq_mul_inv, EReal.coe_div, EReal.coe_natCast]
  rw [hfun]
  exact EReal.tendsto_coe.2 hx.1

end MeasureTheory.MeasurePreserving
