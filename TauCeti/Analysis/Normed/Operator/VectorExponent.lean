/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Asymptotics.ExpGrowth
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import TauCeti.Analysis.Asymptotics.ExpGrowth

/-!
# Exponents of vectors and the maximal exponent

Let `F = (F n)` be a sequence of continuous linear maps `V → W n`. The
*exponent* of a vector `v` is `χ(F, v) = limsup (1 / n) log ‖F n v‖` and the *maximal exponent* is
`χ(F) = limsup (1 / n) log ‖F n‖`, both in `[-∞, ∞]` with `log 0 = -∞`. They are Mathlib's upper
exponential growth rates `ExpGrowth.expGrowthSup` of the sequences `‖F n v‖ₑ` and `‖F n‖ₑ`.
Unlike the Lyapunov exponents of the Furstenberg–Kesten theorem, they are defined at every point,
for every sequence of maps, invertible or not.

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

variable {𝕜 V : Type*} {W : ℕ → Type*} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup V] [NormedSpace 𝕜 V]
  [∀ n, SeminormedAddCommGroup (W n)] [∀ n, NormedSpace 𝕜 (W n)]

/-- The exponent `χ(F, v) = limsup (1 / n) log ‖F n v‖` of a vector `v` under a sequence of
linear maps, in `[-∞, ∞]` with `log 0 = -∞`. -/
noncomputable def vectorExponent (F : (n : ℕ) → V →L[𝕜] W n) (v : V) : EReal :=
  expGrowthSup fun n ↦ ‖F n v‖ₑ

/-- The maximal exponent `χ(F) = limsup (1 / n) log ‖F n‖` of a sequence of linear maps, in
`[-∞, ∞]` with `log 0 = -∞`. -/
noncomputable def maxExponent (F : (n : ℕ) → V →L[𝕜] W n) : EReal :=
  expGrowthSup fun n ↦ ‖F n‖ₑ

variable {F : (n : ℕ) → V →L[𝕜] W n}

/-- The exponent of a vector is the upper exponential growth rate of its image norms. -/
theorem vectorExponent_eq_expGrowthSup (F : (n : ℕ) → V →L[𝕜] W n) (v : V) :
    vectorExponent F v = expGrowthSup fun n ↦ ‖F n v‖ₑ := (rfl)

/-- The maximal exponent is the upper exponential growth rate of the operator norms. -/
theorem maxExponent_eq_expGrowthSup (F : (n : ℕ) → V →L[𝕜] W n) :
    maxExponent F = expGrowthSup fun n ↦ ‖F n‖ₑ := (rfl)

/-- Unfolds the exponent of a vector as an upper limit. -/
theorem vectorExponent_def (F : (n : ℕ) → V →L[𝕜] W n) (v : V) :
    vectorExponent F v = limsup (fun n : ℕ ↦ ENNReal.log ‖F n v‖ₑ / n) atTop := by
  rw [vectorExponent, expGrowthSup]

/-- Unfolds the maximal exponent as an upper limit. -/
theorem maxExponent_def (F : (n : ℕ) → V →L[𝕜] W n) :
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

variable {𝕜 V : Type*} {W : ℕ → Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup V] [NormedSpace 𝕜 V]
  [∀ n, NormedAddCommGroup (W n)] [∀ n, NormedSpace 𝕜 (W n)] {F : (n : ℕ) → V →L[𝕜] W n}

/-- In finite dimension, the maximal exponent is the largest exponent of the vectors of a
basis. -/
theorem maxExponent_eq_iSup_basis [CompleteSpace 𝕜] {ι : Type*} [Finite ι] (b : Basis ι 𝕜 V) :
    maxExponent F = ⨆ i, vectorExponent F (b i) := by
  cases nonempty_fintype ι
  refine le_antisymm ?_ (iSup_le fun i ↦ vectorExponent_le_maxExponent _)
  let C := Fintype.card ι • ‖b.equivFunL.toContinuousLinearMap‖₊
  have h n : ‖F n‖ₑ ≤ C * ∑ i, ‖F n (b i)‖ₑ := by
    have := b.opNNNorm_le (u := F n) (∑ i, ‖F n (b i)‖₊)
      fun i ↦ Finset.single_le_sum (f := fun j ↦ ‖F n (b j)‖₊) (fun j _ ↦ by positivity)
        (Finset.mem_univ i)
    simpa [C, eNorm_eq_nnNorm] using ENNReal.coe_le_coe.2 this
  refine (expGrowthSup_le_of_eventually_le ENNReal.coe_ne_top (.of_forall h)).trans_eq ?_
  have hsum := expGrowthSup_sum (fun i n ↦ ‖F n (b i)‖ₑ) Finset.univ
  simp only [Finset.mem_univ, iSup_pos] at hsum
  simpa only [Finset.sum_fn, vectorExponent] using hsum

/-- In finite dimension, the maximal exponent is the supremum of the exponents of the vectors. -/
theorem iSup_vectorExponent [CompleteSpace 𝕜] [FiniteDimensional 𝕜 V] :
    ⨆ v, vectorExponent F v = maxExponent F :=
  le_antisymm (iSup_le vectorExponent_le_maxExponent)
    ((maxExponent_eq_iSup_basis (Module.finBasis 𝕜 V)).trans_le
      (iSup_comp_le (vectorExponent F) (Module.finBasis 𝕜 V)))

/-- In finite dimension, the maximal exponent is the exponent of some vector. -/
theorem exists_vectorExponent_eq_maxExponent [CompleteSpace 𝕜] [FiniteDimensional 𝕜 V] :
    ∃ v, vectorExponent F v = maxExponent F := by
  have hb := maxExponent_eq_iSup_basis (F := F) (Module.finBasis 𝕜 V)
  rcases isEmpty_or_nonempty (Fin (finrank 𝕜 V)) with h | h
  · exact ⟨0, by rw [hb, iSup_of_empty, vectorExponent_zero]⟩
  · obtain ⟨i, hi⟩ := exists_eq_ciSup_of_finite (f := fun i ↦ vectorExponent F (finBasis 𝕜 V i))
    exact ⟨_, hi.trans hb.symm⟩

end FiniteDimensional

end TauCeti
