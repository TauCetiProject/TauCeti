/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Algebra.Logarithm
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.LinearAlgebra.UnitaryGroup
public import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Form
public import TauCeti.RepresentationTheory.DiscreteSeries.LowestKType.Steep
import TauCeti.Analysis.Matrix.Logarithm
import TauCeti.LinearAlgebra.Matrix.Submatrix.Basic

/-!
# Laplace data

Let `ε : n → ℤˣ` and `η : m → ℤˣ` be signs and `l : n → ℤ`, `k : m → ℤ` doubled Harish-Chandra
parameters for them, with lowest `K`-types `TauCeti.lowestKType ε l` and `TauCeti.lowestKType η k`.
This file sets up the data of Laplace's method for the period of a product of two discrete series
coefficients over a group `S` with a homomorphism `j : S →* U(ε) × U(η)`, where `U(ε)` is
`Matrix.unitaryGroupOf` of the diagonal sign matrix of `ε`. The phase `φ : S →* Multiplicative ℂ`
enters through the factor `exp (-φ s)`, which multiplies the product `c_l(g) · conj (c_k(g'))` of
the two Flensted-Jensen coefficients in the Laplace integrand.

## Main definitions

* `TauCeti.DiscreteSeries.phaseDiff`: the `ℂ`-linear phase difference `tr (μ Y) - tr (μ' Y')` at
  `(Y, Y')`, where `μ`, `μ'` are the lowest `K`-types of `l`, `k` as diagonal matrices.
* `TauCeti.DiscreteSeries.subOnePair`: the pair `(g - 1, g' - 1)` for `j s = (g, g')`.
* `TauCeti.DiscreteSeries.IsLaplaceDatum`: the properties of `j`, `τ : X ↪ m` and `φ` that
  Laplace's method uses, including steepness (`TauCeti.DiscreteSeries.IsSteep`) of `l`.

## Main results

* `TauCeti.DiscreteSeries.phaseDiff_apply`, `phaseDiff_eq_trace`, `subOnePair_mul`: evaluation.
* `TauCeti.DiscreteSeries.norm_phaseDiff_log_sub_le`: a quadratic bound on the difference between
  the logarithmic phase and the phase at the shifted matrices.
* `TauCeti.DiscreteSeries.IsLaplaceDatum.norm_cexp_neg_phase`: `exp (-φ s)` has norm `1`.
* `TauCeti.DiscreteSeries.IsLaplaceDatum.exists_subOnePair_eq_and_phase_eq_zero`: diagonal lifts.

## References

* <https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh>
  (Apache 2.0, Copyright 2026 Anthropic, PBC): adapted from `New.HCParam.phase`,
  `New.DiscreteSeries.subOnePair` and `New.DiscreteSeries.IsLaplaceDatum`
  (`src/New/Appendix/DiscreteSeries/SteepParameters.lean`), with `New.USign ε` replaced by
  `Matrix.unitaryGroupOf` of the diagonal sign matrix, `inclMatrix ℂ σ` by
  `(1 : Matrix n n ℂ).submatrix id σ`, the map `τ : X → m` by an embedding and the additive
  phase by a bundled homomorphism. The logarithmic phase comparison follows the phase comparison
  in `New.DiscreteSeries.IsLaplaceDatum.norm_laplaceIntegrand_le_mul_re_add`
  (`src/New/Appendix/DiscreteSeries/Periods.lean`).
-/

public section

open Matrix

namespace TauCeti.DiscreteSeries

variable {n m X S : Type*} [Fintype n] [Fintype m]

section phaseDiff

variable (ε : n → ℤˣ) (l : n → ℤ) (η : m → ℤˣ) (k : m → ℤ)

/-- The difference `tr (μ Y) - tr (μ' Y')` of the two phases at `x = (Y, Y')`, where `μ` and `μ'`
are the lowest `K`-types of `l` and `k`, read as diagonal matrices (`phaseDiff_eq_trace`). It is
`ℂ`-linear, so `map_add`, `map_sub`, `map_neg`, `map_smul` and `map_zero` apply. -/
def phaseDiff : (Matrix n n ℂ × Matrix m m ℂ) →ₗ[ℂ] ℂ where
  toFun x := ∑ i, (lowestKType ε l i : ℂ) * x.1 i i - ∑ i, (lowestKType η k i : ℂ) * x.2 i i
  map_add' x y := by
    simp only [Prod.fst_add, Prod.snd_add, Matrix.add_apply, mul_add, Finset.sum_add_distrib]
    ring
  map_smul' c x := by
    simp only [Prod.smul_fst, Prod.smul_snd, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply,
      mul_sub, Finset.mul_sum, mul_left_comm c]

/-- Unfold the phase difference as a difference of weighted diagonal sums. -/
theorem phaseDiff_apply (x : Matrix n n ℂ × Matrix m m ℂ) : phaseDiff ε l η k x =
    ∑ i, (lowestKType ε l i : ℂ) * x.1 i i - ∑ i, (lowestKType η k i : ℂ) * x.2 i i := (rfl)

/-- The phase difference is a difference of traces of diagonal multiples. -/
theorem phaseDiff_eq_trace [DecidableEq n] [DecidableEq m] (x : Matrix n n ℂ × Matrix m m ℂ) :
    phaseDiff ε l η k x = (diagonal (fun i ↦ (lowestKType ε l i : ℂ)) * x.1).trace -
      (diagonal (fun i ↦ (lowestKType η k i : ℂ)) * x.2).trace := by
  simp [phaseDiff_apply, trace, diagonal_mul]

end phaseDiff

variable [DecidableEq n] [DecidableEq m] {ε : n → ℤˣ} {η : m → ℤˣ}

open scoped Matrix.Norms.Frobenius in
/-- If `g` and `g'` are within Frobenius distance `1 / 2` of the identity, the phase differences at
`(log g, log g')` and `(g - 1, g' - 1)` differ in norm by at most
`‖D‖ * ‖g - 1‖ ^ 2 + ‖D'‖ * ‖g' - 1‖ ^ 2`, where `D` and `D'` are the diagonal matrices of the
lowest `K`-types of `l` and `k`, and all matrix norms are Frobenius norms. When `g` and `g'` are the
components of `j s` for a Laplace datum with phase `φ`, the second phase difference is `φ s` by
`IsLaplaceDatum.phase_eq`. -/
theorem norm_phaseDiff_log_sub_le {l : n → ℤ} {k : m → ℤ}
    {g : Matrix n n ℂ} {g' : Matrix m m ℂ} (hg : ‖g - 1‖ ≤ 2⁻¹) (hg' : ‖g' - 1‖ ≤ 2⁻¹) :
    let D := diagonal (fun i ↦ (lowestKType ε l i : ℂ))
    let D' := diagonal (fun i ↦ (lowestKType η k i : ℂ))
    ‖phaseDiff ε l η k (NormedSpace.log g, NormedSpace.log g') -
      phaseDiff ε l η k (g - 1, g' - 1)‖ ≤
        ‖D‖ * ‖g - 1‖ ^ 2 + ‖D'‖ * ‖g' - 1‖ ^ 2 := by
  intro D D'
  rw [← map_sub, phaseDiff_eq_trace]
  simp only [Prod.fst_sub, Prod.snd_sub]
  refine (norm_sub_le _ _).trans ?_
  simpa only [add_sub_cancel] using
    add_le_add (norm_trace_mul_log_one_add_sub_self_le D hg)
      (norm_trace_mul_log_one_add_sub_self_le D' hg')

section Monoid

variable [Monoid S]

variable (j : S →* unitaryGroupOf (diagonal fun i ↦ ((ε i : ℤ) : ℂ)) ×
    unitaryGroupOf (diagonal fun i ↦ ((η i : ℤ) : ℂ)))

/-- The pair `(g - 1, g' - 1)` for the two components `(g, g')` of `j s`. -/
def subOnePair (s : S) : Matrix n n ℂ × Matrix m m ℂ :=
  ((((j s).1 : GL n ℂ) : Matrix n n ℂ) - 1, (((j s).2 : GL m ℂ) : Matrix m m ℂ) - 1)

/-- The first component of `subOnePair j s` is `g - 1`. -/
@[simp] theorem subOnePair_fst (s : S) :
    (subOnePair j s).1 = (((j s).1 : GL n ℂ) : Matrix n n ℂ) - 1 := (rfl)

/-- The second component of `subOnePair j s` is `g' - 1`. -/
@[simp] theorem subOnePair_snd (s : S) :
    (subOnePair j s).2 = (((j s).2 : GL m ℂ) : Matrix m m ℂ) - 1 := (rfl)

/-- The shifted pair of `1` is `0`. -/
@[simp] theorem subOnePair_one : subOnePair j 1 = 0 := by ext <;> simp

/-- The shifted pair of `s * t` is `x + y + x * y` for the shifted pairs `x`, `y` of `s`, `t`. -/
theorem subOnePair_mul (s t : S) :
    subOnePair j (s * t) = subOnePair j s + subOnePair j t + subOnePair j s * subOnePair j t := by
  ext : 1 <;> simp [mul_sub, sub_mul] <;> abel

end Monoid

variable [Group S] [Fintype X] [DecidableEq X]

/-- The properties of `j : S →* U(ε) × U(η)`, `τ : X ↪ m` and `φ : S →* Multiplicative ℂ` that
Laplace's method uses: `l` is steep for `B` and `e`; `φ` is the phase difference at `j s - 1` and
purely imaginary; the two components of `j s - 1` have the same trace; `η = +1` and the lowest
`K`-type of `k` vanishes on the image of `τ`; that lowest `K`-type is nonnegative, and at most
`3 B` at every index whose sign differs from that of another; and the image of `j` contains a
diagonal copy of `U(X)`, placed by `e ∘ Sum.inl` in the first factor and by `τ` in the second. -/
structure IsLaplaceDatum (ε : n → ℤˣ) (l : n → ℤ) (η : m → ℤˣ) (k : m → ℤ)
    (j : S →* unitaryGroupOf (diagonal fun i ↦ ((ε i : ℤ) : ℂ)) ×
      unitaryGroupOf (diagonal fun i ↦ ((η i : ℤ) : ℂ)))
    (τ : X ↪ m) (B : ℝ) {M : ℕ} (e : X ⊕ Fin M ≃ n) (φ : S →* Multiplicative ℂ) : Prop
    extends IsSteep ε l B e where
  /-- `φ s` is the phase difference at `j s - 1`. -/
  phase_eq (s : S) : phaseDiff ε l η k (subOnePair j s) = (φ s).toAdd
  /-- The two components of `j s - 1` have the same trace. -/
  trace_eq (s : S) : (subOnePair j s).1.trace = (subOnePair j s).2.trace
  /-- The phase is purely imaginary. -/
  re_phase_eq_zero (s : S) : (φ s).toAdd.re = 0
  /-- On the image of `τ` the sign `η` is `+1` and the lowest `K`-type of `k` is `0`. -/
  sign_weight_right (x : X) : η (τ x) = 1 ∧ lowestKType η k (τ x) = 0
  /-- The lowest `K`-type of `k` is nonnegative, and at most `3 B` at each index whose sign
  differs from that of some other index. -/
  weight_nonneg_and_le (i i' : m) :
    0 ≤ lowestKType η k i ∧ (η i ≠ η i' → (lowestKType η k i : ℝ) ≤ 3 * B)
  /-- For every unitary `u` on `ℂ^X` some `s` has `j s - 1` equal to `u - 1` on `e (inl X)` in
  the first factor and on `τ X` in the second, and `0` elsewhere. -/
  exists_diagonal : ∀ u ∈ unitaryGroup X ℂ, ∃ s : S,
    subOnePair j s =
      ((1 : Matrix n n ℂ).submatrix id (e ∘ Sum.inl) * (u - 1) *
          ((1 : Matrix n n ℂ).submatrix id (e ∘ Sum.inl))ᴴ,
        (1 : Matrix m m ℂ).submatrix id ⇑τ * (u - 1) * ((1 : Matrix m m ℂ).submatrix id ⇑τ)ᴴ)

namespace IsLaplaceDatum

variable {l : n → ℤ} {k : m → ℤ}
  {j : S →* unitaryGroupOf (diagonal fun i ↦ ((ε i : ℤ) : ℂ)) ×
    unitaryGroupOf (diagonal fun i ↦ ((η i : ℤ) : ℂ))}
  {τ : X ↪ m} {B : ℝ} {M : ℕ} {e : X ⊕ Fin M ≃ n} {φ : S →* Multiplicative ℂ}

/-- Since the phase is purely imaginary, `exp (-φ s)` has norm `1`. -/
theorem norm_cexp_neg_phase (h : IsLaplaceDatum ε l η k j τ B e φ) (s : S) :
    ‖Complex.exp (-(φ s).toAdd)‖ = 1 := by
  rw [Complex.norm_exp, Complex.neg_re, h.re_phase_eq_zero, neg_zero, Real.exp_zero]

/-- The diagonal lifts of `exists_diagonal` can be chosen in the kernel of the phase, since both
lowest `K`-types vanish on the coordinates they move. -/
theorem exists_subOnePair_eq_and_phase_eq_zero (h : IsLaplaceDatum ε l η k j τ B e φ)
    (u : Matrix X X ℂ) (hu : u ∈ unitaryGroup X ℂ) : ∃ s : S,
    subOnePair j s =
      ((1 : Matrix n n ℂ).submatrix id (e ∘ Sum.inl) * (u - 1) *
          ((1 : Matrix n n ℂ).submatrix id (e ∘ Sum.inl))ᴴ,
        (1 : Matrix m m ℂ).submatrix id ⇑τ * (u - 1) * ((1 : Matrix m m ℂ).submatrix id ⇑τ)ᴴ) ∧
      (φ s).toAdd = 0 := by
  obtain ⟨s, hs⟩ := h.exists_diagonal u hu
  refine ⟨s, hs, ?_⟩
  rw [← h.phase_eq, hs, phaseDiff_eq_trace, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    diagonal_mul_submatrix_one_eq_zero (fun x ↦ by simp [h.weight_inl x]), ← Matrix.mul_assoc,
    ← Matrix.mul_assoc,
    diagonal_mul_submatrix_one_eq_zero (fun x ↦ by simp [(h.sign_weight_right x).2])]
  simp

end IsLaplaceDatum

end TauCeti.DiscreteSeries
