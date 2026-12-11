/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.LinearAlgebra.UnitaryGroup
public import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Form
public import TauCeti.RepresentationTheory.DiscreteSeries.LowestKType.Basic

/-!
# Steep parameters and Laplace data

Let `ε : n → ℤˣ` and `η : m → ℤˣ` be signs and `l : n → ℤ`, `k : m → ℤ` doubled Harish-Chandra
parameters for them, with lowest `K`-types `TauCeti.lowestKType ε l` and `TauCeti.lowestKType η k`.
This file sets up the data of Laplace's method for the period of a product of two discrete series
coefficients over a group `S` with a homomorphism `j : S →* U(ε) × U(η)`, where `U(ε)` is
`Matrix.unitaryGroupOf` of the diagonal sign matrix of `ε`.

## Main definitions

* `TauCeti.DiscreteSeries.phaseDiff`: the phase difference `tr (μ Y) - tr (μ' Y')` at
  `(Y, Y')`, where `μ`, `μ'` are the lowest `K`-types of `l`, `k` as diagonal matrices.
* `TauCeti.DiscreteSeries.IsSteep`: the parameter `l` is steep for `B` and a splitting
  `e : X ⊕ Fin M ≃ n` of the coordinates: on `X` the sign is `+1` and the weight is `0`; on
  `Fin M` the signs alternate starting with `+1` and the weight decreases strictly in `[-3B, -B]`.
* `TauCeti.DiscreteSeries.subOnePair`: the pair `(g - 1, g' - 1)` for `j s = (g, g')`.
* `TauCeti.DiscreteSeries.IsLaplaceDatum`: the properties of `j`, `τ : X ↪ m` and `φ : S → ℂ`
  that Laplace's method uses.

## Main results

* `TauCeti.DiscreteSeries.IsSteep.lowestKType_neg`: for `0 < B`, the weights off `X` are negative.
* `TauCeti.DiscreteSeries.IsLaplaceDatum.phase_one`, `.phase_inv`, `.norm_cexp_neg_phase`: `φ` is
  a homomorphism to `ℂ` with values on the imaginary axis, so `exp (-φ s)` has norm `1`.

The Laplace integrand `c_l(g) · conj (c_k(g')) · exp (-φ s)` is not defined here: it needs the
Flensted-Jensen coefficient `c_l`.

## References

* <https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh>
  (Apache 2.0, Copyright 2026 Anthropic, PBC): adapted from `New.HCParam.phase`,
  `New.DiscreteSeries.IsSteep`, `New.DiscreteSeries.subOnePair` and
  `New.DiscreteSeries.IsLaplaceDatum` (`src/New/Appendix/DiscreteSeries/SteepParameters.lean`),
  with `New.USign ε` replaced by `Matrix.unitaryGroupOf` of the diagonal sign matrix and
  `inclMatrix ℂ σ` by `(1 : Matrix n n ℂ).submatrix id σ` and the map `τ : X → m` by an embedding.
-/

public section

open Matrix

namespace TauCeti.DiscreteSeries

variable {n m X S : Type*} [Fintype n]

/-- The parameter `l` for the signs `ε` is steep with respect to `B` and the splitting
`e : X ⊕ Fin M ≃ n` of the coordinates: on `X` the sign is `+1` and the lowest `K`-type is `0`;
on the other `M` coordinates the signs are `+, -, +, …` and the lowest `K`-type decreases
strictly with values in `[-3 B, -B]`. -/
structure IsSteep (ε : n → ℤˣ) (l : n → ℤ) (B : ℝ) {M : ℕ} (e : X ⊕ Fin M ≃ n) : Prop where
  /-- The sign is `+1` on `X`. -/
  sign_inl (x : X) : ε (e (.inl x)) = 1
  /-- On the other `M` coordinates the signs alternate, starting with `+1`. -/
  sign_inr (i : Fin M) : ε (e (.inr i)) = (-1) ^ (i : ℕ)
  /-- The lowest `K`-type vanishes on `X`. -/
  weight_inl (x : X) : lowestKType ε l (e (.inl x)) = 0
  /-- On the other `M` coordinates the lowest `K`-type is strictly decreasing. -/
  strictAnti_weight_inr : StrictAnti fun i : Fin M ↦ lowestKType ε l (e (.inr i))
  /-- On the other `M` coordinates the lowest `K`-type lies in `[-3 B, -B]`. -/
  weight_inr_mem_Icc (i : Fin M) : (lowestKType ε l (e (.inr i)) : ℝ) ∈ Set.Icc (-3 * B) (-B)

/-- For `0 < B`, the lowest `K`-type of a steep parameter is negative off `X`. -/
theorem IsSteep.lowestKType_neg {ε : n → ℤˣ} {l : n → ℤ} {B : ℝ} {M : ℕ} {e : X ⊕ Fin M ≃ n}
    (h : IsSteep ε l B e) (hB : 0 < B) (i : Fin M) : lowestKType ε l (e (.inr i)) < 0 := by
  exact_mod_cast (Set.mem_Icc.mp (h.weight_inr_mem_Icc i)).2.trans_lt (neg_neg_of_pos hB)

variable [DecidableEq n] [Fintype m] [DecidableEq m]

/-- The difference `tr (μ Y) - tr (μ' Y')` of the two phases at `x = (Y, Y')`, where `μ` and `μ'`
are the lowest `K`-types of `l` and `k`, read as diagonal matrices. -/
def phaseDiff (ε : n → ℤˣ) (l : n → ℤ) (η : m → ℤˣ) (k : m → ℤ)
    (x : Matrix n n ℂ × Matrix m m ℂ) : ℂ :=
  (diagonal (fun i ↦ (lowestKType ε l i : ℂ)) * x.1).trace -
    (diagonal (fun i ↦ (lowestKType η k i : ℂ)) * x.2).trace

variable [Group S] {ε : n → ℤˣ} {η : m → ℤˣ}

/-- The pair `(g - 1, g' - 1)` for the two components `(g, g')` of `j s`. -/
def subOnePair (j : S →* unitaryGroupOf (diagonal fun i ↦ ((ε i : ℤ) : ℂ)) ×
    unitaryGroupOf (diagonal fun i ↦ ((η i : ℤ) : ℂ))) (s : S) :
    Matrix n n ℂ × Matrix m m ℂ :=
  ((((j s).1 : GL n ℂ) : Matrix n n ℂ) - 1, (((j s).2 : GL m ℂ) : Matrix m m ℂ) - 1)

/-- The first component of `subOnePair j s` is `g - 1`. -/
@[simp] theorem subOnePair_fst (j : S →* unitaryGroupOf (diagonal fun i ↦ ((ε i : ℤ) : ℂ)) ×
    unitaryGroupOf (diagonal fun i ↦ ((η i : ℤ) : ℂ))) (s : S) :
    (subOnePair j s).1 = (((j s).1 : GL n ℂ) : Matrix n n ℂ) - 1 :=
  (rfl)

/-- The second component of `subOnePair j s` is `g' - 1`. -/
@[simp] theorem subOnePair_snd (j : S →* unitaryGroupOf (diagonal fun i ↦ ((ε i : ℤ) : ℂ)) ×
    unitaryGroupOf (diagonal fun i ↦ ((η i : ℤ) : ℂ))) (s : S) :
    (subOnePair j s).2 = (((j s).2 : GL m ℂ) : Matrix m m ℂ) - 1 :=
  (rfl)

variable [Fintype X] [DecidableEq X]

/-- The properties of `j : S →* U(ε) × U(η)`, `τ : X ↪ m` and `φ : S → ℂ` that Laplace's method
uses: `l` is steep for `B` and `e`; `φ` is the phase difference at `j s - 1`, additive and purely
imaginary; the two components of `j s - 1` have the same trace; `η = +1` and the lowest `K`-type
of `k` vanishes on the image of `τ`; that lowest `K`-type is nonnegative, and at most `3 B` at
every index whose sign differs from that of another; and the image of `j` contains a diagonal copy
of `U(X)`, placed by `e ∘ Sum.inl` in the first factor and by `τ` in the second. -/
structure IsLaplaceDatum (ε : n → ℤˣ) (l : n → ℤ) (η : m → ℤˣ) (k : m → ℤ)
    (j : S →* unitaryGroupOf (diagonal fun i ↦ ((ε i : ℤ) : ℂ)) ×
      unitaryGroupOf (diagonal fun i ↦ ((η i : ℤ) : ℂ)))
    (τ : X ↪ m) (B : ℝ) {M : ℕ} (e : X ⊕ Fin M ≃ n) (φ : S → ℂ) : Prop
    extends IsSteep ε l B e where
  /-- `φ s` is the phase difference at `j s - 1`. -/
  phase_eq (s : S) : phaseDiff ε l η k (subOnePair j s) = φ s
  /-- The two components of `j s - 1` have the same trace. -/
  trace_eq (s : S) : (subOnePair j s).1.trace = (subOnePair j s).2.trace
  /-- The function `φ` is additive. -/
  phase_mul (s t : S) : φ (s * t) = φ s + φ t
  /-- The function `φ` is purely imaginary. -/
  re_phase_eq_zero (s : S) : (φ s).re = 0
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
  {τ : X ↪ m} {B : ℝ} {M : ℕ} {e : X ⊕ Fin M ≃ n} {φ : S → ℂ}

/-- The additive function `φ` vanishes at `1`. -/
theorem phase_one (h : IsLaplaceDatum ε l η k j τ B e φ) : φ 1 = 0 := by
  have h1 := h.phase_mul 1 1
  rw [mul_one] at h1
  exact left_eq_add.mp h1

/-- The additive function `φ` changes sign under inversion. -/
theorem phase_inv (h : IsLaplaceDatum ε l η k j τ B e φ) (s : S) : φ s⁻¹ = -φ s := by
  have h1 := h.phase_mul s⁻¹ s
  rw [inv_mul_cancel, h.phase_one] at h1
  exact eq_neg_of_add_eq_zero_left h1.symm

/-- Since `φ` is purely imaginary, `exp (-φ s)` has norm `1`. -/
theorem norm_cexp_neg_phase (h : IsLaplaceDatum ε l η k j τ B e φ) (s : S) :
    ‖Complex.exp (-φ s)‖ = 1 := by
  rw [Complex.norm_exp, Complex.neg_re, h.re_phase_eq_zero, neg_zero, Real.exp_zero]

end IsLaplaceDatum

end TauCeti.DiscreteSeries
