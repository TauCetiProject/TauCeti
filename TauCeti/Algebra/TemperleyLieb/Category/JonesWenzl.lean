/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.TemperleyLieb.Category.Dagger
public import TauCeti.Algebra.TemperleyLieb.Category.Presentation
public import TauCeti.Algebra.TemperleyLieb.Category.Trace
public import TauCeti.Algebra.TemperleyLieb.JonesWenzl
import TauCeti.Algebra.TemperleyLieb.Category.Adjoint

/-!
# Jones–Wenzl projections in the diagram algebras: reflection, partial trace and absorption

Suppose the quantum integers `[1]` through `[n + 1]` are units. In the diagram algebra,
closing the last strand of the Jones–Wenzl projection on `n + 1` strands gives the projection
on `n` strands scaled by `[n + 2] / [n + 1]`. This holds even when `[n + 2]` vanishes.

Write `f_n` for the Jones–Wenzl projection in the diagram algebra on `n` strands. When
`[1], …, [a + k + b]` are units, `f_(a + k + b)` absorbs the smaller projection `f_k` placed on any
`k` consecutive strands, on either side:
`f_(a + k + b) (𝟙_a ⊗ f_k ⊗ 𝟙_b) = f_(a + k + b) = (𝟙_a ⊗ f_k ⊗ 𝟙_b) f_(a + k + b)`.
Indeed `f_(a + k + b)` multiplies every element as its augmentation, and adding straight strands
preserves the augmentation, which is `1` on `f_k`.

Vertical reflection fixes `f_n`, without any unit hypothesis.

## Main results

* `TauCeti.TemperleyLieb.star_toTLAlg_jonesWenzl`: invariance under vertical reflection.
* `TauCeti.TemperleyLieb.condExp_toTLAlg_jonesWenzl`: the partial trace.
* `TauCeti.TemperleyLieb.toTLAlg_jonesWenzl_mul_inclMid_toTLAlg_jonesWenzl`,
  `TauCeti.TemperleyLieb.inclMid_toTLAlg_jonesWenzl_mul_toTLAlg_jonesWenzl`: absorption.

## References

* J. Chen, *The Temperley–Lieb categories and skein modules*, arXiv:1502.06845, over the rational
  function field `ℂ(q)`: Remark 2.3.3, p. 15, for absorption, and p. 16, before Proposition 2.3.6,
  for the partial trace.
-/

public section

namespace TauCeti.TemperleyLieb

variable {R : Type*} [CommRing R] {δ : R} {n : ℕ}

/-- **Vertical reflection fixes the Jones–Wenzl projection** in the diagram algebra. The star here
is vertical reflection, which fixes the coefficients. No unit hypothesis is needed. -/
@[simp]
theorem star_toTLAlg_jonesWenzl (n : ℕ) :
    star (toTLAlg R δ n (jonesWenzl δ n)) = toTLAlg R δ n (jonesWenzl δ n) := by
  -- For the trivial star on `R`, vertical reflection is the analytic adjoint. For this star
  -- `star δ` is `δ` by definition (`starRingOfComm`), so `δ` is self-adjoint by `rfl`.
  let : StarRing R := starRingOfComm
  have : Fact (IsSelfAdjoint δ) := ⟨rfl⟩
  have h := toTLAlg_star (jonesWenzl δ n)
  rw [star_jonesWenzl, TLAlg.adjoint_eq_star_conjEquivOfStarEq, ← toTLAlg_conjEquivOfStarEq,
    conjEquivOfStarEq_jonesWenzl] at h
  exact h.symm

/-- Closing the rightmost strand multiplies the preceding Jones–Wenzl projection by
the ratio of successive quantum dimensions. -/
theorem condExp_toTLAlg_jonesWenzl (h : ∀ k ∈ Finset.Icc 1 (n + 1), IsUnit (qInt R δ k)) :
    TLAlg.condExp R δ n (toTLAlg R δ (n + 1) (jonesWenzl δ (n + 1))) =
      (qInt R δ (n + 2) * Ring.inverse (qInt R δ (n + 1))) •
        toTLAlg R δ n (jonesWenzl δ n) := by
  rw [qInt_add_two_mul_inverse δ n (h _ (by simp))]
  cases n with
  | zero => simp
  | succ m =>
    have hidem := isIdempotentElem_jonesWenzl (n := m + 1) (δ := δ)
      (isUnit_qInt_of_le (by omega) h)
    rw [jonesWenzl_add_two]
    simp only [map_sub, map_smul, map_mul, toTLAlg_strandIncl, toTLAlg_e,
      TLAlg.condExp_incl, TLAlg.condExp_incl_mul_e_last_mul_incl]
    rw [← map_mul, hidem.eq, sub_smul]

/-! ### Absorption -/

/-- In the diagram algebra the Jones–Wenzl projection multiplies every element on the left as its
augmentation, when `[1], …, [n]` are units. -/
theorem toTLAlg_jonesWenzl_mul (h : ∀ k ∈ Finset.Icc 1 n, IsUnit (qInt R δ k)) (x : TLAlg R δ n) :
    toTLAlg R δ n (jonesWenzl δ n) * x =
      aug ((presentedTLEquiv R δ n).symm x) • toTLAlg R δ n (jonesWenzl δ n) := by
  obtain ⟨y, rfl⟩ := (presentedTLEquiv R δ n).surjective x
  rw [AlgEquiv.symm_apply_apply, presentedTLEquiv_apply, ← map_mul, jonesWenzl_mul h, map_smul]

/-- In the diagram algebra the Jones–Wenzl projection multiplies every element on the right as its
augmentation, when `[1], …, [n]` are units. -/
theorem mul_toTLAlg_jonesWenzl (h : ∀ k ∈ Finset.Icc 1 n, IsUnit (qInt R δ k)) (x : TLAlg R δ n) :
    x * toTLAlg R δ n (jonesWenzl δ n) =
      aug ((presentedTLEquiv R δ n).symm x) • toTLAlg R δ n (jonesWenzl δ n) := by
  obtain ⟨y, rfl⟩ := (presentedTLEquiv R δ n).surjective x
  rw [AlgEquiv.symm_apply_apply, presentedTLEquiv_apply, ← map_mul, mul_jonesWenzl h, map_smul]

/-- The smaller projection with straight strands on both sides has augmentation `1`. -/
private theorem aug_presentedTLEquiv_symm_inclMid_jonesWenzl (a k b : ℕ) :
    aug ((presentedTLEquiv R δ (a + k + b)).symm
      (TLAlg.inclMid R δ a k b (toTLAlg R δ k (jonesWenzl δ k)))) = 1 := by
  rw [aug_presentedTLEquiv_symm_inclMid, ← presentedTLEquiv_apply, AlgEquiv.symm_apply_apply,
    aug_jonesWenzl]

/-- **Absorption** on the right: `f_(a + k + b) (𝟙_a ⊗ f_k ⊗ 𝟙_b) = f_(a + k + b)` in the diagram
algebra, when `[1], …, [a + k + b]` are units. -/
@[simp]
theorem toTLAlg_jonesWenzl_mul_inclMid_toTLAlg_jonesWenzl {a k b : ℕ}
    (h : ∀ i ∈ Finset.Icc 1 (a + k + b), IsUnit (qInt R δ i)) :
    toTLAlg R δ (a + k + b) (jonesWenzl δ (a + k + b)) *
        TLAlg.inclMid R δ a k b (toTLAlg R δ k (jonesWenzl δ k)) =
      toTLAlg R δ (a + k + b) (jonesWenzl δ (a + k + b)) := by
  rw [toTLAlg_jonesWenzl_mul h, aug_presentedTLEquiv_symm_inclMid_jonesWenzl, one_smul]

/-- **Absorption** on the left: `(𝟙_a ⊗ f_k ⊗ 𝟙_b) f_(a + k + b) = f_(a + k + b)` in the diagram
algebra, when `[1], …, [a + k + b]` are units. -/
@[simp]
theorem inclMid_toTLAlg_jonesWenzl_mul_toTLAlg_jonesWenzl {a k b : ℕ}
    (h : ∀ i ∈ Finset.Icc 1 (a + k + b), IsUnit (qInt R δ i)) :
    TLAlg.inclMid R δ a k b (toTLAlg R δ k (jonesWenzl δ k)) *
        toTLAlg R δ (a + k + b) (jonesWenzl δ (a + k + b)) =
      toTLAlg R δ (a + k + b) (jonesWenzl δ (a + k + b)) := by
  rw [mul_toTLAlg_jonesWenzl h, aug_presentedTLEquiv_symm_inclMid_jonesWenzl, one_smul]

end TauCeti.TemperleyLieb
