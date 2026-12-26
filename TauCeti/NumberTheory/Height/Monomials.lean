/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Finsupp.Weight
public import Mathlib.NumberTheory.Height.Basic
import TauCeti.Data.Finsupp.Multiset

/-!
# Heights of tuples of monomials

Let `K` be a field with admissible absolute values and `x` a finite tuple of elements of `K`.
The tuple of values at `x` of a finite family of monomials of the same degree `d` has height at
most the `d`-th power of the height of `x`, because these values occur among the coordinates of
the `d`-fold Segre product of `x` with itself. If the family contains all the pure powers `Xᵢ ^ d`,
then the height is exactly the `d`-th power. In particular the `d`-uple Veronese embedding
multiplies the logarithmic height by exactly `d`.

A family of monomials is given by its exponent vectors `s : κ → σ →₀ ℕ`, and the value at `x` of
the monomial with exponent vector `e` is `e.prod fun i n ↦ x i ^ n`.

## Main results

* `Height.mulHeight_finsuppProd_le`, `Height.logHeight_finsuppProd_le`: the upper bound for any
  family of monomials of degree `d`.
* `Height.mulHeight_finsuppProd_eq`, `Height.logHeight_finsuppProd_eq`: equality for a family
  containing the pure `d`-th powers.
-/

public section

namespace Height

variable {K : Type*} [Field K] [AdmissibleAbsValues K]
  {σ κ : Type*} [Finite σ] [Finite κ] {d : ℕ} {s : κ → σ →₀ ℕ}

/-- The values at `x` of a finite family of monomials of degree `d` form a tuple of
multiplicative height at most `mulHeight x ^ d`. -/
theorem mulHeight_finsuppProd_le (hs : ∀ k, (s k).degree = d) (x : σ → K) :
    mulHeight (fun k ↦ (s k).prod fun i n ↦ x i ^ n) ≤ mulHeight x ^ d := by
  -- Write each monomial as a product of `d` variables `X (f k t)`.
  have hex (k : κ) : ∃ f : Fin d → σ, ∑ t, Finsupp.single (f t) 1 = s k :=
    (Finsupp.exists_sum_single_eq_iff (s k)).mpr (by rw [hs k, Fintype.card_fin])
  choose f hf using hex
  have hfam : (fun k ↦ (s k).prod fun i n ↦ x i ^ n) =
      (fun I : Fin d → σ ↦ ∏ t, x (I t)) ∘ f := by
    funext k
    rw [← hf k, ← Finsupp.prod_finsetSum_index (h := fun i n ↦ x i ^ n) (fun _ ↦ pow_zero _)
      fun _ _ _ ↦ pow_add _ _ _]
    simp [Finsupp.prod_single_index]
  rw [hfam]
  refine (mulHeight_comp_le f _).trans ?_
  rcases eq_or_ne x 0 with rfl | hx
  · cases d <;> simp
  · exact (mulHeight_fun_prod_eq (x := fun _ : Fin d ↦ x) fun _ ↦ hx).le.trans (by simp)

/-- The logarithmic form of `Height.mulHeight_finsuppProd_le`. -/
theorem logHeight_finsuppProd_le (hs : ∀ k, (s k).degree = d) (x : σ → K) :
    logHeight (fun k ↦ (s k).prod fun i n ↦ x i ^ n) ≤ d * logHeight x := by
  simpa only [logHeight_eq_log_mulHeight, Real.log_pow] using
    Real.log_le_log (mulHeight_pos _) (mulHeight_finsuppProd_le hs x)

/-- The values at `x` of a finite family of monomials of degree `d` that contains every pure power
`Xᵢ ^ d` form a tuple of multiplicative height exactly `mulHeight x ^ d`. -/
theorem mulHeight_finsuppProd_eq (hs : ∀ k, (s k).degree = d)
    (hpow : ∀ i, ∃ k, s k = Finsupp.single i d) (x : σ → K) :
    mulHeight (fun k ↦ (s k).prod fun i n ↦ x i ^ n) = mulHeight x ^ d := by
  refine le_antisymm (mulHeight_finsuppProd_le hs x) ?_
  choose g hg using hpow
  have hx : x ^ d = (fun k ↦ (s k).prod fun i n ↦ x i ^ n) ∘ g := by
    funext i
    simp [hg, Finsupp.prod_single_index]
  rw [← mulHeight_pow x d, hx]
  exact mulHeight_comp_le g _

/-- The logarithmic form of `Height.mulHeight_finsuppProd_eq`. -/
theorem logHeight_finsuppProd_eq (hs : ∀ k, (s k).degree = d)
    (hpow : ∀ i, ∃ k, s k = Finsupp.single i d) (x : σ → K) :
    logHeight (fun k ↦ (s k).prod fun i n ↦ x i ^ n) = d * logHeight x := by
  simp only [logHeight_eq_log_mulHeight, mulHeight_finsuppProd_eq hs hpow, Real.log_pow]

end Height
