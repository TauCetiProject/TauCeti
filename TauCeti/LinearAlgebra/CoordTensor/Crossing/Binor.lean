/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.CoordTensor.Crossing.ExactResolution
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fin.VecNotation

/-!
# The exact resolution of the crossing tensor

For one bit, the binor identity
`[x₀ = x₂] [x₁ = x₃] = [x₁ = x₂] [x₀ = x₃] + ε(x₀, x₁) ε(x₂, x₃)`
holds, where `ε` is the `2 × 2` matrix with `ε(0, 1) = 1`, `ε(1, 0) = -1` and zero diagonal. The
first term routes the bit around the square `0, 1, 2, 3` through the sides `1–2` and `3–0`, and
the second passes it through the sides `0–1` and `2–3` as signs. Multiplying the identity over the
`w` bits of the crossing tensor `X_w` and expanding writes `X_w` exactly as the sum, over the sets
`S` of bit positions, of `2 ^ w` square terms: in the term of `S` the bits at the positions in `S`
are resolved by signs and the others are routed, so it has widths `(|S|, w - |S|)` and load `w`,
and its tables have entries `0` and `±1`.

So the crossing tensor has exact resolutions, and the two-error crossing rule holds for `D = 1`
with `C = 0` and every precision: the content of the rule lies in resolutions by `2 ^ o(w)` terms.

## Main results

* `TauCeti.exists_sum_coeff_eq_crossingCoeff`: `X_w` is the sum of `2 ^ w` square terms of height
  `0` and load `w`.
* `TauCeti.hasExactCrossingResolution_two_pow`: the same as an exact rational resolution.
* `TauCeti.hasCloseCrossingResolution_two_pow`: the same as a resolution at every precision.

## References

* R. Penrose, *Applications of negative dimensional tensors*, in *Combinatorial Mathematics and
  its Applications* (D. J. A. Welsh, ed.), Academic Press, 1971, pp. 221–244: the binor identity
  `δ^a_c δ^b_d - δ^a_d δ^b_c = ε^(ab) ε_(cd)` in dimension `2`.
-/

public section

open Filter

namespace TauCeti

namespace Binor

/-- The sign matrix `ε` with `ε 0 1 = 1`, `ε 1 0 = -1` and zero diagonal. -/
private def sign : Fin 2 → Fin 2 → ℤ :=
  ![![0, 1], ![-1, 0]]

/-- The binor identity for one bit. -/
private theorem crossing_bit (a b c d : Fin 2) :
    (if a = c ∧ b = d then 1 else 0 : ℤ) =
      (if b = c ∧ a = d then 1 else 0) + sign a b * sign c d := by
  revert a b c d
  decide

variable {w : ℕ}

/-- The restriction of a bit vector to a set `S` of positions, read in increasing order. -/
private def restr (S : Finset (Fin w)) (y : Fin w → Fin 2) : Fin S.card → Fin 2 :=
  fun k => y (S.orderEmbOfFin rfl k)

/-- The square term of the resolution in which the bits at the positions in `S` are resolved by
the signs and the others are routed around the square. -/
private def term (S : Finset (Fin w)) : SquareTerm (Fin w → Fin 2) :=
  ⟨S.card, Sᶜ.card, ![fun y i b => if restr S y = i ∧ restr Sᶜ y = b then 1 else 0,
    fun y i a => (∏ k, sign (i k) (restr S y k)) * if restr Sᶜ y = a then 1 else 0,
    fun y j a => if restr S y = j ∧ restr Sᶜ y = a then 1 else 0,
    fun y j b => (∏ k, sign (j k) (restr S y k)) * if restr Sᶜ y = b then 1 else 0]⟩

private theorem coeff_term (S : Finset (Fin w)) (x : Fin 4 → Fin w → Fin 2) :
    (term S).coeff x = (∏ k, sign (restr S (x 0) k) (restr S (x 1) k)) *
      (∏ k, sign (restr S (x 2) k) (restr S (x 3) k)) *
      ((if restr Sᶜ (x 1) = restr Sᶜ (x 2) then 1 else 0) *
        if restr Sᶜ (x 0) = restr Sᶜ (x 3) then 1 else 0) := by
  simp only [SquareTerm.coeff_def, term, Matrix.cons_val]
  simp [ite_and, ite_mul, mul_ite, Finset.sum_ite_eq]
  split_ifs <;> rfl

private theorem restr_eq_restr_iff (S : Finset (Fin w)) (y z : Fin w → Fin 2) :
    restr S y = restr S z ↔ ∀ k ∈ S, y k = z k := by
  simp only [restr, funext_iff]
  constructor
  · intro h k hk
    obtain ⟨i, rfl⟩ : k ∈ Set.range (S.orderEmbOfFin rfl) := by simpa using hk
    exact h i
  · exact fun h i => h _ (S.orderEmbOfFin_mem rfl i)

/-- The coordinate of the term of `S` is the product, over the positions in `S`, of the sign terms
of the binor identity and, over the other positions, of its routed terms. -/
private theorem coeff_term_eq_prod (S : Finset (Fin w)) (x : Fin 4 → Fin w → Fin 2) :
    (term S).coeff x = (∏ k ∈ S, sign (x 0 k) (x 1 k) * sign (x 2 k) (x 3 k)) *
      ∏ k ∈ Sᶜ, (if x 1 k = x 2 k ∧ x 0 k = x 3 k then 1 else 0) := by
  -- A product over `Fin S.card`, read through `restr S`, is a product over `S`.
  have hS (g : Fin w → ℤ) : ∏ k, g (S.orderEmbOfFin rfl k) = ∏ k ∈ S, g k := by
    have h := Finset.prod_map Finset.univ (S.orderEmbOfFin rfl).toEmbedding g
    rwa [Finset.map_orderEmbOfFin_univ, eq_comm] at h
  rw [coeff_term, Finset.prod_boole, Finset.prod_mul_distrib]
  simp only [restr, hS fun k => sign (x 0 k) (x 1 k), hS fun k => sign (x 2 k) (x 3 k)]
  congr 1
  simp only [ite_zero_mul_ite_zero, mul_one, restr_eq_restr_iff, imp_and, forall_and]

private theorem isOfHeight_term (S : Finset (Fin w)) : (term S).IsOfHeight 0 := by
  have hsign (a b : Fin 2) : |sign a b| ≤ 1 := by revert a b; decide
  have hprod (i j : Fin S.card → Fin 2) : |∏ k, sign (i k) (j k)| ≤ 1 := by
    rw [Finset.abs_prod]
    exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) fun k _ => hsign _ _
  rw [SquareTerm.isOfHeight_iff, pow_zero]
  intro k y i a
  fin_cases k <;> simp only [term, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val] <;>
    split_ifs <;> first | (rw [mul_one]; exact hprod _ _) | simp

private theorem load_term (S : Finset (Fin w)) : (term S).load = w := by
  simp [SquareTerm.load_def, term]

end Binor

/-- The crossing tensor `X_w` is exactly the sum, over the sets `S` of bit positions, of the square
terms in which the bits at the positions in `S` are resolved by the sign matrix of the binor
identity and the other bits are routed around the square: `2 ^ w` square terms of height `0` and
load `w`. -/
theorem exists_sum_coeff_eq_crossingCoeff (w : ℕ) :
    ∃ τ : Fin (2 ^ w) → SquareTerm (Fin w → Fin 2),
      (∀ l, (τ l).IsOfHeight 0 ∧ (τ l).load = w) ∧
        ∀ x, ∑ l, (τ l).coeff x = crossingCoeff x := by
  let E : Finset (Fin w) ≃ Fin (2 ^ w) := Fintype.equivFinOfCardEq (by simp)
  refine ⟨fun l => Binor.term (E.symm l), fun l => ⟨?_, ?_⟩, fun x => ?_⟩
  · exact Binor.isOfHeight_term _
  · exact Binor.load_term _
  · rw [E.symm.sum_comp fun S => (Binor.term S).coeff x]
    simp only [Binor.coeff_term_eq_prod]
    -- Expand the binor identity at every bit over the sets of positions resolved by the signs.
    rw [← Finset.powerset_univ,
      ← Finset.sum_congr rfl fun S _ => by rw [Finset.compl_eq_univ_sdiff], ← Finset.prod_add,
      crossingCoeff_def]
    have hprod : (if ∀ k, x 0 k = x 2 k ∧ x 1 k = x 3 k then 1 else 0 : ℤ) =
        ∏ k, if x 0 k = x 2 k ∧ x 1 k = x 3 k then 1 else 0 := by
      rw [Finset.prod_boole]
      simp
    simp only [funext_iff, ← forall_and, hprod]
    exact Finset.prod_congr rfl fun k _ => by rw [add_comm]; exact (Binor.crossing_bit _ _ _ _).symm

/-- The crossing tensor `X_w` is exactly a sum of `2 ^ w` square terms of height `0` and load `w`,
with coefficients `1`. -/
theorem hasExactCrossingResolution_two_pow (w : ℕ) :
    HasExactCrossingResolution (Fin w → Fin 2) 0 w (2 ^ w) := by
  obtain ⟨τ, hτ, hx⟩ := exists_sum_coeff_eq_crossingCoeff w
  refine hasExactCrossingResolution_iff.2 ⟨2 ^ w, fun _ => 1, τ, le_rfl, fun l => ?_, fun x => ?_⟩
  · exact ⟨by simp, by simp, (hτ l).1, (hτ l).2.le⟩
  · rw [← hx x]
    push_cast
    simp

/-- For every precision `P`, the crossing tensor `X_w` has a `P`-close resolution by `2 ^ w` square
terms of height `0` and load `w`, with exponents `0`: it is exactly their sum. In particular the
two-error crossing rule holds for `D = 1`, with `C = 0`. -/
theorem hasCloseCrossingResolution_two_pow (w P : ℕ) :
    HasCloseCrossingResolution (Fin w → Fin 2) P 0 w (2 ^ w) := by
  obtain ⟨τ, hτ, hx⟩ := exists_sum_coeff_eq_crossingCoeff w
  refine hasCloseCrossingResolution_iff.2 ⟨2 ^ w, fun _ => 0, τ, le_rfl,
    fun l => ⟨by simp, (hτ l).1, (hτ l).2.le⟩, fun x => ?_⟩
  rw [← hx x]
  push_cast
  simp

end TauCeti
