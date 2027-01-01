/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.CoordTensor.UpperPrice.Basic
public import TauCeti.NumberTheory.Zsqrtd.WordApproximation

/-!
# Block discounts

Let `𝒱` be a wire system on a finite set `S` of sites of a pseudometric space, with tensor
`V = 𝒱.tensor ℂ` and cost `cost 𝒱`. A block discount of `𝒱` at rate `δ` says that the powers of
`V` can be approximated, under the two errors of `P`-closeness (`TauCeti.IsPClose`), by sums of
words in a fixed finite alphabet whose prices save `δ` per copy of `V`.

Precisely, for `δ : ℝ`, `p : ℕ` and `η : ℝ`, a block discount of `(𝒱, δ, p, η)` with blocks of
`h ≥ 1` copies of `V` (`TauCeti.IsBlockDiscount`) is given by a nonempty finite alphabet `Λ` with
`|Λ| ≤ 2 ^ (η h)`, a nonzero letter `z a` of the format of `W = V ^ h` and a real price
`π a ≥ UP(z a)` for each `a ∈ Λ`, where `UP` is the upper price `TauCeti.upperPrice`, such that for
every `k` some set `F` of words `f : Fin k → Λ` has

* `∑ l, π (f l) ≤ (cost 𝒱 - δ) k h` for every `f ∈ F`, and
* `V ^ (k h)` is `(p k h)`-close, at every coordinate, to `∑ f ∈ F, z (f 0) ⊗ ⋯ ⊗ z (f (k - 1))`.

Powers are the Kronecker powers `npowRec`, and `V ^ (k h)` is grouped as `npowRec k W`, in `k`
blocks of `h` copies of `V`. The word `z (f 0) ⊗ ⋯ ⊗ z (f (k - 1))` has the format of
`npowRec k W`, and its coordinate at `x` is the product of the coordinates of its letters at the
indices `TauCeti.CoordTensor.npowRecIndex` into which `x` splits. The alphabet, the letters and
their prices do not depend on `k`.

* *The trivial discount.* If `δ ≤ 0`, the single letter `V ^ h`, priced `h · cost 𝒱`, and the
  constant words form a block discount with blocks of `h` copies, for every `h ≥ 1`, every `p` and
  every `η ≥ 0` (`TauCeti.isBlockDiscount_of_nonpos`): `UP(V ^ h) ≤ h · cost 𝒱` because `V` is the
  tensor of the wire system, and the constant word of length `k` is exactly `V ^ (k h)`.
* *Powers of tables.* If the nonzero entries `z_ij` of a table with two exponents
  (`TauCeti.TwoExponentTable`) on the format of a tensor `W` have `UP(z_ij) ≤ c + α a_i + β d_j`,
  then every nonzero entry of its `k`-th power has upper price at most `k c + α a + β d`, where
  `a` and `d` are its row and column exponents
  (`TauCeti.TwoExponentTable.upperPrice_pi_entry_le`). This is the subadditivity of the upper
  price under the Kronecker product, applied to the letters of the entry.
* *The table criterion.* If such a table on the format of `W = V ^ h` has total `W`, with
  `α, β ≥ 0`, `|R| |C| ≤ 2 ^ (η h)` and `c + (α (p + η) + β p) h ≤ (cost 𝒱 - δ) h`, then its
  nonzero entries, priced `c + α a_i + β d_j`, form the alphabet of a block discount of
  `(𝒱, δ, p, η)` (`TauCeti.TwoExponentTable.isBlockDiscount`). The words come from trimming the
  powers of the table
  (`TauCeti.TwoExponentTable.exists_finset_sum_price_le_and_isPClose_prod_total`).

## Main definitions

* `TauCeti.IsBlockDiscount`: block discounts of a wire system.

## Main results

* `TauCeti.IsBlockDiscount.mono`: a block discount stays one at a smaller rate, a smaller
  precision and a larger alphabet bound.
* `TauCeti.isBlockDiscount_of_nonpos`: the trivial discount.
* `TauCeti.TwoExponentTable.upperPrice_pi_entry_le`: the upper prices of the entries of the powers
  of a table.
* `TauCeti.TwoExponentTable.isBlockDiscount`: the table criterion.

## References

* The formal library of the repository [openai/math](https://github.com/openai/math), not peer
  reviewed, treats discounts and tables with two exponents in the folder
  `lean/OAI/NumberTheory/Transcendence/Tensor/Robust`. No declaration is taken from it.
-/

public section

namespace TauCeti

open CoordTensor Finset

variable {X : Type*} [DecidableEq X] [PseudoMetricSpace X] {S : Finset X}

/-- A block discount of `(𝒱, δ, p, η)` with blocks of `h ≥ 1` copies of the tensor `V` of the wire
system `𝒱`: a nonempty finite alphabet `Λ` with `|Λ| ≤ 2 ^ (η h)`, a nonzero letter `z a` of the
format of `npowRec h V` and a price `π a` at least its upper price for each `a ∈ Λ`, such that for
every `k` the power `npowRec k (npowRec h V)` of `V` is `(p k h)`-close, at every coordinate, to a
sum of words of length `k` in the letters, each of total price at most `(cost 𝒱 - δ) k h`. -/
structure IsBlockDiscount (𝒱 : WireSystem S) (δ : ℝ) (p : ℕ) (η : ℝ) (h : ℕ) {Λ : Type*}
    [Fintype Λ] (z : Λ → (∀ s, Fin ((npowRec h (𝒱.tensor ℂ)).dim s)) → ℂ) (π : Λ → ℝ) :
    Prop where
  /-- A block has at least one copy of the tensor of the wire system. -/
  pos : 0 < h
  /-- The alphabet is nonempty. -/
  nonempty : Nonempty Λ
  /-- The alphabet has at most `2 ^ (η h)` letters. -/
  card_le : (Fintype.card Λ : ℝ) ≤ 2 ^ (η * h)
  /-- Every letter is nonzero. -/
  ne_zero (a : Λ) : z a ≠ 0
  /-- The price of a letter is at least its upper price. -/
  upperPrice_le (a : Λ) :
    upperPrice (⟨(npowRec h (𝒱.tensor ℂ)).dim, z a⟩ : CoordTensor ℂ S) ≤ π a
  /-- For every `k`, the `k`-th power of `npowRec h V` is `(p k h)`-close to a sum of cheap words
  of length `k`. -/
  exists_finset (k : ℕ) : ∃ F : Finset (Fin k → Λ),
    (∀ f ∈ F, ∑ l, π (f l) ≤ (𝒱.cost - δ) * (k * h)) ∧
      ∀ x, IsPClose (p * (k * h)) ((npowRec k (npowRec h (𝒱.tensor ℂ))).coeff x)
        (∑ f ∈ F, ∏ l, z (f l) ((npowRec h (𝒱.tensor ℂ)).npowRecIndex k x l))

/-- A block discount at rate `δ`, precision `p` and alphabet bound `η` is one at every smaller rate,
every smaller precision and every larger alphabet bound. -/
theorem IsBlockDiscount.mono {𝒱 : WireSystem S} {δ δ' : ℝ} {p p' : ℕ} {η η' : ℝ} {h : ℕ}
    {Λ : Type*} [Fintype Λ] {z : Λ → (∀ s, Fin ((npowRec h (𝒱.tensor ℂ)).dim s)) → ℂ}
    {π : Λ → ℝ} (hz : IsBlockDiscount 𝒱 δ p η h z π) (hδ : δ' ≤ δ) (hp : p' ≤ p) (hη : η ≤ η') :
    IsBlockDiscount 𝒱 δ' p' η' h z π where
  pos := hz.pos
  nonempty := hz.nonempty
  card_le := hz.card_le.trans (Real.rpow_le_rpow_of_exponent_le one_le_two
    (mul_le_mul_of_nonneg_right hη (Nat.cast_nonneg h)))
  ne_zero := hz.ne_zero
  upperPrice_le := hz.upperPrice_le
  exists_finset k := by
    obtain ⟨F, hF, hclose⟩ := hz.exists_finset k
    exact ⟨F, fun f hf => (hF f hf).trans (mul_le_mul_of_nonneg_right (by linarith)
      (by positivity)), fun x => (hclose x).mono (Nat.mul_le_mul_right _ hp)⟩

/-- **The trivial discount.** If `δ ≤ 0` and `h ≥ 1`, the single letter `V ^ h`, priced
`h · cost 𝒱`, and the constant words form a block discount of `(𝒱, δ, p, η)` with blocks of `h`
copies of `V`, for every `p` and every `η ≥ 0`. -/
theorem isBlockDiscount_of_nonpos (𝒱 : WireSystem S) {δ : ℝ} (hδ : δ ≤ 0) (p : ℕ) {η : ℝ}
    (hη : 0 ≤ η) {h : ℕ} (hh : 0 < h) :
    IsBlockDiscount 𝒱 δ p η h (fun _ : Unit => (npowRec h (𝒱.tensor ℂ)).coeff)
      fun _ => h * 𝒱.cost where
  pos := hh
  nonempty := inferInstance
  card_le := by
    rw [Fintype.card_unit, Nat.cast_one]
    exact Real.one_le_rpow one_le_two (by positivity)
  ne_zero _ := 𝒱.coeff_npowRec_tensor_ne_zero ℂ h
  upperPrice_le _ := (upperPrice_npowRec_le _ h).trans
    (mul_le_mul_of_nonneg_left 𝒱.upperPrice_tensor_le (Nat.cast_nonneg h))
  exists_finset k := by
    refine ⟨univ, fun _ _ => ?_, fun x => ?_⟩
    · rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc, mul_comm]
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    · -- The constant word is exactly the power, so the goal closes by `IsPClose.refl`.
      rw [Fintype.sum_unique, ← coeff_npowRec_eq_prod]

namespace TwoExponentTable

variable {R C : Type*} [Fintype C]

/-- **The upper prices of the entries of the powers of a table.** Let the nonzero entries `z_ij`
of a table on the format of a tensor `W` have upper prices `UP(z_ij) ≤ c + α a_i + β d_j`. Then a
nonzero entry of the `k`-th power of the table, in the format of `npowRec k W`, has upper price at
most `k c + α a + β d`, where `a` and `d` are its row and column exponents. -/
theorem upperPrice_pi_entry_le (W : CoordTensor ℂ S) (T : TwoExponentTable R C (∀ s, Fin (W.dim s)))
    {c α β : ℝ} (hT : ∀ i j, T.entry i j ≠ 0 →
      upperPrice (⟨W.dim, T.entry i j⟩ : CoordTensor ℂ S) ≤ c + α * T.rowExp i + β * T.colExp j)
    {k : ℕ} {i : Fin k → R} {j : Fin k → C} (hij : (pi fun _ : Fin k => T).entry i j ≠ 0) :
    upperPrice (⟨(npowRec k W).dim, fun x => (pi fun _ : Fin k => T).entry i j
        (W.npowRecIndex k x)⟩ : CoordTensor ℂ S) ≤
      k * c + α * (pi fun _ : Fin k => T).rowExp i + β * (pi fun _ : Fin k => T).colExp j := by
  -- Every letter of a nonzero entry of the power is nonzero.
  obtain ⟨x, hx⟩ := Function.ne_iff.1 hij
  rw [pi_entry, Pi.zero_apply] at hx
  have hl (l : Fin k) : T.entry (i l) (j l) ≠ 0 :=
    Function.ne_iff.2 ⟨x l, (prod_ne_zero_iff.1 hx) l (mem_univ l)⟩
  simp only [pi_entry, pi_rowExp, pi_colExp]
  refine (upperPrice_prod_npowRecIndex_le W fun l => T.entry (i l) (j l)).trans ?_
  refine (sum_le_sum fun l _ => hT (i l) (j l) (hl l)).trans_eq ?_
  push_cast
  rw [sum_add_distrib, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_sum, mul_sum]

variable [Fintype R]

/-- **The table criterion.** Let a table on the format of `npowRec h V`, for the tensor `V` of a
wire system `𝒱` and `h ≥ 1`, have total `npowRec h V`, and let its nonzero entries satisfy
`UP(z_ij) ≤ c + α a_i + β d_j` with `α, β ≥ 0`. If `|R| |C| ≤ 2 ^ (η h)` and
`c + (α (p + η) + β p) h ≤ (cost 𝒱 - δ) h`, then the nonzero entries, priced
`c + α a_i + β d_j`, form the alphabet of a block discount of `(𝒱, δ, p, η)`. -/
theorem isBlockDiscount (𝒱 : WireSystem S) {δ : ℝ} {p : ℕ} {η : ℝ} {h : ℕ} (hh : 0 < h)
    (T : TwoExponentTable R C (∀ s, Fin ((npowRec h (𝒱.tensor ℂ)).dim s)))
    (htotal : T.total = (npowRec h (𝒱.tensor ℂ)).coeff) {c α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hT : ∀ i j, T.entry i j ≠ 0 →
      upperPrice (⟨(npowRec h (𝒱.tensor ℂ)).dim, T.entry i j⟩ : CoordTensor ℂ S) ≤
        c + α * T.rowExp i + β * T.colExp j)
    (hcard : (Fintype.card R * Fintype.card C : ℝ) ≤ 2 ^ (η * h))
    (hcost : c + (α * (p + η) + β * p) * h ≤ (𝒱.cost - δ) * h) :
    IsBlockDiscount 𝒱 δ p η h
      (fun a : {a : R × C // T.entry a.1 a.2 ≠ 0} => T.entry a.val.1 a.val.2)
      fun a => c + α * T.rowExp a.val.1 + β * T.colExp a.val.2 := by
  -- The total is nonzero, so the table has a nonzero entry.
  obtain ⟨x, hx⟩ := Function.ne_iff.1 (htotal ▸ 𝒱.coeff_npowRec_tensor_ne_zero ℂ h)
  rw [total_apply, Pi.zero_apply] at hx
  obtain ⟨i, -, hi⟩ := exists_ne_zero_of_sum_ne_zero hx
  obtain ⟨j, -, hj⟩ := exists_ne_zero_of_sum_ne_zero hi
  have hne : T.entry i j ≠ 0 := Function.ne_iff.2 ⟨x, hj⟩
  have hC : (1 : ℝ) ≤ Fintype.card C := Nat.one_le_cast.2 (Fintype.card_pos_iff.2 ⟨j⟩)
  refine ⟨hh, ⟨⟨(i, j), hne⟩⟩, ?_, fun a => a.property, fun a => hT _ _ a.property, fun k => ?_⟩
  · refine le_trans ?_ hcard
    rw [← Nat.cast_mul, Nat.cast_le, ← Fintype.card_prod]
    exact Fintype.card_subtype_le _
  · -- Trim the `k`-th power of the table at precision `p k h`, dropping at most `2 ^ (η k h)` rows.
    obtain ⟨F, hF, hclose⟩ := T.exists_finset_sum_price_le_and_isPClose_prod_total
      (b := η * h) (c := c) (α := α) (β := β) (p := p * h) (B := (𝒱.cost - δ) * h)
      (fun a => c + α * T.rowExp a.val.1 + β * T.colExp a.val.2)
      (le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) hC) hcard) hα hβ (fun _ => le_rfl)
      (le_of_eq_of_le (by push_cast; ring) hcost) k
    refine ⟨F, fun f hf => (hF f hf).trans_eq (by ring), fun y => ?_⟩
    rw [coeff_npowRec_eq_prod, show p * (k * h) = p * h * k by ring]
    simpa only [htotal] using hclose ((npowRec h (𝒱.tensor ℂ)).npowRecIndex k y)

end TwoExponentTable

end TauCeti
