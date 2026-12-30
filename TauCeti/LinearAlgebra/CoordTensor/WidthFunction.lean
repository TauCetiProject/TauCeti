/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import TauCeti.LinearAlgebra.CoordTensor.ForcedValue
public import TauCeti.LinearAlgebra.CoordTensor.MoveLeg

/-!
# Labels, wires, moving legs and the width function of a local price

Let `F` be a local price for a nonarchimedean absolute value `v` on a field `K` at a width function
`W` on a set `X` of sites (`TauCeti.IsLocalPrice`). Its values on labels and wires are forced, and
they constrain `W`.

* *Labels.* On a nonempty finite set `S` of sites, the label `Δ_S(q)`, the diagonal tensor with
  one index of dimension `q ≥ 1` at every site and all diagonal entries `1`, has the value
  `W S · log₂ q` (`TauCeti.IsLocalPrice.apply_diagonal_one`): it is the sum of the block family
  `⊗_s e_j`, `j < q`, whose members have the value `0`. At `q = 2` the value is `W S`
  (`TauCeti.IsLocalPrice.apply_diagonal_one_two`).
* *Wires.* At two sites `a ≠ b`, the wire `E_ab(q)`, the `q × q` identity matrix as a tensor at
  `a` and `b`, has the value `W {a, b} · log₂ q` (`TauCeti.IsLocalPrice.apply_ofMatrix_one`).
* *Moving a leg.* Moving a leg of dimension `q` from a site `a` to a site `b` raises the value by
  at most `W {a, b} · log₂ q` (`TauCeti.IsLocalPrice.apply_placeLeg_le`): for `a ≠ b` the moved
  tensor is an integral restriction of the product of the original one with the wire `E_ab(q)`
  (`TauCeti.CoordTensor.isIntegralRestriction_placeLeg`).
* *Monotonicity.* `W` is monotone on nonempty finite sets (`TauCeti.IsLocalPrice.width_mono`): for
  `S ⊆ S'` the label on `S`, padded to `S'`, is an integral restriction of the label on `S'`, by
  all-ones covectors at the sites of `S' \ S`
  (`TauCeti.CoordTensor.isIntegralRestriction_pad_diagonal`).
* *Subadditivity.* If `S₁` and `S₂` meet, `W (S₁ ∪ S₂) ≤ W S₁ + W S₂`
  (`TauCeti.IsLocalPrice.width_union_le`): the label on `S₁ ∪ S₂` is read off the Kronecker
  product of the labels on `S₁` and `S₂`, by equating the two indices at the common sites
  (`TauCeti.CoordTensor.isIntegralRestriction_diagonal_union`).
* *The wire pseudometric.* So `d_W(a, b) = W {a, b}` satisfies the triangle inequality
  (`TauCeti.IsLocalPrice.width_pair_le_add`), and it is a pseudometric on `X`
  (`TauCeti.IsLocalPrice.pseudoMetricSpace`): `W {a} = 0` and `{a, b} = {b, a}`.

The comparisons for `W` use the labels with `q = 2`, whose values are `W S`.

## Main definitions

* `TauCeti.IsLocalPrice.pseudoMetricSpace`: the pseudometric `d_W(a, b) = W {a, b}` on the sites.

## Main results

* `TauCeti.IsLocalPrice.apply_diagonal_one`: the value of a label.
* `TauCeti.IsLocalPrice.apply_diagonal_one_two`: the value `W S` of the label of level `2`.
* `TauCeti.IsLocalPrice.apply_ofMatrix_one`: the value of a wire.
* `TauCeti.IsLocalPrice.apply_placeLeg_le`: the cost of moving a leg.
* `TauCeti.IsLocalPrice.width_mono`: the width function is monotone on nonempty sets.
* `TauCeti.IsLocalPrice.width_union_le`: the width function is subadditive on sets that meet.
* `TauCeti.IsLocalPrice.width_pair_le_add`: the triangle inequality for the width of pairs.

## References

* OpenAI, *Adelic comparison for tensors and Hodge filtrations*, December 11, 2026 edition, in the
  repository [openai/math](https://github.com/openai/math); not peer reviewed. The value of a
  label and the bound for moving a leg are in Theorem A.1 (1)–(2), p. 6, and the value of a wire
  in the paragraph after it, p. 7.
  That paper uses natural logarithms. Monotonicity and subadditivity of the width function and
  the wire pseudometric are not stated there.
-/

public section

namespace TauCeti

open CoordTensor

variable {K X : Type*} [Field K] [DecidableEq X] {v : AbsoluteValue K ℝ} {W : Finset X → ℝ}
  {F : (S : Finset X) → CoordTensor K S → WithBot ℝ}

namespace IsLocalPrice

/-- **The value of a label.** On a nonempty finite set `S` of sites, a local price gives the label
`Δ_S(q)`, the diagonal tensor with one index of dimension `q ≥ 1` at every site and all diagonal
entries `1`, the value `W S · log₂ q`. -/
theorem apply_diagonal_one (hF : IsLocalPrice v W F) {S : Finset X} (hS : S.Nonempty) {q : ℕ}
    (hq : q ≠ 0) :
    F S (diagonal (fun _ => q) (1 : Fin q → K)) = ((W S * Real.logb 2 q : ℝ) : WithBot ℝ) := by
  classical
  have : Nonempty {j : Fin q // (1 : Fin q → K) j ≠ 0} :=
    ⟨⟨⟨0, Nat.pos_of_ne_zero hq⟩, one_ne_zero⟩⟩
  rw [hF.apply_diagonal hS _ 1 fun j _ _ => j.isLt]
  simp only [Pi.one_apply, map_one, Real.logb_one, WithBot.coe_zero]
  rw [softMax_const (hF.width_nonneg S hS), zero_add]
  simp

/-- On a nonempty finite set `S` of sites, a local price gives the label with one index of dimension
`2` at every site, `Δ_S(2)`, the value `W S`. So a local price determines its width function on
nonempty sets. -/
theorem apply_diagonal_one_two (hF : IsLocalPrice v W F) {S : Finset X} (hS : S.Nonempty) :
    F S (diagonal (fun _ => 2) (1 : Fin 2 → K)) = (W S : WithBot ℝ) := by
  rw [hF.apply_diagonal_one hS two_ne_zero, Nat.cast_ofNat, Real.logb_self_eq_one one_lt_two,
    mul_one]

/-- **The value of a wire.** At two sites `a ≠ b`, a local price gives the wire `E_ab(q)`, the
`q × q` identity matrix as a tensor at `a` and `b`, the value `W {a, b} · log₂ q` for `q ≥ 1`. -/
theorem apply_ofMatrix_one (hF : IsLocalPrice v W F) {a b : X} (hab : a ≠ b) {q : ℕ}
    (hq : q ≠ 0) :
    F {a, b} (ofMatrix hab (1 : Matrix (Fin q) (Fin q) K)) =
      ((W {a, b} * Real.logb 2 q : ℝ) : WithBot ℝ) := by
  have hd : (ofMatrix hab (1 : Matrix (Fin q) (Fin q) K)).dim = fun _ => q :=
    funext fun s => by simp [dim_ofMatrix]
  rw [ofMatrix_eq_diagonal hab (Matrix.isRectDiag_iff_isDiag.2 Matrix.isDiag_one), hd,
    Matrix.rectDiag_eq_diag, Matrix.diag_one]
  exact hF.apply_diagonal_one (Finset.insert_nonempty _ _) hq

/-- **Moving a leg.** Let `a` and `b` be sites of `S`. Moving a leg of dimension `q` of a tensor
on `S` from `a` to `b` raises the value of a local price by at most `W {a, b} · log₂ q`, which for
`a ≠ b` and `q ≠ 0` is the value of the wire `E_ab(q)`. Here the tensor carries, besides the legs
grouped at the sites with the dimensions `d`, one leg of dimension `q`, placed at `a` or at `b`
(`CoordTensor.placeLeg`). -/
theorem apply_placeLeg_le (hF : IsLocalPrice v W F) {S : Finset X} {a b : X} (ha : a ∈ S)
    (hb : b ∈ S) (d : S → ℕ) (q : ℕ) (f : (∀ s, Fin (d s)) → Fin q → K) :
    F S (placeLeg ⟨b, hb⟩ d q f) ≤
      F S (placeLeg ⟨a, ha⟩ d q f) + ((W {a, b} * Real.logb 2 q : ℝ) : WithBot ℝ) := by
  rcases eq_or_ne a b with rfl | hab
  · simp [hF.width_singleton]
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · -- A leg of dimension `0` leaves no index tuple, so the tensor with the leg at `b` is zero.
    rw [(hF.eq_bot_iff S _).2 (funext fun x => absurd (x ⟨b, hb⟩).isLt (by simp))]
    exact bot_le
  have hle := hF.mono S _ _ (isIntegralRestriction_placeLeg hab ha hb d q f v)
  rwa [hF.map_mul, hF.map_pad, hF.apply_ofMatrix_one hab hq.ne'] at hle

/-- **The width function is monotone.** If a local price at the width `W` exists, then
`W S ≤ W S'` for finite sets `S ⊆ S'` of sites with `S` nonempty. -/
theorem width_mono (hF : IsLocalPrice v W F) {S S' : Finset X} (hS : S.Nonempty) (h : S ⊆ S') :
    W S ≤ W S' := by
  have hle := hF.mono S' _ _ (isIntegralRestriction_pad_diagonal v h (1 : Fin 2 → K))
  rwa [hF.map_pad, hF.apply_diagonal_one_two hS, hF.apply_diagonal_one_two (hS.mono h),
    WithBot.coe_le_coe] at hle

/-- **The width function is subadditive on sets that meet.** If a local price at the width `W`
exists, then `W (S₁ ∪ S₂) ≤ W S₁ + W S₂` for finite sets `S₁` and `S₂` of sites with a common
site. -/
theorem width_union_le (hF : IsLocalPrice v W F) {S₁ S₂ : Finset X} (h : (S₁ ∩ S₂).Nonempty) :
    W (S₁ ∪ S₂) ≤ W S₁ + W S₂ := by
  have hle := hF.mono _ _ _ (isIntegralRestriction_diagonal_union v h (1 : Fin 2 → K) 1)
  rwa [mul_one, hF.map_mul, hF.map_pad, hF.map_pad,
    hF.apply_diagonal_one_two (h.mono (Finset.inter_subset_left.trans Finset.subset_union_left)),
    hF.apply_diagonal_one_two (h.mono Finset.inter_subset_left),
    hF.apply_diagonal_one_two (h.mono Finset.inter_subset_right), ← WithBot.coe_add,
    WithBot.coe_le_coe] at hle

/-- **The triangle inequality for the width.** If a local price at the width `W` exists, then
`W {a, c} ≤ W {a, b} + W {b, c}` for all sites `a`, `b`, `c`. -/
theorem width_pair_le_add (hF : IsLocalPrice v W F) (a b c : X) :
    W {a, c} ≤ W {a, b} + W {b, c} :=
  calc W {a, c} ≤ W ({a, b} ∪ {b, c}) :=
        hF.width_mono (Finset.insert_nonempty _ _) fun x hx => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> simp
    _ ≤ W {a, b} + W {b, c} := hF.width_union_le ⟨b, by simp⟩

/-- **The wire pseudometric.** If a local price at the width `W` exists, then
`d_W(a, b) = W {a, b}` is a pseudometric on the sites, with the triangle inequality
`TauCeti.IsLocalPrice.width_pair_le_add`. It is not an instance, since the sites may carry a
distance of their own, as the points of the plane do. -/
@[instance_reducible]
def pseudoMetricSpace (hF : IsLocalPrice v W F) : PseudoMetricSpace X where
  dist a b := W {a, b}
  dist_self a := by simp [hF.width_singleton]
  dist_comm a b := by rw [Finset.pair_comm]
  dist_triangle a b c := hF.width_pair_le_add a b c

/-- The distance of the wire pseudometric is the width of the pair. -/
@[simp]
theorem dist_pseudoMetricSpace (hF : IsLocalPrice v W F) (a b : X) :
    @dist X hF.pseudoMetricSpace.toDist a b = W {a, b} :=
  (rfl)

end IsLocalPrice

end TauCeti
