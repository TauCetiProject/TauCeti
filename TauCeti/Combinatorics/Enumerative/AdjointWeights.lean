/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Multiset.Sym
public import Mathlib.Data.Multiset.Powerset
public import Mathlib.Data.Multiset.Bind
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Algebra.BigOperators.Multiset.Count

/-!
# Adjoint weights of the classical similitude groups

Let `V` be a finite-dimensional vector space graded by a cocharacter, whose weights, listed with
multiplicity, form the multiset `s : Multiset ℤ`. This file computes, as multisets of integers,
the weights of the adjoint representations of the classical groups attached to `V`:

* the general linear group `GL(V)`, whose Lie algebra is `End(V) = V ⊗ V^∨`, with weights
  `a - b` for ordered pairs of weights `a, b` of `V`
  (`Multiset.endWeights`);
* the symplectic similitude group `GSp(V)` of a pairing `V ⊗ V → L` with values in a line `L`
  of weight `c`: its Lie algebra is `sp(V) ⊕ 1`, with `sp(V) ≅ Sym²(V) ⊗ L^∨`, so its weights are
  `a + b - c` over unordered pairs of weights of `V` with repetition, together with the
  similitude direction in weight `0` (`Multiset.gspAdjointWeights`);
* the orthogonal similitude group `GO(V)` of such a pairing, with `so(V) ≅ Λ²(V) ⊗ L^∨`, whose
  weights are `a + b - c` over unordered pairs of distinct basis vectors, again together with the
  similitude direction in weight `0` (`Multiset.goAdjointWeights`).

The multiplicity of a weight `a` in these multisets is the adjoint Hodge number `h^a` of the
group for the filtration induced by the cocharacter, and their cardinalities are the dimensions
`N²`, `N(N + 1)/2 + 1` and `N(N - 1)/2 + 1`, where `N = dim V`.

## Main results

* `Multiset.mem_endWeights`, `Multiset.mem_symmetricSquareWeights`,
  `Multiset.mem_exteriorSquareWeights`, `Multiset.mem_gspAdjointWeights` and
  `Multiset.mem_goAdjointWeights`: which weights occur.
* `Multiset.count_endWeights`: `h^t(GL) = ∑_{a ∈ s} m_{a - t}`, where `m_q` is the
  multiplicity of `q` in `s`; in particular `h^0(GL) = ∑_q m_q²`.
* `Multiset.two_mul_count_gspAdjointWeights` and `Multiset.two_mul_count_goAdjointWeights_add`:
  with `m'_t` the multiplicity of `(t + c) / 2` in `s`,
  `2 h^t(GSp) = ∑_{a ∈ s} m_{t + c - a} + m'_t + 2 [t = 0]` and
  `2 h^t(GO) + m'_t = ∑_{a ∈ s} m_{t + c - a} + 2 [t = 0]`. At `t = 0`
  (`Multiset.two_mul_count_zero_gspAdjointWeights`,
  `Multiset.two_mul_count_zero_goAdjointWeights_add`), with `m_mid = m'_0` the multiplicity of
  `c / 2`, `2 h^0(GSp) = ∑_{a ∈ s} m_{c - a} + m_mid + 2` and
  `2 h^0(GO) + m_mid = ∑_{a ∈ s} m_{c - a} + 2`. When `s` is symmetric about `c / 2`, as it is
  for a perfect pairing, `∑_{a ∈ s} m_{c - a}` is `∑_q m_q²`.
* `Multiset.two_mul_count_zero_endWeights_lt`, `Multiset.two_mul_count_zero_gspAdjointWeights_lt`
  and `Multiset.two_mul_count_zero_goAdjointWeights_lt`: if `V ≠ 0` and `2 ∑_q m_q² ≤ N²` then
  `2 h^0 < dim H + rank H` for `H = GL(V)` and `H = GSp(V)`, and also for `H = GO(V)` when `c / 2`
  is a weight of `V` (which forces `V ≠ 0`). The ranks are `N` and `⌊N / 2⌋ + 1`.
* `Multiset.map_neg_endWeights`, `Multiset.map_neg_gspAdjointWeights` and
  `Multiset.map_neg_goAdjointWeights`: the adjoint weights are symmetric under negation (for
  `GSp` and `GO` when `s` is symmetric about `c / 2`). With
  `Multiset.card_eq_count_zero_add_two_mul_countP_pos` this gives `D = h^0 + 2 A`, where `A`
  counts the positive weights, so the criterion can equally be read as `h^0 < rank H + 2 A`.

## References

* Brian Lawrence and Will Sawin, *The Shafarevich conjecture for hypersurfaces in abelian
  varieties*, Annals of Mathematics 202 (2025), Appendix A, Lemma A.1.
-/

public section

namespace Multiset

variable (s : Multiset ℤ)

/-! ### The weight multisets -/

/-- The weights of `End(V) = V ⊗ V^∨`, the Lie algebra of `GL(V)`, when `V` has weights `s`:
the differences `a - b` over ordered pairs of elements of `s`. -/
def endWeights : Multiset ℤ :=
  (s ×ˢ s).map fun p => p.1 - p.2

/-- The weights of the symmetric square `Sym²(V)` when `V` has weights `s`: the sums `a + b` over
unordered pairs of elements of `s`, repetitions allowed. -/
def symmetricSquareWeights : Multiset ℤ :=
  s.sym2.map Sym2.add

/-- The weights of the exterior square `Λ²(V)` when `V` has weights `s`: the sums of the
two-element submultisets of `s`. -/
def exteriorSquareWeights : Multiset ℤ :=
  (s.powersetCard 2).map sum

/-- The weights of the Lie algebra of the symplectic similitude group `GSp(V)` of a pairing
`V ⊗ V → L` into a line of weight `c`, when `V` has weights `s`. It is `sp(V) ⊕ 1` with
`sp(V) ≅ Sym²(V) ⊗ L^∨`, so its weights are those of `Sym²(V)` shifted by `-c`, together with the
similitude direction in weight `0`. -/
def gspAdjointWeights (c : ℤ) : Multiset ℤ :=
  0 ::ₘ s.symmetricSquareWeights.map (· - c)

/-- The weights of the Lie algebra of the orthogonal similitude group `GO(V)` of a pairing
`V ⊗ V → L` into a line of weight `c`, when `V` has weights `s`. It is `so(V) ⊕ 1` with
`so(V) ≅ Λ²(V) ⊗ L^∨`, so its weights are those of `Λ²(V)` shifted by `-c`, together with the
similitude direction in weight `0`. -/
def goAdjointWeights (c : ℤ) : Multiset ℤ :=
  0 ::ₘ s.exteriorSquareWeights.map (· - c)

theorem endWeights_def : s.endWeights = (s ×ˢ s).map fun p => p.1 - p.2 := (rfl)

theorem symmetricSquareWeights_def : s.symmetricSquareWeights = s.sym2.map Sym2.add := (rfl)

theorem exteriorSquareWeights_def : s.exteriorSquareWeights = (s.powersetCard 2).map sum := (rfl)

theorem gspAdjointWeights_def (c : ℤ) :
    s.gspAdjointWeights c = 0 ::ₘ s.symmetricSquareWeights.map (· - c) := (rfl)

theorem goAdjointWeights_def (c : ℤ) :
    s.goAdjointWeights c = 0 ::ₘ s.exteriorSquareWeights.map (· - c) := (rfl)

/-! ### Membership -/

section Mem

variable {s} {t : ℤ}

/-- The weights of `End(V)` are the differences of two weights of `V`. -/
@[simp]
theorem mem_endWeights : t ∈ s.endWeights ↔ ∃ a ∈ s, ∃ b ∈ s, a - b = t := by
  simp [endWeights, and_assoc]

/-- The weights of `Sym²(V)` are the sums of two, not necessarily distinct, weights of `V`. -/
@[simp]
theorem mem_symmetricSquareWeights :
    t ∈ s.symmetricSquareWeights ↔ ∃ a ∈ s, ∃ b ∈ s, a + b = t := by
  simp [symmetricSquareWeights, mem_sym2_iff, Sym2.exists, and_assoc]

/-- The weights of `Λ²(V)` are the sums `a + b` of the two-element submultisets `{a, b}` of the
weights of `V`. -/
@[simp]
theorem mem_exteriorSquareWeights :
    t ∈ s.exteriorSquareWeights ↔ ∃ a b, {a, b} ≤ s ∧ a + b = t := by
  simp only [exteriorSquareWeights, mem_map, mem_powersetCard]
  constructor
  · rintro ⟨u, ⟨hu, hc⟩, rfl⟩
    obtain ⟨a, b, rfl⟩ := card_eq_two.mp hc
    exact ⟨a, b, hu, by simp⟩
  · rintro ⟨a, b, h, rfl⟩
    exact ⟨{a, b}, ⟨h, by simp⟩, by simp⟩

/-- The weights of the Lie algebra of `GSp(V)` are `0` and the weights `t` with `t + c` a weight
of `Sym²(V)`. -/
@[simp]
theorem mem_gspAdjointWeights {c : ℤ} :
    t ∈ s.gspAdjointWeights c ↔ t = 0 ∨ t + c ∈ s.symmetricSquareWeights := by
  simp [gspAdjointWeights, sub_eq_iff_eq_add]

/-- The weights of the Lie algebra of `GO(V)` are `0` and the weights `t` with `t + c` a weight
of `Λ²(V)`. -/
@[simp]
theorem mem_goAdjointWeights {c : ℤ} :
    t ∈ s.goAdjointWeights c ↔ t = 0 ∨ t + c ∈ s.exteriorSquareWeights := by
  simp only [goAdjointWeights, mem_cons, mem_map, sub_eq_iff_eq_add, exists_eq_right]

end Mem

/-! ### Dimensions -/

@[simp]
theorem card_endWeights : card s.endWeights = card s ^ 2 := by
  simp [endWeights, sq]

@[simp]
theorem card_symmetricSquareWeights : card s.symmetricSquareWeights = (card s + 1).choose 2 := by
  simp [symmetricSquareWeights, card_sym2]

@[simp]
theorem card_exteriorSquareWeights : card s.exteriorSquareWeights = (card s).choose 2 := by
  simp [exteriorSquareWeights]

@[simp]
theorem card_gspAdjointWeights (c : ℤ) :
    card (s.gspAdjointWeights c) = (card s + 1).choose 2 + 1 := by
  simp [gspAdjointWeights]

@[simp]
theorem card_goAdjointWeights (c : ℤ) :
    card (s.goAdjointWeights c) = (card s).choose 2 + 1 := by
  simp [goAdjointWeights]

/-! ### Small cases -/

@[simp]
theorem endWeights_zero : (0 : Multiset ℤ).endWeights = 0 := (rfl)

@[simp]
theorem symmetricSquareWeights_zero : (0 : Multiset ℤ).symmetricSquareWeights = 0 := (rfl)

@[simp]
theorem exteriorSquareWeights_zero : (0 : Multiset ℤ).exteriorSquareWeights = 0 := (rfl)

@[simp]
theorem gspAdjointWeights_zero (c : ℤ) : (0 : Multiset ℤ).gspAdjointWeights c = {0} := (rfl)

@[simp]
theorem goAdjointWeights_zero (c : ℤ) : (0 : Multiset ℤ).goAdjointWeights c = {0} := (rfl)

/-- Adding a weight `a` to `V` adds the weights `0`, `a - b` and `b - a`, for `b` a weight of `V`,
to `End(V)`. -/
theorem endWeights_cons (a : ℤ) :
    (a ::ₘ s).endWeights = 0 ::ₘ (s.endWeights + s.map (a - ·) + s.map (· - a)) := by
  simp only [endWeights, cons_product, product_cons, map_add, map_cons, map_map,
    Function.comp_def, sub_self, cons_add]
  rw [add_comm, add_comm (map _ s)]

/-- Adding a weight `a` to `V` adds the weights `a + b`, for `b` a weight of `V`, to `Λ²(V)`. -/
theorem exteriorSquareWeights_cons (a : ℤ) :
    (a ::ₘ s).exteriorSquareWeights = s.exteriorSquareWeights + s.map (a + ·) := by
  simp [exteriorSquareWeights, powersetCard_one]

/-- Adding a weight `a` to `V` adds the weights `2 a` and `a + b`, for `b` a weight of `V`, to
`Sym²(V)`. -/
theorem symmetricSquareWeights_cons (a : ℤ) :
    (a ::ₘ s).symmetricSquareWeights = (a + a) ::ₘ (s.symmetricSquareWeights + s.map (a + ·)) := by
  simp only [symmetricSquareWeights, sym2_cons, map_add, map_cons, map_map, Function.comp_def,
    Sym2.add_mk]
  rw [cons_add, add_comm (s.map _)]

/-- Adding a weight `a` to `V` adds the weights `2 a - c` and `a + b - c`, for `b` a weight of
`V`, to the Lie algebra of `GSp(V)`. -/
theorem gspAdjointWeights_cons (a c : ℤ) :
    (a ::ₘ s).gspAdjointWeights c =
      (a + a - c) ::ₘ (s.gspAdjointWeights c + s.map (a + · - c)) := by
  simp only [gspAdjointWeights, symmetricSquareWeights_cons, map_cons, map_add, map_map,
    Function.comp_def, cons_add]
  exact cons_swap _ _ _

/-- Adding a weight `a` to `V` adds the weights `a + b - c`, for `b` a weight of `V`, to the Lie
algebra of `GO(V)`. -/
theorem goAdjointWeights_cons (a c : ℤ) :
    (a ::ₘ s).goAdjointWeights c = s.goAdjointWeights c + s.map (a + · - c) := by
  simp only [goAdjointWeights, exteriorSquareWeights_cons, map_add, map_map, Function.comp_def,
    cons_add]

/-- `Sym²(V) = Λ²(V) ⊕ (squares of basis vectors)`: the weights of `Sym²(V)` are those of
`Λ²(V)` together with the doubles of the weights of `V`. -/
theorem symmetricSquareWeights_eq_exteriorSquareWeights_add :
    s.symmetricSquareWeights = s.exteriorSquareWeights + s.map (2 * ·) := by
  induction s using Multiset.induction_on with
  | empty => rfl
  | cons a s ih =>
    rw [symmetricSquareWeights_cons, exteriorSquareWeights_cons, ih, map_cons, two_mul, add_cons,
      add_right_comm]

/-! ### Weight multiplicities -/

/-- The multiplicity of the weight `t` in `End(V)` is `∑_{a ∈ s} m_{a - t}`, where `m_q` is the
multiplicity of `q` in `s`. -/
theorem count_endWeights (t : ℤ) :
    count t s.endWeights = (s.map fun a => count (a - t) s).sum := by
  have h (a : ℤ) : count t (s.map (a - ·)) = count (a - t) s := by
    simpa using count_map_eq_count' (a - ·) s (sub_right_injective) (a - t)
  simp only [endWeights, SProd.sprod, product, map_bind, map_map, Function.comp_def,
    count_bind, h]

/-- The weight-zero multiplicity of `End(V)` is the sum of the squared multiplicities of the
weights of `V`, written as `∑_{a ∈ s} m_a`. -/
theorem count_zero_endWeights : count 0 s.endWeights = (s.map fun a => count a s).sum := by
  simp [count_endWeights]

/-- Ordered pairs of weights of `V` with sum `t` are twice the unordered pairs of distinct basis
vectors with weight sum `t`, plus the basis vectors of weight `t / 2`:
`2 h^t(Λ²(V)) + #{a ∈ s | 2 a = t} = ∑_{a ∈ s} m_{t - a}`. -/
theorem two_mul_count_exteriorSquareWeights_add_count_map (t : ℤ) :
    2 * count t s.exteriorSquareWeights + count t (s.map (2 * ·)) =
      (s.map fun a => count (t - a) s).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have h1 : count t (s.map (a + ·)) = count (t - a) s := by
      simpa using count_map_eq_count' (a + ·) s (add_right_injective a) (t - a)
    have h2 (u : Multiset ℤ) :
        (u.map fun x => if t - x = a then 1 else 0).sum = count (t - a) u := by
      rw [sum_map_eq_nsmul_single (t - a) fun x h _ => by simp [show t - x ≠ a by omega]]
      simp
    simp only [exteriorSquareWeights_cons, count_add, map_cons, count_cons, sum_cons, sum_map_add,
      h1, h2]
    split_ifs <;> omega

/-- The multiplicity of the weight `t` in `Sym²(V)`: twice it is
`∑_{a ∈ s} m_{t - a} + #{a ∈ s | 2 a = t}`. -/
theorem two_mul_count_symmetricSquareWeights (t : ℤ) :
    2 * count t s.symmetricSquareWeights =
      (s.map fun a => count (t - a) s).sum + count t (s.map (2 * ·)) := by
  rw [symmetricSquareWeights_eq_exteriorSquareWeights_add, count_add,
    ← two_mul_count_exteriorSquareWeights_add_count_map]
  ring

/-- The multiplicity of the weight `t` in the Lie algebra of `GSp(V)` is that of `t + c` in
`Sym²(V)`, plus `1` for the similitude direction when `t = 0`. -/
theorem count_gspAdjointWeights (c t : ℤ) :
    count t (s.gspAdjointWeights c) =
      count (t + c) s.symmetricSquareWeights + if t = 0 then 1 else 0 := by
  have h := count_map_eq_count' (· - c) s.symmetricSquareWeights sub_left_injective (t + c)
  rw [add_sub_cancel_right] at h
  rw [gspAdjointWeights, count_cons, h]

/-- The multiplicity of the weight `t` in the Lie algebra of `GO(V)` is that of `t + c` in
`Λ²(V)`, plus `1` for the similitude direction when `t = 0`. -/
theorem count_goAdjointWeights (c t : ℤ) :
    count t (s.goAdjointWeights c) =
      count (t + c) s.exteriorSquareWeights + if t = 0 then 1 else 0 := by
  have h := count_map_eq_count' (· - c) s.exteriorSquareWeights sub_left_injective (t + c)
  rw [add_sub_cancel_right] at h
  rw [goAdjointWeights, count_cons, h]

/-- The multiplicity of the weight `t` in the Lie algebra of `GSp(V)`:
`2 h^t = ∑_{a ∈ s} m_{t + c - a} + #{a ∈ s | 2 a = t + c} + 2 [t = 0]`. -/
theorem two_mul_count_gspAdjointWeights (c t : ℤ) :
    2 * count t (s.gspAdjointWeights c) =
      (s.map fun a => count (t + c - a) s).sum + count (t + c) (s.map (2 * ·)) +
        if t = 0 then 2 else 0 := by
  rw [count_gspAdjointWeights, mul_add, two_mul_count_symmetricSquareWeights]
  split_ifs <;> rfl

/-- The multiplicity of the weight `t` in the Lie algebra of `GO(V)`:
`2 h^t + #{a ∈ s | 2 a = t + c} = ∑_{a ∈ s} m_{t + c - a} + 2 [t = 0]`. -/
theorem two_mul_count_goAdjointWeights_add (c t : ℤ) :
    2 * count t (s.goAdjointWeights c) + count (t + c) (s.map (2 * ·)) =
      (s.map fun a => count (t + c - a) s).sum + if t = 0 then 2 else 0 := by
  rw [count_goAdjointWeights, ← two_mul_count_exteriorSquareWeights_add_count_map]
  split_ifs <;> ring

/-- The weight-zero multiplicity of the Lie algebra of `GSp(V)`:
`2 h^0 = ∑_{a ∈ s} m_{c - a} + m_mid + 2`, where `m_mid = #{a ∈ s | 2 a = c}`. -/
theorem two_mul_count_zero_gspAdjointWeights (c : ℤ) :
    2 * count 0 (s.gspAdjointWeights c) =
      (s.map fun a => count (c - a) s).sum + count c (s.map (2 * ·)) + 2 := by
  simpa using s.two_mul_count_gspAdjointWeights c 0

/-- The weight-zero multiplicity of the Lie algebra of `GO(V)`:
`2 h^0 + m_mid = ∑_{a ∈ s} m_{c - a} + 2`, where `m_mid = #{a ∈ s | 2 a = c}`. -/
theorem two_mul_count_zero_goAdjointWeights_add (c : ℤ) :
    2 * count 0 (s.goAdjointWeights c) + count c (s.map (2 * ·)) =
      (s.map fun a => count (c - a) s).sum + 2 := by
  simpa using s.two_mul_count_goAdjointWeights_add c 0

/-! ### Comparing the pairings `a ↦ m_a` and `a ↦ m_{c - a}` -/

/-- `∑_{a ∈ s} m_{c - a} ≤ ∑_{a ∈ s} m_a`: the weight-zero part of the pairing of `V` with
itself is largest when `V` is symmetric about `c / 2`. -/
theorem sum_map_count_sub_le (c : ℤ) :
    (s.map fun a => count (c - a) s).sum ≤ (s.map fun a => count a s).sum := by
  have hinj : Function.Injective (c - · : ℤ → ℤ) := sub_right_injective
  have h1 (a : ℤ) : count (c - a) s = count a (s.map (c - ·)) := by
    simpa using (count_map_eq_count' (c - ·) s hinj (c - a)).symm
  have h2 : ((s.map (c - ·)).map fun a => count a (s.map (c - ·))).sum =
      (s.map fun a => count a s).sum := by
    simp only [map_map, Function.comp_def, count_map_eq_count' _ _ hinj]
  have := two_mul_sum_map_count_le s (s.map (c - ·))
  simp only [h2] at this
  simp only [h1]
  omega

/-- If `s` is symmetric about `c / 2`, as the weights of a perfect pairing into a line of
weight `c` are, then `∑_{a ∈ s} m_{c - a} = ∑_{a ∈ s} m_a`. -/
theorem sum_map_count_sub_of_map_sub_eq {c : ℤ} (hs : s.map (c - ·) = s) :
    (s.map fun a => count (c - a) s).sum = (s.map fun a => count a s).sum := by
  refine congrArg sum (map_congr rfl fun a _ => ?_)
  conv_rhs => rw [← hs]
  simpa using (count_map_eq_count' (c - ·) s sub_right_injective (c - a)).symm

/-- The multiplicity of the middle weight `c / 2` is bounded by the square root of the sum of the
squared multiplicities: `m_mid² ≤ ∑_{a ∈ s} m_a`. -/
theorem sq_count_map_two_mul_le (c : ℤ) :
    count c (s.map (2 * ·)) ^ 2 ≤ (s.map fun a => count a s).sum := by
  by_cases hc : c ∈ s.map (2 * ·)
  · obtain ⟨x, hx, rfl⟩ := mem_map.mp hc
    rw [count_map_eq_count' _ _ (mul_right_injective₀ two_ne_zero), sum_map_count_self]
    exact Finset.single_le_sum (f := fun q => count q s ^ 2) (fun _ _ => Nat.zero_le _)
      (mem_toFinset.mpr hx)
  · simp [count_eq_zero.mpr hc]

/-! ### The criterion `2 h^0 < dim H + rank H` -/

/-- For `GL(V)`, `N = dim V > 0`: if `2 ∑_q m_q² ≤ N²` then `2 h^0 < dim GL(V) + rank GL(V)`,
where `dim GL(V) = N²` and `rank GL(V) = N`. -/
theorem two_mul_count_zero_endWeights_lt (hs : s ≠ 0)
    (h : 2 * (s.map fun a => count a s).sum ≤ card s ^ 2) :
    2 * count 0 s.endWeights < card s.endWeights + card s := by
  rw [count_zero_endWeights, card_endWeights]
  have : 0 < card s := card_pos.mpr hs
  omega

/-- For the symplectic similitude group `GSp(V)` of a pairing into a line of weight `c`, with
`N = dim V > 0`: if `2 ∑_q m_q² ≤ N²` then `2 h^0 < dim GSp(V) + rank GSp(V)`, where
`dim GSp(V) = N(N + 1)/2 + 1` and `rank GSp(V) = N/2 + 1`. -/
theorem two_mul_count_zero_gspAdjointWeights_lt (c : ℤ) (hs : s ≠ 0)
    (h : 2 * (s.map fun a => count a s).sum ≤ card s ^ 2) :
    2 * count 0 (s.gspAdjointWeights c) < card (s.gspAdjointWeights c) + (card s / 2 + 1) := by
  have h0 := two_mul_count_zero_gspAdjointWeights s c
  have h1 := sum_map_count_sub_le s c
  have h2 := sq_count_map_two_mul_le s c
  have h3 : count c (s.map (2 * ·)) ≤ card s := (count_le_card _ _).trans (card_map _ _).le
  have h4 : 0 < card s := card_pos.mpr hs
  have h5 := Nat.two_mul_choose_two (card s + 1)
  rw [card_gspAdjointWeights]
  set N := card s
  set m := count c (s.map (2 * ·))
  -- `m = N` would force `∑_q m_q² ≥ N²`, against `2 ∑_q m_q² ≤ N²`.
  have hm : m < N := by
    by_contra hmN
    have : m = N := by omega
    rw [this] at h2
    nlinarith
  rw [Nat.add_sub_cancel] at h5
  have : 2 * (N / 2) + 1 ≥ N := by omega
  nlinarith

/-- For the orthogonal similitude group `GO(V)` of a pairing into a line of weight `c`, when
`c / 2` is a weight of `V`: if `2 ∑_q m_q² ≤ N²` then `2 h^0 < dim GO(V) + rank GO(V)`, where
`dim GO(V) = N(N - 1)/2 + 1` and `rank GO(V) = ⌊N/2⌋ + 1`. Without a middle weight this can fail:
for weights `0, 1` and `c = 1`, `GO(V) = GO₂` has `2 h^0 = 4 = dim + rank`. -/
theorem two_mul_count_zero_goAdjointWeights_lt {c : ℤ} (hc : c ∈ s.map (2 * ·))
    (h : 2 * (s.map fun a => count a s).sum ≤ card s ^ 2) :
    2 * count 0 (s.goAdjointWeights c) < card (s.goAdjointWeights c) + (card s / 2 + 1) := by
  have h0 := two_mul_count_zero_goAdjointWeights_add s c
  have h1 := sum_map_count_sub_le s c
  have hm : 0 < count c (s.map (2 * ·)) := count_pos.mpr hc
  have h5 := Nat.two_mul_choose_two (card s)
  rw [card_goAdjointWeights]
  set N := card s
  have : 2 * (N / 2) + 1 ≥ N := by omega
  rcases N with _ | N
  · simp at h0 h1 h
    omega
  · rw [Nat.add_sub_cancel] at h5
    nlinarith

/-! ### Symmetry under negation -/

/-- The weights of `End(V)` are symmetric under negation. -/
@[simp]
theorem map_neg_endWeights : s.endWeights.map Neg.neg = s.endWeights := by
  have h := congrArg (map fun p : ℤ × ℤ => p.1 - p.2) (map_swap_product s s)
  rw [map_map] at h
  rw [endWeights, map_map, ← h]
  exact map_congr rfl fun p _ => by simp

/-- The weights of `Λ²(V)` for the reflected weights `c - a` are `2 c` minus those of `Λ²(V)`. -/
theorem exteriorSquareWeights_map_sub (c : ℤ) :
    (s.map (c - ·)).exteriorSquareWeights = s.exteriorSquareWeights.map (2 * c - ·) := by
  rw [exteriorSquareWeights, powersetCard_map, map_map, exteriorSquareWeights, map_map]
  refine map_congr rfl fun u hu => ?_
  obtain ⟨a, b, rfl⟩ := card_eq_two.mp (mem_powersetCard.mp hu).2
  simp only [Function.comp_apply, insert_eq_cons, map_cons, map_singleton, sum_cons,
    sum_singleton]
  ring

/-- The weights of `Sym²(V)` for the reflected weights `c - a` are `2 c` minus those of
`Sym²(V)`. -/
theorem symmetricSquareWeights_map_sub (c : ℤ) :
    (s.map (c - ·)).symmetricSquareWeights = s.symmetricSquareWeights.map (2 * c - ·) := by
  rw [symmetricSquareWeights_eq_exteriorSquareWeights_add,
    symmetricSquareWeights_eq_exteriorSquareWeights_add, exteriorSquareWeights_map_sub, map_add,
    map_map, map_map]
  congr 1
  exact map_congr rfl fun a _ => by simp only [Function.comp_apply]; ring

/-- If the weights of `V` are symmetric about `c / 2`, the weights of the Lie algebra of
`GSp(V)` are symmetric under negation. -/
theorem map_neg_gspAdjointWeights {c : ℤ} (hs : s.map (c - ·) = s) :
    (s.gspAdjointWeights c).map Neg.neg = s.gspAdjointWeights c := by
  conv_rhs => rw [gspAdjointWeights, ← hs, symmetricSquareWeights_map_sub]
  simp only [gspAdjointWeights, map_cons, map_map, Function.comp_def, neg_zero]
  congr 2
  funext a
  ring

/-- If the weights of `V` are symmetric about `c / 2`, the weights of the Lie algebra of
`GO(V)` are symmetric under negation. -/
theorem map_neg_goAdjointWeights {c : ℤ} (hs : s.map (c - ·) = s) :
    (s.goAdjointWeights c).map Neg.neg = s.goAdjointWeights c := by
  conv_rhs => rw [goAdjointWeights, ← hs, exteriorSquareWeights_map_sub]
  simp only [goAdjointWeights, map_cons, map_map, Function.comp_def, neg_zero]
  congr 2
  funext a
  ring

end Multiset
