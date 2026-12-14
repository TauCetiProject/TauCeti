/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Nat.Factorial.DoubleFactorial
public import Mathlib.NumberTheory.DirichletCharacter.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.Nat.ModEq
import Mathlib.GroupTheory.OrderOfElement
import TauCeti.NumberTheory.DirichletCharacter.IntervalSum
import TauCeti.NumberTheory.MulChar.Basic
import TauCeti.NumberTheory.MulChar.WeilBound

/-!
# Burgess's moment bound for character sums

Let `p` be a prime, `χ ≠ 1` a complex Dirichlet character modulo `p` of order `d ≥ 2`, and `r ≥ 1`
an integer. Burgess's moment bound controls the `2r`-th moment of shifted short character sums:

`∑ x : ZMod p, ‖∑ b ∈ Icc 1 ⌊B⌋₊, χ (x + b)‖ ^ (2 * r) ≤`
`  (2 * r - 1)‼ * B ^ r * p + (2 * r - 1) * B ^ (2 * r) * √p`

for every real `B ≥ 0` (Treviño 2015, Theorem A, without the superfluous hypothesis `r ≤ 9 B`;
Booker 2006 for quadratic `χ`), together with its shifted integer form over `Finset.range h`.

Expanding the `2r`-th power over pairs of `r`-tuples `(a, b) ∈ (Fin H)^r × (Fin H)^r` (after
reducing the length modulo `p` via periodicity of nonprincipal character sums), each tuple yields
the character sum `∑_{x : ZMod p} χ (f (x))` for
`f(X) = (∏ i, (X + a i)) * (∏ i, (X + b i) ^ (d - 1))`. Since `H < p`, distinct entries give
distinct roots in `ZMod p`, so `f` is a constant times a `d`-th power if and only if `(a, b)` is
`d`-degenerate: every value `v` appears in `a` and `b` with counts congruent modulo `d`.

The non-degenerate tuples are bounded by `(2r - 1) √p` each via Weil's bound
(`MulChar.norm_sum_apply_eval_le`), while the `d`-degenerate tuples number at most
`(2r - 1)‼ * H ^ r` for every `d ≠ 1`:

* for `d = 0` or `r < d`, every `d`-degenerate tuple is a rearrangement, covered by
  `(Fin r → Fin H) × Equiv.Perm (Fin r)` (`≤ r! H^r ≤ (2r - 1)‼ H^r`);
* for even `d`, every value occurs an even number of times in total, bounded by induction on `r`
  pairing index `0` with another index of the same value (`≤ (2r - 1)‼ H^r`);
* for `d = 3` and `r ∈ {3, 4}`, non-rearrangement tuples are covered by explicit small families;
* for odd `d ≥ 3` and `r ≥ 5`, discrete averaging over `M = r + 1` shifts of `(dM)`-th roots of
  unity and finite Jensen's inequality bound the count by `(3 / 2)^r r! H^r ≤ (2r - 1)‼ H^r`.

## Main results

* `TauCeti.card_degenerateTuples_le`: for `d ≠ 1`, the number of `d`-degenerate pairs of `r`-tuples
  in `Fin H` is at most `(2 * r - 1)‼ * H ^ r`.
* `DirichletCharacter.burgess_moment_bound_range`: shifted integer form of Burgess's `2r`-th
  moment bound over `Finset.range h`.
* `DirichletCharacter.burgess_moment_bound`: Burgess's `2r`-th moment bound over `Icc 1 ⌊B⌋₊` for
  real `B ≥ 0`.

## References

* D. A. Burgess, *On character sums and L-series*, Proc. London Math. Soc. (3) 12 (1962), 193–206.
* E. Treviño, *The Burgess inequality and the least k-th power non-residue*, Int. J. Number Theory
  11 (2015), Theorem A.
* E. Treviño, *The least k-th power non-residue*, J. Number Theory 149 (2015), Theorem 1.2.
-/

public section

open Complex Finset Polynomial Real
open scoped Nat Polynomial

namespace TauCeti

/-! ### Degenerate-tuple combinatorics -/

/-- `r! ≤ (2 * r - 1)‼` for every natural number `r`. -/
private theorem factorial_le_doubleFactorial_two_mul_sub_one (r : ℕ) : r ! ≤ (2 * r - 1)‼ := by
  induction r with
  | zero => simp
  | succ n ih =>
    rw [Nat.factorial_succ, show 2 * (n + 1) - 1 = 2 * n + 1 by omega, Nat.doubleFactorial_add_one]
    rcases n with _ | m
    · simp
    · rw [show 2 * (m + 1) - 1 = 2 * m + 1 by omega] at ih
      exact Nat.mul_le_mul (by omega) ih

/-- The number of pairs of `r`-tuples in `Fin H` that are rearrangements of each other is at most
`r! * H ^ r`, because every such pair has the form `(a, a ∘ σ)` for `σ : Equiv.Perm (Fin r)`. -/
private theorem card_rearrangementTuples_le (H r : ℕ) :
    #{p : (Fin r → Fin H) × (Fin r → Fin H) |
        ∀ v : Fin H, #{i : Fin r | p.fst i = v} = #{i : Fin r | p.snd i = v}} ≤ r ! * H ^ r := by
  classical
  let Φ : (Fin r → Fin H) × Equiv.Perm (Fin r) → (Fin r → Fin H) × (Fin r → Fin H) :=
    fun ⟨a, σ⟩ ↦ (a, a ∘ σ)
  have hsub : (univ.filter fun p : (Fin r → Fin H) × (Fin r → Fin H) ↦
      ∀ v : Fin H, #{i : Fin r | p.fst i = v} = #{i : Fin r | p.snd i = v}) ⊆ univ.image Φ := by
    intro p hp
    have hcnt := (mem_filter.mp hp).right
    have hfib (v : Fin H) :
        Fintype.card {i : Fin r // p.fst i = v} = Fintype.card {i : Fin r // p.snd i = v} := by
      simpa only [Fintype.card_subtype] using hcnt v
    let e (v : Fin H) : {i : Fin r // p.fst i = v} ≃ {i : Fin r // p.snd i = v} :=
      Fintype.equivOfCardEq (hfib v)
    let σ : Equiv.Perm (Fin r) :=
      (Equiv.sigmaFiberEquiv p.snd).symm.trans
        ((Equiv.sigmaCongrRight fun v ↦ (e v).symm).trans (Equiv.sigmaFiberEquiv p.fst))
    refine mem_image.mpr ⟨(p.fst, σ), mem_univ _, Prod.ext rfl (funext fun i ↦ ?_)⟩
    change p.fst ((e (p.snd i)).symm ⟨i, rfl⟩).val = p.snd i
    exact ((e (p.snd i)).symm ⟨i, rfl⟩).property
  calc #{p : (Fin r → Fin H) × (Fin r → Fin H) |
          ∀ v : Fin H, #{i : Fin r | p.fst i = v} = #{i : Fin r | p.snd i = v}}
      ≤ #(univ.image Φ) := card_le_card hsub
    _ ≤ #(univ : Finset ((Fin r → Fin H) × Equiv.Perm (Fin r))) := card_image_le
    _ = r ! * H ^ r := by simp [Fintype.card_perm, mul_comm]

/-- Removing index `0` and index `j.succ` (both carrying value `v`) from `c : Fin (m + 2) → Fin H`
decreases the multiplicity of `v` by `2` and leaves all other multiplicities unchanged. -/
private theorem even_card_removeNth_tail {H m : ℕ} (c : Fin (m + 2) → Fin H)
    (heven : ∀ w : Fin H, Even #{i : Fin (m + 2) | c i = w}) {j : Fin (m + 1)}
    (hj : Fin.tail c j = c 0) (w : Fin H) :
    Even #{k : Fin m | j.removeNth (Fin.tail c) k = w} := by
  classical
  have h1 : #{i : Fin (m + 2) | c i = w} =
      (if c 0 = w then 1 else 0) + #{i : Fin (m + 1) | Fin.tail c i = w} := by
    rw [card_filter, card_filter, Fin.sum_univ_succ]
    rfl
  have h2 : #{i : Fin (m + 1) | Fin.tail c i = w} =
      (if Fin.tail c j = w then 1 else 0) +
        #{k : Fin m | j.removeNth (Fin.tail c) k = w} := by
    rw [card_filter, card_filter, Fin.sum_univ_succAbove _ j]
    rfl
  have htot := heven w
  rw [h1, h2, hj] at htot
  rw [Nat.even_iff] at htot ⊢
  split_ifs at htot <;> omega

/-- The number of `2r`-tuples in `Fin H` in which every value appears an even number of times is
at most `(2 * r - 1)‼ * H ^ r`. -/
private theorem card_evenCountTuples_le (H r : ℕ) :
    #{c : Fin (2 * r) → Fin H | ∀ v : Fin H, Even #{i : Fin (2 * r) | c i = v}} ≤
      (2 * r - 1)‼ * H ^ r := by
  classical
  induction r with
  | zero => simp
  | succ r ih =>
    let E (m : ℕ) : Finset (Fin (2 * m) → Fin H) :=
      univ.filter fun c ↦ ∀ v : Fin H, Even #{i : Fin (2 * m) | c i = v}
    change #(E (r + 1)) ≤ (2 * (r + 1) - 1)‼ * H ^ (r + 1)
    let Φ : Fin (2 * r + 1) × Fin H × (Fin (2 * r) → Fin H) → Fin (2 * (r + 1)) → Fin H :=
      fun ⟨j, v, c'⟩ ↦ Fin.cons v (j.insertNth v c')
    have hsub : E (r + 1) ⊆
        ((univ : Finset (Fin (2 * r + 1))) ×ˢ ((univ : Finset (Fin H)) ×ˢ E r)).image Φ := by
      intro c hc
      have heven := (mem_filter.mp hc).right
      have h0even := heven (c 0)
      have htail_pos : 0 < #{i : Fin (2 * r + 1) | Fin.tail c i = c 0} := by
        have h1 : #{i : Fin (2 * (r + 1)) | c i = c 0} =
            1 + #{i : Fin (2 * r + 1) | Fin.tail c i = c 0} := by
          rw [card_filter, card_filter]
          exact (Fin.sum_univ_succ
            (fun i : Fin ((2 * r + 1) + 1) ↦ if c i = c 0 then 1 else 0)).trans
            (by simp only [ite_true]; rfl)
        rw [h1, Nat.even_iff] at h0even
        omega
      obtain ⟨j, hj⟩ := card_pos.mp htail_pos
      have hjEq : Fin.tail c j = c 0 := (mem_filter.mp hj).right
      let c' : Fin (2 * r) → Fin H := j.removeNth (Fin.tail c)
      refine mem_image.mpr ⟨(j, c 0, c'), mem_product.mpr ⟨mem_univ _,
        mem_product.mpr ⟨mem_univ _, mem_filter.mpr ⟨mem_univ _,
          even_card_removeNth_tail c heven hjEq⟩⟩⟩, ?_⟩
      have htail : j.insertNth (c 0) c' = Fin.tail c := by
        rw [← hjEq]
        exact Fin.insertNth_self_removeNth j (Fin.tail c)
      simp only [Φ, htail, Fin.cons_self_tail]
    have hle : #(E (r + 1)) ≤ (2 * r + 1) * H * #(E r) := by
      calc #(E (r + 1)) ≤ #(((univ : Finset (Fin (2 * r + 1))) ×ˢ
            ((univ : Finset (Fin H)) ×ˢ E r)).image Φ) := card_le_card hsub
        _ ≤ #((univ : Finset (Fin (2 * r + 1))) ×ˢ ((univ : Finset (Fin H)) ×ˢ E r)) :=
            card_image_le
        _ = (2 * r + 1) * H * #(E r) := by simp [mul_assoc]
    have hstep : (2 * (r + 1) - 1)‼ = (2 * r + 1) * (2 * r - 1)‼ := by
      rw [show 2 * (r + 1) - 1 = 2 * r + 1 by omega, Nat.doubleFactorial_add_one]
    rw [hstep, pow_succ]
    calc #(E (r + 1)) ≤ (2 * r + 1) * H * #(E r) := hle
      _ ≤ (2 * r + 1) * H * ((2 * r - 1)‼ * H ^ r) := Nat.mul_le_mul_left _ ih
      _ = (2 * r + 1) * (2 * r - 1)‼ * (H ^ r * H) := by ring

/-- For even `d`, every `d`-degenerate pair of `r`-tuples in `Fin H` maps injectively into the
even-multiplicity `2r`-tuples, so there are at most `(2 * r - 1)‼ * H ^ r` of them. -/
private theorem card_degenerateTuples_le_of_even {H r d : ℕ} (heven : Even d) :
    #{p : (Fin r → Fin H) × (Fin r → Fin H) |
        ∀ v : Fin H, #{i : Fin r | p.fst i = v} ≡ #{i : Fin r | p.snd i = v} [MOD d]} ≤
      (2 * r - 1)‼ * H ^ r := by
  classical
  have h2dvd : 2 ∣ d := even_iff_two_dvd.mp heven
  let e : Fin (2 * r) ≃ Fin r ⊕ Fin r := (finCongr (two_mul r)).trans finSumFinEquiv.symm
  let Φ : (Fin r → Fin H) × (Fin r → Fin H) → (Fin (2 * r) → Fin H) :=
    fun p i ↦ Sum.elim p.fst p.snd (e i)
  have hΦinj : Function.Injective Φ := by
    intro p₁ p₂ hEq
    apply Prod.ext <;> funext i
    · simpa [Φ] using congrFun hEq (e.symm (Sum.inl i))
    · simpa [Φ] using congrFun hEq (e.symm (Sum.inr i))
  refine (Finset.card_le_card_of_injOn Φ (fun p hp ↦ ?_) (fun p₁ _ p₂ _ h ↦ hΦinj h)).trans
    (card_evenCountTuples_le H r)
  refine mem_filter.mpr ⟨mem_univ _, fun v ↦ ?_⟩
  have hcnt : #{i : Fin (2 * r) | Φ p i = v} =
      #{i : Fin r | p.fst i = v} + #{i : Fin r | p.snd i = v} := by
    rw [card_filter, card_filter, card_filter]
    calc ∑ i : Fin (2 * r), (if Φ p i = v then 1 else 0)
        = ∑ s : Fin r ⊕ Fin r, (if Sum.elim p.fst p.snd s = v then 1 else 0) :=
          Fintype.sum_equiv e _ _ fun _ ↦ rfl
      _ = (∑ i : Fin r, if p.fst i = v then 1 else 0) +
            ∑ i : Fin r, if p.snd i = v then 1 else 0 := by
          rw [Fintype.sum_sum_type]
          rfl
  rw [hcnt, Nat.even_iff]
  have hmod2 : #{i : Fin r | p.fst i = v} ≡ #{i : Fin r | p.snd i = v} [MOD 2] :=
    ((mem_filter.mp hp).right v).of_dvd h2dvd
  rw [Nat.ModEq] at hmod2
  omega

/-- For `d = 0` or `r < d`, every `d`-degenerate pair of `r`-tuples is a rearrangement, giving at
most `r! * H ^ r` tuples. -/
private theorem card_degenerateTuples_le_of_eq_zero_or_lt {H r d : ℕ} (hd : d = 0 ∨ r < d) :
    #{p : (Fin r → Fin H) × (Fin r → Fin H) |
        ∀ v : Fin H, #{i : Fin r | p.fst i = v} ≡ #{i : Fin r | p.snd i = v} [MOD d]} ≤
      r ! * H ^ r := by
  classical
  refine (card_le_card (s := univ.filter _) (t := univ.filter _) fun p hp ↦ ?_).trans
    (card_rearrangementTuples_le H r)
  refine mem_filter.mpr ⟨mem_univ _, fun v ↦ ?_⟩
  have hmod := (mem_filter.mp hp).right v
  rcases hd with rfl | hlt
  · simpa [Nat.ModEq] using hmod
  · have h1 : #{i : Fin r | p.fst i = v} < d :=
      lt_of_le_of_lt (by simpa using card_filter_le (univ : Finset (Fin r)) _) hlt
    have h2 : #{i : Fin r | p.snd i = v} < d :=
      lt_of_le_of_lt (by simpa using card_filter_le (univ : Finset (Fin r)) _) hlt
    rw [Nat.ModEq, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hmod
    exact hmod

/-- If `f : Fin n → Fin H` takes value `u` at all `n` positions, then `f` is constant `u`. -/
private theorem eq_const_of_card_filter_eq {H n : ℕ} (f : Fin n → Fin H) (u : Fin H)
    (h : #{i : Fin n | f i = u} = n) : ∀ i : Fin n, f i = u := by
  have heq : ({i : Fin n | f i = u} : Finset (Fin n)) = univ :=
    eq_of_subset_of_card_le (subset_univ _) (by simp [h])
  intro i
  have hmem : i ∈ ({k : Fin n | f k = u} : Finset (Fin n)) := by rw [heq]; exact mem_univ i
  exact (mem_filter.mp hmem).right

/-- If `f : Fin 3 → Fin H` is constant `u` and `3`-degenerate against `g` with `g` avoiding `u`,
then `g` is also constant. -/
private theorem is_const_of_three_degenerate {H : ℕ} (f g : Fin 3 → Fin H) (u : Fin H)
    (hf : ∀ i : Fin 3, f i = u)
    (hmod : ∀ w : Fin H, #{i : Fin 3 | f i = w} ≡ #{i : Fin 3 | g i = w} [MOD 3])
    (hu0 : #{i : Fin 3 | g i = u} = 0) : ∀ i : Fin 3, g i = g 0 := by
  have hne : g 0 ≠ u := fun h ↦ by
    have hmem : (0 : Fin 3) ∈ ({i : Fin 3 | g i = u} : Finset _) := mem_filter.mpr ⟨mem_univ _, h⟩
    simp [card_eq_zero.mp hu0] at hmem
  have hfu : #{i : Fin 3 | f i = g 0} = 0 := by
    rw [card_eq_zero, filter_eq_empty_iff]
    intro i _ hi
    exact hne (hi.symm.trans (hf i))
  have hpos : 0 < #{i : Fin 3 | g i = g 0} :=
    card_pos.mpr ⟨0, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
  have hle : #{i : Fin 3 | g i = g 0} ≤ 3 := by simpa using card_filter_le (univ : Finset (Fin 3)) _
  have hm := hmod (g 0)
  rw [hfu, Nat.ModEq] at hm
  exact eq_const_of_card_filter_eq g (g 0) (by omega)

/-- Non-rearrangement `3`-degenerate pairs of `3`-tuples in `Fin H` are pairs of constant tuples,
giving at most `15 * H ^ 3` total `3`-degenerate pairs. -/
private theorem card_degenerateTuples_three_three_le (H : ℕ) :
    #{p : (Fin 3 → Fin H) × (Fin 3 → Fin H) |
        ∀ v : Fin H, #{i : Fin 3 | p.fst i = v} ≡ #{i : Fin 3 | p.snd i = v} [MOD 3]} ≤
      (2 * 3 - 1)‼ * H ^ 3 := by
  classical
  let D := (univ : Finset ((Fin 3 → Fin H) × (Fin 3 → Fin H))).filter
    fun p ↦ ∀ v : Fin H, #{i : Fin 3 | p.fst i = v} ≡ #{i : Fin 3 | p.snd i = v} [MOD 3]
  let R := D.filter fun p ↦ ∀ v : Fin H, #{i : Fin 3 | p.fst i = v} = #{i : Fin 3 | p.snd i = v}
  let N := D.filter fun p ↦ ¬∀ v : Fin H, #{i : Fin 3 | p.fst i = v} = #{i : Fin 3 | p.snd i = v}
  have hsplit : #D = #R + #N := (card_filter_add_card_filter_not _).symm
  have hR : #R ≤ 3 ! * H ^ 3 :=
    (card_le_card fun p hp ↦ mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hp).right⟩).trans
      (card_rearrangementTuples_le H 3)
  let decode : Fin H × Fin H → (Fin 3 → Fin H) × (Fin 3 → Fin H) :=
    fun ⟨v, w⟩ ↦ (fun _ ↦ v, fun _ ↦ w)
  have hNsub : N ⊆ univ.image decode := by
    intro p hp
    have hD := (mem_filter.mp (mem_filter.mp hp).left).right
    have hnr := (mem_filter.mp hp).right
    push Not at hnr
    obtain ⟨v, hv⟩ := hnr
    have h1 : #{i : Fin 3 | p.fst i = v} ≤ 3 :=
      (card_filter_le (univ : Finset (Fin 3)) _).trans_eq (by simp)
    have h2 : #{i : Fin 3 | p.snd i = v} ≤ 3 :=
      (card_filter_le (univ : Finset (Fin 3)) _).trans_eq (by simp)
    have hvmod := hD v
    rw [Nat.ModEq] at hvmod
    refine mem_image.mpr ⟨(p.fst 0, p.snd 0), mem_univ _, ?_⟩
    rcases (by omega : (#{i : Fin 3 | p.fst i = v} = 3 ∧ #{i : Fin 3 | p.snd i = v} = 0) ∨
        (#{i : Fin 3 | p.fst i = v} = 0 ∧ #{i : Fin 3 | p.snd i = v} = 3)) with
        ⟨h13, h20⟩ | ⟨h10, h23⟩
    · have hf := eq_const_of_card_filter_eq p.fst v h13
      have hg := is_const_of_three_degenerate p.fst p.snd v hf hD h20
      exact Prod.ext (funext fun i ↦ (hf 0).trans (hf i).symm) (funext fun i ↦ (hg i).symm)
    · have hg := eq_const_of_card_filter_eq p.snd v h23
      have hf := is_const_of_three_degenerate p.snd p.fst v hg (fun w ↦ (hD w).symm) h10
      exact Prod.ext (funext fun i ↦ (hf i).symm) (funext fun i ↦ (hg 0).trans (hg i).symm)
  have hN : #N ≤ H ^ 2 :=
    (card_le_card hNsub).trans (card_image_le.trans (by simp [sq]))
  change #D ≤ (2 * 3 - 1)‼ * H ^ 3
  rw [hsplit]
  rcases eq_or_ne H 0 with rfl | hH
  · simp only [zero_pow (by decide : 3 ≠ 0), zero_pow (by decide : 2 ≠ 0), mul_zero] at hR hN ⊢
    omega
  · have hH2 : H ^ 2 ≤ H ^ 3 := Nat.pow_le_pow_right (Nat.pos_of_ne_zero hH) (by omega)
    have hdf : (2 * 3 - 1)‼ = 15 := by decide
    have hf3 : 3 ! = 6 := by decide
    rw [hdf]; rw [hf3] at hR; omega

/-- A `4`-tuple taking value `v₀` at least `3` times agrees with `v₀` off some single index `i₀`. -/
private theorem exists_eq_const_off_one_of_three_le {H : ℕ} (f : Fin 4 → Fin H) {v₀ : Fin H}
    (hf3 : 3 ≤ #{i : Fin 4 | f i = v₀}) : ∃ i₀ : Fin 4, ∀ i : Fin 4, i ≠ i₀ → f i = v₀ := by
  classical
  have hle : #{i : Fin 4 | f i = v₀} ≤ 4 := by
    simpa using card_filter_le (univ : Finset (Fin 4)) (fun i ↦ f i = v₀)
  by_cases h4 : #{i : Fin 4 | f i = v₀} = 4
  · exact ⟨0, fun i _ ↦ eq_const_of_card_filter_eq f v₀ h4 i⟩
  · have hne1 : #{i : Fin 4 | f i ≠ v₀} = 1 := by
      have htot := card_filter_add_card_filter_not (s := (univ : Finset (Fin 4)))
        (fun i ↦ f i = v₀)
      simp only [ne_eq, card_univ, Fintype.card_fin] at htot ⊢
      omega
    obtain ⟨i₀, hi₀⟩ := card_eq_one.mp hne1
    refine ⟨i₀, fun i hi ↦ by_contra fun hfv ↦ hi ?_⟩
    have : i ∈ ({k : Fin 4 | f k ≠ v₀} : Finset (Fin 4)) := mem_filter.mpr ⟨mem_univ _, hfv⟩
    rwa [hi₀, mem_singleton] at this

/-- For `g : Fin 4 → Fin H` with `g j₀ = u`, `#{g = u} = 1`, and `#{g = w} = 3` for some `w ≠ u`,
every index `j ≠ j₀` satisfies `g j = w`. -/
private theorem eq_val_off_unique_of_card_three {H : ℕ} (g : Fin 4 → Fin H) {j₀ : Fin 4}
    {u w : Fin H} (hgj₀ : g j₀ = u) (hwu : w ≠ u) (hgw3 : #{j : Fin 4 | g j = w} = 3)
    (j : Fin 4) (hj : j ≠ j₀) : g j = w := by
  classical
  have hne1 : #{j : Fin 4 | g j ≠ w} = 1 := by
    have htot := card_filter_add_card_filter_not (s := (univ : Finset (Fin 4))) (fun j ↦ g j = w)
    simp only [ne_eq, card_univ, Fintype.card_fin] at htot ⊢
    omega
  have heq1 : ({j : Fin 4 | g j ≠ w} : Finset (Fin 4)) = {j₀} :=
    (eq_of_subset_of_card_le (singleton_subset_iff.mpr
      (mem_filter.mpr ⟨mem_univ _, hgj₀ ▸ hwu.symm⟩)) (by simp [hne1])).symm
  by_contra hne'
  have : j ∈ ({k : Fin 4 | g k ≠ w} : Finset (Fin 4)) := mem_filter.mpr ⟨mem_univ _, hne'⟩
  rw [heq1, mem_singleton] at this
  exact hj this

/-- Helper for `exists_almost_const_of_four_three`: when `g j₀ = u` has multiplicity `1` in `g`,
some value `w ≠ u` occurs `3` times in `g`. -/
private theorem exists_val_card_three_of_card_one {H : ℕ} (f g : Fin 4 → Fin H) {i₀ j₀ : Fin 4}
    {v₀ u : Fin H} (hfeq : f = fun i ↦ if i = i₀ then u else v₀)
    (hmod : ∀ x : Fin H, #{i : Fin 4 | f i = x} ≡ #{i : Fin 4 | g i = x} [MOD 3])
    (hf3 : 3 ≤ #{i : Fin 4 | f i = v₀}) (hne : #{i : Fin 4 | f i = v₀} ≠ #{i : Fin 4 | g i = v₀})
    (hgj₀ : g j₀ = u) (hgu1 : #{j : Fin 4 | g j = u} = 1) :
    ∃ w : Fin H, w ≠ u ∧ #{j : Fin 4 | g j = w} = 3 := by
  classical
  let k₀ : Fin 4 := if j₀ = 0 then 1 else 0
  have hk₀ne : k₀ ≠ j₀ := by simp only [k₀]; fin_cases j₀ <;> decide
  set w := g k₀
  have hwu : w ≠ u := fun h ↦ by
    have hsub : ({j₀, k₀} : Finset (Fin 4)) ⊆ ({j : Fin 4 | g j = u} : Finset (Fin 4)) := by
      intro k hk; simp only [mem_insert, mem_singleton] at hk
      rcases hk with rfl | rfl <;> exact mem_filter.mpr ⟨mem_univ _, by assumption⟩
    have h2 := card_le_card hsub; rw [card_pair hk₀ne.symm, hgu1] at h2; omega
  have hwv : w ≠ v₀ := by
    rintro rfl
    have hle1 : #{i : Fin 4 | f i = w} ≤ 4 :=
      (card_filter_le (univ : Finset (Fin 4)) _).trans_eq (by simp)
    have hfi0 : f i₀ = u := by rw [hfeq]; simp
    have hne4 : #{i : Fin 4 | f i = w} ≠ 4 := fun h4 ↦
      hwu ((eq_const_of_card_filter_eq f w h4 i₀).symm.trans hfi0)
    have hgw_mod := hmod w; rw [Nat.ModEq] at hgw_mod
    have hgw_pos : 0 < #{j : Fin 4 | g j = w} := card_pos.mpr ⟨k₀, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
    have hgw_le : #{j : Fin 4 | g j = w} ≤ 4 :=
      (card_filter_le (univ : Finset (Fin 4)) _).trans_eq (by simp)
    omega
  have hfw0 : #{i : Fin 4 | f i = w} = 0 := by
    rw [card_eq_zero, filter_eq_empty_iff]
    intro i _ hi; rw [hfeq] at hi; dsimp only at hi
    split_ifs at hi <;> [exact hwu hi.symm; exact hwv hi.symm]
  refine ⟨w, hwu, ?_⟩
  have hgw_mod := hmod w; rw [hfw0, Nat.ModEq] at hgw_mod
  have hgw_pos : 0 < #{j : Fin 4 | g j = w} := card_pos.mpr ⟨k₀, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
  have hgw_lt4 : #{j : Fin 4 | g j = w} < 4 := by
    have hsub : ({j : Fin 4 | g j = w} : Finset (Fin 4)) ⊂ univ :=
      ssubset_iff_of_subset (subset_univ _) |>.mpr ⟨j₀, mem_univ _, by simp [hgj₀, hwu.symm]⟩
    simpa using card_lt_card hsub
  omega

/-- If `f, g : Fin 4 → Fin H` are `3`-degenerate and some `v₀` satisfies `#{f = v₀} ≥ 3` and
`#{f = v₀} ≠ #{g = v₀}`, then `f` and `g` each take a constant value off a single position where
both agree. -/
private theorem exists_almost_const_of_four_three {H : ℕ} (f g : Fin 4 → Fin H)
    (hmod : ∀ x : Fin H, #{i : Fin 4 | f i = x} ≡ #{i : Fin 4 | g i = x} [MOD 3])
    {v₀ : Fin H} (hf3 : 3 ≤ #{i : Fin 4 | f i = v₀})
    (hne : #{i : Fin 4 | f i = v₀} ≠ #{i : Fin 4 | g i = v₀}) :
    ∃ i₀ j₀ : Fin 4, ∃ v w u : Fin H,
      f = (fun i ↦ if i = i₀ then u else v) ∧ g = (fun j ↦ if j = j₀ then u else w) := by
  classical
  obtain ⟨i₀, hi₀⟩ := exists_eq_const_off_one_of_three_le f hf3
  set u := f i₀
  have hfeq : f = fun i ↦ if i = i₀ then u else v₀ :=
    funext fun i ↦ by split_ifs with h <;> [exact h ▸ rfl; exact hi₀ i h]
  have hgu_mod : #{j : Fin 4 | g j = u} % 3 = 1 := by
    have hmodu := hmod u; rw [Nat.ModEq] at hmodu
    by_cases huv : u = v₀
    · have hf4 : #{i : Fin 4 | f i = u} = 4 := by
        rw [show ({i : Fin 4 | f i = u} : Finset _) = univ from by ext i; simp [hfeq, huv]]; simp
      omega
    · have hf1 : #{i : Fin 4 | f i = u} = 1 := by
        rw [show ({i : Fin 4 | f i = u} : Finset _) = {i₀} from by
          ext i; simp [hfeq, Ne.symm huv]]; simp
      omega
  obtain ⟨j₀, hj₀⟩ := card_pos.mp (by omega : 0 < #{j : Fin 4 | g j = u})
  have hgj₀ : g j₀ = u := (mem_filter.mp hj₀).right
  by_cases hg4 : #{j : Fin 4 | g j = u} = 4
  · exact ⟨i₀, j₀, v₀, u, u, hfeq, funext fun j ↦ by simp [eq_const_of_card_filter_eq g u hg4 j]⟩
  · have hgu1 : #{j : Fin 4 | g j = u} = 1 := by
      have hle : #{j : Fin 4 | g j = u} ≤ 4 :=
        (card_filter_le (univ : Finset (Fin 4)) _).trans_eq (by simp)
      omega
    obtain ⟨w, hwu, hgw3⟩ := exists_val_card_three_of_card_one f g hfeq hmod hf3 hne hgj₀ hgu1
    exact ⟨i₀, j₀, v₀, w, u, hfeq, funext fun j ↦ by
      split_ifs with h <;>
        [exact h ▸ hgj₀; exact eq_val_off_unique_of_card_three g hgj₀ hwu hgw3 j h]⟩

/-- Every non-rearrangement `3`-degenerate pair of `4`-tuples in `Fin H` lies in the image of
`Fin 4 × Fin 4 × Fin H × Fin H × Fin H`, giving at most `105 * H ^ 4` total `3`-degenerate
`4`-tuples. -/
private theorem card_degenerateTuples_four_three_le (H : ℕ) :
    #{p : (Fin 4 → Fin H) × (Fin 4 → Fin H) |
        ∀ v : Fin H, #{i : Fin 4 | p.fst i = v} ≡ #{i : Fin 4 | p.snd i = v} [MOD 3]} ≤
      (2 * 4 - 1)‼ * H ^ 4 := by
  classical
  let D := (univ : Finset ((Fin 4 → Fin H) × (Fin 4 → Fin H))).filter
    fun p ↦ ∀ v : Fin H, #{i : Fin 4 | p.fst i = v} ≡ #{i : Fin 4 | p.snd i = v} [MOD 3]
  let R := D.filter fun p ↦ ∀ v : Fin H, #{i : Fin 4 | p.fst i = v} = #{i : Fin 4 | p.snd i = v}
  let N := D.filter fun p ↦ ¬∀ v : Fin H, #{i : Fin 4 | p.fst i = v} = #{i : Fin 4 | p.snd i = v}
  have hsplit : #D = #R + #N := (card_filter_add_card_filter_not _).symm
  have hR : #R ≤ 4 ! * H ^ 4 :=
    (card_le_card fun p hp ↦ mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hp).right⟩).trans
      (card_rearrangementTuples_le H 4)
  let decode : Fin 4 × Fin 4 × Fin H × Fin H × Fin H → (Fin 4 → Fin H) × (Fin 4 → Fin H) :=
    fun ⟨i₀, j₀, v, w, u⟩ ↦
      (fun i ↦ if i = i₀ then u else v, fun j ↦ if j = j₀ then u else w)
  have hNsub : N ⊆ univ.image decode := by
    intro p hp
    have hD := (mem_filter.mp (mem_filter.mp hp).left).right
    have hnr := (mem_filter.mp hp).right
    push Not at hnr
    obtain ⟨v₀, hv₀⟩ := hnr
    have h1 : #{i : Fin 4 | p.fst i = v₀} ≤ 4 :=
      (card_filter_le (univ : Finset (Fin 4)) _).trans_eq (by simp)
    have h2 : #{i : Fin 4 | p.snd i = v₀} ≤ 4 :=
      (card_filter_le (univ : Finset (Fin 4)) _).trans_eq (by simp)
    have hmod := hD v₀; rw [Nat.ModEq] at hmod
    rcases (by omega : 3 ≤ #{i : Fin 4 | p.fst i = v₀} ∨ 3 ≤ #{i : Fin 4 | p.snd i = v₀}) with
        hf3 | hg3
    · obtain ⟨i₀, j₀, v, w, u, h1, h2⟩ := exists_almost_const_of_four_three p.fst p.snd hD hf3 hv₀
      exact mem_image.mpr ⟨(i₀, j₀, v, w, u), mem_univ _, Prod.ext h1.symm h2.symm⟩
    · obtain ⟨j₀, i₀, w, v, u, h2, h1⟩ :=
        exists_almost_const_of_four_three p.snd p.fst (fun x ↦ (hD x).symm) hg3 hv₀.symm
      exact mem_image.mpr ⟨(i₀, j₀, v, w, u), mem_univ _, Prod.ext h1.symm h2.symm⟩
  have hN : #N ≤ 16 * H ^ 3 :=
    (card_le_card hNsub).trans (card_image_le.trans (by
      simp only [card_univ, Fintype.card_prod, Fintype.card_fin]
      ring_nf; exact le_rfl))
  change #D ≤ (2 * 4 - 1)‼ * H ^ 4
  rw [hsplit]
  rcases eq_or_ne H 0 with rfl | hH
  · simp only [zero_pow (by decide : 4 ≠ 0), zero_pow (by decide : 3 ≠ 0), mul_zero] at hR hN ⊢
    omega
  · have hH3 : H ^ 3 ≤ H ^ 4 := Nat.pow_le_pow_right (Nat.pos_of_ne_zero hH) (by omega)
    have hdf : (2 * 4 - 1)‼ = 105 := by decide
    have hf4 : 4 ! = 24 := by decide
    rw [hdf]; rw [hf4] at hR; omega

/-! ### Discrete root-of-unity Jensen bound for odd `d ≥ 3` and `r ≥ 5` -/

/-- The `n`-th root of unity `e(k / n) = exp(2πi k / n)`. -/
private noncomputable def rootUnity (n : ℕ) (k : ℤ) : ℂ :=
  Complex.exp (2 * π * I * k / n)

private theorem rootUnity_add (n : ℕ) (a b : ℤ) :
    rootUnity n (a + b) = rootUnity n a * rootUnity n b := by
  simp only [rootUnity, Int.cast_add, mul_add, add_div, Complex.exp_add]

private theorem rootUnity_mul_nat (n : ℕ) (k : ℤ) (m : ℕ) :
    rootUnity n (m * k) = rootUnity n k ^ m := by
  simp only [rootUnity, Int.cast_mul, Int.cast_natCast, ← Complex.exp_natCast_mul]; congr 1; ring

private theorem star_rootUnity (n : ℕ) (k : ℤ) : star (rootUnity n k) = rootUnity n (-k) := by
  simp only [rootUnity, Complex.star_def, ← Complex.exp_conj]; congr 1
  simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, map_intCast,
    map_natCast, Int.cast_neg]; ring

private theorem rootUnity_eq_one_iff {n : ℕ} (hn : 0 < n) (k : ℤ) :
    rootUnity n k = 1 ↔ (n : ℤ) ∣ k := by
  rw [rootUnity, Complex.exp_eq_one_iff]
  have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  constructor
  · rintro ⟨m, hm⟩
    have hpi : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
    rw [div_eq_iff hnC] at hm
    have h1 : (2 * π * I : ℂ) * (k : ℂ) = (2 * π * I : ℂ) * ((m : ℂ) * (n : ℂ)) := by
      linear_combination hm
    have h2 : (k : ℂ) = ((n * m : ℤ) : ℂ) := by
      push_cast; linear_combination mul_left_cancel₀ hpi h1
    exact ⟨m, by exact_mod_cast h2⟩
  · rintro ⟨m, rfl⟩
    exact ⟨m, by push_cast; field_simp [hnC]⟩

/-- Orthogonality of `n`-th roots of unity: `∑_{k : Fin n} e(k(a - b)/n)` is `n` if
`a ≡ b [MOD n]` and `0` otherwise. -/
private theorem sum_rootUnity_sub {n : ℕ} (hn : 0 < n) (a b : ℕ) :
    ∑ k : Fin n, rootUnity n ((k.val : ℤ) * ((a : ℤ) - b)) =
      if a ≡ b [MOD n] then (n : ℂ) else 0 := by
  have hterm (k : Fin n) :
      rootUnity n ((k.val : ℤ) * ((a : ℤ) - b)) = rootUnity n ((a : ℤ) - b) ^ k.val :=
    rootUnity_mul_nat n ((a : ℤ) - b) k.val
  simp_rw [hterm, Fin.sum_univ_eq_sum_range]
  have hdvd : (n : ℤ) ∣ ((a : ℤ) - b) ↔ a ≡ b [MOD n] := by
    rw [← Int.modEq_iff_dvd, Int.modEq_comm, Int.natCast_modEq_iff]
  split_ifs with hmod
  · have h1 : rootUnity n ((a : ℤ) - b) = 1 := (rootUnity_eq_one_iff hn _).mpr (hdvd.mpr hmod)
    simp [h1]
  · have hne : rootUnity n ((a : ℤ) - b) ≠ 1 := by
      rwa [ne_eq, rootUnity_eq_one_iff hn, hdvd]
    have hgeom := mul_geom_sum (rootUnity n ((a : ℤ) - b)) n
    have hpow : rootUnity n ((a : ℤ) - b) ^ n = 1 := by
      rw [← rootUnity_mul_nat, rootUnity_eq_one_iff hn]
      exact dvd_mul_right _ _
    rw [hpow, sub_self] at hgeom
    exact (mul_eq_zero.mp hgeom).resolve_left (sub_ne_zero.mpr hne)

/-- Expanding `‖∑_v e(z v / n)‖ ^ (2 * r)` in `ℂ` as a sum over pairs of `r`-tuples. -/
private theorem norm_sum_rootUnity_pow_eq_sum {n H r : ℕ} (z : Fin H → Fin n) :
    ((‖∑ v : Fin H, rootUnity n (z v).val‖ ^ (2 * r) : ℝ) : ℂ) =
      ∑ p : (Fin r → Fin H) × (Fin r → Fin H),
        ∏ v : Fin H, rootUnity n (((z v).val : ℤ) * ((#{i : Fin r | p.fst i = v} : ℤ) -
          #{i : Fin r | p.snd i = v})) := by
  classical
  have hlhs : ((‖∑ v : Fin H, rootUnity n (z v).val‖ ^ (2 * r) : ℝ) : ℂ) =
      (∑ v : Fin H, rootUnity n (z v).val) ^ r *
        (star (∑ v : Fin H, rootUnity n (z v).val)) ^ r := by
    rw [pow_mul, ← mul_pow, Complex.star_def, Complex.mul_conj']
    push_cast
    rfl
  rw [hlhs, Fintype.sum_pow, star_sum, Fintype.sum_pow, sum_mul_sum, ← Fintype.sum_prod_type']
  refine sum_congr rfl fun p _ ↦ ?_
  have h1 : ∏ i : Fin r, rootUnity n (z (p.fst i)).val =
      ∏ v : Fin H, rootUnity n (((z v).val : ℤ) * #{i : Fin r | p.fst i = v}) := by
    rw [← Finset.prod_fiberwise_of_maps_to (g := p.fst) (t := univ) (fun _ _ ↦ mem_univ _)]
    refine prod_congr rfl fun v _ ↦ ?_
    rw [prod_congr rfl fun i hi ↦ by rw [(mem_filter.mp hi).right], prod_const, ← rootUnity_mul_nat,
      mul_comm]
  have h2 : ∏ i : Fin r, star (rootUnity n (z (p.snd i)).val) =
      ∏ v : Fin H, rootUnity n (-(((z v).val : ℤ) * #{i : Fin r | p.snd i = v})) := by
    rw [← Finset.prod_fiberwise_of_maps_to (g := p.snd) (t := univ) (fun _ _ ↦ mem_univ _)]
    refine prod_congr rfl fun v _ ↦ ?_
    simp_rw [star_rootUnity]
    rw [prod_congr rfl fun i hi ↦ by rw [(mem_filter.mp hi).right], prod_const, ← rootUnity_mul_nat]
    congr 1; ring
  rw [h1, h2, ← prod_mul_distrib]
  refine prod_congr rfl fun v _ ↦ by rw [← rootUnity_add]; congr 1; ring

/-- The `2r`-th moment of the sum of `H` independent `n`-th roots of unity counts `n`-degenerate
pairs of `r`-tuples scaled by `n ^ H`. -/
private theorem sum_norm_sum_rootUnity_pow {n : ℕ} (hn : 0 < n) (H r : ℕ) :
    ∑ z : Fin H → Fin n, ‖∑ v : Fin H, rootUnity n (z v).val‖ ^ (2 * r) =
      (n : ℝ) ^ H *
        (#{p : (Fin r → Fin H) × (Fin r → Fin H) |
            ∀ v : Fin H, #{i : Fin r | p.fst i = v} ≡ #{i : Fin r | p.snd i = v} [MOD n]} : ℝ) := by
  classical
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum]
  conv_rhs => rw [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_natCast,
    Complex.ofReal_natCast]
  simp_rw [norm_sum_rootUnity_pow_eq_sum]
  rw [sum_comm]
  have hinner (p : (Fin r → Fin H) × (Fin r → Fin H)) :
      ∑ z : Fin H → Fin n, ∏ v : Fin H,
          rootUnity n (((z v).val : ℤ) *
            ((#{i : Fin r | p.fst i = v} : ℤ) - #{i : Fin r | p.snd i = v})) =
        if ∀ v : Fin H, #{i : Fin r | p.fst i = v} ≡ #{i : Fin r | p.snd i = v} [MOD n] then
          (n : ℂ) ^ H
        else 0 := by
    rw [← Fintype.prod_sum (fun v (k : Fin n) ↦
      rootUnity n ((k.val : ℤ) * ((#{i : Fin r | p.fst i = v} : ℤ) - #{i : Fin r | p.snd i = v})))]
    simp_rw [sum_rootUnity_sub hn]
    split_ifs with hall
    · simp [hall]
    · push Not at hall
      obtain ⟨v, hv⟩ := hall
      exact prod_eq_zero (mem_univ v) (by simp [hv])
  simp_rw [hinner, sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul, mul_comm]

/-- Modulus of `e(1 / n) - 1` equals `2 * sin (π / n)` for `n ≥ 1`. -/
private theorem norm_rootUnity_one_sub_one {n : ℕ} (hn : 1 ≤ n) :
    ‖rootUnity n 1 - 1‖ = 2 * Real.sin (π / n) := by
  set θ : ℝ := π / n
  have harg : (2 * π * I * (1 : ℤ) / n : ℂ) = 2 * ((θ : ℂ) * I) := by simp only [θ]; push_cast; ring
  have hfac : rootUnity n 1 - 1 = Complex.exp ((θ : ℂ) * I) * (2 * I * (Real.sin θ : ℂ)) := by
    have hdiff : Complex.exp ((θ : ℂ) * I) - Complex.exp (-((θ : ℂ) * I)) =
        2 * I * (Real.sin θ : ℂ) := by
      have h1 := Complex.exp_mul_I (θ : ℂ)
      have h2 := Complex.exp_mul_I (-(θ : ℂ)); rw [neg_mul] at h2
      rw [h1, h2, Complex.cos_neg, Complex.sin_neg, ← Complex.ofReal_sin]; ring
    have hmul : Complex.exp ((θ : ℂ) * I) * Complex.exp (-((θ : ℂ) * I)) = 1 := by
      rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    rw [rootUnity, harg, ← hdiff, mul_sub, hmul, ← Complex.exp_add, two_mul]
  rw [hfac, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_mul, norm_mul,
    Complex.norm_ofNat, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg]
  exact Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
    (div_le_self Real.pi_nonneg (by exact_mod_cast hn))

/-- Modulus of the discrete phase average `M⁻¹ ∑_{j < M} e(j / (dM))` equals
`sin (π / d) / (M * sin (π / (dM)))`. -/
private theorem norm_avg_rootUnity_eq {d M : ℕ} (hd : 3 ≤ d) (hM : 1 ≤ M) :
    ‖((M : ℂ)⁻¹ * ∑ j : Fin M, rootUnity (d * M) j.val)‖ =
      Real.sin (π / d) / (M * Real.sin (π / (d * M))) := by
  set N := d * M
  have hN1 : 1 ≤ N := Nat.mul_pos (by omega) (by omega)
  have hgeom : (rootUnity N 1 - 1) * ∑ j : Fin M, rootUnity N j.val = rootUnity d 1 - 1 := by
    have h1 : ∑ j : Fin M, rootUnity N j.val = ∑ j ∈ range M, rootUnity N 1 ^ j := by
      rw [← Fin.sum_univ_eq_sum_range]
      refine sum_congr rfl fun j _ ↦ ?_
      rw [← rootUnity_mul_nat, mul_one]
    rw [h1, mul_geom_sum, ← rootUnity_mul_nat, mul_one]
    congr 1
    simp only [rootUnity, N, Nat.cast_mul, Int.cast_natCast, Int.cast_one]
    have hMC : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hMC]
  have hNgt : 1 < N := by dsimp only [N]; nlinarith
  have hN_sin_pos : 0 < Real.sin (π / N) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity)
      (div_lt_self Real.pi_pos (by exact_mod_cast hNgt))
  have hmul := congrArg norm hgeom
  rw [norm_mul, norm_rootUnity_one_sub_one hN1, norm_rootUnity_one_sub_one (by omega)] at hmul
  have hsum_norm : ‖∑ j : Fin M, rootUnity N j.val‖ = Real.sin (π / d) / Real.sin (π / N) := by
    rw [eq_div_iff hN_sin_pos.ne']
    linarith
  have hNcast : ((N : ℕ) : ℝ) = d * M := by dsimp only [N]; push_cast; rfl
  rw [norm_mul, norm_inv, Complex.norm_natCast, hsum_norm, hNcast]
  field_simp

/-- For `d ≥ 3` and `M ≥ 1`, the average `α = M⁻¹ ∑_{j < M} e(j / (dM))` satisfies
`2 / 3 ≤ ‖α‖ ^ 2`. -/
private theorem two_div_three_le_norm_avg_rootUnity_sq {d M : ℕ} (hd : 3 ≤ d) (hM : 1 ≤ M) :
    (2 / 3 : ℝ) ≤ ‖((M : ℂ)⁻¹ * ∑ j : Fin M, rootUnity (d * M) j.val)‖ ^ 2 := by
  have hN_sin_pos : 0 < Real.sin (π / (d * M)) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity)
      (div_lt_self Real.pi_pos (by
        have h1 : 1 < d * M := by nlinarith
        exact_mod_cast h1))
  have hge_sinc : Real.sin (π / d) / (π / d) ≤
      ‖((M : ℂ)⁻¹ * ∑ j : Fin M, rootUnity (d * M) j.val)‖ := by
    rw [norm_avg_rootUnity_eq hd hM]
    have hsin_le : (M : ℝ) * Real.sin (π / (d * M)) ≤ π / d := by
      calc (M : ℝ) * Real.sin (π / (d * M)) ≤ (M : ℝ) * (π / (d * M)) :=
            mul_le_mul_of_nonneg_left (Real.sin_le (by positivity)) (by positivity)
        _ = π / d := by
            have hM0 : (M : ℝ) ≠ 0 := by positivity
            field_simp [hM0]
    have hdsin_nonneg : 0 ≤ Real.sin (π / d) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
        (div_le_self Real.pi_nonneg (by exact_mod_cast (by omega : 1 ≤ d)))
    exact div_le_div_of_nonneg_left hdsin_nonneg (mul_pos (by positivity) hN_sin_pos) hsin_le
  have hcube : 1 - (π / 3) ^ 2 / 6 ≤ Real.sin (π / d) / (π / d) := by
    have hxpos : 0 < π / d := by positivity
    have hxle : π / d ≤ π / 3 :=
      div_le_div_of_nonneg_left Real.pi_nonneg (by positivity) (by exact_mod_cast hd)
    have hgt := Real.sin_gt_sub_cube hxpos
    have hdiv : 1 - (π / d) ^ 2 / 6 < Real.sin (π / d) / (π / d) := by
      rw [lt_div_iff₀ hxpos]
      nlinarith
    nlinarith
  have hsq : (π / 3) ^ 2 < 11 / 10 := by nlinarith [Real.pi_pos, Real.pi_lt_d4]
  have hlow : (2 / 3 : ℝ) ≤ (1 - (π / 3) ^ 2 / 6) ^ 2 := by
    nlinarith [sq_nonneg (1 - (π / 3) ^ 2 / 6 - 49 / 60)]
  exact hlow.trans (pow_le_pow_left₀ (by linarith) (hcube.trans hge_sinc) 2)

/-- For `r ≥ 5`, `(3 / 2)^r * r! ≤ (2r - 1)‼`. -/
private theorem three_div_two_pow_mul_factorial_le {r : ℕ} (hr : 5 ≤ r) :
    (3 / 2 : ℝ) ^ r * (r ! : ℝ) ≤ ((2 * r - 1)‼ : ℝ) := by
  induction r, hr using Nat.le_induction with
  | base =>
    have h1 : (5 ! : ℝ) = 120 := by norm_num [Nat.factorial]
    have h2 : ((2 * 5 - 1)‼ : ℝ) = 945 := by exact_mod_cast (by decide : (2 * 5 - 1)‼ = 945)
    rw [h1, h2]; norm_num
  | succ k hk ih =>
    have hstep : ((2 * (k + 1) - 1)‼ : ℝ) = (2 * k + 1 : ℝ) * ((2 * k - 1)‼ : ℝ) := by
      have : (2 * (k + 1) - 1)‼ = (2 * k + 1) * (2 * k - 1)‼ := by
        rw [show 2 * (k + 1) - 1 = 2 * k + 1 by omega, Nat.doubleFactorial_add_one]
      exact_mod_cast this
    have hcoef : (3 / 2 : ℝ) * ((k + 1 : ℕ) : ℝ) ≤ (2 * k + 1 : ℝ) := by
      have hk5 : (5 : ℝ) ≤ k := by exact_mod_cast hk
      push_cast; linarith
    rw [pow_succ, Nat.factorial_succ, hstep]
    calc (3 / 2 : ℝ) ^ k * (3 / 2) * ((k + 1 : ℕ) * k ! : ℕ)
        = (3 / 2 * (k + 1 : ℕ)) * ((3 / 2 : ℝ) ^ k * (k ! : ℝ)) := by push_cast; ring
      _ ≤ (2 * k + 1 : ℝ) * ((2 * k - 1)‼ : ℝ) :=
          mul_le_mul hcoef ih (by positivity) (by positivity)

/-- Shifting `H` independent `d`-th roots of unity by `M` discrete phases multiplies their sum by
the average `α = M⁻¹ ∑_{j < M} e(j / (dM))`. -/
private theorem mul_sum_rootUnity_eq_avg {H d M : ℕ} (hM : 0 < M) (z : Fin H → Fin d) :
    ((M : ℂ)⁻¹ * ∑ j : Fin M, rootUnity (d * M) j.val) * ∑ v : Fin H, rootUnity d (z v).val =
      ((M : ℂ) ^ H)⁻¹ *
        ∑ j : Fin H → Fin M, ∑ v : Fin H, rootUnity (d * M) ((z v).val * M + (j v).val) := by
  conv_lhs => rw [mul_sum]
  conv_rhs => rw [Finset.sum_comm, mul_sum]
  refine sum_congr rfl fun v _ ↦ ?_
  have hsplit (j : Fin H → Fin M) :
      rootUnity (d * M) ((z v).val * M + (j v).val) =
        rootUnity d (z v).val * rootUnity (d * M) (j v).val := by
    rw [rootUnity_add]; congr 1
    simp only [rootUnity]; congr 1
    have hMC : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
    push_cast; field_simp [hMC]
  simp_rw [hsplit, ← mul_sum]
  have hpi : ∑ j : Fin H → Fin M, rootUnity (d * M) (j v).val =
      (M : ℂ) ^ (H - 1) * ∑ t : Fin M, rootUnity (d * M) t.val := by
    have h1 : ∑ j : Fin H → Fin M, rootUnity (d * M) (j v).val =
        ∑ j : Fin H → Fin M, ∏ w : Fin H, if w = v then rootUnity (d * M) (j w).val else 1 :=
      sum_congr rfl fun j _ ↦ by simp
    rw [h1, ← Fintype.prod_sum (fun w (t : Fin M) ↦
      if w = v then rootUnity (d * M) t.val else 1), ← mul_prod_erase univ _ (mem_univ v)]
    simp only [ite_true]
    have h2 : ∏ w ∈ univ.erase v, ∑ t : Fin M,
        (if w = v then rootUnity (d * M) t.val else 1) = (M : ℂ) ^ (H - 1) := by
      calc ∏ w ∈ univ.erase v, ∑ t : Fin M, (if w = v then rootUnity (d * M) t.val else 1)
          = ∏ _w ∈ univ.erase v, (M : ℂ) :=
            prod_congr rfl fun w hw ↦ by simp [(mem_erase.mp hw).left]
        _ = (M : ℂ) ^ (H - 1) := by
            rw [prod_const, card_erase_of_mem (mem_univ v), card_univ, Fintype.card_fin]
    rw [h2, mul_comm]
  rw [hpi]
  have hH1 : (M : ℂ) ^ H = (M : ℂ) * (M : ℂ) ^ (H - 1) := by
    rcases H with _ | H; · exact Fin.elim0 v
    simp [pow_succ']
  have hMC : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  rw [hH1]; field_simp [hMC]

/-- Finite Jensen comparison between the `2r`-th root-of-unity moments at levels `d` and `d * M`. -/
private theorem norm_avg_pow_mul_sum_rootUnity_le {H r d M : ℕ} (hM : 0 < M) :
    ‖((M : ℂ)⁻¹ * ∑ j : Fin M, rootUnity (d * M) j.val)‖ ^ (2 * r) *
        ∑ z : Fin H → Fin d, ‖∑ v : Fin H, rootUnity d (z v).val‖ ^ (2 * r) ≤
      ((M : ℝ) ^ H)⁻¹ * ∑ u : Fin H → Fin (d * M),
        ‖∑ v : Fin H, rootUnity (d * M) (u v).val‖ ^ (2 * r) := by
  let α : ℂ := (M : ℂ)⁻¹ * ∑ j : Fin M, rootUnity (d * M) j.val
  have hjensen (z : Fin H → Fin d) :
      ‖α‖ ^ (2 * r) * ‖∑ v : Fin H, rootUnity d (z v).val‖ ^ (2 * r) ≤
        ((M : ℝ) ^ H)⁻¹ * ∑ j : Fin H → Fin M,
          ‖∑ v : Fin H, rootUnity (d * M) ((z v).val * M + (j v).val)‖ ^ (2 * r) := by
    rw [← mul_pow, ← norm_mul, mul_sum_rootUnity_eq_avg hM z, norm_mul, norm_inv, norm_pow,
      Complex.norm_natCast]
    have htri := norm_sum_le (univ : Finset (Fin H → Fin M))
      (fun j ↦ ∑ v : Fin H, rootUnity (d * M) ((z v).val * M + (j v).val))
    have hMne : ((M : ℝ) ^ H) ≠ 0 := pow_ne_zero H (Nat.cast_ne_zero.mpr hM.ne')
    have havg := (convexOn_pow (2 * r)).map_sum_le (t := (univ : Finset (Fin H → Fin M)))
      (w := fun _ ↦ ((M : ℝ) ^ H)⁻¹)
      (p := fun j ↦ ‖∑ v : Fin H, rootUnity (d * M) ((z v).val * M + (j v).val)‖)
      (fun _ _ ↦ by positivity) (by simp [mul_inv_cancel₀ hMne])
      (fun _ _ ↦ Set.mem_Ici.mpr (norm_nonneg _))
    simp only [smul_eq_mul, ← mul_sum] at havg
    have hpow := pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_left htri (by positivity : (0 : ℝ) ≤ ((M : ℝ) ^ H)⁻¹)) (2 * r)
    exact hpow.trans havg
  rw [mul_sum]
  refine (sum_le_sum fun z _ ↦ hjensen z).trans_eq ?_
  rw [← mul_sum, ← Fintype.sum_prod_type']
  congr 1
  let e : (Fin H → Fin d) × (Fin H → Fin M) ≃ (Fin H → Fin (d * M)) :=
    { toFun := fun p v ↦ ⟨(p.fst v).val * M + (p.snd v).val, by
        have h1 := (p.fst v).isLt; have h2 := (p.snd v).isLt
        calc (p.fst v).val * M + (p.snd v).val < (p.fst v).val * M + M := Nat.add_lt_add_left h2 _
          _ = ((p.fst v).val + 1) * M := by ring
          _ ≤ d * M := Nat.mul_le_mul_right M h1⟩
      invFun := fun u ↦ (fun v ↦ ⟨(u v).val / M,
          Nat.div_lt_of_lt_mul (lt_of_lt_of_eq (u v).isLt (mul_comm d M))⟩,
        fun v ↦ ⟨(u v).val % M, Nat.mod_lt _ hM⟩)
      left_inv := fun ⟨z, j⟩ ↦ Prod.ext
        (funext fun v ↦ Fin.ext (by
          dsimp only
          rw [mul_comm _ M, Nat.mul_add_div hM, Nat.div_eq_of_lt (j v).isLt, add_zero]))
        (funext fun v ↦ Fin.ext (by
          dsimp only
          rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (j v).isLt]))
      right_inv := fun u ↦ funext fun v ↦ Fin.ext (by
        dsimp only
        rw [mul_comm, Nat.div_add_mod]) }
  refine Fintype.sum_equiv e _ _ fun ⟨z, j⟩ ↦ rfl

/-- Discrete root-of-unity Jensen inequality: for `d ≥ 3` and `r ≥ 5`, the number of `d`-degenerate
pairs of `r`-tuples in `Fin H` is at most `(2 * r - 1)‼ * H ^ r`. -/
private theorem card_degenerateTuples_le_of_three_le_of_five_le {H r d : ℕ} (hd : 3 ≤ d)
    (hr : 5 ≤ r) :
    #{p : (Fin r → Fin H) × (Fin r → Fin H) |
        ∀ v : Fin H, #{i : Fin r | p.fst i = v} ≡ #{i : Fin r | p.snd i = v} [MOD d]} ≤
      (2 * r - 1)‼ * H ^ r := by
  classical
  set M := r + 1
  have hdpos : 0 < d := by omega
  have hMpos : 0 < M := by omega
  have hNpos : 0 < d * M := Nat.mul_pos hdpos hMpos
  have hsum := norm_avg_pow_mul_sum_rootUnity_le (H := H) (r := r) (d := d) hMpos
  rw [sum_norm_sum_rootUnity_pow hdpos H r, sum_norm_sum_rootUnity_pow hNpos H r] at hsum
  have hDN : (#{p : (Fin r → Fin H) × (Fin r → Fin H) |
      ∀ v : Fin H, #{i : Fin r | p.fst i = v} ≡ #{i : Fin r | p.snd i = v} [MOD d * M]} : ℝ) ≤
      (r ! : ℝ) * (H : ℝ) ^ r := by
    have hlt : r < d * M := lt_of_lt_of_le (Nat.lt_succ_self r) (Nat.le_mul_of_pos_left M hdpos)
    exact_mod_cast card_degenerateTuples_le_of_eq_zero_or_lt (Or.inr hlt)
  have hdH : (0 : ℝ) < (d : ℝ) ^ H := by positivity
  have hMH : (M : ℝ) ^ H ≠ 0 := pow_ne_zero H (by positivity)
  set α : ℂ := (M : ℂ)⁻¹ * ∑ j : Fin M, rootUnity (d * M) j.val
  set Cd : ℝ := (#{p : (Fin r → Fin H) × (Fin r → Fin H) |
      ∀ v : Fin H, #{i : Fin r | p.fst i = v} ≡ #{i : Fin r | p.snd i = v} [MOD d]} : ℝ)
  set CN : ℝ := (#{p : (Fin r → Fin H) × (Fin r → Fin H) |
      ∀ v : Fin H, #{i : Fin r | p.fst i = v} ≡ #{i : Fin r | p.snd i = v} [MOD d * M]} : ℝ)
  have hcancel : ‖α‖ ^ (2 * r) * Cd ≤ (r ! : ℝ) * (H : ℝ) ^ r := by
    have hrhs : ((M : ℝ) ^ H)⁻¹ * (((d * M : ℕ) : ℝ) ^ H * CN) = (d : ℝ) ^ H * CN := by
      push_cast; rw [mul_pow]; field_simp [hMH]
    rw [hrhs] at hsum
    exact (le_of_mul_le_mul_left (by linarith : (d : ℝ) ^ H * (‖α‖ ^ (2 * r) * Cd) ≤
      (d : ℝ) ^ H * CN) hdH).trans hDN
  have hα : (2 / 3 : ℝ) ^ r ≤ ‖α‖ ^ (2 * r) := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (by norm_num) (two_div_three_le_norm_avg_rootUnity_sq hd hMpos) r
  have hreal : Cd ≤ ((2 * r - 1)‼ : ℝ) * (H : ℝ) ^ r := by
    have hmul : (2 / 3 : ℝ) ^ r * Cd ≤ (r ! : ℝ) * (H : ℝ) ^ r :=
      (mul_le_mul_of_nonneg_right hα (Nat.cast_nonneg _)).trans hcancel
    have h1 := mul_le_mul_of_nonneg_left hmul (by positivity : (0 : ℝ) ≤ (3 / 2 : ℝ) ^ r)
    have hcancel23 : (3 / 2 : ℝ) ^ r * (2 / 3 : ℝ) ^ r = 1 := by rw [← mul_pow]; norm_num
    rw [← mul_assoc, hcancel23, one_mul, ← mul_assoc] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (three_div_two_pow_mul_factorial_le hr)
      (by positivity))
  dsimp only [Cd] at hreal
  exact_mod_cast hreal

/-- **Degenerate-tuple count.** For every `H`, `r` and `d ≠ 1`, the number of pairs of `r`-tuples
`(a, b) ∈ (Fin H)^r × (Fin H)^r` whose value multiplicities agree modulo `d` is at most
`(2 * r - 1)‼ * H ^ r`. -/
theorem card_degenerateTuples_le {H r d : ℕ} (hd : d ≠ 1) :
    #{p : (Fin r → Fin H) × (Fin r → Fin H) |
        ∀ v : Fin H, #{i : Fin r | p.fst i = v} ≡ #{i : Fin r | p.snd i = v} [MOD d]} ≤
      (2 * r - 1)‼ * H ^ r := by
  by_cases h0 : d = 0
  · exact (card_degenerateTuples_le_of_eq_zero_or_lt (Or.inl h0)).trans
      (Nat.mul_le_mul_right _ (factorial_le_doubleFactorial_two_mul_sub_one r))
  by_cases hlt : r < d
  · exact (card_degenerateTuples_le_of_eq_zero_or_lt (Or.inr hlt)).trans
      (Nat.mul_le_mul_right _ (factorial_le_doubleFactorial_two_mul_sub_one r))
  by_cases heven : Even d
  · exact card_degenerateTuples_le_of_even heven
  have hodd : d % 2 = 1 := by rw [Nat.even_iff] at heven; omega
  have hd3 : 3 ≤ d := by omega
  by_cases hr5 : 5 ≤ r
  · exact card_degenerateTuples_le_of_three_le_of_five_le hd3 hr5
  have hd_eq3 : d = 3 := by omega
  subst hd_eq3
  have hr34 : r = 3 ∨ r = 4 := by omega
  rcases hr34 with rfl | rfl
  · exact card_degenerateTuples_three_three_le H
  · exact card_degenerateTuples_four_three_le H

/-! ### Burgess's general `2r`-th moment bound -/

/-- A nonprincipal complex Dirichlet character modulo a prime `p` has order at least `2`. -/
private theorem two_le_orderOf_dirichletChar {p : ℕ} [Fact p.Prime] (χ : DirichletCharacter ℂ p)
    (hχ : χ ≠ 1) : 2 ≤ orderOf χ := by
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  have hfin : IsOfFinOrder χ := isOfFinOrder_iff_pow_eq_one.mpr
    ⟨p - 1, by omega, by simpa [ZMod.card] using MulChar.pow_card_sub_one_eq_one χ⟩
  have hpos : 0 < orderOf χ := orderOf_pos_iff.mpr hfin
  have hne1 : orderOf χ ≠ 1 := mt orderOf_eq_one_iff.mp hχ
  omega

/-- For a nonprincipal character `χ` modulo a prime `p` of order `d = orderOf χ`, conjugation is
raising the argument to the `(d - 1)`-th power: `star (χ y) = χ (y ^ (d - 1))`. -/
private theorem star_dirichletChar_eq_apply_pow {p : ℕ} [Fact p.Prime]
    (χ : DirichletCharacter ℂ p) (hχ : χ ≠ 1) (y : ZMod p) :
    star (χ y) = χ (y ^ (orderOf χ - 1)) := by
  have hd2 := two_le_orderOf_dirichletChar χ hχ
  by_cases hy : y = 0
  · subst hy
    rw [MulChar.map_zero, star_zero, zero_pow (by omega), MulChar.map_zero]
  · have hu : IsUnit y := isUnit_iff_ne_zero.mpr hy
    rw [MulChar.star_apply']
    have hinv : χ⁻¹ = χ ^ (orderOf χ - 1) := by
      refine inv_eq_of_mul_eq_one_right ?_
      rw [← pow_succ', Nat.sub_add_cancel (by omega), pow_orderOf_eq_one]
    rw [hinv, ← hu.unit_spec, MulChar.pow_apply_coe, map_pow]

/-- Root multiplicity of a finite product of nonzero polynomials over a field is the sum of root
multiplicities. -/
private theorem rootMultiplicity_finset_prod {K : Type*} [Field K] {ι : Type*}
    (s : Finset ι) (g : ι → K[X]) (hg : ∀ i ∈ s, g i ≠ 0) (a : K) :
    rootMultiplicity a (∏ i ∈ s, g i) = ∑ i ∈ s, rootMultiplicity a (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [prod_insert hi, sum_insert hi,
      rootMultiplicity_mul (mul_ne_zero (hg i (mem_insert_self i s))
        (prod_ne_zero_iff.mpr fun j hj ↦ hg j (mem_insert_of_mem hj))),
      ih fun j hj ↦ hg j (mem_insert_of_mem hj)]

/-- Root multiplicity of `g ^ k` over a field is `k * rootMultiplicity a g`. -/
private theorem rootMultiplicity_finset_pow {K : Type*} [Field K] {g : K[X]}
    (hg : g ≠ 0) (k : ℕ) (a : K) :
    rootMultiplicity a (g ^ k) = k * rootMultiplicity a g := by
  classical
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, rootMultiplicity_mul (mul_ne_zero (pow_ne_zero k hg) hg), ih]
    ring

/-- Root multiplicity of the Burgess polynomial at `-v` for `H < p`. -/
private theorem rootMultiplicity_burgessPoly {p H r d : ℕ} [Fact p.Prime] (hHp : H < p)
    (p' : (Fin r → Fin H) × (Fin r → Fin H)) (v : Fin H) :
    rootMultiplicity (-(v : ZMod p))
        ((∏ i : Fin r, (X + C (p'.fst i : ZMod p))) *
          (∏ i : Fin r, (X + C (p'.snd i : ZMod p)) ^ (d - 1))) =
      #{i : Fin r | p'.fst i = v} + (d - 1) * #{i : Fin r | p'.snd i = v} := by
  classical
  have hcast_inj (u w : Fin H) (h : (u : ZMod p) = (w : ZMod p)) : u = w := by
    apply Fin.ext
    have h1 := congrArg ZMod.val h
    rwa [ZMod.val_natCast_of_lt (lt_trans u.isLt hHp),
      ZMod.val_natCast_of_lt (lt_trans w.isLt hHp)] at h1
  have hlin_ne (u : Fin H) : (X + C (u : ZMod p) : (ZMod p)[X]) ≠ 0 := by
    rw [show X + C (u : ZMod p) = X - C (-(u : ZMod p)) by simp]
    exact X_sub_C_ne_zero _
  have hfne : (∏ i : Fin r, (X + C (p'.fst i : ZMod p))) *
      (∏ i : Fin r, (X + C (p'.snd i : ZMod p)) ^ (d - 1)) ≠ 0 :=
    mul_ne_zero (prod_ne_zero_iff.mpr fun _ _ ↦ hlin_ne _)
      (prod_ne_zero_iff.mpr fun _ _ ↦ pow_ne_zero _ (hlin_ne _))
  have hrm_lin (u : Fin H) :
      rootMultiplicity (-(v : ZMod p)) (X + C (u : ZMod p)) = if u = v then 1 else 0 := by
    rw [show X + C (u : ZMod p) = X - C (-(u : ZMod p)) by simp, rootMultiplicity_X_sub_C]
    by_cases huv : u = v
    · simp [huv]
    · have hne : -(v : ZMod p) ≠ -(u : ZMod p) :=
        fun h ↦ huv (hcast_inj u v (neg_injective h.symm))
      simp [huv, hne]
  rw [rootMultiplicity_mul hfne, rootMultiplicity_finset_prod _ _ (fun _ _ ↦ hlin_ne _),
    rootMultiplicity_finset_prod _ _ (fun _ _ ↦ pow_ne_zero _ (hlin_ne _))]
  simp_rw [rootMultiplicity_finset_pow (hlin_ne _), hrm_lin, sum_boole, Nat.cast_id]
  rw [← mul_sum]; simp [sum_boole]

/-- If `(a, b) ∈ (Fin H)^r × (Fin H)^r` is not `d`-degenerate with `H < p` and `d ≥ 2`, then
`(∏ i, (X + a i)) * (∏ i, (X + b i) ^ (d - 1))` over `ZMod p` is not a constant times a `d`-th
power. -/
private theorem burgessPoly_not_pow {p H r d : ℕ} [Fact p.Prime] (hHp : H < p) (hd : 2 ≤ d)
    (p' : (Fin r → Fin H) × (Fin r → Fin H))
    (hnd : ¬∀ v : Fin H, #{i : Fin r | p'.fst i = v} ≡ #{i : Fin r | p'.snd i = v} [MOD d]) :
    ¬∃ c : ZMod p, ∃ g : (ZMod p)[X],
      (∏ i : Fin r, (X + C (p'.fst i : ZMod p))) *
        (∏ i : Fin r, (X + C (p'.snd i : ZMod p)) ^ (d - 1)) = C c * g ^ d := by
  classical
  have hlin_ne (u : Fin H) : (X + C (u : ZMod p) : (ZMod p)[X]) ≠ 0 := by
    rw [show X + C (u : ZMod p) = X - C (-(u : ZMod p)) by simp]
    exact X_sub_C_ne_zero _
  have hfne : (∏ i : Fin r, (X + C (p'.fst i : ZMod p))) *
      (∏ i : Fin r, (X + C (p'.snd i : ZMod p)) ^ (d - 1)) ≠ 0 :=
    mul_ne_zero (prod_ne_zero_iff.mpr fun _ _ ↦ hlin_ne _)
      (prod_ne_zero_iff.mpr fun _ _ ↦ pow_ne_zero _ (hlin_ne _))
  rintro ⟨c, g, hfg⟩
  have hc0 : c ≠ 0 := by rintro rfl; simp only [map_zero, zero_mul] at hfg; exact hfne hfg
  have hg0 : g ≠ 0 := by
    rintro rfl; simp only [zero_pow (by omega : d ≠ 0), mul_zero] at hfg; exact hfne hfg
  push Not at hnd
  obtain ⟨v, hv⟩ := hnd
  have hrm := rootMultiplicity_burgessPoly (d := d) hHp p' v
  obtain ⟨q, hq⟩ : d ∣ #{i : Fin r | p'.fst i = v} + (d - 1) * #{i : Fin r | p'.snd i = v} :=
    ⟨rootMultiplicity (-(v : ZMod p)) g, by
      rw [← hrm, hfg, rootMultiplicity_C_mul hc0, rootMultiplicity_finset_pow hg0]⟩
  apply hv; rw [Nat.ModEq]
  have hsum : #{i : Fin r | p'.fst i = v} + (d - 1) * #{i : Fin r | p'.snd i = v} +
      #{i : Fin r | p'.snd i = v} =
      #{i : Fin r | p'.fst i = v} + d * #{i : Fin r | p'.snd i = v} := by
    have : (d - 1) + 1 = d := by omega
    calc _ = #{i : Fin r | p'.fst i = v} + ((d - 1) + 1) * #{i : Fin r | p'.snd i = v} := by ring
      _ = _ := by rw [this]
  have hmod : (#{i : Fin r | p'.fst i = v} + d * #{i : Fin r | p'.snd i = v}) % d =
      (d * q + #{i : Fin r | p'.snd i = v}) % d := by rw [← hsum, hq]
  simpa [Nat.add_mul_mod_self_left, Nat.mul_add_mod_self_left] using hmod

open Classical in
/-- The Burgess polynomial `(∏ i, (X + a i)) * (∏ i, (X + b i) ^ (d - 1))` has at most `2 * r`
distinct roots in `AlgebraicClosure (ZMod p)`. -/
private theorem card_roots_burgessPoly_le {p H r d : ℕ} [Fact p.Prime]
    (p' : (Fin r → Fin H) × (Fin r → Fin H)) :
    ((((∏ i : Fin r, (X + C (p'.fst i : ZMod p))) *
        (∏ i : Fin r, (X + C (p'.snd i : ZMod p)) ^ (d - 1)) : (ZMod p)[X]).map
        (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)))).roots.toFinset.card) ≤ 2 * r := by
  let f : (ZMod p)[X] := (∏ i : Fin r, (X + C (p'.fst i : ZMod p))) *
    (∏ i : Fin r, (X + C (p'.snd i : ZMod p)) ^ (d - 1))
  have hlin_ne (u : Fin H) : (X + C (u : ZMod p) : (ZMod p)[X]) ≠ 0 := by
    rw [show X + C (u : ZMod p) = X - C (-(u : ZMod p)) by simp]
    exact X_sub_C_ne_zero _
  have hfne : f ≠ 0 :=
    mul_ne_zero (prod_ne_zero_iff.mpr fun i _ ↦ hlin_ne _)
      (prod_ne_zero_iff.mpr fun i _ ↦ pow_ne_zero _ (hlin_ne _))
  let ι := algebraMap (ZMod p) (AlgebraicClosure (ZMod p))
  let S : Finset (AlgebraicClosure (ZMod p)) :=
    (univ.image fun i : Fin r ↦ -ι (p'.fst i : ZMod p)) ∪
      (univ.image fun i : Fin r ↦ -ι (p'.snd i : ZMod p))
  have hsub : (f.map ι).roots.toFinset ⊆ S := by
    intro z hz
    have hroot : (f.map ι).eval z = 0 := (mem_roots (Polynomial.map_ne_zero hfne)).mp
      (Multiset.mem_toFinset.mp hz)
    simp only [f, Polynomial.map_mul, Polynomial.map_prod, Polynomial.map_pow, Polynomial.map_add,
      Polynomial.map_X, Polynomial.map_C, eval_mul, eval_prod, eval_pow, eval_add, eval_X,
      eval_C, mul_eq_zero, prod_eq_zero_iff] at hroot
    rcases hroot with ⟨i, _, hi⟩ | ⟨i, _, hi⟩
    · exact mem_union_left _ (mem_image.mpr ⟨i, mem_univ _, (eq_neg_of_add_eq_zero_left hi).symm⟩)
    · exact mem_union_right _ (mem_image.mpr ⟨i, mem_univ _,
        (eq_neg_of_add_eq_zero_left (eq_zero_of_pow_eq_zero hi)).symm⟩)
  calc (f.map ι).roots.toFinset.card ≤ #S := card_le_card hsub
    _ ≤ #(univ.image fun i : Fin r ↦ -ι (p'.fst i : ZMod p)) +
          #(univ.image fun i : Fin r ↦ -ι (p'.snd i : ZMod p)) := card_union_le _ _
    _ ≤ #(univ : Finset (Fin r)) + #(univ : Finset (Fin r)) :=
        add_le_add card_image_le card_image_le
    _ = 2 * r := by simp [two_mul]

/-- Expanding `∑_{x : ZMod p} ‖∑_{m < H} χ (x + m)‖ ^ (2 * r)` over `2r`-tuples gives the sum
over `p' : (Fin r → Fin H)^2` of `∑_x χ ((f p').eval x)`. -/
private theorem sum_norm_pow_eq_sum_burgessPoly {p : ℕ} [Fact p.Prime]
    (χ : DirichletCharacter ℂ p) (hχ : χ ≠ 1) (r H : ℕ) :
    ((∑ x : ZMod p, ‖∑ m ∈ range H, χ (x + m)‖ ^ (2 * r) : ℝ) : ℂ) =
      ∑ p' : (Fin r → Fin H) × (Fin r → Fin H), ∑ x : ZMod p,
        χ ((((∏ i : Fin r, (X + C (p'.fst i : ZMod p))) *
          (∏ i : Fin r, (X + C (p'.snd i : ZMod p)) ^ (orderOf χ - 1))) :
            (ZMod p)[X]).eval x) := by
  rw [Complex.ofReal_sum]
  have hterm (x : ZMod p) :
      ((‖∑ m ∈ range H, χ (x + m)‖ ^ (2 * r) : ℝ) : ℂ) =
        ∑ p' : (Fin r → Fin H) × (Fin r → Fin H),
          χ ((((∏ i : Fin r, (X + C (p'.fst i : ZMod p))) *
            (∏ i : Fin r, (X + C (p'.snd i : ZMod p)) ^ (orderOf χ - 1))) :
              (ZMod p)[X]).eval x) := by
    have hsq : ((‖∑ m ∈ range H, χ (x + m)‖ ^ (2 * r) : ℝ) : ℂ) =
        (∑ m : Fin H, χ (x + m)) ^ r * (star (∑ m : Fin H, χ (x + m))) ^ r := by
      rw [← Fin.sum_univ_eq_sum_range (fun m ↦ χ (x + m)), pow_mul, ← mul_pow, Complex.star_def,
        Complex.mul_conj']
      push_cast
      rfl
    rw [hsq, Fintype.sum_pow, star_sum, Fintype.sum_pow, sum_mul_sum, ← Fintype.sum_prod_type']
    refine sum_congr rfl fun p' _ ↦ ?_
    simp only [eval_mul, eval_prod, eval_pow, eval_add, eval_X, eval_C, map_mul, map_prod]
    congr 1
    refine prod_congr rfl fun i _ ↦ ?_
    exact star_dirichletChar_eq_apply_pow χ hχ (x + (p'.snd i : ZMod p))
  simp_rw [hterm]
  exact sum_comm

/-- Weil's bound for a single non-degenerate Burgess tuple:
`‖∑_x χ ((f p').eval x)‖ ≤ (2 * r - 1) * √p`. -/
private theorem norm_sum_burgessPoly_le_of_not_degenerate {p H r : ℕ} [Fact p.Prime]
    (χ : DirichletCharacter ℂ p) (hχ : χ ≠ 1) (hHp : H < p)
    (p' : (Fin r → Fin H) × (Fin r → Fin H))
    (hnd : ¬∀ v : Fin H,
        #{i : Fin r | p'.fst i = v} ≡ #{i : Fin r | p'.snd i = v} [MOD orderOf χ]) :
    ‖∑ x : ZMod p, χ ((((∏ i : Fin r, (X + C (p'.fst i : ZMod p))) *
        (∏ i : Fin r, (X + C (p'.snd i : ZMod p)) ^ (orderOf χ - 1))) :
          (ZMod p)[X]).eval x)‖ ≤ (2 * (r : ℝ) - 1) * √p := by
  classical
  have hd2 : 2 ≤ orderOf χ := two_le_orderOf_dirichletChar χ hχ
  have hnot := burgessPoly_not_pow hHp hd2 p' hnd
  have hw := MulChar.norm_sum_apply_eval_le χ hnot
  rw [Nat.card_eq_fintype_card, ZMod.card] at hw
  refine hw.trans (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
  have hcast : (((((∏ i : Fin r, (X + C (p'.fst i : ZMod p))) *
      (∏ i : Fin r, (X + C (p'.snd i : ZMod p)) ^ (orderOf χ - 1)) : (ZMod p)[X]).map
      (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)))).roots.toFinset.card : ℝ)) ≤
      2 * (r : ℝ) := by
    exact_mod_cast card_roots_burgessPoly_le (d := orderOf χ) p'
  linarith

/-- Burgess's `2r`-th moment bound for `H < p`: combining `card_degenerateTuples_le` for
degenerate tuples and `norm_sum_burgessPoly_le_of_not_degenerate` for non-degenerate tuples. -/
private theorem burgess_moment_bound_range_of_lt {p : ℕ} [Fact p.Prime]
    (χ : DirichletCharacter ℂ p) (hχ : χ ≠ 1) {r H : ℕ} (hr : 1 ≤ r) (hHp : H < p) :
    ∑ x : ZMod p, ‖∑ m ∈ range H, χ (x + m)‖ ^ (2 * r) ≤
      ((2 * r - 1)‼ : ℝ) * (H : ℝ) ^ r * p + (2 * r - 1) * (H : ℝ) ^ (2 * r) * √p := by
  classical
  set d := orderOf χ
  have hd2 : 2 ≤ d := two_le_orderOf_dirichletChar χ hχ
  let f (p' : (Fin r → Fin H) × (Fin r → Fin H)) : (ZMod p)[X] :=
    (∏ i : Fin r, (X + C (p'.fst i : ZMod p))) *
      (∏ i : Fin r, (X + C (p'.snd i : ZMod p)) ^ (d - 1))
  let D := (univ : Finset ((Fin r → Fin H) × (Fin r → Fin H))).filter
    fun p' ↦ ∀ v : Fin H, #{i : Fin r | p'.fst i = v} ≡ #{i : Fin r | p'.snd i = v} [MOD d]
  have hreal : ∑ x : ZMod p, ‖∑ m ∈ range H, χ (x + m)‖ ^ (2 * r) ≤
      ∑ p' ∈ D, ‖∑ x : ZMod p, χ ((f p').eval x)‖ +
        ∑ p' ∈ univ \ D, ‖∑ x : ZMod p, χ ((f p').eval x)‖ := by
    have hnn : (0 : ℝ) ≤ ∑ x : ZMod p, ‖∑ m ∈ range H, χ (x + m)‖ ^ (2 * r) :=
      sum_nonneg fun _ _ ↦ by positivity
    rw [← add_comm, sum_sdiff (subset_univ D), ← abs_of_nonneg hnn, ← Real.norm_eq_abs,
      ← Complex.norm_real, sum_norm_pow_eq_sum_burgessPoly χ hχ r H]
    exact norm_sum_le _ _
  have hD_le : ∑ p' ∈ D, ‖∑ x : ZMod p, χ ((f p').eval x)‖ ≤
      ((2 * r - 1)‼ : ℝ) * (H : ℝ) ^ r * p := by
    calc ∑ p' ∈ D, ‖∑ x : ZMod p, χ ((f p').eval x)‖
        ≤ ∑ _p' ∈ D, (p : ℝ) := sum_le_sum fun _ _ ↦ (norm_sum_le _ _).trans
          ((sum_le_sum fun _ _ ↦ χ.norm_le_one _).trans_eq (by simp [ZMod.card]))
      _ = (#D : ℝ) * p := by rw [sum_const, nsmul_eq_mul]
      _ ≤ (((2 * r - 1)‼ * H ^ r : ℕ) : ℝ) * p :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast card_degenerateTuples_le (by omega))
            (Nat.cast_nonneg _)
      _ = ((2 * r - 1)‼ : ℝ) * (H : ℝ) ^ r * p := by push_cast; rfl
  have hND_le : ∑ p' ∈ univ \ D, ‖∑ x : ZMod p, χ ((f p').eval x)‖ ≤
      (2 * r - 1) * (H : ℝ) ^ (2 * r) * √p := by
    have hcard : (#(univ \ D) : ℝ) ≤ (H : ℝ) ^ (2 * r) := by
      exact_mod_cast (card_le_card (subset_univ _)).trans_eq (by simp [two_mul, pow_add])
    have hcoeff : (0 : ℝ) ≤ 2 * (r : ℝ) - 1 := by
      linarith [(by exact_mod_cast hr : (1 : ℝ) ≤ r)]
    calc ∑ p' ∈ univ \ D, ‖∑ x : ZMod p, χ ((f p').eval x)‖
        ≤ ∑ _p' ∈ univ \ D, ((2 * (r : ℝ) - 1) * √p) := sum_le_sum fun p' hp' ↦
          norm_sum_burgessPoly_le_of_not_degenerate χ hχ hHp p'
            (by simpa [D] using (mem_sdiff.mp hp').right)
      _ = (#(univ \ D) : ℝ) * ((2 * (r : ℝ) - 1) * √p) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ (H : ℝ) ^ (2 * r) * ((2 * (r : ℝ) - 1) * √p) :=
          mul_le_mul_of_nonneg_right hcard (mul_nonneg hcoeff (Real.sqrt_nonneg _))
      _ = (2 * (r : ℝ) - 1) * (H : ℝ) ^ (2 * r) * √p := by ring
  linarith

end TauCeti

namespace DirichletCharacter

/-- **Burgess's moment bound (shifted integer form).** For a nonprincipal character `χ` modulo a
prime `p`, every integer `r ≥ 1` and every `h : ℕ`,
`∑_{x : ZMod p} ‖∑_{m < h} χ (x + m)‖ ^ (2 * r) ≤ (2r - 1)‼ h^r p + (2r - 1) h^(2r) √p`. -/
theorem burgess_moment_bound_range {p : ℕ} [Fact p.Prime] (χ : DirichletCharacter ℂ p)
    (hχ : χ ≠ 1) {r : ℕ} (hr : 1 ≤ r) (h : ℕ) :
    ∑ x : ZMod p, ‖∑ m ∈ range h, χ (x + m)‖ ^ (2 * r) ≤
      ((2 * r - 1)‼ : ℝ) * (h : ℝ) ^ r * p + (2 * r - 1) * (h : ℝ) ^ (2 * r) * √p := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hmod (x : ZMod p) : ∑ m ∈ range h, χ (x + m) = ∑ m ∈ range (h % p), χ (x + m) := by
    have h1 (n : ℕ) : ∑ m ∈ range n, χ (x + m) = χ.intervalSum ((x.val : ℤ) - 1) n := by
      rw [intervalSum_eq_sum_range]
      simp
    rw [h1 h, h1 (h % p), intervalSum_mod_level hχ]
  simp_rw [hmod]
  have hle : ((h % p : ℕ) : ℝ) ≤ (h : ℝ) := by exact_mod_cast Nat.mod_le h p
  have hcoeff : (0 : ℝ) ≤ 2 * (r : ℝ) - 1 := by linarith [(by exact_mod_cast hr : (1 : ℝ) ≤ r)]
  refine (TauCeti.burgess_moment_bound_range_of_lt χ hχ hr (Nat.mod_lt h hp)).trans
    (add_le_add (by gcongr) ?_)
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hle _) hcoeff)
    (Real.sqrt_nonneg _)

/-- **Burgess's moment bound** (Treviño 2015, Theorem A, without its hypothesis `r ≤ 9 B`). For a
nonprincipal character `χ` modulo a prime `p`, every integer `r ≥ 1` and real `B ≥ 0`,
`∑_{x : ZMod p} ‖∑_{1 ≤ b ≤ ⌊B⌋₊} χ (x + b)‖ ^ (2 * r) ≤ (2r - 1)‼ B^r p + (2r - 1) B^(2r) √p`. -/
theorem burgess_moment_bound {p : ℕ} [Fact p.Prime] (χ : DirichletCharacter ℂ p) (hχ : χ ≠ 1)
    {r : ℕ} (hr : 1 ≤ r) {B : ℝ} (hB : 0 ≤ B) :
    ∑ x : ZMod p, ‖∑ b ∈ Icc 1 ⌊B⌋₊, χ (x + b)‖ ^ (2 * r) ≤
      ((2 * r - 1)‼ : ℝ) * B ^ r * p + (2 * r - 1) * B ^ (2 * r) * √p := by
  have hshift : ∑ x : ZMod p, ‖∑ b ∈ Icc 1 ⌊B⌋₊, χ (x + b)‖ ^ (2 * r) =
      ∑ x : ZMod p, ‖∑ m ∈ range ⌊B⌋₊, χ (x + m)‖ ^ (2 * r) := by
    refine Fintype.sum_equiv (Equiv.addRight (1 : ZMod p)) _ _ fun x ↦ ?_
    congr 2
    rw [← Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range]
    refine sum_congr rfl fun m _ ↦ ?_
    simp only [Equiv.coe_addRight, Nat.cast_add, Nat.cast_one]; congr 1; ring
  rw [hshift]
  have hle : (⌊B⌋₊ : ℝ) ≤ B := Nat.floor_le hB
  have hcoeff : (0 : ℝ) ≤ 2 * (r : ℝ) - 1 := by linarith [(by exact_mod_cast hr : (1 : ℝ) ≤ r)]
  refine (burgess_moment_bound_range χ hχ hr ⌊B⌋₊).trans (add_le_add (by gcongr) ?_)
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hle _) hcoeff)
    (Real.sqrt_nonneg _)

end DirichletCharacter
