/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.CommunicationComplexity.Discrepancy
public import TauCeti.Combinatorics.CommunicationComplexity.FoolingSet
public import TauCeti.Combinatorics.CommunicationComplexity.InnerProduct.Rank
import TauCeti.Order.Partition.Fibre

/-!
# Examples of communication complexity with one-bit inputs

Alice and Bob each hold one bit. A constant function is computed by a leaf: it has communication
complexity `0`, and its discrepancy under the uniform distribution is `1`, the largest possible
value.

The function `x && y` is computed by the protocol `andProtocol` of depth `2`: Alice sends `x`;
after `false` the protocol stops with output `false`, and after `true` Bob sends `y`, which is the
output. Its transcripts are `[false]`, `[true, false]` and `[true, true]`, and the inputs with a
given transcript are the rectangles `{false} × Bool`, `{true} × {false}` and `{true} × {true}`:
three parts, below the bound `2 ^ 2 = 4` of the rectangle partition. The fooling set
`{(false, true), (true, false)}` shows that no partition into monochromatic rectangles has fewer
than three parts, so `χ(x && y) = 3` and `D(x && y) = 2`.

As the inner product of `1`-bit strings, `x && y` inherits the ranks `1` and `2` of the `0`–`1`
matrices of the function and of its negation, whose sum `3` is the partition number. Its sign
matrix, the Sylvester matrix of order `2`, is a Hadamard matrix, while its `0`–`1` matrix is not.

Under the uniform distribution the discrepancy of `x && y` is `1/2`, attained by the whole square.
The protocol of depth `0` that answers `false` errs on the single input `(true, true)`, of weight
`1/4`, and attains the distributional discrepancy bound `1 - 2 · 1/4 ≤ 2 ^ 0 · 1/2`. For a
probability distribution on protocols of depth `0`, the public-coin discrepancy bound gives error
probability at least `1/4` at some input, while the error probabilities at `(false, false)` and at
`(true, true)` add up to `1`, so one of them is at least `1/2`.

## References

* Troy Lee and Adi Shraibman, *Lower Bounds in Communication Complexity*, Foundations and Trends
  in Theoretical Computer Science 3(4), 2009, Chapter 2 (protocols, rectangles and the rank
  bound) and Chapter 4 (discrepancy).
* Sanjeev Arora and Boaz Barak, *Computational Complexity: A Modern Approach*, draft of January
  2007, Chapter 12.
-/

public section

open Finset TauCeti TauCeti.CommunicationComplexity Protocol

namespace TauCeti.Examples.CommunicationComplexity

/-! ### Constant functions -/

/-- A constant function of two bits has communication complexity `0`. -/
example (b : Bool) : commComplexity (fun _ _ : Bool => b) = 0 :=
  commComplexity_const b

/-- Under the uniform distribution a constant function of two bits has discrepancy `1`. -/
example (b : Bool) : discrepancy (fun _ => (1 / 4 : ℝ)) (fun _ _ : Bool => b) = 1 := by
  rw [discrepancy_const fun _ => by norm_num]
  simp

/-! ### The protocol for `x && y` -/

/-- The protocol for `x && y`: Alice sends `x`; after `false` the protocol stops with output
`false`, and after `true` Bob sends `y`, which is the output. -/
def andProtocol : Protocol Bool Bool Bool :=
  alice id (leaf false) (bob id (leaf false) (leaf true))

/-- The protocol `andProtocol` computes `x && y`. -/
@[simp]
theorem eval_andProtocol (x y : Bool) : andProtocol.eval x y = (x && y) := by
  cases x <;> cases y <;> simp [andProtocol]

/-- The protocol `andProtocol` has depth `2`. -/
@[simp]
theorem depth_andProtocol : andProtocol.depth = 2 := by
  simp [andProtocol]

/-- The transcript of `andProtocol` is `[false]` when Alice holds `false` and `[true, y]` when
she holds `true`. -/
@[simp]
theorem transcript_andProtocol (x y : Bool) :
    andProtocol.transcript x y = if x then [true, y] else [false] := by
  cases x <;> cases y <;> simp [andProtocol]

/-- The inputs on which `andProtocol` sends only `false` form the rectangle `{false} × Bool`. -/
example : ({q : Bool × Bool | andProtocol.transcript q.1 q.2 = [false]} : Finset (Bool × Bool)) =
    {false} ×ˢ univ := by
  simp only [transcript_andProtocol]
  decide

/-- The inputs on which `andProtocol` sends `true` and then `false` form the rectangle
`{true} × {false}`. -/
example : ({q : Bool × Bool | andProtocol.transcript q.1 q.2 = [true, false]} :
    Finset (Bool × Bool)) = ({true} : Finset Bool) ×ˢ {false} := by
  simp only [transcript_andProtocol]
  decide

/-- The inputs on which `andProtocol` sends `true` two times form the rectangle
`{true} × {true}`. -/
example : ({q : Bool × Bool | andProtocol.transcript q.1 q.2 = [true, true]} :
    Finset (Bool × Bool)) = ({true} : Finset Bool) ×ˢ {true} := by
  simp only [transcript_andProtocol]
  decide

/-- The partition of `Bool × Bool` into the fibres of the transcript of `andProtocol`. -/
def andPartition : Finpartition (univ : Finset (Bool × Bool)) :=
  fibrePartition fun q : Bool × Bool => andProtocol.transcript q.1 q.2

/-- The parts of `andPartition` are the three rectangles `{false} × Bool`, `{true} × {false}` and
`{true} × {true}`. -/
theorem parts_andPartition : andPartition.parts =
    {({false} : Finset Bool) ×ˢ univ, ({true} : Finset Bool) ×ˢ {false},
      ({true} : Finset Bool) ×ˢ {true}} := by
  have h : andPartition.parts = univ.image fun a : Bool × Bool =>
      ({b | andProtocol.transcript b.1 b.2 = andProtocol.transcript a.1 a.2} : Finset _) := by
    ext B
    simp [andPartition]
  simp only [h, transcript_andProtocol]
  decide

/-- The parts of `andPartition` are monochromatic rectangles of `x && y`. -/
theorem isMonoRectangle_of_mem_parts_andPartition {R : Finset (Bool × Bool)}
    (hR : R ∈ andPartition.parts) : IsMonoRectangle (fun x y => x && y) R := by
  simp only [parts_andPartition, mem_insert, mem_singleton] at hR
  rcases hR with rfl | rfl | rfl
  · exact isMonoRectangle_product_iff.2 ⟨false, by decide⟩
  all_goals rw [singleton_product_singleton]; exact isMonoRectangle_singleton _ _

/-! ### Lower bounds for `x && y` -/

/-- The pairs `(false, true)` and `(true, false)` form a fooling set of `x && y` with value
`false`. -/
theorem isFoolingSet_and : IsFoolingSet (fun x y => x && y) false {(false, true), (true, false)} :=
  isFoolingSet_iff.2 (by decide)

/-- The pairs `(false, false)` and `(false, true)` do not form a fooling set of `x && y`: the
function is `false` at both crossed pairs. -/
example : ¬IsFoolingSet (fun x y => x && y) false {(false, false), (false, true)} := by
  rw [isFoolingSet_iff]
  decide

/-- The partition number of `x && y` is `3`. -/
theorem partitionNumber_and : partitionNumber (fun x y : Bool => x && y) = 3 := by
  refine le_antisymm ?_ ?_
  · refine (andPartition.partitionNumber_le_card_parts
      fun _ => isMonoRectangle_of_mem_parts_andPartition).trans_eq ?_
    rw [parts_andPartition]
    decide
  · exact card_add_one_le_partitionNumber_of_isFoolingSet isFoolingSet_and ⟨true, true, rfl⟩

/-- The communication complexity of `x && y` is `2`. -/
theorem commComplexity_and : commComplexity (fun x y : Bool => x && y) = 2 :=
  commComplexity_eq_add_one_of_isFoolingSet (n := 1) (by decide) isFoolingSet_and (by decide)
    ⟨true, true, rfl⟩

/-- The depth of `andProtocol` bounds the communication complexity of `x && y` from above. -/
example : commComplexity (fun x y : Bool => x && y) ≤ andProtocol.depth :=
  commComplexity_le_depth andProtocol eval_andProtocol

/-! ### `x && y` as the inner product of `1`-bit strings -/

/-- The inner product of two `1`-bit strings is the `and` of their bits. -/
@[simp]
theorem innerProduct_one (x y : Fin 1 → Bool) : innerProduct 1 x y = (x 0 && y 0) := by
  rw [← boolSign_inj, boolSign_innerProduct, Fin.prod_univ_one]

/-- The identification of a bit with a `1`-bit string. -/
abbrev bitEquiv : Bool ≃ (Fin 1 → Bool) :=
  (Equiv.funUnique (Fin 1) Bool).symm

/-- The communication matrix of `x && y` is that of the inner product of `1`-bit strings. -/
theorem commMatrix_and (R : Type*) [Zero R] [One R] :
    commMatrix R (fun x y : Bool => x && y) =
      (commMatrix R (innerProduct 1)).submatrix bitEquiv bitEquiv := by
  ext x y
  simp [innerProduct_one]

/-- Over `ℝ`, the `0`–`1` matrix of `x && y` has rank `1`. -/
theorem rank_commMatrix_and : (commMatrix ℝ fun x y : Bool => x && y).rank = 1 := by
  rw [commMatrix_and, Matrix.rank_submatrix, rank_commMatrix_innerProduct]
  rfl

/-- Over `ℝ`, the `0`–`1` matrix of the negation of `x && y` has full rank `2`. -/
theorem rank_commMatrix_not_and : (commMatrix ℝ fun x y : Bool => !(x && y)).rank = 2 := by
  have h : commMatrix ℝ (fun x y : Bool => !(x && y)) =
      (commMatrix ℝ fun x y => !innerProduct 1 x y).submatrix bitEquiv bitEquiv := by
    ext x y
    simp [innerProduct_one]
  rw [h, Matrix.rank_submatrix, rank_commMatrix_not_innerProduct]
  rfl

/-- For `x && y` the rank bound `rank M_f + rank M_¬f ≤ χ(f)` is an equality. -/
example : (commMatrix ℝ fun x y : Bool => x && y).rank +
    (commMatrix ℝ fun x y : Bool => !(x && y)).rank = partitionNumber fun x y : Bool => x && y := by
  rw [rank_commMatrix_and, rank_commMatrix_not_and, partitionNumber_and]

/-- The sign matrix of `x && y`, the Sylvester matrix `[[1, 1], [1, -1]]` in the order
`false, true`, is a Hadamard matrix. -/
theorem isHadamard_boolSign_and :
    (Matrix.of fun x y : Bool => boolSign (x && y)).IsHadamard := by
  have h : (Matrix.of fun x y : Bool => boolSign (x && y)) =
      (Matrix.of fun x y => boolSign (innerProduct 1 x y)).submatrix bitEquiv bitEquiv := by
    ext x y
    simp [innerProduct_one]
  rw [h, Matrix.isHadamard_submatrix_equiv_iff]
  exact isHadamard_innerProduct

/-- The square of the Sylvester matrix of order `2` is `2` times the identity matrix. -/
example : Matrix.of (fun x y : Bool => boolSign (x && y)) *
    Matrix.of (fun x y : Bool => boolSign (x && y)) = (2 : ℝ) • 1 := by
  ext x y
  cases x <;> cases y <;> norm_num [Matrix.mul_apply]

/-- The `0`–`1` matrix of `x && y` is not a Hadamard matrix: its entry at `(false, false)` is `0`,
which is not `±1`. -/
example : ¬(commMatrix ℝ fun x y : Bool => x && y).IsHadamard := fun h => by
  simpa [Unitary.mem_iff] using h.apply_mem false false

/-! ### Discrepancy of `x && y` -/

/-- Under the uniform distribution the discrepancy of `x && y` is `1/2`, attained by the whole
square. -/
theorem discrepancy_and :
    discrepancy (fun _ => (1 / 4 : ℝ)) (fun x y : Bool => x && y) = 1 / 2 := by
  refine le_antisymm (discrepancy_le_iff.2 fun A B => ?_) ?_
  · -- there are four sets of bits, so sixteen rectangles
    have hA : A ∈ (univ : Finset (Finset Bool)) := mem_univ A
    have hB : B ∈ (univ : Finset (Finset Bool)) := mem_univ B
    rw [show (univ : Finset (Finset Bool)) = {∅, {false}, {true}, univ} by decide] at hA hB
    simp only [mem_insert, mem_singleton] at hA hB
    rcases hA with rfl | rfl | rfl | rfl <;> rcases hB with rfl | rfl | rfl | rfl <;> norm_num
  · have h := abs_sum_le_discrepancy (fun _ => (1 / 4 : ℝ)) (fun x y : Bool => x && y) univ univ
    norm_num at h
    linarith

/-- The protocol of depth `0` that answers `false` errs exactly on `(true, true)`, of weight `1/4`
under the uniform distribution. -/
example : ∑ q : Bool × Bool with (leaf false : Protocol Bool Bool Bool).eval q.1 q.2 ≠ (q.1 && q.2),
    (1 / 4 : ℝ) = 1 / 4 := by
  simp only [eval_leaf]
  rw [show ({q : Bool × Bool | false ≠ (q.1 && q.2)} : Finset _) = {(true, true)} by decide]
  simp

/-- The distributional discrepancy bound `1 - 2 ε ≤ 2 ^ depth · disc(f)` is attained by the
protocol of depth `0` that answers `false` on `x && y`, with `ε = 1/4`. -/
example : 1 - 2 * (1 / 4 : ℝ) =
    2 ^ (leaf false : Protocol Bool Bool Bool).depth *
      discrepancy (fun _ => (1 / 4 : ℝ)) (fun x y : Bool => x && y) := by
  rw [depth_leaf, discrepancy_and]
  norm_num

/-- For a probability distribution on protocols of depth `0` that errs with probability at most
`ε` on every input of `x && y`, the public-coin discrepancy bound gives `ε ≥ 1/4`. -/
example {ι : Type*} [Fintype ι] (ps : ι → Protocol Bool Bool Bool) {w : ι → ℝ}
    (hw₀ : ∀ i, 0 ≤ w i) (hw : ∑ i, w i = 1) (hd : ∀ i, (ps i).depth = 0) {ε : ℝ}
    (hε : ∀ x y, ∑ i with (ps i).eval x y ≠ (x && y), w i ≤ ε) : 1 / 4 ≤ ε := by
  have h := one_sub_two_mul_le_two_pow_mul_discrepancy_of_publicCoin ps hw₀ hw
    (fun i => (hd i).le) hε (μ := fun _ => 1 / 4) (fun _ => by norm_num) (by norm_num)
  rw [discrepancy_and] at h
  linarith

/-- If a family of protocols of depth `0` with weights of total `1` errs with weight at most `ε` on
every input of `x && y`, then `ε ≥ 1/2`: each protocol is a leaf, and it errs at exactly one of the
inputs `(false, false)` and `(true, true)`. So for protocols of depth `0` the public-coin
discrepancy bound `ε ≥ 1/4` is not attained. The weights may be negative. -/
theorem one_half_le_of_depth_eq_zero {ι : Type*} [Fintype ι] (ps : ι → Protocol Bool Bool Bool)
    {w : ι → ℝ} (hw : ∑ i, w i = 1) (hd : ∀ i, (ps i).depth = 0) {ε : ℝ}
    (hε : ∀ x y, ∑ i with (ps i).eval x y ≠ (x && y), w i ≤ ε) : 1 / 2 ≤ ε := by
  choose z hz using fun i => depth_eq_zero_iff.1 (hd i)
  have hff := hε false false
  have htt := hε true true
  simp only [hz, eval_leaf, Bool.and_self] at hff htt
  -- the protocols that err at `(false, false)` are those that do not err at `(true, true)`
  have h := sum_filter_add_sum_filter_not univ (fun i => z i ≠ false) w
  simp only [ne_eq, Bool.not_eq_false, hw] at h hff htt
  linarith

end TauCeti.Examples.CommunicationComplexity
