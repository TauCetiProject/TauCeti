/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Numerics.Interval.Expression
public import TauCeti.Numerics.Interval.OutwardRounding

-- The inclusion principle is proved by structural induction on the expression, which unfolds the
-- natural extension `IntervalExpr.enclosure` at each constructor; its body is not exposed.
import all TauCeti.Numerics.Interval.Expression

/-!
# Rounded evaluation of real expressions and the floating-point inclusion principle

Floating-point interval arithmetic evaluates an expression on a box by rounding outward after
every step. For roundings `rd`, `ru` with values in `EReal` and a family `φ` of set functions
standing for the enclosures of the standard functions, `IntervalExpr.roundedEnclosure rd ru φ X e`
is the set obtained from the expression `e` and the box `X` as follows: every input interval and
every constant is rounded outward, every arithmetic operation is the outward rounding of the
exact operation on the rounded arguments, and a unary function `f` is replaced by `φ f`.

The inclusion principle states that rounding never loses a value. If the roundings are faithful,
`rd x ≤ x ≤ ru x`, and `f '' S ⊆ φ f S` for all `f` and `S`, then the natural interval extension
`e.enclosure X` lies in the rounded evaluation; since the range of `e` over the box lies in the
natural extension, the rounded evaluation encloses the range. The directed roundings of a
floating-point format are faithful, also on overflow, where the rounded evaluation becomes an
unbounded set.

## Main definitions

* `TauCeti.IntervalExpr.roundedEnclosure rd ru φ X e`: the rounded evaluation of `e` on the box
  `X`, with one evaluation lemma for each constructor (`roundedEnclosure_var`,
  `roundedEnclosure_const`, `roundedEnclosure_add`, `roundedEnclosure_sub`,
  `roundedEnclosure_mul`, `roundedEnclosure_div`, `roundedEnclosure_unary`).

## Main results

* `TauCeti.IntervalExpr.enclosure_subset_roundedEnclosure`: for faithful roundings and enclosures
  `φ` of the unary functions, the natural extension lies in the rounded evaluation.
* `TauCeti.IntervalExpr.eval_mem_roundedEnclosure`: under the same hypotheses, every value of the
  expression on the box lies in the rounded evaluation.
* `TauCeti.IntervalExpr.image_subset_enclosure_subset_roundedEnclosure`: the floating-point
  inclusion principle, for the directed roundings of a floating-point format.

## References

* S. M. Rump, *Verification methods: rigorous results using floating-point arithmetic*, Acta
  Numerica 19 (2010), (5.15) and the inclusion principle, pp. 313–314.
* J.-M. Muller et al., *Handbook of Floating-Point Arithmetic*, 2nd ed. (2018), §12.3.1, p. 465.
-/

public section

noncomputable section

namespace TauCeti

namespace IntervalExpr

variable {ι : Type*} {rd ru : ℝ → EReal} {φ : (ℝ → ℝ) → Set ℝ → Set ℝ}
  {X : ι → NonemptyInterval ℝ}

/-- The rounded evaluation of an expression on the box `X`: input intervals and constants are
rounded outward by `rd` and `ru`, each arithmetic operation is the outward rounding of the exact
operation on the rounded arguments, and a unary function `f` is replaced by the set function
`φ f` (its domain plays no role). No rounding is applied after `φ f`. -/
def roundedEnclosure (rd ru : ℝ → EReal) (φ : (ℝ → ℝ) → Set ℝ → Set ℝ)
    (X : ι → NonemptyInterval ℝ) : IntervalExpr ι → Set ℝ
  | .var i => outward rd ru (X i)
  | .const c => outward rd ru {c}
  | .add a b => outward rd ru (Set.image2 (· + ·) (a.roundedEnclosure rd ru φ X)
      (b.roundedEnclosure rd ru φ X))
  | .sub a b => outward rd ru (Set.image2 (· - ·) (a.roundedEnclosure rd ru φ X)
      (b.roundedEnclosure rd ru φ X))
  | .mul a b => outward rd ru (Set.image2 (· * ·) (a.roundedEnclosure rd ru φ X)
      (b.roundedEnclosure rd ru φ X))
  | .div a b => outward rd ru (Set.image2 (· / ·) (a.roundedEnclosure rd ru φ X)
      (b.roundedEnclosure rd ru φ X))
  | .unary f _ a => φ f (a.roundedEnclosure rd ru φ X)

/-- The rounded evaluation of a variable is the outward rounding of its interval. -/
@[simp]
theorem roundedEnclosure_var (i : ι) :
    (var i).roundedEnclosure rd ru φ X = outward rd ru (X i) := by
  rw [roundedEnclosure]

/-- The rounded evaluation of a constant is the outward rounding of the singleton. -/
@[simp]
theorem roundedEnclosure_const (c : ℝ) :
    (const c : IntervalExpr ι).roundedEnclosure rd ru φ X = outward rd ru {c} := by
  rw [roundedEnclosure]

/-- The rounded evaluation of a sum is the outward rounding of the set of sums of the rounded
evaluations. -/
@[simp]
theorem roundedEnclosure_add (a b : IntervalExpr ι) :
    (add a b).roundedEnclosure rd ru φ X = outward rd ru
      (Set.image2 (· + ·) (a.roundedEnclosure rd ru φ X) (b.roundedEnclosure rd ru φ X)) := by
  rw [roundedEnclosure]

/-- The rounded evaluation of a difference is the outward rounding of the set of differences of
the rounded evaluations. -/
@[simp]
theorem roundedEnclosure_sub (a b : IntervalExpr ι) :
    (sub a b).roundedEnclosure rd ru φ X = outward rd ru
      (Set.image2 (· - ·) (a.roundedEnclosure rd ru φ X) (b.roundedEnclosure rd ru φ X)) := by
  rw [roundedEnclosure]

/-- The rounded evaluation of a product is the outward rounding of the set of products of the
rounded evaluations. -/
@[simp]
theorem roundedEnclosure_mul (a b : IntervalExpr ι) :
    (mul a b).roundedEnclosure rd ru φ X = outward rd ru
      (Set.image2 (· * ·) (a.roundedEnclosure rd ru φ X) (b.roundedEnclosure rd ru φ X)) := by
  rw [roundedEnclosure]

/-- The rounded evaluation of a quotient is the outward rounding of the set of quotients of the
rounded evaluations (with `x / 0 = 0`). -/
@[simp]
theorem roundedEnclosure_div (a b : IntervalExpr ι) :
    (div a b).roundedEnclosure rd ru φ X = outward rd ru
      (Set.image2 (· / ·) (a.roundedEnclosure rd ru φ X) (b.roundedEnclosure rd ru φ X)) := by
  rw [roundedEnclosure]

/-- The rounded evaluation of a unary function `f` applies the set function `φ f` to the rounded
evaluation of the argument. -/
@[simp]
theorem roundedEnclosure_unary (f : ℝ → ℝ) (dom : Set ℝ) (a : IntervalExpr ι) :
    (unary f dom a).roundedEnclosure rd ru φ X = φ f (a.roundedEnclosure rd ru φ X) := by
  rw [roundedEnclosure]

/-- **Inclusion principle for faithful roundings.** If `rd x ≤ x ≤ ru x` for every real `x` and
`φ f S` contains `f '' S` for all `f` and `S`, then the natural interval extension of an
expression lies in its rounded evaluation. -/
theorem enclosure_subset_roundedEnclosure (hrd : ∀ x : ℝ, rd x ≤ (x : EReal))
    (hru : ∀ x : ℝ, (x : EReal) ≤ ru x) (hφ : ∀ f S, f '' S ⊆ φ f S) (e : IntervalExpr ι)
    (X : ι → NonemptyInterval ℝ) : e.enclosure X ⊆ e.roundedEnclosure rd ru φ X := by
  have hout (S : Set ℝ) : S ⊆ outward rd ru S := subset_outward (fun x _ ↦ hrd x) fun x _ ↦ hru x
  induction e with
  | var i => simpa only [enclosure, roundedEnclosure_var] using hout (X i)
  | const c => simpa only [enclosure, roundedEnclosure_const] using hout {c}
  | add a b ha hb =>
    simpa only [enclosure, roundedEnclosure_add] using (Set.image2_subset ha hb).trans (hout _)
  | sub a b ha hb =>
    simpa only [enclosure, roundedEnclosure_sub] using (Set.image2_subset ha hb).trans (hout _)
  | mul a b ha hb =>
    simpa only [enclosure, roundedEnclosure_mul] using (Set.image2_subset ha hb).trans (hout _)
  | div a b ha hb =>
    simpa only [enclosure, roundedEnclosure_div] using (Set.image2_subset ha hb).trans (hout _)
  | unary f dom a ha =>
    simpa only [enclosure, roundedEnclosure_unary] using (Set.image_mono ha).trans (hφ f _)

/-- For faithful roundings and enclosures `φ f S ⊇ f '' S` of the unary functions, every value of
an expression at a point of the box lies in its rounded evaluation. -/
theorem eval_mem_roundedEnclosure (hrd : ∀ x : ℝ, rd x ≤ (x : EReal))
    (hru : ∀ x : ℝ, (x : EReal) ≤ ru x) (hφ : ∀ f S, f '' S ⊆ φ f S) (e : IntervalExpr ι)
    {x : ι → ℝ} (hx : x ∈ box X) : e.eval x ∈ e.roundedEnclosure rd ru φ X :=
  enclosure_subset_roundedEnclosure hrd hru hφ e X (e.eval_mem_enclosure hx)

/-- **Floating-point inclusion principle.** For the directed roundings `rd`, `ru` of a
floating-point format and enclosures `φ f S ⊇ f '' S` of the unary functions, the range of an
expression over a box lies in its natural interval extension, which lies in its rounded
evaluation. On overflow the rounded evaluation is unbounded and the inclusions still hold. -/
theorem image_subset_enclosure_subset_roundedEnclosure (F : FloatingPointFormat)
    {rd ru : ℝ → EReal} (hd : F.IsRounding .down rd) (hu : F.IsRounding .up ru)
    (φ : (ℝ → ℝ) → Set ℝ → Set ℝ) (hφ : ∀ f S, f '' S ⊆ φ f S) (e : IntervalExpr ι)
    (X : ι → NonemptyInterval ℝ) :
    e.eval '' box X ⊆ e.enclosure X ∧ e.enclosure X ⊆ e.roundedEnclosure rd ru φ X :=
  ⟨Set.image_subset_iff.2 fun _ hx ↦ e.eval_mem_enclosure hx,
    enclosure_subset_roundedEnclosure hd.down_le hu.le_up hφ e X⟩

end IntervalExpr

end TauCeti
