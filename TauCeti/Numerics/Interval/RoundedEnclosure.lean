/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Numerics.Interval.Expression
public import TauCeti.Numerics.Interval.OutwardRounding

/-!
# Rounded evaluation of interval expressions

A computer evaluates the natural interval extension of an expression with floating-point
endpoints: the input intervals and the constants are rounded outward, the result of each
arithmetic operation is rounded outward before it is used, and each standard function is
evaluated by a library routine that returns some enclosure of its exact range. This file models
that computation as the set `IntervalExpr.roundedEnclosure rd ru φ X e`, for roundings
`rd, ru : ℝ → EReal` and a set-valued evaluator `φ f` for each standard function `f`.

The floating-point inclusion principle says that this computation cannot lose a value: if the
roundings are faithful (`rd x ≤ x ≤ ru x`, which holds for the directed roundings of a
floating-point format by `FloatingPointFormat.IsRounding.down_le` and
`FloatingPointFormat.IsRounding.le_up`) and every `φ f` encloses the exact image, then the natural
extension, and hence every value of the expression on the box, lies in the rounded evaluation.
Overflow does not break this: an endpoint rounded to `⊥` or `⊤` makes that outward-rounding step
unbounded, not wrong.

## Main definitions

* `TauCeti.IntervalExpr.roundedEnclosure rd ru φ X e`: rounded evaluation of `e` on the box `X`.

## Main results

* `TauCeti.IntervalExpr.enclosure_subset_roundedEnclosure`: the natural extension lies in the
  rounded evaluation.
* `TauCeti.IntervalExpr.eval_mem_roundedEnclosure`: every value of the expression at a point of
  the box lies in the rounded evaluation.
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

variable {ι : Type*}

/-- Rounded evaluation of an expression on the box `X`: each input interval and each constant is
rounded outward by `rd` and `ru`, each arithmetic operation is the outward rounding of the exact
operation on the rounded arguments, and each standard function `f` is evaluated by the supplied
set map `φ f`. With the directed roundings of a floating-point format this models interval
arithmetic with floating-point endpoints, where `φ f` is the enclosure that a library routine for
`f` returns. -/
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

section roundedEnclosure

variable (rd ru : ℝ → EReal) (φ : (ℝ → ℝ) → Set ℝ → Set ℝ) (X : ι → NonemptyInterval ℝ)

@[simp]
theorem roundedEnclosure_var (i : ι) :
    (var i).roundedEnclosure rd ru φ X = outward rd ru (X i) := (rfl)

@[simp]
theorem roundedEnclosure_const (c : ℝ) :
    (const c : IntervalExpr ι).roundedEnclosure rd ru φ X = outward rd ru {c} := (rfl)

@[simp]
theorem roundedEnclosure_add (a b : IntervalExpr ι) :
    (a.add b).roundedEnclosure rd ru φ X = outward rd ru
      (Set.image2 (· + ·) (a.roundedEnclosure rd ru φ X) (b.roundedEnclosure rd ru φ X)) :=
  (rfl)

@[simp]
theorem roundedEnclosure_sub (a b : IntervalExpr ι) :
    (a.sub b).roundedEnclosure rd ru φ X = outward rd ru
      (Set.image2 (· - ·) (a.roundedEnclosure rd ru φ X) (b.roundedEnclosure rd ru φ X)) :=
  (rfl)

@[simp]
theorem roundedEnclosure_mul (a b : IntervalExpr ι) :
    (a.mul b).roundedEnclosure rd ru φ X = outward rd ru
      (Set.image2 (· * ·) (a.roundedEnclosure rd ru φ X) (b.roundedEnclosure rd ru φ X)) :=
  (rfl)

@[simp]
theorem roundedEnclosure_div (a b : IntervalExpr ι) :
    (a.div b).roundedEnclosure rd ru φ X = outward rd ru
      (Set.image2 (· / ·) (a.roundedEnclosure rd ru φ X) (b.roundedEnclosure rd ru φ X)) :=
  (rfl)

@[simp]
theorem roundedEnclosure_unary (f : ℝ → ℝ) (dom : Set ℝ) (a : IntervalExpr ι) :
    (unary f dom a).roundedEnclosure rd ru φ X = φ f (a.roundedEnclosure rd ru φ X) := (rfl)

end roundedEnclosure

variable {rd ru : ℝ → EReal} {φ : (ℝ → ℝ) → Set ℝ → Set ℝ}

/-- **Floating-point inclusion principle.** If the roundings are faithful, `rd x ≤ x ≤ ru x`, and
each standard-function evaluator `φ f` contains the exact image `f '' S` of every set `S`, then the
natural interval extension lies in the rounded evaluation. The directed roundings of a
floating-point format are faithful by `FloatingPointFormat.IsRounding.down_le` and
`FloatingPointFormat.IsRounding.le_up`. -/
theorem enclosure_subset_roundedEnclosure (hrd : ∀ x : ℝ, rd x ≤ (x : EReal))
    (hru : ∀ x : ℝ, (x : EReal) ≤ ru x) (hφ : ∀ f S, f '' S ⊆ φ f S) (e : IntervalExpr ι)
    (X : ι → NonemptyInterval ℝ) : e.enclosure X ⊆ e.roundedEnclosure rd ru φ X := by
  have hout (S : Set ℝ) : S ⊆ outward rd ru S :=
    subset_outward (fun x _ ↦ hrd x) (fun x _ ↦ hru x)
  induction e with
  | var i =>
    rw [enclosure_var, roundedEnclosure_var]
    exact hout _
  | const c =>
    rw [enclosure_const, roundedEnclosure_const]
    exact hout _
  | add a b ha hb | sub a b ha hb | mul a b ha hb | div a b ha hb =>
    simp only [enclosure_add, enclosure_sub, enclosure_mul, enclosure_div, roundedEnclosure_add,
      roundedEnclosure_sub, roundedEnclosure_mul, roundedEnclosure_div]
    exact (Set.image2_subset ha hb).trans (hout _)
  | unary f dom a ha =>
    rw [enclosure_unary, roundedEnclosure_unary]
    exact (Set.image_mono ha).trans (hφ f _)

/-- **Floating-point inclusion principle, pointwise.** Under the hypotheses of
`enclosure_subset_roundedEnclosure`, the value of the expression at every point of the box lies in
the rounded evaluation. -/
theorem eval_mem_roundedEnclosure (hrd : ∀ x : ℝ, rd x ≤ (x : EReal))
    (hru : ∀ x : ℝ, (x : EReal) ≤ ru x) (hφ : ∀ f S, f '' S ⊆ φ f S) (e : IntervalExpr ι)
    {X : ι → NonemptyInterval ℝ} {x : ι → ℝ} (hx : x ∈ box X) :
    e.eval x ∈ e.roundedEnclosure rd ru φ X :=
  enclosure_subset_roundedEnclosure hrd hru hφ e X (e.eval_mem_enclosure hx)

/-- **Floating-point inclusion principle.** For the directed roundings `rd`, `ru` of a
floating-point format and enclosures `φ f S ⊇ f '' S` of the unary functions, the range of an
expression over a box lies in its natural interval extension, which lies in its rounded
evaluation. The inclusions hold also on overflow. -/
theorem image_subset_enclosure_subset_roundedEnclosure (F : FloatingPointFormat)
    {rd ru : ℝ → EReal} (hd : F.IsRounding .down rd) (hu : F.IsRounding .up ru)
    (φ : (ℝ → ℝ) → Set ℝ → Set ℝ) (hφ : ∀ f S, f '' S ⊆ φ f S) (e : IntervalExpr ι)
    (X : ι → NonemptyInterval ℝ) :
    e.eval '' box X ⊆ e.enclosure X ∧ e.enclosure X ⊆ e.roundedEnclosure rd ru φ X :=
  ⟨Set.image_subset_iff.2 fun _ hx ↦ e.eval_mem_enclosure hx,
    enclosure_subset_roundedEnclosure hd.down_le hu.le_up hφ e X⟩

end IntervalExpr

end TauCeti
