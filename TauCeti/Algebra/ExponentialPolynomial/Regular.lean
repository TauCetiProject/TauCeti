/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.LinearRecurrence.ExponentialPolynomial
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Algebra.Group.Hom.Basic

/-!
# Extension of exponential polynomials

A regular function of a character and an additive parameter is determined by
its values on the natural powers of `generator`. This uniqueness result lets
polynomial relations on natural samples extend to every point of `Point`.

## References

* D. W. Morris, *Ratner's Theorems on Unipotent Flows*, §4.3, Proposition 4.3.3 and
  Theorem 4.3.4, pp. 131–132, for the real Jordan factors in an algebraic group.
  The interpolation argument here uses exponential polynomials.
-/

public section

open Polynomial

namespace TauCeti.ExponentialPolynomial

/-- A character evaluates the exponential factors. The second coordinate
evaluates the polynomial factors. -/
abbrev Point := (ℂˣ →* ℂˣ) × Multiplicative ℂ

theorem Point.ext {z w : Point} (h₁ : ∀ a, (z.1 a : ℂ) = (w.1 a : ℂ))
    (h₂ : z.2.toAdd = w.2.toAdd) : z = w :=
  Prod.ext (MonoidHom.ext fun a ↦ Units.ext (h₁ a)) (Multiplicative.toAdd.injective h₂)

noncomputable section

/-- The point `(id, ofAdd 1)`. Its `n`th power evaluates exponential polynomials at `n`. -/
def generator : Point := (MonoidHom.id _, Multiplicative.ofAdd 1)

@[simp] theorem generator_fst : generator.1 = MonoidHom.id _ := (rfl)

@[simp] theorem generator_snd : generator.2.toAdd = 1 := (rfl)

theorem generator_pow_fst (n : ℕ) (a : ℂˣ) :
    ((generator ^ n).1 a : ℂ) = (a : ℂ) ^ n := by
  simp [generator]

theorem generator_pow_snd (n : ℕ) :
    (generator ^ n).2.toAdd = (n : ℂ) := by
  simp [generator]

/-- Finite sums of products of a character value and a polynomial. -/
inductive Regular : (Point → ℂ) → Prop
  /-- One exponential factor times one polynomial. -/
  | atom (a : ℂˣ) (p : ℂ[X]) : Regular (fun z ↦ (z.1 a : ℂ) * p.eval z.2.toAdd)
  /-- Addition of two expressions. -/
  | add {f g : Point → ℂ} : Regular f → Regular g → Regular (fun z ↦ f z + g z)

namespace Regular

variable {f g : Point → ℂ}

theorem const (c : ℂ) : Regular (fun _ ↦ c) := by
  simpa using atom 1 (C c)

theorem mul (hf : Regular f) (hg : Regular g) : Regular (fun z ↦ f z * g z) := by
  induction hf with
  | add _ _ ih jh => simpa only [add_mul] using add ih jh
  | atom a p =>
    induction hg with
    | add _ _ ih jh => simpa only [mul_add] using add ih jh
    | atom b q =>
      convert atom (a * b) (p * q) using 1
      funext z
      rw [map_mul, Units.val_mul, eval_mul]
      ring

theorem neg (hf : Regular f) : Regular (fun z ↦ -f z) := by
  simpa using (const (-1)).mul hf

theorem sub (hf : Regular f) (hg : Regular g) : Regular (fun z ↦ f z - g z) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem sum {ι : Type*} (s : Finset ι) {f : ι → Point → ℂ}
    (h : ∀ i ∈ s, Regular (f i)) : Regular (fun z ↦ ∑ i ∈ s, f i z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const 0
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

theorem translate (hf : Regular f) (w : Point) : Regular (fun z ↦ f (z * w)) := by
  induction hf with
  | add _ _ ih jh => exact ih.add jh
  | atom a p =>
    convert (atom a (taylor w.2.toAdd p)).mul (const (w.1 a : ℂ)) using 1
    funext z
    simp only [Prod.fst_mul, Prod.snd_mul, MonoidHom.mul_apply, Units.val_mul, taylor_eval,
      toAdd_mul]
    ring

private theorem grouped (hf : Regular f) :
    ∃ (s : Finset ℂˣ) (p : ℂˣ → ℂ[X]), ∀ t : Finset ℂˣ, s ⊆ t → ∀ z : Point,
      f z = ∑ a ∈ t, (z.1 a : ℂ) * (p a).eval z.2.toAdd := by
  classical
  induction hf with
  | atom a p =>
    refine ⟨{a}, fun b ↦ if b = a then p else 0, fun t ht z ↦ ?_⟩
    have ha := Finset.singleton_subset_iff.mp ht
    rw [Finset.sum_eq_single_of_mem a ha]
    · simp
    · intro b _ hb
      simp [hb]
  | add _ _ ih jh =>
    obtain ⟨s, p, hp⟩ := ih
    obtain ⟨t, q, hq⟩ := jh
    refine ⟨s ∪ t, fun a ↦ p a + q a, fun u hu z ↦ ?_⟩
    simp only [hp u (Finset.union_subset_iff.mp hu).1, hq u (Finset.union_subset_iff.mp hu).2,
      eval_add, mul_add, Finset.sum_add_distrib]

/-- The natural samples determine a regular function. -/
theorem eq_zero_of_forall_generator_pow (hf : Regular f)
    (h : ∀ n : ℕ, f (generator ^ n) = 0) (z : Point) :
    f z = 0 := by
  classical
  obtain ⟨s, p, hp⟩ := hf.grouped
  have he (n : ℕ) : ∑ a ∈ s, (a : ℂ) ^ n * (p a).eval (n : ℂ) = 0 := by
    simpa only [hp s (Finset.Subset.refl _), generator_pow_fst, generator_pow_snd] using h n
  let q : ℂ → ℂ[X] := Function.extend Units.val p 0
  have hq (a : ℂˣ) : q a = p a := Units.val_injective.extend_apply p 0 a
  have hz : ∀ a ∈ s.image Units.val, q a = 0 := by
    apply TauCeti.eq_zero_of_sum_eval_mul_pow_eq_zero
    · intro a ha
      obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp ha
      exact u.ne_zero
    intro n
    rw [Finset.sum_image Units.val_injective.injOn]
    simpa only [hq, mul_comm] using he n
  rw [hp s (Finset.Subset.refl _)]
  refine Finset.sum_eq_zero fun a ha ↦ ?_
  rw [← hq, hz _ (Finset.mem_image_of_mem _ ha), eval_zero, mul_zero]

theorem eq_of_forall_generator_pow (hf : Regular f) (hg : Regular g)
    (h : ∀ n : ℕ, f (generator ^ n) = g (generator ^ n)) (z : Point) : f z = g z :=
  sub_eq_zero.mp ((hf.sub hg).eq_zero_of_forall_generator_pow (fun n ↦ sub_eq_zero.mpr (h n)) z)

end Regular

end

end TauCeti.ExponentialPolynomial
