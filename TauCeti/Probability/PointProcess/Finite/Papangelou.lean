/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Fin

/-!
# Hereditary functions and the Papangelou intensity

A function `f` on the finite subsets of a type `α`, such as the unnormalised density of a finite
point process, is *hereditary* if its support is closed under taking subsets: `f x ≠ 0` and
`y ⊆ x` give `f y ≠ 0` (Møller and Waagepetersen, (6.9)). Its *Papangelou intensity*
`papangelou f x ξ` is the ratio `f (x ∪ {ξ}) / f x`; the configuration comes first and the point
second, and in a group with zero the ratio is `0` where `f x = 0` (Møller and Waagepetersen,
Definition 6.1). The values may lie in any group with zero, such as `ℝ≥0` or `ℝ`.

## Main results

* `TauCeti.Probability.IsHereditary`: hereditary functions on finite sets.
* `TauCeti.Probability.papangelou`: the Papangelou intensity.
* `TauCeti.Probability.IsHereditary.papangelou_mul`: for hereditary `f`,
  `papangelou f x ξ * f x = f (x ∪ {ξ})`.
* `TauCeti.Probability.eq_mul_prod_papangelou`: a hereditary `f` is `f ∅` times the product of
  its Papangelou intensities along any list of points, repetitions allowed (van Lieshout (2019),
  Theorem 4.3, p. 109).
* `TauCeti.Probability.IsHereditary.mul_apply_empty_eq_of_papangelou_eq`: hereditary functions
  with the same Papangelou intensities at `x` are proportional there, `f x * g ∅ = g x * f ∅`.

## References

* J. Møller and R. P. Waagepetersen, *Statistical Inference and Simulation for Spatial Point
  Processes*, Chapman & Hall/CRC, 2004, Chapter 6.
* M. N. M. van Lieshout, *Theory of Spatial Statistics*, Chapman & Hall/CRC, 2019, Chapter 4.

The definitions are adapted from `MSSS/GibbsPointProcesses/Finite.lean` of
https://github.com/bjbraams/lean-MSSS.
-/

public section

namespace TauCeti.Probability

variable {α M : Type*}

section Hereditary

variable [Zero M] {f : Finset α → M}

/-- A function on finite sets is *hereditary* if its support is closed under taking subsets:
`f x ≠ 0` and `y ⊆ x` give `f y ≠ 0`. -/
def IsHereditary (f : Finset α → M) : Prop :=
  ∀ x y, y ⊆ x → f x ≠ 0 → f y ≠ 0

theorem isHereditary_def : IsHereditary f ↔ ∀ x y, y ⊆ x → f x ≠ 0 → f y ≠ 0 :=
  Iff.rfl

/-- A hereditary function is nonzero on every subset of a set where it is nonzero. -/
theorem IsHereditary.ne_zero (hf : IsHereditary f) {x y : Finset α} (hyx : y ⊆ x)
    (hx : f x ≠ 0) : f y ≠ 0 :=
  hf x y hyx hx

/-- A hereditary function vanishes on every superset of a set where it vanishes. -/
theorem IsHereditary.eq_zero_of_subset (hf : IsHereditary f) {x y : Finset α} (hyx : y ⊆ x)
    (hy : f y = 0) : f x = 0 :=
  not_not.mp fun hx ↦ hf x y hyx hx hy

end Hereditary

section Papangelou

variable [DecidableEq α]

/-- The *Papangelou intensity* `f (x ∪ {ξ}) / f x` of a function `f` on finite sets, at the
configuration `x` and the point `ξ`. In a group with zero it is `0` where `f x = 0`. -/
def papangelou [GroupWithZero M] (f : Finset α → M) (x : Finset α) (ξ : α) : M :=
  f (insert ξ x) / f x

section GroupWithZero

variable [GroupWithZero M] {f : Finset α → M} {x : Finset α} {ξ : α}

theorem papangelou_def : papangelou f x ξ = f (insert ξ x) / f x :=
  (rfl)

/-- The Papangelou intensity vanishes where the function vanishes, whatever its value at
`x ∪ {ξ}`. -/
theorem papangelou_of_eq_zero (hx : f x = 0) : papangelou f x ξ = 0 := by
  rw [papangelou_def, hx, div_zero]

/-- The Papangelou intensity at a point already in the configuration is `1` where the function
is nonzero. -/
theorem papangelou_of_mem (hξ : ξ ∈ x) (hx : f x ≠ 0) : papangelou f x ξ = 1 := by
  rw [papangelou_def, Finset.insert_eq_of_mem hξ, div_self hx]

/-- For a hereditary function, multiplying by the Papangelou intensity adds the point:
`papangelou f x ξ * f x = f (x ∪ {ξ})`. -/
theorem IsHereditary.papangelou_mul (hf : IsHereditary f) (x : Finset α) (ξ : α) :
    papangelou f x ξ * f x = f (insert ξ x) := by
  by_cases hx : f x = 0
  · rw [hx, mul_zero, hf.eq_zero_of_subset (Finset.subset_insert ξ x) hx]
  · rw [papangelou_def, div_mul_cancel₀ _ hx]

end GroupWithZero

/-- A hereditary function is `f ∅` times the product of its Papangelou intensities along any
list of points: `f {x₁, …, xₙ} = f ∅ * ∏ᵢ papangelou f {x₁, …, x_{i-1}} xᵢ`. Repeated entries
are allowed; where `f {x₁, …, xₙ} = 0` both sides vanish. -/
theorem eq_mul_prod_papangelou [CommGroupWithZero M] {f : Finset α → M}
    (hf : IsHereditary f) (l : List α) :
    f l.toFinset = f ∅ * ∏ i : Fin l.length, papangelou f (l.take i).toFinset l[i] := by
  induction l using List.reverseRecOn with
  | nil => simp
  | append_singleton l a ih =>
    have hl : (l ++ [a]).toFinset = insert a l.toFinset := by
      ext; simp
    have hn : l.length + 1 = (l ++ [a]).length := by simp
    rw [hl, ← hf.papangelou_mul, ih, ← Fin.prod_congr' _ hn,
      Fin.prod_univ_castSucc, mul_comm, mul_assoc]
    congr 2
    · refine Finset.prod_congr rfl fun i _ ↦ ?_
      simp [List.take_append_of_le_length i.isLt.le, List.getElem_append_left]
    · simp

/-- Two hereditary functions whose Papangelou intensities agree at each point `ξ` of `x` and
each subset of `x` not containing `ξ` are proportional at `x`: `f x * g ∅ = g x * f ∅`. -/
theorem IsHereditary.mul_apply_empty_eq_of_papangelou_eq [CommGroupWithZero M]
    {f g : Finset α → M} (hf : IsHereditary f) (hg : IsHereditary g) {x : Finset α}
    (h : ∀ ξ ∈ x, ∀ y ⊆ x, ξ ∉ y → papangelou f y ξ = papangelou g y ξ) :
    f x * g ∅ = g x * f ∅ := by
  set l := x.toList
  have hprod : ∏ i : Fin l.length, papangelou f (l.take i).toFinset l[i] =
      ∏ i : Fin l.length, papangelou g (l.take i).toFinset l[i] := by
    refine Finset.prod_congr rfl fun i _ ↦ h _ (Finset.mem_toList.1 (List.getElem_mem _)) _
      (fun a ha ↦ Finset.mem_toList.1 (List.mem_of_mem_take (List.mem_toFinset.1 ha))) ?_
    rw [List.mem_toFinset, List.mem_take_iff_getElem]
    rintro ⟨j, hj, he⟩
    exact (Nat.lt_min.1 hj).1.ne ((x.nodup_toList.getElem_inj_iff).1 he)
  rw [← x.toList_toFinset, eq_mul_prod_papangelou hf, eq_mul_prod_papangelou hg, hprod,
    mul_right_comm, mul_right_comm (g ∅), mul_comm (f ∅)]

end Papangelou

end TauCeti.Probability
