/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.FreeMagma.Basic
public import TauCeti.NumericalAnalysis.FloatingPoint.RoundingError
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Rounding errors of summation in any order

Every summation scheme that repeatedly replaces two summands by their computed sum is the
evaluation of a binary tree whose leaves are the terms, that is, of an element `t` of the free
additive magma `FreeAddMagma ι`. Recursive summation in any order, pairwise summation and
insertion summation are instances. `t.roundedSum rnd x` evaluates the tree on `x : ι → ℝ` with
one rounding `rnd` at each addition, and the exact sum is Mathlib's `FreeAddMagma.lift x t`.

The analysis is format-free: `rnd` is an arbitrary map `ℝ → ℝ`, and the hypothesis
`t.HasStableEvaluation rnd x u` asks for the standard model `HasRelativeError u` only at the
additions the evaluation performs. Under it, each term of the computed sum carries at most
`t.height` rounding factors, which gives the backward and forward error bounds with the constant
`γ_height = roundingGamma u t.height`. The height of a tree with `n` leaves is at most `n - 1`,
and it is `r` for pairwise summation of `2 ^ r` terms. Under the inverse model
`t.HasInverseRelativeError rnd x u` at each addition, the error is bounded a posteriori by `u`
times the sum of the absolute values of the computed partial sums.

## Main definitions

* `FreeAddMagma.roundedSum rnd x t`: evaluation of the tree `t` with one rounding at each addition.
* `FreeAddMagma.HasStableEvaluation rnd x u t`: the standard model at each addition.
* `FreeAddMagma.HasInverseRelativeError rnd x u t`: the inverse model at each addition.
* `FreeAddMagma.sumAbsPartialSums rnd x t`: the sum of the absolute values of the computed
  partial sums.

## Main results

Here `y = t.roundedSum rnd x` is the computed sum and `S` the exact sum.

* `FreeAddMagma.exists_roundedSum_eq_lift_mul`, `FreeAddMagma.exists_roundedSum_eq_sum_mul`:
  backward error, the computed sum is `∑ xᵢ (1 + εᵢ)` with `|εᵢ| ≤ γ_height`.
* `FreeAddMagma.abs_roundedSum_sub_lift_le`, `FreeAddMagma.abs_roundedSum_sub_sum_le`: forward
  error, `|y - S| ≤ γ_height ∑ |xᵢ|`.
* `FreeAddMagma.abs_roundedSum_sub_sum_le_card`: `|y - S| ≤ γ_{n-1} ∑ |xᵢ|` for `n` terms.
* `FreeAddMagma.abs_roundedSum_balanced_sub_sum_le`: pairwise summation of `2 ^ r` terms has
  `|y - S| ≤ γ_r ∑ |xᵢ|`.
* `FreeAddMagma.abs_roundedSum_sub_lift_le_sumAbsPartialSums`: the a posteriori bound
  `|y - S| ≤ u ∑ |Tᵢ|` over the computed partial sums `Tᵢ`.

## References

* N. J. Higham, *Accuracy and Stability of Numerical Algorithms*, 1st ed., SIAM, 1996,
  Algorithm 4.1, p. 89, (4.2)–(4.4), p. 90, and (4.6), p. 92.
* J.-M. Muller et al., *Handbook of Floating-Point Arithmetic*, 2nd ed., Birkhäuser, 2018,
  (5.5), p. 168, and (5.13), p. 178.
* S. M. Rump, Verification methods: rigorous results using floating-point arithmetic,
  *Acta Numerica* 19 (2010), 287–449, (2.5), p. 303.

The forward error bound in the height form and the a posteriori bound were formalized, for a
summation-tree type of its own, in `lean-NASC` (https://github.com/bjbraams/lean-NASC),
`NASC/FloatingPoint.lean`.
-/

public section

noncomputable section

namespace FreeAddMagma

open TauCeti

variable {ι : Type*}

/-! ### Rounded evaluation -/

/-- The evaluation of the tree `t` on the terms `x`, rounding each addition with `rnd`. -/
def roundedSum (rnd : ℝ → ℝ) (x : ι → ℝ) : FreeAddMagma ι → ℝ
  | of i => x i
  | a + b => rnd (a.roundedSum rnd x + b.roundedSum rnd x)

/-- A leaf is evaluated without rounding. -/
@[simp]
theorem roundedSum_of (rnd : ℝ → ℝ) (x : ι → ℝ) (i : ι) : (of i).roundedSum rnd x = x i := (rfl)

/-- The sum of two subtrees is rounded once. -/
@[simp]
theorem roundedSum_add (rnd : ℝ → ℝ) (x : ι → ℝ) (a b : FreeAddMagma ι) :
    (a + b).roundedSum rnd x = rnd (a.roundedSum rnd x + b.roundedSum rnd x) := (rfl)

/-- With exact additions, the rounded evaluation is the exact sum. -/
@[simp]
theorem roundedSum_id (x : ι → ℝ) (t : FreeAddMagma ι) : t.roundedSum id x = lift x t := by
  induction t with
  | ih1 i => simp
  | ih2 a b ha hb => simp [ha, hb]

/-! ### The standard and inverse models at every addition -/

/-- The standard model `∘(a + b) = (a + b)(1 + δ)` with `|δ| ≤ u` at every addition performed in
the evaluation of `t`. -/
def HasStableEvaluation (rnd : ℝ → ℝ) (x : ι → ℝ) (u : ℝ) : FreeAddMagma ι → Prop
  | of _ => True
  | a + b => a.HasStableEvaluation rnd x u ∧ b.HasStableEvaluation rnd x u ∧
      HasRelativeError u (a.roundedSum rnd x + b.roundedSum rnd x)
        (rnd (a.roundedSum rnd x + b.roundedSum rnd x))

/-- A leaf performs no addition. -/
@[simp]
theorem hasStableEvaluation_of (rnd : ℝ → ℝ) (x : ι → ℝ) (u : ℝ) (i : ι) :
    (of i).HasStableEvaluation rnd x u :=
  trivial

/-- The standard model holds on `a + b` when it holds on `a`, on `b` and at the root. -/
@[simp]
theorem hasStableEvaluation_add_iff {rnd : ℝ → ℝ} {x : ι → ℝ} {u : ℝ} {a b : FreeAddMagma ι} :
    (a + b).HasStableEvaluation rnd x u ↔
      a.HasStableEvaluation rnd x u ∧ b.HasStableEvaluation rnd x u ∧
        HasRelativeError u (a.roundedSum rnd x + b.roundedSum rnd x)
          (rnd (a.roundedSum rnd x + b.roundedSum rnd x)) :=
  Iff.rfl

/-- A rounding function satisfying the standard model at every real number satisfies it at every
addition of every evaluation. -/
theorem hasStableEvaluation_of_forall {rnd : ℝ → ℝ} {u : ℝ}
    (h : ∀ s, HasRelativeError u s (rnd s)) (x : ι → ℝ) (t : FreeAddMagma ι) :
    t.HasStableEvaluation rnd x u := by
  induction t with
  | ih1 _ => trivial
  | ih2 a b ha hb => exact ⟨ha, hb, h _⟩

/-- The inverse model `a + b = ∘(a + b)(1 + δ)` with `|δ| ≤ u` at every addition performed in the
evaluation of `t`. -/
def HasInverseRelativeError (rnd : ℝ → ℝ) (x : ι → ℝ) (u : ℝ) : FreeAddMagma ι → Prop
  | of _ => True
  | a + b => a.HasInverseRelativeError rnd x u ∧ b.HasInverseRelativeError rnd x u ∧
      HasRelativeError u (rnd (a.roundedSum rnd x + b.roundedSum rnd x))
        (a.roundedSum rnd x + b.roundedSum rnd x)

/-- A leaf performs no addition. -/
@[simp]
theorem hasInverseRelativeError_of (rnd : ℝ → ℝ) (x : ι → ℝ) (u : ℝ) (i : ι) :
    (of i).HasInverseRelativeError rnd x u :=
  trivial

/-- The inverse model holds on `a + b` when it holds on `a`, on `b` and at the root. -/
@[simp]
theorem hasInverseRelativeError_add_iff {rnd : ℝ → ℝ} {x : ι → ℝ} {u : ℝ}
    {a b : FreeAddMagma ι} :
    (a + b).HasInverseRelativeError rnd x u ↔
      a.HasInverseRelativeError rnd x u ∧ b.HasInverseRelativeError rnd x u ∧
        HasRelativeError u (rnd (a.roundedSum rnd x + b.roundedSum rnd x))
          (a.roundedSum rnd x + b.roundedSum rnd x) :=
  Iff.rfl

/-- A rounding function satisfying the inverse model at every real number satisfies it at every
addition of every evaluation. -/
theorem hasInverseRelativeError_of_forall {rnd : ℝ → ℝ} {u : ℝ}
    (h : ∀ s, HasRelativeError u (rnd s) s) (x : ι → ℝ) (t : FreeAddMagma ι) :
    t.HasInverseRelativeError rnd x u := by
  induction t with
  | ih1 _ => trivial
  | ih2 a b ha hb => exact ⟨ha, hb, h _⟩

/-- `∑ |Tᵢ|`, the sum of the absolute values of the partial sums computed in the evaluation of `t`,
one for each addition. -/
def sumAbsPartialSums (rnd : ℝ → ℝ) (x : ι → ℝ) : FreeAddMagma ι → ℝ
  | of _ => 0
  | a + b => |rnd (a.roundedSum rnd x + b.roundedSum rnd x)| + a.sumAbsPartialSums rnd x +
      b.sumAbsPartialSums rnd x

/-- A leaf computes no partial sum. -/
@[simp]
theorem sumAbsPartialSums_of (rnd : ℝ → ℝ) (x : ι → ℝ) (i : ι) :
    (of i).sumAbsPartialSums rnd x = 0 := (rfl)

/-- The partial sums of `a + b` are those of `a`, those of `b` and the computed root sum. -/
@[simp]
theorem sumAbsPartialSums_add (rnd : ℝ → ℝ) (x : ι → ℝ) (a b : FreeAddMagma ι) :
    (a + b).sumAbsPartialSums rnd x = |rnd (a.roundedSum rnd x + b.roundedSum rnd x)| +
      a.sumAbsPartialSums rnd x + b.sumAbsPartialSums rnd x := (rfl)

/-! ### Relabelling the leaves -/

section map

variable {κ : Type*} (f : ι → κ)

/-- Evaluating a relabelled tree on `x` is evaluating the tree on `x ∘ f`. -/
@[simp]
theorem roundedSum_map (rnd : ℝ → ℝ) (x : κ → ℝ) (t : FreeAddMagma ι) :
    (map f t).roundedSum rnd x = t.roundedSum rnd (x ∘ f) := by
  induction t with
  | ih1 i => rfl
  | ih2 a b ha hb => simp [ha, hb]

/-- The standard model holds on a relabelled tree when it holds on the tree with the relabelled
terms. -/
@[simp]
theorem hasStableEvaluation_map {rnd : ℝ → ℝ} {x : κ → ℝ} {u : ℝ} {t : FreeAddMagma ι} :
    (map f t).HasStableEvaluation rnd x u ↔ t.HasStableEvaluation rnd (x ∘ f) u := by
  induction t with
  | ih1 i => simp
  | ih2 a b ha hb => simp [ha, hb]

/-- The inverse model holds on a relabelled tree when it holds on the tree with the relabelled
terms. -/
@[simp]
theorem hasInverseRelativeError_map {rnd : ℝ → ℝ} {x : κ → ℝ} {u : ℝ} {t : FreeAddMagma ι} :
    (map f t).HasInverseRelativeError rnd x u ↔ t.HasInverseRelativeError rnd (x ∘ f) u := by
  induction t with
  | ih1 i => simp
  | ih2 a b ha hb => simp [ha, hb]

/-- The computed partial sums of a relabelled tree are those of the tree with the relabelled
terms. -/
@[simp]
theorem sumAbsPartialSums_map (rnd : ℝ → ℝ) (x : κ → ℝ) (t : FreeAddMagma ι) :
    (map f t).sumAbsPartialSums rnd x = t.sumAbsPartialSums rnd (x ∘ f) := by
  induction t with
  | ih1 i => rfl
  | ih2 a b ha hb => simp [ha, hb]

end map

/-! ### Backward and forward error -/

/-- A tree with at least one addition can satisfy the standard model only for `0 ≤ u`. -/
theorem HasStableEvaluation.nonneg {rnd : ℝ → ℝ} {x : ι → ℝ} {u : ℝ} {t : FreeAddMagma ι}
    (ht : t.HasStableEvaluation rnd x u) (h : 0 < t.height) : 0 ≤ u := by
  cases t with
  | of i => simp at h
  | add a b => exact (hasStableEvaluation_add_iff.1 ht).2.2.nonneg

/-- **Backward error of summation**: if the indices of the leaves are distinct, the computed sum
is the exact sum of the terms `xᵢ (1 + εᵢ)` with `|εᵢ| ≤ γ_height`. -/
theorem exists_roundedSum_eq_lift_mul {rnd : ℝ → ℝ} {x : ι → ℝ} {u : ℝ} {t : FreeAddMagma ι}
    (hnd : (Traversable.toList t).Nodup) (ht : t.HasStableEvaluation rnd x u)
    (hu : (t.height : ℝ) * u < 1) :
    ∃ ε : ι → ℝ, (∀ i, |ε i| ≤ roundingGamma u t.height) ∧
      t.roundedSum rnd x = lift (fun i ↦ x i * (1 + ε i)) t := by
  classical
  induction t with
  | ih1 i => exact ⟨0, by simp, by simp⟩
  | ih2 a b iha ihb =>
    rw [toList_add, List.nodup_append] at hnd
    obtain ⟨hta, htb, δ, hδ, hδeq⟩ := hasStableEvaluation_add_iff.1 ht
    rw [height_add] at hu ⊢
    have hm := natCast_mul_lt_one_of_le (max a.height b.height).le_succ hu
    obtain ⟨εa, hεa, ha⟩ := iha hnd.1 hta
      (natCast_mul_lt_one_of_le (le_max_left _ _) hm)
    obtain ⟨εb, hεb, hb⟩ := ihb hnd.2.1 htb
      (natCast_mul_lt_one_of_le (le_max_right _ _) hm)
    -- Each leaf picks up the root factor `1 + δ` on top of the factor from its own subtree.
    refine ⟨fun i ↦ if i ∈ Traversable.toList a then (1 + εa i) * (1 + δ) - 1
      else (1 + εb i) * (1 + δ) - 1, fun i ↦ ?_, ?_⟩
    · dsimp only
      split_ifs
      · exact abs_one_add_mul_one_add_sub_one_le (le_max_left _ _) hu (hεa i) hδ
      · exact abs_one_add_mul_one_add_sub_one_le (le_max_right _ _) hu (hεb i) hδ
    · rw [roundedSum_add, hδeq, ha, hb, map_add]
      simp only [lift_eq_sum_toList, add_mul, ← List.sum_map_mul_right]
      congr 1
      · refine congrArg List.sum (List.map_congr_left fun i hi ↦ ?_)
        simp only [hi, ↓reduceIte]
        ring
      · refine congrArg List.sum (List.map_congr_left fun i hi ↦ ?_)
        have : i ∉ Traversable.toList a := fun h ↦ hnd.2.2 i h i hi rfl
        simp only [this, ↓reduceIte]
        ring

/-- **Backward error of summation** for a summation scheme, a tree in which every index occurs
exactly once: the computed sum is `∑ xᵢ (1 + εᵢ)` with `|εᵢ| ≤ γ_height`. -/
theorem exists_roundedSum_eq_sum_mul [Fintype ι] {rnd : ℝ → ℝ} {x : ι → ℝ} {u : ℝ}
    {t : FreeAddMagma ι} (hnd : (Traversable.toList t).Nodup)
    (hmem : ∀ i, i ∈ Traversable.toList t) (ht : t.HasStableEvaluation rnd x u)
    (hu : (t.height : ℝ) * u < 1) :
    ∃ ε : ι → ℝ, (∀ i, |ε i| ≤ roundingGamma u t.height) ∧
      t.roundedSum rnd x = ∑ i, x i * (1 + ε i) := by
  obtain ⟨ε, hε, h⟩ := exists_roundedSum_eq_lift_mul hnd ht hu
  exact ⟨ε, hε, h.trans (lift_eq_sum _ hnd hmem)⟩

/-- One rounded addition of two approximate sums: if `|e - s| ≤ g A`, `|e' - s'| ≤ g B`,
`|s| ≤ A`, `|s'| ≤ B` and `|δ| ≤ u`, then `(e + e')(1 + δ)` is within `(g + u + u g)(A + B)` of
`s + s'`. -/
private theorem abs_add_mul_one_add_sub_add_le {s s' e e' A B g u δ : ℝ} (hg : 0 ≤ g)
    (he : |e - s| ≤ g * A) (he' : |e' - s'| ≤ g * B) (hs : |s| ≤ A) (hs' : |s'| ≤ B)
    (hδ : |δ| ≤ u) : |(e + e') * (1 + δ) - (s + s')| ≤ (g + u + u * g) * (A + B) := by
  have h₁ : |e| ≤ (1 + g) * A := by linarith [abs_sub_abs_le_abs_sub e s]
  have h₂ : |e'| ≤ (1 + g) * B := by linarith [abs_sub_abs_le_abs_sub e' s']
  have h₃ : |(e + e') * δ| ≤ (1 + g) * (A + B) * u := by
    rw [abs_mul]
    exact mul_le_mul (by linarith [abs_add_le e e']) hδ (abs_nonneg δ)
      (by nlinarith [abs_nonneg s, abs_nonneg s'])
  calc |(e + e') * (1 + δ) - (s + s')| = |(e - s) + (e' - s') + (e + e') * δ| := by
        congr 1; ring
    _ ≤ |e - s| + |e' - s'| + |(e + e') * δ| := abs_add_three _ _ _
    _ ≤ (g + u + u * g) * (A + B) := by linarith

/-- **Forward error of summation**: the computed sum `y` and the exact sum `S` satisfy
`|y - S| ≤ γ_height ∑ |xᵢ|`, the sum on the right taken over the leaves with multiplicity. -/
theorem abs_roundedSum_sub_lift_le {rnd : ℝ → ℝ} {x : ι → ℝ} {u : ℝ} {t : FreeAddMagma ι}
    (ht : t.HasStableEvaluation rnd x u) (hu : (t.height : ℝ) * u < 1) :
    |t.roundedSum rnd x - lift x t| ≤ roundingGamma u t.height * lift (fun i ↦ |x i|) t := by
  induction t with
  | ih1 i => simp
  | ih2 a b iha ihb =>
    obtain ⟨hta, htb, δ, hδ, hδeq⟩ := hasStableEvaluation_add_iff.1 ht
    have hu0 : 0 ≤ u := (abs_nonneg δ).trans hδ
    rw [height_add] at hu ⊢
    set m := max a.height b.height
    have hm := natCast_mul_lt_one_of_le m.le_succ hu
    have hu1 : u < 1 := by simpa using natCast_mul_lt_one_of_le (j := 1) (by omega) hu
    have hγ : 0 ≤ roundingGamma u m := roundingGamma_nonneg hu0 hm
    -- The subtree errors, enlarged to the common constant `γ_m`.
    have hsub {c : FreeAddMagma ι} (hc : c.height ≤ m) (htc : c.HasStableEvaluation rnd x u)
        (ihc : c.HasStableEvaluation rnd x u → (c.height : ℝ) * u < 1 →
          |c.roundedSum rnd x - lift x c| ≤ roundingGamma u c.height * lift (fun i ↦ |x i|) c) :
        |c.roundedSum rnd x - lift x c| ≤ roundingGamma u m * lift (fun i ↦ |x i|) c :=
      (ihc htc (lt_of_le_of_lt (by gcongr) hm)).trans (mul_le_mul_of_nonneg_right
        (roundingGamma_mono hu0 hc hm) (lift_nonneg (fun _ ↦ abs_nonneg _) c))
    rw [roundedSum_add, hδeq, map_add, map_add]
    refine (abs_add_mul_one_add_sub_add_le hγ (hsub (le_max_left _ _) hta iha)
      (hsub (le_max_right _ _) htb ihb) (abs_lift_le x a) (abs_lift_le x b) hδ).trans ?_
    -- `γ_m + u + u γ_m ≤ γ_m + γ_1 + γ_m γ_1 ≤ γ_{m+1}`.
    have hγ₁ := roundingGamma_add_add_mul_le (u := u) (j := m) (k := 1) (by exact_mod_cast hu)
    have hu₁ := le_roundingGamma_one hu1
    gcongr
    · exact add_nonneg (lift_nonneg (fun _ ↦ abs_nonneg _) a)
        (lift_nonneg (fun _ ↦ abs_nonneg _) b)
    · nlinarith [mul_le_mul_of_nonneg_right hu₁ hγ]

/-- **Forward error of summation** for a summation scheme: the computed sum `y` and the exact sum
`S = ∑ i, x i` satisfy `|y - S| ≤ γ_height ∑ |xᵢ|`. -/
theorem abs_roundedSum_sub_sum_le [Fintype ι] {rnd : ℝ → ℝ} {x : ι → ℝ} {u : ℝ}
    {t : FreeAddMagma ι} (hnd : (Traversable.toList t).Nodup)
    (hmem : ∀ i, i ∈ Traversable.toList t) (ht : t.HasStableEvaluation rnd x u)
    (hu : (t.height : ℝ) * u < 1) :
    |t.roundedSum rnd x - ∑ i, x i| ≤ roundingGamma u t.height * ∑ i, |x i| := by
  rw [← lift_eq_sum _ hnd hmem, ← lift_eq_sum (fun i ↦ |x i|) hnd hmem]
  exact abs_roundedSum_sub_lift_le ht hu

/-- **Forward error of summation** for a summation scheme on `n` terms, in the form independent of
the order: the computed sum `y` and the exact sum `S` satisfy `|y - S| ≤ γ_{n-1} ∑ |xᵢ|`. -/
theorem abs_roundedSum_sub_sum_le_card [Fintype ι] {rnd : ℝ → ℝ} {x : ι → ℝ} {u : ℝ}
    {t : FreeAddMagma ι} (hnd : (Traversable.toList t).Nodup)
    (hmem : ∀ i, i ∈ Traversable.toList t) (ht : t.HasStableEvaluation rnd x u)
    (hu : ((Fintype.card ι - 1 : ℕ) : ℝ) * u < 1) :
    |t.roundedSum rnd x - ∑ i, x i| ≤ roundingGamma u (Fintype.card ι - 1) * ∑ i, |x i| := by
  -- Only the shape of the root matters.
  cases t with
  | of i =>
    -- A single leaf is computed exactly, and it is the only index, so `n - 1 = 0`.
    have hcard : Fintype.card ι - 1 = 0 := by
      have := length_eq_card hnd hmem
      simp only [length] at this
      omega
    simpa [hcard] using abs_roundedSum_sub_sum_le hnd hmem ht (by simp)
  | add a b =>
    -- An addition forces `0 ≤ u`, and the height is at most `n - 1`.
    rw [add_eq] at hnd hmem ht ⊢
    have hu0 := ht.nonneg (by simp)
    have hlen : (a + b).height ≤ Fintype.card ι - 1 := by
      have := (a + b).height_lt_length
      rw [length_eq_card hnd hmem] at this
      omega
    exact (abs_roundedSum_sub_sum_le hnd hmem ht (lt_of_le_of_lt (by gcongr) hu)).trans
      (mul_le_mul_of_nonneg_right (roundingGamma_mono hu0 hlen hu)
        (Finset.sum_nonneg fun i _ ↦ abs_nonneg (x i)))

/-- **Pairwise summation**: summing `2 ^ r` terms pairwise gives a computed sum `y` with
`|y - S| ≤ γ_r ∑ |xᵢ|`, where `S` is the exact sum. -/
theorem abs_roundedSum_balanced_sub_sum_le {r : ℕ} {rnd : ℝ → ℝ} {x : Fin (2 ^ r) → ℝ} {u : ℝ}
    (ht : (balanced r).HasStableEvaluation rnd x u) (hu : (r : ℝ) * u < 1) :
    |(balanced r).roundedSum rnd x - ∑ i, x i| ≤ roundingGamma u r * ∑ i, |x i| := by
  have h := abs_roundedSum_sub_sum_le (t := balanced r) (by simp [List.nodup_finRange])
    (by simp) ht (by simpa using hu)
  rwa [height_balanced] at h

/-! ### A posteriori bound -/

/-- **A posteriori error bound**: under the inverse model at every addition, the error of the
computed sum is at most `u` times the sum of the absolute values of the computed partial sums,
`|y - S| ≤ u ∑ |Tᵢ|` for the computed sum `y`, the exact sum `S` and the computed partial sums
`Tᵢ`. -/
theorem abs_roundedSum_sub_lift_le_sumAbsPartialSums {rnd : ℝ → ℝ} {x : ι → ℝ} {u : ℝ}
    {t : FreeAddMagma ι} (ht : t.HasInverseRelativeError rnd x u) :
    |t.roundedSum rnd x - lift x t| ≤ u * t.sumAbsPartialSums rnd x := by
  induction t with
  | ih1 i => simp
  | ih2 a b iha ihb =>
    obtain ⟨hta, htb, h⟩ := hasInverseRelativeError_add_iff.1 ht
    have hroot := h.abs_sub_le
    rw [abs_sub_comm] at hroot
    rw [roundedSum_add, sumAbsPartialSums_add, map_add,
      show rnd (a.roundedSum rnd x + b.roundedSum rnd x) - (lift x a + lift x b) =
        (rnd (a.roundedSum rnd x + b.roundedSum rnd x) -
          (a.roundedSum rnd x + b.roundedSum rnd x)) +
          (a.roundedSum rnd x - lift x a) + (b.roundedSum rnd x - lift x b) by ring]
    linarith [abs_add_three (rnd (a.roundedSum rnd x + b.roundedSum rnd x) -
      (a.roundedSum rnd x + b.roundedSum rnd x)) (a.roundedSum rnd x - lift x a)
      (b.roundedSum rnd x - lift x b), iha hta, ihb htb]

end FreeAddMagma
