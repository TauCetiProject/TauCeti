/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import TauCeti.NumberTheory.LocalField.Tame.GoodPresentation
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Nat.Periodic
import Mathlib.GroupTheory.Perm.Finite
import Mathlib.Tactic.Abel
import TauCeti.Data.Int.Digits

/-!
# Orientation of tame presentations

For a tuple of permutations `s` indexed by `ℤ / f`, write `s_τ = s₀ s_{f-1} ⋯ s₁` and
`f' = f * orderOf s_τ`. The transported weight at index `j` is
`α'_j = (s_j ⋯ s₁)⁻¹ · μ_j`, where `μ` is the weight with the usual shift by
`η = (n - 1, …, 0)` already included. The exponent vector at embedding `j` is
`a'^(j) = ∑ k < f', p ^ k α'_{k-j}`.

The orientation at `j` is the inverse of the partial product ending at the index `f' - 1 - j`.
It orders the exponent vector in decreasing order for a lowest-alcove presentation: the last
digit decides each comparison, since the differences in the earlier digits are bounded by `p`.
We also record its change under a shift by `f` and its action at the opposite index on the
transported weights. These are the permutations used to order the eigenbasis coordinates of
Frobenius and the diagonal weight matrices in the monodromy equations.

## Reference

* C. Breuil, F. Herzig, Y. Hu, S. Morra and B. Schraen, *Gelfand–Kirillov dimension and
  mod p cohomology for GL₂*, Invent. Math. 234 (2023), §2.3, equations (11)–(13) and Remark 2.3.6.
-/

public section

open Equiv Finset Function

namespace TauCeti.TamePresentation

variable {n f : ℕ}

/-- The niveau of the common fundamental character for a tame presentation. -/
noncomputable def niveau (s : ZMod f → Perm (Fin n)) : ℕ :=
  f * orderOf (typePerm s)

/-- The common niveau is the residue degree times the order of `s_τ`. -/
theorem niveau_def (s : ZMod f → Perm (Fin n)) : niveau s = f * orderOf (typePerm s) := (rfl)

/-- The common niveau is positive if the base residue degree is positive. -/
theorem niveau_pos [NeZero f] (s : ZMod f → Perm (Fin n)) : 0 < niveau s :=
  Nat.mul_pos (NeZero.pos _) (orderOf_pos_iff.mpr (isOfFinOrder_of_finite _))

/-- The partial products are periodic with period the common niveau. -/
theorem periodic_partialPerm (s : ZMod f → Perm (Fin n)) :
    Periodic (partialPerm s) (niveau s) := by
  intro j
  rw [niveau_def, partialPerm_add_mul, pow_orderOf_eq_one, mul_one]

/-- Partial products can be computed using the canonical representative modulo the niveau. -/
@[simp]
theorem partialPerm_mod_niveau (s : ZMod f → Perm (Fin n)) (j : ℕ) :
    partialPerm s (j % niveau s) = partialPerm s j :=
  (periodic_partialPerm s).map_mod_nat j

/-- The transported weight `α'_j` in the common niveau, in coordinates for the action
`(w · x)_i = x_{w⁻¹(i)}`. The weight `μ` is the input including the shift by `η`. -/
noncomputable def transportedWeight (s : ZMod f → Perm (Fin n)) (μ : ZMod f → Fin n → ℤ)
    (j : ZMod (niveau s)) (i : Fin n) : ℤ :=
  μ (ZMod.val j : ZMod f) (partialPerm s j.val i)

/-- The `i`-th coordinate of the transported weight at `j`. -/
theorem transportedWeight_apply (s : ZMod f → Perm (Fin n)) (μ : ZMod f → Fin n → ℤ)
    (j : ZMod (niveau s)) (i : Fin n) :
    transportedWeight s μ j i = μ (ZMod.val j : ZMod f) (partialPerm s j.val i) := (rfl)

/-- The exponent vector `a'^(j)` for the fundamental character at embedding `j`. -/
noncomputable def exponent (p : ℕ) (s : ZMod f → Perm (Fin n)) (μ : ZMod f → Fin n → ℤ)
    (j : ZMod (niveau s)) (i : Fin n) : ℤ :=
  ∑ k ∈ range (niveau s), transportedWeight s μ ((k : ZMod (niveau s)) - j) i * (p : ℤ) ^ k

/-- The `i`-th exponent is a base-`p` sum of the transported coordinates starting at `-j`. -/
theorem exponent_apply (p : ℕ) (s : ZMod f → Perm (Fin n))
    (μ : ZMod f → Fin n → ℤ) (j : ZMod (niveau s)) (i : Fin n) :
    exponent p s μ j i =
      ∑ k ∈ range (niveau s), transportedWeight s μ ((k : ZMod (niveau s)) - j) i *
        (p : ℤ) ^ k := (rfl)

/-- The orientation `s'_{or,j}` is the inverse partial product through the last digit's index,
the representative of `-j - 1` modulo the common niveau. -/
noncomputable def orientation (s : ZMod f → Perm (Fin n))
    (j : ZMod (niveau s)) : Perm (Fin n) :=
  (partialPerm s (ZMod.val (-j - 1)))⁻¹

/-- The orientation in terms of the partial product and the cyclic index. -/
theorem orientation_def (s : ZMod f → Perm (Fin n)) (j : ZMod (niveau s)) :
    orientation s j = (partialPerm s (ZMod.val (-j - 1)))⁻¹ := (rfl)

/-- For an embedding numbered `j < f'`, the inverse partial product ends at `f' - 1 - j`. -/
theorem orientation_natCast_of_lt (s : ZMod f → Perm (Fin n)) {j : ℕ} (hj : j < niveau s) :
    orientation s (j : ZMod (niveau s)) = (partialPerm s (niveau s - 1 - j))⁻¹ := by
  have hs : niveau s - 1 - j + j + 1 = niveau s := by omega
  have h := congrArg (fun k : ℕ => (k : ZMod (niveau s))) hs
  simp only [Nat.cast_add, Nat.cast_one, ZMod.natCast_self] at h
  have he : - (j : ZMod (niveau s)) - 1 = ((niveau s - 1 - j : ℕ) : ZMod (niveau s)) := by
    rw [add_assoc] at h
    rw [eq_neg_of_add_eq_zero_left h]
    abel
  rw [orientation_def, he, ZMod.val_natCast_of_lt (by omega)]

/-- The orientation at the final embedding is the empty product. -/
@[simp]
theorem orientation_neg_one (s : ZMod f → Perm (Fin n)) :
    orientation s (-1) = 1 := by
  simp [orientation_def]

/-- Shifting the embedding forward by `kf` multiplies its orientation by `s_τ^k` on the left. -/
theorem orientation_add_mul (s : ZMod f → Perm (Fin n))
    (j : ZMod (niveau s)) (k : ℕ) :
    orientation s (j + ((f * k : ℕ) : ZMod (niveau s))) =
      typePerm s ^ k * orientation s j := by
  by_cases hf : f = 0
  · subst f
    simp [typePerm_def]
  let : NeZero f := ⟨hf⟩
  let : NeZero (niveau s) := ⟨(niveau_pos s).ne'⟩
  let t := -(j + ((f * k : ℕ) : ZMod (niveau s))) - 1
  have ht : ((t.val + f * k : ℕ) : ZMod (niveau s)) = -j - 1 := by
    rw [Nat.cast_add, ZMod.natCast_zmod_val]
    dsimp [t]
    abel
  have h := partialPerm_add_mul s t.val k
  rw [← partialPerm_mod_niveau s (t.val + f * k), ← ZMod.val_natCast, ht] at h
  rw [orientation_def, orientation_def, h, mul_inv_rev, mul_inv_cancel_left]

/-- The opposite-index orientation turns the transported weight into the weight permuted by
`s_j⁻¹`. In coordinates, acting by the inverse orientation precomposes with the orientation. -/
theorem transportedWeight_orientation [NeZero f] (s : ZMod f → Perm (Fin n))
    (μ : ZMod f → Fin n → ℤ) (j : ZMod (niveau s)) (i : Fin n) :
    transportedWeight s μ j (orientation s (-j) i) =
      μ (ZMod.val j : ZMod f) (s (ZMod.val j : ZMod f) i) := by
  let : NeZero (niveau s) := ⟨(niveau_pos s).ne'⟩
  let l := ZMod.val (j - 1)
  have hl : ((l + 1 : ℕ) : ZMod (niveau s)) = j := by
    simp [l, Nat.cast_add]
  have hd : f ∣ niveau s := niveau_def s ▸ dvd_mul_right f (orderOf (typePerm s))
  have hj : ((l + 1 : ℕ) : ZMod f) = (ZMod.val j : ZMod f) := by
    have h := congrArg (ZMod.castHom hd (ZMod f)) (hl.trans (ZMod.natCast_zmod_val j).symm)
    simpa only [map_natCast] using h
  have hprod := partialPerm_succ s l
  rw [← partialPerm_mod_niveau s (l + 1), ← ZMod.val_natCast, hl, hj] at hprod
  rw [transportedWeight_apply, orientation_def, neg_neg, hprod, Perm.mul_apply, Perm.inv_def,
    Equiv.apply_symm_apply]

/-- At a lowest-alcove presentation, the orientation puts the exponent vector in strictly
decreasing order. The root inequalities are stated for the already shifted weight `μ`. -/
theorem strictAnti_exponent_comp_orientation [NeZero f] {p : ℕ}
    (s : ZMod f → Perm (Fin n)) {μ : ZMod f → Fin n → ℤ}
    (hμ : ∀ j a b, a < b → 0 < μ j a - μ j b ∧ μ j a - μ j b < p)
    (j : ZMod (niveau s)) :
    StrictAnti (exponent p s μ j ∘ orientation s j) := by
  intro a b hab
  let m := niveau s - 1
  have hpos := niveau_pos s
  have hm : m + 1 = niveau s := by omega
  have hmj : (m : ZMod (niveau s)) - j = -j - 1 := by
    have h : ((m + 1 : ℕ) : ZMod (niveau s)) = 0 := by rw [hm, ZMod.natCast_self]
    rw [Nat.cast_add, Nat.cast_one] at h
    rw [eq_neg_of_add_eq_zero_left h]
    abel
  let d (k : ℕ) :=
    transportedWeight s μ ((k : ZMod (niveau s)) - j) (orientation s j a) -
      transportedWeight s μ ((k : ZMod (niveau s)) - j) (orientation s j b)
  have htop : 1 ≤ d m := by
    have hdpos : 0 < d m := by
      simpa only [d, hmj, transportedWeight_apply, orientation_def, Perm.inv_def,
        Equiv.apply_symm_apply] using (hμ (ZMod.val (-j - 1) : ZMod f) a b hab).1
    omega
  have hd (k : Fin m) : |d k| < p := by
    let l := ZMod.val ((k.val : ZMod (niveau s)) - j)
    let a' := partialPerm s l (orientation s j a)
    let b' := partialPerm s l (orientation s j b)
    have hne : a' ≠ b' :=
      (partialPerm s l).injective.ne ((orientation s j).injective.ne hab.ne)
    have hbound : |μ (l : ZMod f) a' - μ (l : ZMod f) b'| < p := by
      rcases hne.lt_or_gt with h | h
      · rw [abs_of_pos (hμ _ _ _ h).1]
        exact (hμ _ _ _ h).2
      · rw [abs_sub_comm, abs_of_pos (hμ _ _ _ h).1]
        exact (hμ _ _ _ h).2
    simpa only [d, transportedWeight_apply, l, a', b'] using hbound
  -- The entire lower part has magnitude strictly less than one unit of the leading place.
  have hlo := Int.abs_sum_mul_pow_le hd
  rw [Fin.sum_univ_eq_sum_range (fun k => d k * (p : ℤ) ^ k)] at hlo
  have hsum : exponent p s μ j (orientation s j a) - exponent p s μ j (orientation s j b) =
      (∑ k ∈ range m, d k * (p : ℤ) ^ k) + d m * (p : ℤ) ^ m := by
    simp only [exponent_apply, ← sum_sub_distrib, ← sub_mul, d]
    exact (congrArg (fun k => ∑ t ∈ range k, d t * (p : ℤ) ^ t) hm.symm).trans
      (sum_range_succ _ _)
  have hlead : (p : ℤ) ^ m ≤ d m * (p : ℤ) ^ m := by
    simpa using mul_le_mul_of_nonneg_right htop (pow_nonneg (Int.natCast_nonneg p) m)
  apply sub_pos.mp
  rw [Function.comp_apply, Function.comp_apply, hsum]
  have hlower := (abs_le.mp hlo).1
  omega

/-- The orientation is the unique permutation that puts the exponent vector in decreasing
order. Even a weakly decreasing rearrangement must use the same permutation. -/
theorem antitone_exponent_comp_iff [NeZero f] {p : ℕ} (s : ZMod f → Perm (Fin n))
    {μ : ZMod f → Fin n → ℤ}
    (hμ : ∀ j a b, a < b → 0 < μ j a - μ j b ∧ μ j a - μ j b < p)
    (j : ZMod (niveau s)) (w : Perm (Fin n)) :
    Antitone (exponent p s μ j ∘ w) ↔ w = orientation s j := by
  have ho := strictAnti_exponent_comp_orientation s hμ j
  refine ⟨fun hw => ?_, fun h => h.symm ▸ ho.antitone⟩
  have hinj : Injective (exponent p s μ j) :=
    ((orientation s j).injective_comp _).mp ho.injective
  exact Equiv.ext fun i => hinj (congrFun (Tuple.unique_antitone hw ho.antitone) i)

end TauCeti.TamePresentation
