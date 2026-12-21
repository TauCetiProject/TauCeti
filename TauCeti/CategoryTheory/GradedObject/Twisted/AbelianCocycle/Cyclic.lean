/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.ZMod.Basic
public import TauCeti.CategoryTheory.GradedObject.Twisted.AbelianCocycle.Basic

/-!
# Abelian three-cocycles on cyclic groups

Abelian `3`-cocycles on a cyclic group are determined up to gauge by their quadratic maps, and
indeed by the self-braiding of the generator `1`. This is the injectivity half of the
Eilenberg–Mac Lane classification of abelian `3`-cocycles by quadratic maps, for cyclic groups.

The proof is a direct construction. If the self-braiding of `1` is trivial, a hexagon equation
shows that the products of `ω i j 1` over a finite cyclic group `j : ZMod n` are trivial, so the
recursion `u i (j + 1) = u i j * ω i j 1` has a solution on `ZMod n`. The resulting `2`-cochain
trivializes `ω`, by induction on the last variable. The braiding corrected by `u` is then a
bicharacter, which is trivial because it is trivial at `(1, 1)`.

## Main statements

* `TauCeti.GradedObject.AbelianThreeCocycle.nonempty_gauge_iff_braid_one_one_eq`: abelian
  `3`-cocycles on `ZMod n` are gauge equivalent exactly when they have the same self-braiding at
  the generator.
* `TauCeti.GradedObject.AbelianThreeCocycle.nonempty_gauge_iff_q_eq`: abelian `3`-cocycles on
  `ZMod n` are gauge equivalent exactly when they have the same quadratic map.

## References

* [P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor categories*][egno15], §8.4
-/

public section

namespace TauCeti.GradedObject.AbelianThreeCocycle

/-- A predicate on `ZMod n` that holds at `0` and is invariant under adding `1` always holds. -/
private lemma zmod_induction {n : ℕ} {P : ZMod n → Prop} (zero : P 0)
    (step : ∀ i, P (i + 1) ↔ P i) (i : ZMod n) : P i := by
  obtain ⟨m, rfl⟩ := ZMod.intCast_surjective i
  induction m using Int.induction_on with
  | zero => simpa using zero
  | succ m ih => simpa using (step _).2 ih
  | pred m ih => exact (step _).1 (by simpa using ih)

/-- The multiplicative recursion `g (j + 1) = g j * f j` has a solution on the integers. -/
private lemma exists_int_recursion {M : Type*} [CommGroup M] (f : ℤ → M) :
    ∃ g : ℤ → M, g 0 = 1 ∧ ∀ j, g (j + 1) = g j * f j := by
  refine ⟨fun
    | .ofNat m => ∏ k ∈ Finset.range m, f k
    | .negSucc m => (∏ k ∈ Finset.range (m + 1), f (.negSucc k))⁻¹, by simp, fun j ↦ ?_⟩
  match j with
  | .ofNat m => exact Finset.prod_range_succ (fun k : ℕ ↦ f k) m
  | .negSucc 0 => simp
  | .negSucc (m + 1) =>
    rw [show Int.negSucc (m + 1) + 1 = Int.negSucc m by lia]
    simp [Finset.prod_range_succ _ (m + 1)]

/-- The multiplicative recursion `g (j + 1) = g j * f j` has a solution on a cyclic group when the
product of `f` around the group is trivial, a condition that is vacuous for the integers. -/
private lemma exists_zmod_recursion {n : ℕ} {M : Type*} [CommGroup M] (f : ZMod n → M)
    (hf : ∀ [NeZero n], ∏ j, f j = 1) :
    ∃ g : ZMod n → M, g 0 = 1 ∧ ∀ j, g (j + 1) = g j * f j := by
  obtain _ | n := n
  · exact exists_int_recursion f
  · refine ⟨fun j ↦ ∏ k ∈ Finset.range j.val, f k, by simp, fun j ↦ ?_⟩
    have hj : ∏ k ∈ Finset.range (j.val + 1), f k = (∏ k ∈ Finset.range j.val, f k) * f j := by
      rw [Finset.prod_range_succ, ZMod.natCast_zmod_val]
    have hs : j + 1 = ((j.val + 1 : ℕ) : ZMod (n + 1)) := by simp
    beta_reduce
    rw [← hj, hs]
    obtain h | h : j.val + 1 < n + 1 ∨ j.val + 1 = n + 1 := (Nat.succ_le_of_lt j.val_lt).lt_or_eq
    · rw [ZMod.val_cast_of_lt h]
    · generalize j.val + 1 = m at h ⊢
      subst h
      rw [ZMod.natCast_self, ZMod.val_zero, Finset.prod_range_zero, ← hf]
      exact (Finset.prod_congr rfl fun k _ ↦ congrArg f (ZMod.natCast_zmod_val k).symm).trans
        (Fin.prod_univ_eq_prod_range (fun k ↦ f (k : ZMod (n + 1))) (n + 1))

variable {n : ℕ} {R : Type*} [CommMonoid R]

/-- If the self-braiding of `1` is trivial, the associator scalars `ω i j 1` multiply to `1` around
a finite cyclic group. -/
private lemma prod_ω_one [NeZero n] (c : AbelianThreeCocycle (ZMod n) R)
    (h : c.braid 1 1 = 1) (i : ZMod n) : ∏ j, c.ω i j 1 = 1 := by
  have shift (f : ZMod n → Rˣ) : ∏ j, f (j + 1) = ∏ j, f j :=
    Equiv.prod_comp (Equiv.addRight 1) f
  have one : ∏ j, c.ω 1 j 1 = 1 := by
    have hj (j : ZMod n) : c.ω 1 j 1 * c.braid 1 (j + 1) = c.braid 1 j := by
      have := c.hexagon_forward 1 j 1
      rw [h, mul_one] at this
      exact mul_right_cancel this
    have := Finset.prod_congr rfl fun j (_ : j ∈ Finset.univ) ↦ hj j
    rwa [Finset.prod_mul_distrib, shift (c.braid 1), mul_eq_right] at this
  refine zmod_induction (P := fun i ↦ ∏ j, c.ω i j 1 = 1) (by simp) (fun i ↦ ?_) i
  have := Finset.prod_congr rfl fun j (_ : j ∈ Finset.univ) ↦ c.cocycle i 1 j 1
  simp only [Finset.prod_mul_distrib, add_comm (1 : ZMod n), one, one_mul] at this
  rw [shift (c.ω i 1), shift (fun j ↦ c.ω i j 1)] at this
  rw [mul_right_cancel this]

/-- A `2`-cochain on a cyclic group solving the recursion given by `ω i j 1` trivializes the
`3`-cocycle `ω`. -/
private lemma coherence_of_recursion (c : TwistingCocycle (ZMod n) R) {u : ZMod n → ZMod n → Rˣ}
    (u_zero : ∀ i, u i 0 = 1) (u_succ : ∀ i j, u i (j + 1) = u i j * c.ω i j 1) (i j k : ZMod n) :
    u i j * u (i + j) k * c.ω i j k = u j k * u i (j + k) := by
  refine zmod_induction
    (P := fun k ↦ u i j * u (i + j) k * c.ω i j k = u j k * u i (j + k))
    (by simp [u_zero]) (fun k ↦ ?_) k
  have hc : c.ω (i + j) k 1 * c.ω i j (k + 1) =
      c.ω i j k * (c.ω j k 1 * c.ω i (j + k) 1) := by rw [c.cocycle, mul_comm]
  have hl : u i j * u (i + j) (k + 1) * c.ω i j (k + 1) =
      u i j * u (i + j) k * c.ω i j k * (c.ω j k 1 * c.ω i (j + k) 1) := by
    rw [u_succ, ← mul_assoc, mul_assoc _ (c.ω _ _ _), hc, ← mul_assoc]
  have hr : u j (k + 1) * u i (j + (k + 1)) =
      u j k * u i (j + k) * (c.ω j k 1 * c.ω i (j + k) 1) := by
    rw [← add_assoc, u_succ, u_succ, mul_mul_mul_comm]
  rw [hl, hr, mul_left_inj]

/-- An abelian `3`-cocycle on a cyclic group whose generator has trivial self-braiding is gauge
equivalent to the trivial one. -/
private lemma nonempty_gauge_one (c : AbelianThreeCocycle (ZMod n) R) (h : c.braid 1 1 = 1) :
    Nonempty (Gauge c 1) := by
  choose u u_zero u_succ using fun i ↦ exists_zmod_recursion (fun j ↦ c.ω i j 1) (c.prod_ω_one h i)
  have coherence := coherence_of_recursion c.toTwistingCocycle u_zero u_succ
  let b (i j : ZMod n) : Rˣ := u i j * c.braid i j / u j i
  have b_add_left (i j k : ZMod n) : b (i + j) k = b i k * b j k := by
    have h₁ := congrArg Additive.ofMul (c.hexagon_reverse i j k)
    have h₂ := congrArg Additive.ofMul (coherence i j k)
    have h₃ := congrArg Additive.ofMul (coherence i k j)
    have h₄ := congrArg Additive.ofMul (coherence k i j)
    rw [add_comm k j] at h₃
    rw [add_comm k i] at h₄
    apply Additive.ofMul.injective
    simp only [ofMul_mul] at h₁ h₂ h₃ h₄
    simp only [b, ofMul_mul, ofMul_div]
    linear_combination (norm := abel) h₁ + h₂ - h₃ + h₄
  have b_add_right (i j k : ZMod n) : b i (j + k) = b i j * b i k := by
    have h₁ := congrArg Additive.ofMul (c.hexagon_forward i j k)
    have h₂ := congrArg Additive.ofMul (coherence i j k)
    have h₃ := congrArg Additive.ofMul (coherence j i k)
    have h₄ := congrArg Additive.ofMul (coherence j k i)
    rw [add_comm j i] at h₃
    rw [add_comm k i] at h₄
    apply Additive.ofMul.injective
    simp only [ofMul_mul] at h₁ h₂ h₃ h₄
    simp only [b, ofMul_mul, ofMul_div]
    linear_combination (norm := abel) h₁ - h₂ + h₃ - h₄
  have b_one_one : b 1 1 = 1 := by simp [b, h]
  have b_one (i : ZMod n) : b i 1 = 1 :=
    zmod_induction (P := fun i ↦ b i 1 = 1) (by simpa using b_add_left 0 0 1)
      (fun i ↦ by rw [b_add_left, b_one_one, mul_one]) i
  have b_eq (i j : ZMod n) : b i j = 1 :=
    zmod_induction (P := fun j ↦ b i j = 1) (by simpa using b_add_right i 0 0)
      (fun j ↦ by rw [b_add_right, b_one, mul_one]) j
  exact ⟨{
    u := u
    u_zero_left := zmod_induction (u_zero 0) fun j ↦ by simp [u_succ]
    u_zero_right := u_zero
    coherence := by simpa using coherence
    braid_comm i j := by simpa [b, div_eq_one] using b_eq i j }⟩

/-- Abelian `3`-cocycles on a cyclic group are gauge equivalent exactly when the generator `1` has
the same self-braiding for both. -/
theorem nonempty_gauge_iff_braid_one_one_eq {c d : AbelianThreeCocycle (ZMod n) R} :
    Nonempty (Gauge c d) ↔ c.braid 1 1 = d.braid 1 1 :=
  ⟨fun ⟨g⟩ ↦ g.braid_self_eq 1, fun h ↦
    (nonempty_gauge_one (c / d) (by simp [h])).map Gauge.ofDiv⟩

/-- Abelian `3`-cocycles on a cyclic group are gauge equivalent exactly when they have the same
quadratic map. -/
theorem nonempty_gauge_iff_q_eq {c d : AbelianThreeCocycle (ZMod n) R} :
    Nonempty (Gauge c d) ↔ c.q = d.q :=
  ⟨fun ⟨g⟩ ↦ g.q_eq, fun h ↦ nonempty_gauge_iff_braid_one_one_eq.2 <| by
    simpa using DFunLike.congr_fun h 1⟩

end TauCeti.GradedObject.AbelianThreeCocycle
