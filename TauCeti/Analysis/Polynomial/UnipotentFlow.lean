/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Nilpotent.NewtonPolyPow
public import TauCeti.RingTheory.MvPolynomial.AlgebraicSet
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.Topology.Algebra.Polynomial
public import Mathlib.Topology.Instances.Matrix
import Mathlib.Algebra.Group.AddChar
import Mathlib.Topology.Instances.Rat
import Mathlib.Tactic.FieldSimp
import TauCeti.LinearAlgebra.Charpoly.Nilpotent

/-!
# Polynomial coordinates of unipotent flows

The binomial expansion gives a polynomial on each arithmetic progression.
Each rational number belongs to a progression that also contains every
natural number. The values on the natural numbers determine the polynomial.
Continuity then gives the formula at every real time. For a real matrix flow, the
Cayley–Hamilton theorem bounds the degree of every coordinate by the matrix size
minus one. This gives the polynomial trajectories used in unipotent dynamics.

See G. A. Margulis and G. M. Tomanov, *Invariant measures for actions of unipotent groups
over local fields on homogeneous spaces*, Invent. Math. 116 (1994), §3.
-/

public section

open Polynomial

/-- For a continuous real function with polynomial samples on each arithmetic
progression, the polynomial for the natural samples gives all real values. -/
theorem Continuous.eval_eq_of_polynomial_progressions {f : ℝ → ℝ} (hf : Continuous f)
    (h : ∀ a s : ℝ, ∃ p : ℝ[X], ∀ n : ℕ, p.eval (n : ℝ) = f (a + n * s))
    {p : ℝ[X]} (hp : ∀ n : ℕ, p.eval (n : ℝ) = f n) : ∀ x : ℝ, p.eval x = f x := by
  suffices (fun x ↦ p.eval x) = f from congrFun this
  apply Rat.denseRange_cast.equalizer p.continuous hf
  ext q
  let m := (-q.num).toNat
  let b := q.num.toNat
  let d := q.den
  have hd : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_ne_zero
  obtain ⟨r, hr⟩ := h (-(m : ℝ) / d) (d : ℝ)⁻¹
  have he : r = p.comp (C (-(m : ℝ) / d) + X * C (d : ℝ)⁻¹) := by
    apply eq_of_infinite_eval_eq
    have hi : Function.Injective (fun n : ℕ ↦ ((n * d + m : ℕ) : ℝ)) := by
      intro n k he
      exact Nat.eq_of_mul_eq_mul_right q.den_pos
        (Nat.add_right_cancel (Nat.cast_injective (R := ℝ) he))
    apply (Set.infinite_range_of_injective hi).mono
    rintro _ ⟨n, rfl⟩
    rw [Set.mem_ofPred_eq, hr]
    simp only [eval_comp, eval_add, eval_mul, eval_C, eval_X]
    have harg : -(m : ℝ) / d + ((n * d + m : ℕ) : ℝ) * (d : ℝ)⁻¹ = n := by
      push_cast
      field_simp
      ring
    rw [harg, hp]
  have hx : -(m : ℝ) / d + (b : ℝ) * (d : ℝ)⁻¹ = q := by
    have hnum : (b : ℝ) - m = q.num := by exact_mod_cast Int.toNat_sub_toNat_neg q.num
    unfold d
    rw [Rat.cast_def, ← hnum]
    ring
  simpa only [Function.comp_apply, he, eval_comp, eval_add, eval_mul, eval_C, eval_X, hx] using hr b

namespace TauCeti

variable {A : Type*} [Ring A] {d : ℕ}

/-- A continuous additive coordinate of a unipotent flow is the Newton polynomial
of the time-one element. Only this element needs a specified nilpotence bound. -/
theorem eval_newtonPolyPow_flow {u : ℝ → A}
    (hm : ∀ s t, u (s + t) = u s * u t) (hn : ∀ s, IsNilpotent (u s - 1))
    (hd : (u 1 - 1) ^ d = 0) (f : A →+ ℝ) (hc : Continuous (f ∘ u)) (t : ℝ) :
    (newtonPolyPow d (u 1) f).eval t = f (u t) := by
  have hunit : IsUnit (u 0) := by simpa using (hn 0).isUnit_add_one
  have h0 : u 0 = 1 := hunit.mul_left_cancel (by rw [← hm, add_zero, mul_one])
  have hp (s : ℝ) (n : ℕ) : u (n * s) = u s ^ n := by
    rw [← nsmul_eq_mul]
    exact (⟨u, h0, hm⟩ : AddChar ℝ A).map_nsmul_eq_pow n s
  apply hc.eval_eq_of_polynomial_progressions
  · intro a s
    obtain ⟨k, hk⟩ := hn s
    let g := f.comp (AddMonoidHom.mulLeft (u a))
    refine ⟨newtonPolyPow k (u s) g, fun n ↦ ?_⟩
    rw [eval_newtonPolyPow_natCast hk, Function.comp_apply, hm, hp]
    simp only [g, AddMonoidHom.comp_apply, AddMonoidHom.coe_mulLeft]
  · intro n
    rw [eval_newtonPolyPow_natCast hd, ← hp, mul_one, Function.comp_apply]

end TauCeti

open TauCeti

/-- Every entry of a continuous real unipotent flow of matrices of size `n` is a
polynomial of degree at most `n - 1`. No differentiability hypothesis is necessary. -/
theorem Continuous.exists_polynomial_entry_of_unipotent_flow {ι : Type*} [Fintype ι] [DecidableEq ι]
    {u : ℝ → Matrix ι ι ℝ} (hc : Continuous u)
    (hm : ∀ s t, u (s + t) = u s * u t) (hn : ∀ s, IsNilpotent (u s - 1)) (i j : ι) :
    ∃ p : ℝ[X], p.natDegree ≤ Fintype.card ι - 1 ∧ ∀ t, p.eval t = u t i j := by
  have hd : (u 1 - 1) ^ Fintype.card ι = 0 := by
    have he := sub_eq_zero.mp
      (Matrix.isNilpotent_charpoly_sub_pow_of_isNilpotent (hn 1)).eq_zero
    exact Matrix.pow_eq_zero_of_charpoly_eq_X_pow he
  let f := Matrix.entryAddMonoidHom ℝ i j
  exact ⟨_, natDegree_newtonPolyPow_le _ (u 1) f,
    eval_newtonPolyPow_flow hm hn hd f (hc.matrix_elem i j)⟩

namespace TauCeti.IsAlgebraicSet

/-- A continuous real unipotent flow lies in an algebraic set if it
meets that set at infinitely many times in the given representation. -/
theorem mem_of_unipotent_flow {G ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ : G → Matrix ι ι ℝ} {S : Set G}
    (hS : IsAlgebraicSet (fun g ↦ Function.uncurry (ρ g)) S) {u : ℝ → G}
    (hc : Continuous (ρ ∘ u)) (hm : ∀ s t, ρ (u (s + t)) = ρ (u s) * ρ (u t))
    (hn : ∀ t, IsNilpotent (ρ (u t) - 1)) (hs : (u ⁻¹' S).Infinite) (t : ℝ) : u t ∈ S := by
  refine hS.mem_of_polynomial_path ?_ hs t
  rintro ⟨i, j⟩
  obtain ⟨p, -, hp⟩ := hc.exists_polynomial_entry_of_unipotent_flow hm hn i j
  exact ⟨p, hp⟩

end TauCeti.IsAlgebraicSet
