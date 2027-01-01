/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Nilpotent.NewtonPolyPow
public import TauCeti.RingTheory.MvPolynomial.AlgebraicSet
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import TauCeti.Analysis.Polynomial.Path
public import Mathlib.Topology.Instances.Matrix
import Mathlib.Algebra.Group.AddChar
import TauCeti.Algebra.Group.Hom.Defs
import TauCeti.LinearAlgebra.Charpoly.Nilpotent
import TauCeti.Topology.Instances.Real.ForwardDiff

/-!
# Polynomial coordinates of unipotent flows

The Newton polynomial gives the coordinates of a continuous unipotent flow.
Each entry of an `n` by `n` real matrix flow has degree at most `n - 1`.
If the flow meets an algebraic set at infinitely many times, the entire flow
lies in that set. See `TauCeti.IsAlgebraicSet.mem_of_unipotent_flow`.

See G. A. Margulis and G. M. Tomanov, *Invariant measures for actions of unipotent groups
over local fields on homogeneous spaces*, Invent. Math. 116 (1994), §3.
-/

public section

open Polynomial

namespace TauCeti

variable {A : Type*} [Ring A] {d : ℕ}

/-- A continuous additive coordinate of a unipotent flow is the Newton polynomial
of the time-one element. Only this element needs a specified nilpotence bound. -/
theorem eval_newtonPolyPow_flow {u : ℝ → A}
    (hm : ∀ s t, u (s + t) = u s * u t) (hn : ∀ s, IsNilpotent (u s - 1))
    (hd : (u 1 - 1) ^ d = 0) (f : A →+ ℝ) (hc : Continuous (f ∘ u)) (t : ℝ) :
    (newtonPolyPow d (u 1) f).eval t = f (u t) := by
  have hunit : IsUnit (u 0) := by simpa using (hn 0).isUnit_add_one
  have h0 : u 0 = 1 := map_zero_eq_one_of_map_add_eq_mul_of_isUnit hm hunit
  have hp (s : ℝ) (n : ℕ) : u (n * s) = u s ^ n := by
    rw [← nsmul_eq_mul]
    exact (⟨u, h0, hm⟩ : AddChar ℝ A).map_nsmul_eq_pow n s
  refine hc.eval_eq_of_polynomial_progressions (fun N m ↦ ?_) (fun n ↦ ?_) t
  · generalize -(N : ℝ) = a, (m : ℝ)⁻¹ = s
    obtain ⟨k, hk⟩ := hn s
    let g := f.comp (AddMonoidHom.mulLeft (u a))
    refine ⟨newtonPolyPow k (u s) g, fun n ↦ ?_⟩
    rw [eval_newtonPolyPow_natCast hk, Function.comp_apply, hm, hp]
    simp only [g, AddMonoidHom.comp_apply, AddMonoidHom.coe_mulLeft]
  · rw [eval_newtonPolyPow_natCast hd, ← hp, mul_one, Function.comp_apply]

end TauCeti

open TauCeti

/-- Every entry of a continuous real unipotent flow of matrices of size `n` is a
polynomial of degree at most `n - 1`. No differentiability hypothesis is necessary. -/
theorem Continuous.isPolynomialPath_uncurry_of_unipotent_flow
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {u : ℝ → Matrix ι ι ℝ} (hc : Continuous u)
    (hm : ∀ s t, u (s + t) = u s * u t) (hn : ∀ s, IsNilpotent (u s - 1)) :
    TauCeti.Polynomial.IsPolynomialPath (Fintype.card ι - 1) (fun t ↦ Function.uncurry (u t)) := by
  refine ⟨?_⟩
  rintro ⟨i, j⟩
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
  obtain ⟨p, -, hp⟩ :=
    (hc.isPolynomialPath_uncurry_of_unipotent_flow hm hn).exists_polynomial (i, j)
  exact ⟨p, hp⟩

end TauCeti.IsAlgebraicSet
