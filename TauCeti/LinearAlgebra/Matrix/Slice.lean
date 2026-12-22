/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Piecewise
public import Mathlib.LinearAlgebra.Matrix.Defs
import TauCeti.Data.Finset.Update

/-!
# Coordinate-slice identities for matrices indexed by dependent products

This file proves the division-free cross-multiplication identity
`Matrix.piecewise_mul_prod_eq_of_slice_eq_smul` for matrices `T : Matrix (∀ s, a s) (∀ s, b s) R`
indexed by dependent products over an arbitrary commutative monoid `R`: for any finite subset
`t : Finset S`, if every `s₀`-slice
`(r, k) ↦ T (Function.update i s₀ r) (Function.update j s₀ k)` for `s₀ ∈ t` is a scalar multiple
of a matrix `B s₀`, then
`T (t.piecewise i r₀) (t.piecewise j k₀) * ∏ s ∈ t, B s (r₀ s) (k₀ s) =
  T r₀ k₀ * ∏ s ∈ t, B s (i s) (j s)`.
-/

public section

namespace Matrix

/-- **Division-free cross-multiplication identity for coordinate slices.** For any finite subset
`t : Finset S`, if every `s₀`-slice of `T : Matrix (∀ s, a s) (∀ s, b s) R` with `s₀ ∈ t` is a
scalar multiple of `B s₀`, then for any indices `r₀, i : ∀ s, a s`, `k₀, j : ∀ s, b s`,
`T (t.piecewise i r₀) (t.piecewise j k₀) * ∏ s ∈ t, B s (r₀ s) (k₀ s) =
  T r₀ k₀ * ∏ s ∈ t, B s (i s) (j s)`. -/
theorem piecewise_mul_prod_eq_of_slice_eq_smul {S R : Type*} [DecidableEq S] [CommMonoid R]
    {a b : S → Type*} (B : ∀ s : S, Matrix (a s) (b s) R) (T : Matrix (∀ s, a s) (∀ s, b s) R)
    (t : Finset S)
    (hslice : ∀ s₀ ∈ t, ∀ (i : ∀ s, a s) (j : ∀ s, b s), ∃ c : R,
      (Matrix.of fun r k ↦ T (Function.update i s₀ r) (Function.update j s₀ k)) = c • B s₀)
    (r₀ : ∀ s, a s) (k₀ : ∀ s, b s) (i : ∀ s, a s) (j : ∀ s, b s) :
    T (t.piecewise i r₀) (t.piecewise j k₀) * ∏ s ∈ t, B s (r₀ s) (k₀ s) =
      T r₀ k₀ * ∏ s ∈ t, B s (i s) (j s) := by
  induction t using Finset.induction_on with
  | empty => simp
  | @insert s₀ t hs₀ ih =>
    obtain ⟨d, hd⟩ := hslice s₀ (Finset.mem_insert_self s₀ t)
      (t.piecewise i r₀) (t.piecewise j k₀)
    have h1 := congrFun (congrFun hd (i s₀)) (j s₀)
    have h2 := congrFun (congrFun hd (r₀ s₀)) (k₀ s₀)
    simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
      t.update_piecewise_self_of_notMem i r₀ hs₀,
      t.update_piecewise_self_of_notMem j k₀ hs₀] at h1 h2
    rw [Finset.piecewise_insert, Finset.piecewise_insert, Finset.prod_insert hs₀,
      Finset.prod_insert hs₀, h1]
    have ih' := ih (fun s hs ↦ hslice s (Finset.mem_insert_of_mem hs))
    rw [h2] at ih'
    calc
      d * B s₀ (i s₀) (j s₀) * (B s₀ (r₀ s₀) (k₀ s₀) * ∏ x ∈ t, B x (r₀ x) (k₀ x))
        = (d * B s₀ (r₀ s₀) (k₀ s₀) * ∏ x ∈ t, B x (r₀ x) (k₀ x)) * B s₀ (i s₀) (j s₀) := by
          ac_rfl
      _ = (T r₀ k₀ * ∏ x ∈ t, B x (i x) (j x)) * B s₀ (i s₀) (j s₀) := by rw [ih']
      _ = T r₀ k₀ * (B s₀ (i s₀) (j s₀) * ∏ x ∈ t, B x (i x) (j x)) := by ac_rfl

end Matrix
