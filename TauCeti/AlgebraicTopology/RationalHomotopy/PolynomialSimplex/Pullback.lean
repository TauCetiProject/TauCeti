/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.RationalHomotopy.PolynomialSimplex.Coordinates
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Polynomial coordinate pullbacks

A map of simplex vertices pulls each barycentric coordinate back to the sum of coordinates
in its fiber. This is the degree-zero part of the simplicial pullbacks in Hess, Definition 1.19.
-/

public section

namespace TauCeti.PolynomialSimplex

variable (K : Type*) [CommRing K] {m n : ℕ}

/-- Fiber sums of barycentric coordinates still sum to one. -/
theorem sum_coordinate_fibers (θ : Fin (m + 1) → Fin (n + 1)) :
    ∑ i : Fin (n + 1), ∑ j ∈ Finset.univ.filter (fun j ↦ θ j = i), coordinate K m j = 1 := by
  rw [Finset.sum_fiberwise]
  exact sum_coordinate K m

/-- Pull back polynomial coordinates along a map of simplex vertices. -/
noncomputable def pullback (θ : Fin (m + 1) → Fin (n + 1)) :
    MvPolynomial (Fin n) K →ₐ[K] MvPolynomial (Fin m) K :=
  lift fun i ↦ ∑ j ∈ Finset.univ.filter (fun j ↦ θ j = i), coordinate K m j

/-- Vertex pullback sends each coordinate to the sum over its fiber. -/
@[simp]
theorem pullback_coordinate (θ : Fin (m + 1) → Fin (n + 1)) (i : Fin (n + 1)) :
    pullback K θ (coordinate K n i) =
      ∑ j ∈ Finset.univ.filter (fun j ↦ θ j = i), coordinate K m j :=
  lift_coordinate _ (sum_coordinate_fibers K θ) i

/-- Vertex pullback evaluates each independent variable by the corresponding coordinate fiber. -/
@[simp]
theorem pullback_X (θ : Fin (m + 1) → Fin (n + 1)) (j : Fin n) :
    pullback K θ (MvPolynomial.X j) =
      ∑ k ∈ Finset.univ.filter (fun k ↦ θ k = j.succ), coordinate K m k := by
  simpa only [coordinate_succ] using pullback_coordinate K θ j.succ

/-- Identity vertex maps induce identity algebra maps. -/
@[simp]
theorem pullback_id : pullback K (id : Fin (n + 1) → Fin (n + 1)) = AlgHom.id K _ := by
  apply algHom_ext_coordinate
  intro i
  simp [Finset.sum_filter]

/-- Composing vertex maps composes polynomial pullbacks in the opposite order. -/
@[simp]
theorem pullback_comp {l : ℕ} (θ : Fin (l + 1) → Fin (m + 1))
    (φ : Fin (m + 1) → Fin (n + 1)) :
    (pullback K θ).comp (pullback K φ) = pullback K (φ ∘ θ) := by
  apply algHom_ext_coordinate
  intro i
  simp only [AlgHom.comp_apply, map_sum, pullback_coordinate]
  simpa only [Function.comp_apply, Finset.mem_filter, Finset.mem_univ, true_and] using
    (Finset.sum_fiberwise_eq_sum_filter (Finset.univ : Finset (Fin (l + 1)))
      (Finset.univ.filter (fun j ↦ φ j = i)) θ (coordinate K l))

end TauCeti.PolynomialSimplex
