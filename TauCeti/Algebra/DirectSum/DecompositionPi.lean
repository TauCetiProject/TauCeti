/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.DirectSum.Decomposition
public import Mathlib.LinearAlgebra.Pi
import TauCeti.Algebra.DirectSum.Internal

/-!
# Decompositions of finite products of graded modules

If finitely many modules `M i` are internal direct sums of submodules `ℳ i k`, then their product
`∀ i, M i` is the internal direct sum of the products of the pieces of each degree, the submodules
`Submodule.pi Set.univ fun i ↦ ℳ i k`: the part of degree `k` of a family is the family of the
parts of degree `k` of its coordinates. A finite product of bigraded complexes, such as the smooth
forms on a finite disjoint union of complex manifolds with their decomposition by type, is
decomposed in this way.

## Main definitions

* `TauCeti.DirectSum.Decomposition.pi`: the decomposition of a finite product of graded modules.

## Main results

* `TauCeti.DirectSum.coe_decompose_pi_apply`: for any decomposition of a product into the
  products of the pieces, the coordinates of the part of degree `k` of a family are the parts of
  degree `k` of its coordinates.
-/

public section

open _root_.DirectSum

namespace TauCeti.DirectSum

variable {ι κ R : Type*} [Semiring R] [DecidableEq κ] {M : ι → Type*} [∀ i, AddCommMonoid (M i)]
  [∀ i, Module R (M i)] (ℳ : ∀ i, κ → Submodule R (M i)) [∀ i, Decomposition (ℳ i)]

/-- The decomposition of a finite product of graded modules: the part of degree `k` of a family is
the family of the parts of degree `k` of its coordinates. -/
noncomputable instance Decomposition.pi [Finite ι] :
    Decomposition fun k ↦ Submodule.pi Set.univ fun i ↦ ℳ i k :=
  letI := Fintype.ofFinite ι
  letI := Classical.decEq ι
  Decomposition.ofLinearMap _
    (∑ i, lmap (fun k ↦ (LinearMap.single R M i).restrict fun _ hx ↦
        Submodule.le_comap_single_pi (I := Set.univ) (fun j ↦ ℳ j k) hx) ∘ₗ
      (decomposeLinearEquiv (ℳ i)).toLinearMap ∘ₗ LinearMap.proj i)
    (LinearMap.pi_ext' fun i ↦ decompose_lhom_ext (ℳ i) fun k ↦ LinearMap.ext fun x ↦ by
      simp only [LinearMap.comp_apply, LinearMap.sum_apply]
      rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [Pi.single_eq_of_ne hj]) (by simp)]
      simp)
    (linearMap_ext R fun k ↦ LinearMap.ext fun y ↦ by
      have hy (i : ι) : (y : ∀ j, M j) i ∈ ℳ i k := Submodule.mem_pi.1 y.property i trivial
      simp only [LinearMap.comp_apply, coeLinearMap_lof, LinearMap.sum_apply,
        LinearEquiv.coe_toLinearMap, LinearMap.proj_apply, decomposeLinearEquiv_apply,
        fun i ↦ decompose_of_mem (ℳ i) (hy i), ← lof_eq_of R, lmap_lof, ← map_sum,
        LinearMap.id_apply]
      congr 1
      exact Subtype.ext (by simp [Finset.univ_sum_single]))

/-- For any decomposition of a product of graded modules into the products of the pieces of each
degree, the coordinates of the part of degree `k` of a family are the parts of degree `k` of its
coordinates. -/
@[simp]
theorem coe_decompose_pi_apply [Decomposition fun k ↦ Submodule.pi Set.univ fun i ↦ ℳ i k]
    (x : ∀ i, M i) (k : κ) (i : ι) :
    (decompose (fun k ↦ Submodule.pi Set.univ fun i ↦ ℳ i k) x k : ∀ i, M i) i =
      decompose (ℳ i) (x i) k :=
  map_decompose_shift _ _ (Pi.evalAddMonoidHom M i) id Function.injective_id
    (fun _ _ hx ↦ Submodule.mem_pi.1 hx i trivial) k x

end TauCeti.DirectSum
