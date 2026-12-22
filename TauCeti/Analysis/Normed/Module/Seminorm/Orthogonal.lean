/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Ring.IsNonarchimedean
public import Mathlib.Analysis.Normed.Module.Seminorm.Basic
public import Mathlib.LinearAlgebra.Finsupp.Supported
import Mathlib.Data.Set.Finite.Lattice

/-!
# Orthogonal families for a nonarchimedean seminorm

A family `v : ι → V` is orthogonal on `A ⊆ ι` for a seminorm `q` if every finite linear
combination `∑ aᵢ • v i` of terms indexed by `A` has seminorm at least each `‖aᵢ‖ * q (v i)`.
For a nonarchimedean seminorm, a vector `w` that is at least as close to `0` as to every point of
a submodule `F` is orthogonal to `F`, and adjoining such a vector to an orthogonal family keeps it
orthogonal.

## Main definitions and results

* `Seminorm.IsOrthogonalOn`: orthogonality of a family on a set of indices for a seminorm.
* `Seminorm.isOrthogonalOn_def`: the defining lower bound for finite linear combinations.
* `Seminorm.isOrthogonalOn_empty`, `Seminorm.IsOrthogonalOn.mono`,
  `Seminorm.isOrthogonalOn_iUnion_of_directed`: orthogonality on the empty set, on subsets, and
  on directed unions.
* `Seminorm.max_le_apply_smul_add_of_isNonarchimedean`: the one-step orthogonality inequality.
* `Seminorm.IsOrthogonalOn.insert`: adjoining a vector orthogonal to the span keeps a family
  orthogonal.

## References

* C. Perez-Garcia and W. H. Schikhof, *Locally Convex Spaces over Non-Archimedean Valued
  Fields*, Cambridge Studies in Advanced Mathematics 119, Cambridge University Press, 2010.
-/

public section

open Submodule

namespace Seminorm

section Definition

variable {K V ι : Type*} [SeminormedRing K] [AddCommGroup V] [Module K V]

/-- A family `v` is *orthogonal on `A`* for a seminorm `q` if every finite linear combination of
terms indexed by `A` has seminorm at least `‖l i‖ * q (v i)` for each of its coefficients
`l i`. -/
def IsOrthogonalOn (q : Seminorm K V) (v : ι → V) (A : Set ι) : Prop :=
  ∀ l ∈ Finsupp.supported K K A, ∀ i, ‖l i‖ * q (v i) ≤ q (Finsupp.linearCombination K v l)

/-- Orthogonality on `A` is characterized by the lower bound for every finite linear combination
of terms indexed by `A`. This is the introduction and elimination interface for
`Seminorm.IsOrthogonalOn`. -/
theorem isOrthogonalOn_def {q : Seminorm K V} {v : ι → V} {A : Set ι} :
    q.IsOrthogonalOn v A ↔
      ∀ l ∈ Finsupp.supported K K A, ∀ i, ‖l i‖ * q (v i) ≤ q (Finsupp.linearCombination K v l) :=
  Iff.rfl

variable {q : Seminorm K V} {v : ι → V}

/-- Every family is orthogonal on the empty set of indices. -/
@[simp]
theorem isOrthogonalOn_empty : q.IsOrthogonalOn v ∅ := fun l hl i ↦ by
  rw [Finsupp.supported_empty, Submodule.mem_bot] at hl
  simp [hl]

/-- Orthogonality on `A` restricts to orthogonality on every subset of `A`. -/
theorem IsOrthogonalOn.mono {A B : Set ι} (hA : q.IsOrthogonalOn v A) (hBA : B ⊆ A) :
    q.IsOrthogonalOn v B :=
  fun l hl ↦ hA l (Finsupp.supported_mono hBA hl)

/-- A family orthogonal on each member of a directed family of index sets is orthogonal on their
union. -/
theorem isOrthogonalOn_iUnion_of_directed {κ : Type*} {A : κ → Set ι}
    (hdir : Directed (· ⊆ ·) A) (hA : ∀ k, q.IsOrthogonalOn v (A k)) :
    q.IsOrthogonalOn v (⋃ k, A k) := by
  rcases isEmpty_or_nonempty κ with hκ | hκ
  · rw [Set.iUnion_of_empty]
    exact isOrthogonalOn_empty
  refine fun l hl ↦ ?_
  obtain ⟨k, hk⟩ := hdir.exists_mem_subset_of_finset_subset_biUnion
    ((Finsupp.mem_supported _ _).1 hl)
  exact hA k l ((Finsupp.mem_supported _ _).2 hk)

end Definition

variable {K V ι : Type*} [NormedField K] [AddCommGroup V] [Module K V] {q : Seminorm K V}

/-- If `w` is at least as close to `0` as to every point of a submodule `F` for a nonarchimedean
seminorm `q`, then adding a multiple of `w` to a point `z` of `F` decreases neither seminorm. -/
theorem max_le_apply_smul_add_of_isNonarchimedean (hq : IsNonarchimedean q) {F : Submodule K V}
    {w : V} (hw : ∀ z ∈ F, q w ≤ q (w - z)) (a : K) {z : V} (hz : z ∈ F) :
    max (‖a‖ * q w) (q z) ≤ q (a • w + z) := by
  have h₁ : ‖a‖ * q w ≤ q (a • w + z) := by
    rcases eq_or_ne a 0 with rfl | ha
    · simp
    have : a • w + z = a • (w - (-a⁻¹) • z) := by simp [smul_smul, ha]
    rw [this, map_smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hw _ (F.smul_mem _ hz)) (norm_nonneg a)
  refine max_le h₁ ?_
  calc q z = q ((a • w + z) + -(a • w)) := by rw [add_neg_cancel_comm]
    _ ≤ max (q (a • w + z)) (q (-(a • w))) := hq _ _
    _ = max (q (a • w + z)) (‖a‖ * q w) := by rw [map_neg_eq_map, map_smul_eq_mul]
    _ ≤ q (a • w + z) := max_le le_rfl h₁

/-- Adjoining to a `q`-orthogonal family `v` on `A` a vector `v n` at least as close to `0` as to
every point of the span of the family keeps it orthogonal, for a nonarchimedean seminorm `q`. -/
theorem IsOrthogonalOn.insert (hq : IsNonarchimedean q) {v : ι → V} {A : Set ι}
    (hA : q.IsOrthogonalOn v A) {n : ι} (hn : ∀ z ∈ span K (v '' A), q (v n) ≤ q (v n - z)) :
    q.IsOrthogonalOn v (insert n A) := by
  classical
  refine isOrthogonalOn_def.2 fun l hl i ↦ ?_
  have hl' : l.erase n ∈ Finsupp.supported K K A := by
    rw [Finsupp.mem_supported] at hl ⊢
    intro j hj
    rw [Finset.mem_coe, Finsupp.support_erase, Finset.mem_erase] at hj
    exact (Set.mem_insert_iff.1 (hl hj.2)).resolve_left hj.1
  have hz : Finsupp.linearCombination K v (l.erase n) ∈ span K (v '' A) :=
    (Finsupp.mem_span_image_iff_linearCombination K).2 ⟨_, hl', rfl⟩
  have hsplit : Finsupp.linearCombination K v l =
      l n • v n + Finsupp.linearCombination K v (l.erase n) := by
    conv_lhs => rw [← Finsupp.single_add_erase n l]
    rw [map_add, Finsupp.linearCombination_single]
  have hmax := max_le_apply_smul_add_of_isNonarchimedean hq hn (l n) hz
  rw [hsplit]
  rcases eq_or_ne i n with rfl | hi
  · exact (le_max_left _ _).trans hmax
  · rw [← Finsupp.erase_ne hi]
    exact (isOrthogonalOn_def.1 hA _ hl' i).trans ((le_max_right _ _).trans hmax)

end Seminorm
