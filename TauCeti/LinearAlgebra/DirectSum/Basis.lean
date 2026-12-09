/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Submodule
public import TauCeti.Algebra.DirectSum.Component

/-!
# Homogeneous bases of homogeneous subspaces

A subspace closed under the components of an internal direct sum has a basis consisting of
homogeneous vectors. This allows basis arguments in a graded module to retain the degrees of
its vectors, without requiring finite-dimensionality of the whole module or of its pieces.
Conversely, in any basis of homogeneous vectors the coordinate along a basis vector only sees the
homogeneous component of that vector's degree (`Module.Basis.repr_decompose_apply_of_mem`).
-/

public section

namespace Submodule

variable {k V ι : Type*} [DivisionRing k] [AddCommGroup V] [Module k V] [DecidableEq ι]
  (H : Submodule k V) (ℳ : ι → Submodule k V) [DirectSum.Decomposition ℳ]

/-- A homogeneous subspace has a basis of homogeneous vectors, indexed by a subset of itself. -/
theorem exists_basis_isHomogeneousElem_of_isHomogeneous (hH : H.IsHomogeneous ℳ) :
    ∃ (t : Set H) (b : Module.Basis t k H), ∀ i, SetLike.IsHomogeneousElem ℳ (b i : V) := by
  classical
  let s : Set H := {x | ∃ d, (x : V) ∈ ℳ d}
  obtain ⟨t, hts, htspan, htli⟩ := exists_linearIndependent k s
  have hs : Submodule.span k s = ⊤ := by
    refine eq_top_iff.mpr fun x _ ↦ ?_
    let c (d : ι) : H := ⟨DirectSum.decompose ℳ (x : V) d, hH d x.property⟩
    have hx : x = ∑ d ∈ (DirectSum.decompose ℳ (x : V)).support, c d := by
      apply Subtype.ext
      simpa only [Submodule.coe_sum] using (DirectSum.sum_support_decompose ℳ (x : V)).symm
    rw [hx]
    exact Submodule.sum_mem _ fun d _ ↦ Submodule.subset_span ⟨d, SetLike.coe_mem _⟩
  have ht : Submodule.span k t = ⊤ := htspan.trans hs
  let b : Module.Basis t k H := .mk htli (by rw [Subtype.range_coe, ht])
  refine ⟨t, b, fun i ↦ ?_⟩
  -- `Basis.mk` uses the chosen independent vectors themselves as basis vectors.
  simpa only [b, Module.Basis.mk_apply, s, Set.mem_ofPred_eq, SetLike.IsHomogeneousElem]
    using hts i.property

end Submodule

namespace Module.Basis

variable {R M ι κ : Type*} [Semiring R] [AddCommMonoid M] [Module R M] [DecidableEq ι]
  {ℳ : ι → Submodule R M} [DirectSum.Decomposition ℳ]

/-- In a basis of homogeneous vectors, `c k` of degree `deg k`, the `k`-th coordinate of a vector
equals that of its homogeneous component of degree `deg k`. -/
theorem repr_decompose_apply_of_mem (c : Basis κ R M) {deg : κ → ι}
    (hc : ∀ k, c k ∈ ℳ (deg k)) (x : M) (k : κ) :
    c.repr (DirectSum.decompose ℳ x (deg k) : M) k = c.repr x k := by
  have hcoord : c.coord k ∘ₗ TauCeti.homogeneousComponent ℳ (deg k) = c.coord k := by
    refine c.ext fun j ↦ ?_
    rw [LinearMap.comp_apply]
    by_cases hj : deg j = deg k
    · rw [TauCeti.homogeneousComponent_apply_of_mem ℳ (hj ▸ hc j)]
    · have hjk : j ≠ k := fun h ↦ hj (h ▸ rfl)
      simp [TauCeti.homogeneousComponent_apply_of_mem_ne ℳ (hc j) hj, hjk]
  simpa using LinearMap.congr_fun hcoord x

/-- The dimension of a homogeneous piece counts the basis vectors of that degree. -/
theorem finrank_homogeneous_eq_natCard {K V ι κ : Type*} [DivisionRing K] [AddCommGroup V]
    [Module K V] [DecidableEq ι] {ℳ : ι → Submodule K V} [DirectSum.Decomposition ℳ]
    (b : Basis κ K V) {d : κ → ι} (hb : ∀ i, b i ∈ ℳ (d i)) (n : ι) :
    Module.finrank K (ℳ n) = Nat.card {i : κ // d i = n} := by
  let v (i : {i : κ // d i = n}) : ℳ n := ⟨b i, by
    simpa only [i.property] using hb i⟩
  have hli : LinearIndependent K v :=
    LinearIndependent.of_comp (ℳ n).subtype (b.linearIndependent.comp _ Subtype.val_injective)
  have hspan : Submodule.span K (Set.range v) = ⊤ := by
    apply Submodule.map_injective_of_injective (ℳ n).injective_subtype
    rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype]
    refine le_antisymm (Submodule.span_le.mpr ?_) fun x hx ↦ ?_
    · rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
      exact (v i).property
    · have heq : (ℳ n).subtype '' Set.range v = b '' {i | d i = n} := by
        rw [← Set.range_comp, ← Subtype.range_coe_subtype, ← Set.range_comp]
        rfl
      rw [heq, b.mem_span_image]
      intro i hi
      by_contra hne
      have h := b.repr_decompose_apply_of_mem hb x i
      rw [DirectSum.decompose_of_mem ℳ hx, DirectSum.of_eq_of_ne _ _ _ hne] at h
      exact (Finsupp.mem_support_iff.mp hi) (by simpa using h.symm)
  exact Module.finrank_eq_nat_card_basis (Basis.mk hli hspan.ge)

end Module.Basis
