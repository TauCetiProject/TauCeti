/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Submodule
public import TauCeti.Algebra.DirectSum.Component
public import TauCeti.Algebra.DirectSum.Internal

/-!
# Homogeneous bases of homogeneous subspaces

A subspace closed under the components of an internal direct sum has a basis consisting of
homogeneous vectors. This allows basis arguments in a graded module to retain the degrees of
its vectors, without requiring finite-dimensionality of the whole module or of its pieces.
Conversely, in any basis of homogeneous vectors the coordinate along a basis vector only sees the
homogeneous component of that vector's degree (`Module.Basis.repr_decompose_apply_of_mem`), each
homogeneous piece is spanned by the basis vectors of its degree
(`Module.Basis.eq_span_image_fiber_of_mem`), and a homogeneous component keeps exactly the
coordinates of its degree (`Module.Basis.repr_decompose_apply`).

In an internal direct sum `M = ⨁ i, A i`, Mathlib's `DirectSum.IsInternal.collectedBasis` collects
bases of the summands into a basis of `M`. Every basis of `M` indexed by a sigma type whose
`⟨i, j⟩`-th vector lies in `A i` arises in this way from unique bases of the summands
(`DirectSum.IsInternal.collectedBasisEquiv`).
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

/-- In a basis of homogeneous vectors, `c k` of degree `deg k`, the degree-`i` piece is spanned by
the basis vectors of degree `i`. -/
theorem eq_span_image_fiber_of_mem (c : Basis κ R M) {deg : κ → ι}
    (hc : ∀ k, c k ∈ ℳ (deg k)) (i : ι) :
    ℳ i = Submodule.span R (c '' {k | deg k = i}) := by
  let := (c.isInternal_span_image_fiber deg).chooseDecomposition
  refine (congrFun (DirectSum.Decomposition.eq_of_subset
    (fun i => Submodule.span R (c '' {k | deg k = i})) ℳ fun i => Submodule.span_le.2 ?_) i).symm
  rintro _ ⟨k, rfl, rfl⟩
  exact hc k

/-- In a basis of homogeneous vectors, `c k` of degree `deg k`, the degree-`i` component of a
vector keeps exactly its coordinates along the basis vectors of degree `i`. -/
theorem repr_decompose_apply (c : Basis κ R M) {deg : κ → ι}
    (hc : ∀ k, c k ∈ ℳ (deg k)) (x : M) (i : ι) (k : κ) :
    c.repr (DirectSum.decompose ℳ x i : M) k = if deg k = i then c.repr x k else 0 := by
  split_ifs with h
  · subst h
    exact c.repr_decompose_apply_of_mem hc x k
  · have hx := c.mem_span_image.1
      ((c.eq_span_image_fiber_of_mem hc i).le (DirectSum.decompose ℳ x i).property)
    exact Finsupp.notMem_support_iff.1 fun hk => h (hx hk)

end Module.Basis

namespace DirectSum.IsInternal

variable {R M ι : Type*} [Semiring R] [AddCommMonoid M] [Module R M] [DecidableEq ι]
  {A : ι → Submodule R M} {α : ι → Type*}

/-- **Bases adapted to an internal direct sum.** For an internal direct sum `M = ⨁ i, A i`,
families of bases of the summands `A i` correspond to the bases of `M` whose `⟨i, j⟩`-th vector
lies in `A i`. The basis of `M` is Mathlib's `DirectSum.IsInternal.collectedBasis`. -/
noncomputable def collectedBasisEquiv (hA : IsInternal A) :
    (∀ i, Module.Basis (α i) R (A i)) ≃
      {b : Module.Basis (Σ i, α i) R M // ∀ x, b x ∈ A x.1} where
  toFun v := ⟨hA.collectedBasis v, hA.collectedBasis_mem v⟩
  invFun b i := .mk (v := fun j ↦ ⟨b.val ⟨i, j⟩, b.property ⟨i, j⟩⟩)
    (.of_comp (A i).subtype (b.val.linearIndependent.comp _ sigma_mk_injective)) (by
      let := hA.chooseDecomposition
      rw [← Submodule.map_le_map_iff_of_injective (A i).injective_subtype, Submodule.map_span,
        Submodule.map_subtype_top]
      refine (b.val.eq_span_image_fiber_of_mem b.property i).le.trans (Submodule.span_mono ?_)
      rintro _ ⟨⟨i, j⟩, rfl, rfl⟩
      exact ⟨_, ⟨j, rfl⟩, rfl⟩)
  left_inv v := by ext i j; simp
  right_inv b := by ext x; simp

@[simp]
theorem coe_collectedBasisEquiv_apply (hA : IsInternal A)
    (v : ∀ i, Module.Basis (α i) R (A i)) :
    (hA.collectedBasisEquiv v : Module.Basis (Σ i, α i) R M) = hA.collectedBasis v := (rfl)

/-- The basis of the summand `A i` obtained from an adapted basis `b` of `M` consists of the
vectors `b ⟨i, j⟩`. -/
@[simp]
theorem coe_collectedBasisEquiv_symm_apply (hA : IsInternal A)
    (b : {b : Module.Basis (Σ i, α i) R M // ∀ x, b x ∈ A x.1}) (i : ι) (j : α i) :
    (hA.collectedBasisEquiv.symm b i j : M) = b.val ⟨i, j⟩ := by
  simp [collectedBasisEquiv]

end DirectSum.IsInternal
