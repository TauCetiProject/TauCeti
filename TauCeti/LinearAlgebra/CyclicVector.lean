/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Determinant

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import TauCeti.LinearAlgebra.LinearIndependent.Iterate

/-!
# Cyclic vectors for additive endomorphisms

A vector is cyclic of rank `n` if its first `n` iterates under an additive endomorphism
form a basis. In a finite free module this is equivalent to the determinant of those
iterates, taken in any basis indexed by `Fin n`, being a unit.

A forward-invariant submodule containing a cyclic vector is the entire module.
Thus if every nonzero vector is cyclic, the only forward-invariant submodules are
zero and the whole module. Over a finite-dimensional vector space the converse
holds for semilinear maps.
-/

public noncomputable section

open Module

namespace TauCeti

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

variable {D : AddMonoid.End M} {n : ℕ} {v : M}

variable (R) in
/-- A *cyclic vector* of rank `n` for an additive endomorphism `D` of an `R`-module `M`: a vector
`v` such that `v, D v, …, D^(n-1) v` form a basis of `M`. -/
def IsCyclicVector (D : AddMonoid.End M) (n : ℕ) (v : M) : Prop :=
  LinearIndependent R (fun i : Fin n ↦ (D ^ (i : ℕ)) v) ∧
    Submodule.span R (Set.range fun i : Fin n ↦ (D ^ (i : ℕ)) v) = ⊤

/-- Unfolds `IsCyclicVector`: the first `n` iterates are linearly independent and span `M`. -/
theorem isCyclicVector_iff : IsCyclicVector R D n v ↔
    LinearIndependent R (fun i : Fin n ↦ (D ^ (i : ℕ)) v) ∧
      Submodule.span R (Set.range fun i : Fin n ↦ (D ^ (i : ℕ)) v) = ⊤ :=
  Iff.rfl

/-- `IsCyclicVector` in terms of the function iterates `(⇑D)^[i]` rather than the powers `D ^ i` in
`AddMonoid.End M`. -/
theorem isCyclicVector_iff_iterate : IsCyclicVector R D n v ↔
    LinearIndependent R (fun i : Fin n ↦ (⇑D)^[i] v) ∧
      Submodule.span R (Set.range fun i : Fin n ↦ (⇑D)^[i] v) = ⊤ := by
  simp only [isCyclicVector_iff, AddMonoid.End.coe_pow]

/-- A vector whose first `n` iterates form a basis is cyclic of rank `n`. -/
theorem IsCyclicVector.of_basis (b : Basis (Fin n) R M) (hb : ∀ i, b i = (D ^ (i : ℕ)) v) :
    IsCyclicVector R D n v := by
  have : ⇑b = fun i : Fin n ↦ (D ^ (i : ℕ)) v := funext hb
  exact ⟨this ▸ b.linearIndependent, this ▸ b.span_eq⟩

/-- A vector is cyclic of rank `n` if and only if the determinant of its first `n` iterates in a
basis indexed by `Fin n` is a unit. -/
theorem isCyclicVector_iff_isUnit_det (b : Basis (Fin n) R M) :
    IsCyclicVector R D n v ↔ IsUnit (b.det fun i ↦ (D ^ (i : ℕ)) v) :=
  b.is_basis_iff_det

/-- The basis `v, D v, …, D^(n-1) v` given by a cyclic vector `v`. -/
def IsCyclicVector.basis (h : IsCyclicVector R D n v) : Basis (Fin n) R M :=
  Basis.mk h.1 h.2.ge

@[simp]
theorem IsCyclicVector.coe_basis (h : IsCyclicVector R D n v) :
    ⇑h.basis = fun i : Fin n ↦ (D ^ (i : ℕ)) v :=
  Basis.coe_mk _ _

/-- The `i`-th cyclic basis vector is the `i`-th iterate of the endomorphism on `v`. -/
theorem IsCyclicVector.basis_apply (h : IsCyclicVector R D n v) (i : Fin n) :
    h.basis i = (D^[i.val]) v := by
  simpa only [AddMonoid.End.coe_pow] using congrFun h.coe_basis i

/-- Summing the iterates of a cyclic vector with the cyclic coordinates of `x` recovers `x`. -/
theorem IsCyclicVector.sum_repr_iterate (h : IsCyclicVector R D n v) (x : M) :
    ∑ i : Fin n, h.basis.repr x i • (D^[i.val]) v = x := by
  simpa only [h.basis_apply] using h.basis.sum_repr x

/-- The basis given by a cyclic vector consists of the function iterates `(⇑D)^[i] v`. -/
theorem IsCyclicVector.coe_basis_eq_iterate (h : IsCyclicVector R D n v) :
    ⇑h.basis = fun i : Fin n ↦ (⇑D)^[i] v := by
  simp only [h.coe_basis, AddMonoid.End.coe_pow]

/-- A forward-invariant submodule containing a cyclic vector is the entire module. -/
theorem IsCyclicVector.eq_top_of_mem (h : IsCyclicVector R D n v) {W : Submodule R M}
    (hv : v ∈ W) (hW : ∀ x ∈ W, D x ∈ W) : W = ⊤ := by
  refine (Submodule.eq_top_iff_forall_basis_mem h.basis).mpr fun i ↦ ?_
  rw [h.basis_apply]
  exact Set.MapsTo.iterate (show Set.MapsTo D W W from fun {y} hy => hW y hy) i.val hv

/-- If all nonzero vectors are cyclic, every forward-invariant submodule is trivial. -/
theorem eq_bot_or_eq_top_of_forall_isCyclicVector
    (h : ∀ x : M, x ≠ 0 → ∃ n, IsCyclicVector R D n x)
    (W : Submodule R M) (hW : ∀ x ∈ W, D x ∈ W) : W = ⊥ ∨ W = ⊤ := by
  by_cases hw : W = ⊥
  · exact Or.inl hw
  obtain ⟨x, hx, hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hw
  obtain ⟨_, hc⟩ := h x hn
  exact Or.inr (hc.eq_top_of_mem hx hW)

section Field

variable {K : Type*} [Field K] [Module K M] [FiniteDimensional K M]

/-- In a finite-dimensional vector space, a vector whose first `finrank K M` iterates are linearly
independent is cyclic of rank `finrank K M`. -/
theorem IsCyclicVector.of_linearIndependent_iterate
    (h : LinearIndependent K fun i : Fin (finrank K M) ↦ (⇑D)^[i] v) :
    IsCyclicVector K D (finrank K M) v :=
  isCyclicVector_iff_iterate.mpr ⟨h, h.span_eq_top_of_card_eq_finrank' (Fintype.card_fin _)⟩

omit [FiniteDimensional K M] in
/-- If the only nonzero forward-invariant subspace is the whole space, every nonzero
vector generates a basis under iteration of the semilinear map. -/
theorem _root_.LinearMap.isCyclicVector_of_eq_top_of_mapsTo {σ : K →+* K} (D : M →ₛₗ[σ] M)
    (hs : ∀ W : Submodule K M, Set.MapsTo D W W → W ≠ ⊥ → W = ⊤)
    (x : M) (hx : x ≠ 0) : IsCyclicVector K D.toAddMonoidHom (finrank K M) x := by
  have hd : ¬ LinearIndependent K (fun i : ℕ => D^[i] x) := by
    intro hi
    let s := (fun i : ℕ => D^[i] x) '' (Set.univ \ {0})
    have he : Submodule.span K s = ⊤ := by
      refine hs _ (Set.mapsTo_iff_image_subset.mpr ((Submodule.image_span_subset D _ _).mpr ?_)) ?_
      · rintro _ ⟨i, _, rfl⟩
        exact Submodule.subset_span ⟨i + 1, by simp, Function.iterate_succ_apply' D i x⟩
      · intro hz
        have h : D^[1] x ∈ Submodule.span K s := Submodule.subset_span ⟨1, by simp, rfl⟩
        exact hi.ne_zero 1 (by simpa only [hz, Submodule.mem_bot] using h)
    exact linearIndependent_iff_notMem_span.mp hi 0 (he.symm ▸ Submodule.mem_top)
  obtain ⟨n, hi, hn⟩ :=
    Function.exists_linearIndependent_iterate_mem_span_of_not_linearIndependent D hx hd
  let W := Submodule.span K (Set.range fun i : Fin (n + 1) => D^[i.val] x)
  have he : x ∈ W := Submodule.subset_span ⟨0, rfl⟩
  have ht : W = ⊤ := by
    refine hs W ?_ (fun h => hx (by simpa [h] using he))
    refine Set.mapsTo_iff_image_subset.mpr ((Submodule.image_span_subset D _ W).mpr ?_)
    rintro _ ⟨i,rfl⟩
    dsimp only
    rw [← Function.iterate_succ_apply' D]
    by_cases h : i.val = n
    · rw [h]; exact hn
    · exact Submodule.subset_span ⟨⟨i.val + 1, by omega⟩, rfl⟩
  have hc : finrank K M = n + 1 :=
    (finrank_eq_card_basis (Module.Basis.mk hi ht.ge)).trans (Fintype.card_fin _)
  rw [hc]
  exact isCyclicVector_iff_iterate.mpr ⟨hi, ht⟩

end Field

end TauCeti
