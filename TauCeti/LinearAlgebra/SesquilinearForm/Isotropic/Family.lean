/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.SesquilinearForm.Orthogonal
import Mathlib.Data.Set.Finite.Lattice

/-!
# Isotropic dual families

Let `B` be an `ε`-hermitian form over a commutative ring `R` with an endomorphism `σ`, that is,
`B x y = ε * σ (B y x)`. If `e` is a countable isotropic family and `f` is dual to it,
`B (f i) (e j) = δᵢⱼ`, then `f` can be corrected by combinations of the vectors `e j` to be
isotropic as well, provided that each `B (f i) (f i)` has the form `d + ε * σ d`. The correction is
triangular, and only the diagonal values need this condition, so no division by two is involved.

## Main results

* `LinearMap.exists_dual_isotropic_family`: a dual family of a countable isotropic family can be
  chosen isotropic, changing each of its vectors by an element of the span of the isotropic family.
-/

public section

namespace LinearMap

/-- Dual partners `f` of a countable isotropic family `e` can be chosen isotropic for an
`ε`-hermitian form `B`, that is, `B x y = ε * σ (B y x)`, if each `B (f i) (f i)` has the form
`d + ε * σ d`. Each partner changes only by an element of the span of `e`. The special cases for
alternating and symmetric bilinear forms are
`LinearMap.BilinForm.IsAlt.exists_dual_isotropic_family` and
`LinearMap.BilinForm.IsSymm.exists_dual_isotropic_family`. The family is countable so that each
partner can be corrected by finitely many vectors of `e`. -/
theorem exists_dual_isotropic_family {R V ι : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    [Countable ι] [DecidableEq ι] {σ : R →+* R} {B : V →ₛₗ[σ] V →ₗ[R] R} {ε : R}
    (hB : ∀ x y, B x y = ε * σ (B y x)) (e f : ι → V)
    (hf : ∀ i, ∃ d, B (f i) (f i) = d + ε * σ d)
    (he : ∀ i j, B (e i) (e j) = 0)
    (hfe : ∀ i j, B (f i) (e j) = if i = j then 1 else 0) :
    ∃ f' : ι → V,
      (∀ i j, B (f' i) (e j) = if i = j then 1 else 0) ∧
      (∀ i j, B (f' i) (f' j) = 0) ∧
      (∀ i, f' i - f i ∈ Submodule.span R (Set.range e)) := by
  choose d hd using hf
  -- Number the family, and correct each partner by the vectors `e j` numbered up to its own index.
  obtain ⟨a, ha⟩ := exists_injective_nat ι
  let s (i : ι) : Finset ι := ((Set.finite_Iic (a i)).preimage ha.injOn).toFinset
  let c (i j : ι) : R := if i = j then -d i else -B (f j) (f i)
  let f' (i : ι) : V := f i + ∑ j ∈ s i, c i j • e j
  have hf'e (i j : ι) : B (f' i) (e j) = if i = j then 1 else 0 := by
    simp [f', he, hfe]
  have hef' (i j : ι) : B (e i) (f' j) = if j = i then ε else 0 := by
    rw [hB, hf'e]
    split_ifs <;> simp
  have hpair (i j : ι) : B (f' i) (f' j) =
      B (f i) (f j) + (if a i ≤ a j then c j i else 0) +
        if a j ≤ a i then ε * σ (c i j) else 0 := by
    have hff' : B (f i) (f' j) = B (f i) (f j) + if a i ≤ a j then c j i else 0 := by
      simp [f', hfe, s]
    rw [← hff', show f' i = f i + ∑ k ∈ s i, c i k • e k from rfl]
    simp [hef', s, mul_comm]
  refine ⟨f', hf'e, fun i j ↦ ?_, fun i ↦ ?_⟩
  swap
  · simp only [f', add_sub_cancel_left]
    exact sum_mem fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  rw [hpair]
  rcases lt_trichotomy (a i) (a j) with hij | hij | hji
  · simp [c, hij.le, hij.not_ge, ne_of_apply_ne a hij.ne']
  · obtain rfl := ha hij
    simp [c, hd]
  · simp [c, hji.le, hji.not_ge, ne_of_apply_ne a hji.ne', ← hB]

end LinearMap
