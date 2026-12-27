/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Submodule
public import TauCeti.Algebra.DirectSum.Component
public import TauCeti.Algebra.DirectSum.Supported

/-!
# Truncations of graded modules

Let `M` be a module with a decomposition `ℳ` into homogeneous pieces. For a set `s` of degrees, a
degree `m` and a submodule `S` of `M`, the submodule `TauCeti.DirectSum.truncation ℳ s m S`
consists of the elements of `M` whose components vanish outside `s` and whose component of degree
`m` lies in `S`. For `s = Set.Iic m` it is a truncation of `M` from above at the degree `m`, and
for `s = Set.Ici m` a truncation from below; the submodule `S` prescribes what is kept in the
boundary degree, for instance the cycles, the coboundaries or a complement of the cycles of a
differential.

## Main definitions

* `TauCeti.DirectSum.truncation`: the elements supported in a set of degrees whose component of a
  given degree lies in a given submodule.

## Main results

* `TauCeti.DirectSum.mem_truncation_iff_of_mem`: the homogeneous elements of a truncation.
* `TauCeti.DirectSum.isHomogeneous_truncation`: truncations are homogeneous submodules.
-/

public section

open DirectSum

namespace TauCeti.DirectSum

variable {ι R M : Type*} [DecidableEq ι] [Semiring R] [AddCommMonoid M] [Module R M]
  (ℳ : ι → Submodule R M) [Decomposition ℳ] (s : Set ι) (m : ι) (S : Submodule R M)

/-- The elements of `M` whose components vanish outside the degrees in `s` and whose component of
degree `m` lies in `S`. -/
def truncation : Submodule R M :=
  (⨆ i : s, ℳ i) ⊓ S.comap (homogeneousComponent ℳ m)

variable {ℳ s m S}

/-- Membership in a truncation: the components outside `s` vanish and the component of degree `m`
lies in `S`. -/
theorem mem_truncation {x : M} :
    x ∈ truncation ℳ s m S ↔
      (∀ i, i ∉ s → (decompose ℳ x i : M) = 0) ∧ (decompose ℳ x m : M) ∈ S := by
  rw [truncation, Submodule.mem_inf, mem_iSup_iff_decompose_eq_zero, Submodule.mem_comap,
    homogeneousComponent_apply]

/-- A homogeneous element of degree `p` lies in a truncation exactly when it vanishes if `p ∉ s`
and lies in `S` if `p = m`. -/
theorem mem_truncation_iff_of_mem {p : ι} {x : M} (hx : x ∈ ℳ p) :
    x ∈ truncation ℳ s m S ↔ (p ∉ s → x = 0) ∧ (p = m → x ∈ S) := by
  have hdec (i : ι) : (decompose ℳ x i : M) = if p = i then x else 0 := by
    rw [← homogeneousProj_apply, coe_homogeneousProj_apply_of_mem ℳ hx]
  have h0 : (0 : M) ∈ S := zero_mem S
  simp only [mem_truncation, hdec]
  grind

variable (ℳ s m S) in
/-- Truncations are homogeneous: they contain the homogeneous components of their elements. -/
theorem isHomogeneous_truncation : (truncation ℳ s m S).IsHomogeneous ℳ := fun i x hx ↦ by
  rw [mem_truncation] at hx
  exact (mem_truncation_iff_of_mem (SetLike.coe_mem _)).2 ⟨hx.1 i, fun hi ↦ hi ▸ hx.2⟩

/-- A truncation is contained in every truncation with a larger set of degrees whose boundary
degree lies outside the original set. -/
theorem truncation_le_truncation {t : Set ι} {n : ι} {T : Submodule R M} (hst : s ⊆ t)
    (hn : n ∉ s) : truncation ℳ s m S ≤ truncation ℳ t n T := fun x hx ↦ by
  rw [mem_truncation] at hx ⊢
  exact ⟨fun i hi ↦ hx.1 i fun his ↦ hi (hst his), by rw [hx.1 n hn]; exact zero_mem T⟩

end TauCeti.DirectSum
