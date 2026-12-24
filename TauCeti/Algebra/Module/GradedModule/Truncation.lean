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

If `M` is a right module over a graded algebra, a homogeneous submodule such as a truncation is a
right submodule as soon as homogeneous elements of the algebra send its homogeneous elements into
it (`Submodule.IsHomogeneous.toRightSubmodule`).

## Main definitions

* `TauCeti.DirectSum.truncation`: the elements supported in a set of degrees whose component of a
  given degree lies in a given submodule.
* `Submodule.IsHomogeneous.toRightSubmodule`: a homogeneous submodule which is stable under the
  action of homogeneous elements on homogeneous elements, as a right submodule.
-/

public section

open DirectSum MulOpposite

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
  rw [mem_truncation]
  refine ⟨fun h ↦ ⟨fun hp ↦ ?_, ?_⟩, fun h ↦ ⟨fun i hi ↦ ?_, ?_⟩⟩
  · rw [← decompose_of_mem_same ℳ hx, h.1 p hp]
  · rintro rfl
    rw [← decompose_of_mem_same ℳ hx]
    exact h.2
  · rcases eq_or_ne p i with rfl | hpi
    · simp [h.1 hi]
    · exact decompose_of_mem_ne ℳ hx hpi
  · rcases eq_or_ne p m with rfl | hpm
    · rw [decompose_of_mem_same ℳ hx]
      exact h.2 rfl
    · rw [decompose_of_mem_ne ℳ hx hpm]
      exact zero_mem S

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

namespace Submodule.IsHomogeneous

variable {ιA ιM σA σM R A M : Type*} [DecidableEq ιA] [DecidableEq ιM] [Semiring R] [Semiring A]
  [AddCommMonoid M] [Module R M] [Module Aᵐᵒᵖ M] [SetLike σA A] [AddSubmonoidClass σA A]
  [SetLike σM M] [AddSubmonoidClass σM M] (𝒜 : ιA → σA) [Decomposition 𝒜] {ℳ : ιM → σM}
  [Decomposition ℳ] {P Q : Submodule R M} (hP : P.IsHomogeneous ℳ) (hQ : Q.IsHomogeneous ℳ)
  (hPs : ∀ e, ∀ a ∈ 𝒜 e, ∀ p, ∀ x ∈ ℳ p, x ∈ P → op a • x ∈ P)
  (hQs : ∀ e, ∀ a ∈ 𝒜 e, ∀ p, ∀ x ∈ ℳ p, x ∈ Q → op a • x ∈ Q)

variable {𝒜} in
include hP hPs in
/-- A homogeneous submodule is stable under the right action of an algebra as soon as homogeneous
elements of the algebra send its homogeneous elements into it. -/
theorem op_smul_mem (a : A) {x : M} (hx : x ∈ P) : op a • x ∈ P := by
  classical
  rw [← sum_support_decompose 𝒜 a, ← sum_support_decompose ℳ x, Finset.op_sum, Finset.sum_smul]
  refine sum_mem fun e _ ↦ ?_
  rw [Finset.smul_sum]
  exact sum_mem fun p _ ↦ hPs e _ (SetLike.coe_mem _) p _ (SetLike.coe_mem _) (hP p hx)

/-- A homogeneous submodule, as a right submodule over an algebra whose homogeneous elements send
its homogeneous elements into it. -/
def toRightSubmodule : Submodule Aᵐᵒᵖ M where
  carrier := P
  add_mem' := P.add_mem
  zero_mem' := P.zero_mem
  smul_mem' a x hx := by
    rw [SetLike.mem_coe] at hx ⊢
    rw [← op_unop a]
    exact hP.op_smul_mem hPs a.unop hx

/-- The elements of `toRightSubmodule` are those of the original submodule. -/
@[simp]
theorem mem_toRightSubmodule {x : M} : x ∈ hP.toRightSubmodule 𝒜 hPs ↔ x ∈ P :=
  Iff.rfl

/-- The right submodule carried by a homogeneous submodule is homogeneous. -/
theorem isHomogeneous_toRightSubmodule : (hP.toRightSubmodule 𝒜 hPs).IsHomogeneous ℳ :=
  fun p _ hx ↦ (hP.mem_toRightSubmodule 𝒜 hPs).2 (hP p ((hP.mem_toRightSubmodule 𝒜 hPs).1 hx))

/-- The passage to right submodules preserves and reflects inclusions. -/
@[simp]
theorem toRightSubmodule_le_toRightSubmodule :
    hP.toRightSubmodule 𝒜 hPs ≤ hQ.toRightSubmodule 𝒜 hQs ↔ P ≤ Q :=
  Iff.rfl

end Submodule.IsHomogeneous
