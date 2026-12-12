/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Basic

/-!
# The joint eigenspace of an augmentation

Let `𝔬` be a commutative semiring, `A` an `𝔬`-algebra acting on a module `V`, and
`χ : A →ₐ[𝔬] 𝔬` an augmentation. The joint eigenspace of `χ` is
`{y ∈ V | a • y = χ a • y for all a}`, as a subspace for any ring `K` acting on `V` compatibly
with `A` and `𝔬`. When `𝔬` and `A` are commutative rings and the actions are compatible, it is
the submodule of `V` killed by the kernel of `χ`.

## Main definitions

* `AlgHom.jointEigenspace`: the joint eigenspace `{y | ∀ a, a • y = χ a • y}` of `χ`.

## Main results

* `AlgHom.jointEigenspace_eq_iInf_eigenspace`: the joint eigenspace is the intersection of the
  eigenspaces of the operators `a • ·` for the eigenvalues `χ a`.
* `AlgHom.apply_mem_jointEigenspace_of_mem_span`: the span of the action preserves it.
* `AlgHom.mem_torsionBySet_ker_iff`: the vectors killed by `ker χ` are the joint eigenvectors.
-/

public section

open Submodule

namespace AlgHom

section Definition

variable {𝔬 A K V : Type*} [CommSemiring 𝔬] [Semiring A] [Algebra 𝔬 A] [AddCommMonoid V]
  [Module A V] [Module 𝔬 V] (χ : A →ₐ[𝔬] 𝔬)

variable (K V) [Semiring K] [Module K V] [SMulCommClass A K V] [SMulCommClass 𝔬 K V]

/-- The joint eigenspace of an augmentation `χ : A →ₐ[𝔬] 𝔬`: the vectors `y` with
`a • y = χ a • y` for every `a : A`, as a `K`-subspace for a ring `K` acting compatibly. -/
def jointEigenspace : Submodule K V where
  carrier := {y | ∀ a : A, a • y = χ a • y}
  add_mem' hx hy a := by rw [smul_add, smul_add, hx a, hy a]
  zero_mem' a := by rw [smul_zero, smul_zero]
  smul_mem' c y hy a := by rw [smul_comm a c, hy a, ← smul_comm (χ a) c y]

variable {K V}

/-- A vector lies in the joint eigenspace of `χ` exactly when `a • y = χ a • y` for every
`a : A`. -/
@[simp]
theorem mem_jointEigenspace {y : V} :
    y ∈ χ.jointEigenspace K V ↔ ∀ a : A, a • y = χ a • y :=
  Iff.rfl

/-- The joint eigenspace of `χ` is stable under the action of `𝔬`: on it, `c : 𝔬` acts as
`algebraMap 𝔬 A c`. -/
theorem smul_mem_jointEigenspace (c : 𝔬) {y : V} (hy : y ∈ χ.jointEigenspace K V) :
    c • y ∈ χ.jointEigenspace K V := by
  intro a
  have hc : algebraMap 𝔬 A c • y = c • y := by simpa using hy (algebraMap 𝔬 A c)
  rw [← hc, ← mul_smul, hy]
  simp [mul_smul, hc]

/-- The kernel of `χ` kills the joint eigenspace of `χ`. -/
theorem smul_eq_zero_of_mem_ker_of_mem_jointEigenspace {p : A}
    (hp : p ∈ RingHom.ker (χ : A →+* 𝔬)) {y : V}
    (hy : y ∈ χ.jointEigenspace K V) : p • y = 0 := by
  rw [hy p, ← RingHom.coe_coe, RingHom.mem_ker.1 hp, zero_smul]

/-- Every operator in the `K`-span of the action of `A` maps the joint eigenspace of `χ` into
itself. -/
theorem apply_mem_jointEigenspace_of_mem_span {K : Type*} [CommSemiring K] [Module K V]
    [SMulCommClass A K V] [SMulCommClass 𝔬 K V] {P : Module.End K V}
    (hP : P ∈ span K (Set.range (Module.toModuleEnd K (S := A) V))) {z : V}
    (hz : z ∈ χ.jointEigenspace K V) : P z ∈ χ.jointEigenspace K V := by
  induction hP using span_induction with
  | mem _ h =>
    obtain ⟨a, rfl⟩ := h
    rw [Module.toModuleEnd_apply, DistribSMul.toLinearMap_apply, (χ.mem_jointEigenspace).1 hz a]
    exact χ.smul_mem_jointEigenspace _ hz
  | zero => exact zero_mem _
  | add _ _ _ _ h₁ h₂ => exact add_mem h₁ h₂
  | smul c _ _ h => exact smul_mem _ c h

end Definition

/-- The joint eigenspace of `χ` is the intersection of the eigenspaces of the operators `a • ·`
for the eigenvalues `χ a`. -/
theorem jointEigenspace_eq_iInf_eigenspace {𝔬 A K V : Type*} [CommSemiring 𝔬] [Semiring A]
    [Algebra 𝔬 A] [CommRing K] [Algebra 𝔬 K] [AddCommGroup V] [Module A V] [Module 𝔬 V]
    [Module K V] [SMulCommClass A K V] [IsScalarTower 𝔬 K V] (χ : A →ₐ[𝔬] 𝔬) :
    χ.jointEigenspace K V = ⨅ a : A,
      Module.End.eigenspace (Module.toModuleEnd K (S := A) V a) (algebraMap 𝔬 K (χ a)) := by
  ext y
  simp [algebraMap_smul]

/-- The elements of `V` killed by the kernel of an augmentation `χ : A →ₐ[𝔬] 𝔬` are its joint
eigenvectors, the `x` with `a • x = χ a • x` for every `a`. -/
theorem mem_torsionBySet_ker_iff {𝔬 A V : Type*} [CommRing 𝔬] [CommRing A] [Algebra 𝔬 A]
    [AddCommMonoid V] [Module A V] [Module 𝔬 V] [IsScalarTower 𝔬 A V] (χ : A →ₐ[𝔬] 𝔬)
    {x : V} : x ∈ torsionBySet A V (RingHom.ker (χ : A →+* 𝔬)) ↔ ∀ a : A, a • x = χ a • x := by
  rw [mem_torsionBySet_iff]
  refine ⟨fun h a => ?_, fun h p => ?_⟩
  · have hp : a - algebraMap 𝔬 A (χ a) ∈ RingHom.ker (χ : A →+* 𝔬) := by simp [RingHom.mem_ker]
    calc a • x = (a - algebraMap 𝔬 A (χ a) + algebraMap 𝔬 A (χ a)) • x := by
          rw [sub_add_cancel]
      _ = χ a • x := by rw [add_smul, h ⟨_, hp⟩, zero_add, algebraMap_smul]
  · rw [h, ← RingHom.coe_coe, RingHom.mem_ker.1 p.property, zero_smul]

end AlgHom
