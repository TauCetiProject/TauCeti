/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import TauCeti.RingTheory.Idempotents.SquareRootOne

import TauCeti.LinearAlgebra.End.Basic

/-!
# The eigenspace projections of an involution

Let `g` be an involution of a module `Y` over a commutative ring `k` in which `2` is invertible,
and let `μ : k` with `μ * μ = 1`. Then `μ • g` squares to `1`, so `½ (1 + μ g)`
(`TauCeti.halfOneAdd k (μ • g)`) projects `Y` onto the `μ`-eigenspace of `g`. It fixes that
eigenspace and kills the `-μ`-eigenspace, and the projections for `μ` and `-μ` add up to the
identity.

## Main definitions

* `Module.End.eigenProjOfInvolutive`: the projection `½ (1 + μ g) : Y → Eig(g, μ)`.

## Main results

* `Module.End.coe_eigenProjOfInvolutive_apply`: the projection is `y ↦ ½ (y + μ g y)`.
* `Module.End.eigenProjOfInvolutive_apply_of_mem`: it fixes the `μ`-eigenspace.
* `Module.End.eigenProjOfInvolutive_apply_of_mem_neg`: it kills the `ν`-eigenspace for `μ ν = -1`.
* `Module.End.eigenProjOfInvolutive_add_eigenProjOfInvolutive_neg`: the projections for `μ` and
  `-μ` add up to the identity.
* `Module.End.hasEigenvalue_or_neg_of_involutive`: one of these eigenspaces is nonzero if
  `Y` is nontrivial.
* `Module.End.eigenspace_one_eq_bot_iff_eq_neg_one`: if `2` is a non-zero-divisor on `Y`, an
  involution has no nonzero fixed vector exactly when it is `-1`.
* `Module.End.exists_apply_eq_one_and_apply_eq_neg_of_involutive`: over a field in which `2` is
  invertible, a nonzero functional `φ` with `φ ∘ g = -φ` takes the value `1` on the
  `-1`-eigenspace of `g`.
-/

public section

noncomputable section

namespace Module.End

open TauCeti

variable {k Y : Type*} [CommRing k] [Invertible (2 : k)] [AddCommGroup Y] [Module k Y]
  {g : Module.End k Y}

/-- The projection `½ (1 + μ g)` of `Y` onto the `μ`-eigenspace of an involution `g`, for
`μ * μ = 1`. -/
def eigenProjOfInvolutive (hg : Function.Involutive g) {μ : k} (hμ : μ * μ = 1) :
    Y →ₗ[k] g.eigenspace μ :=
  LinearMap.codRestrict _ (halfOneAdd k (μ • g)) fun y ↦ by
    have h : g * halfOneAdd k (μ • g) = μ • halfOneAdd k (μ • g) := by
      conv_rhs => rw [← mul_halfOneAdd k (smul_mul_smul_self_eq_one hg hμ)]
      rw [smul_mul_assoc, smul_smul, hμ, one_smul]
    exact mem_eigenspace_iff.2 (LinearMap.congr_fun h y)

/-- The projection onto the `μ`-eigenspace of an involution is `y ↦ ½ (y + μ g y)`. -/
@[simp]
theorem coe_eigenProjOfInvolutive_apply (hg : Function.Involutive g) {μ : k} (hμ : μ * μ = 1)
    (y : Y) : (eigenProjOfInvolutive hg hμ y : Y) = (⅟2 : k) • (y + μ • g y) := by
  simp [eigenProjOfInvolutive, halfOneAdd_def]

/-- The projection onto the `μ`-eigenspace fixes the `μ`-eigenspace. -/
@[simp]
theorem eigenProjOfInvolutive_apply_of_mem (hg : Function.Involutive g) {μ : k}
    (hμ : μ * μ = 1) (y : g.eigenspace μ) : eigenProjOfInvolutive hg hμ y = y := by
  apply Subtype.ext
  rw [coe_eigenProjOfInvolutive_apply, mem_eigenspace_iff.1 y.property, smul_smul, hμ, one_smul,
    ← two_smul k, invOf_smul_smul]

/-- The projection onto the `μ`-eigenspace kills the `ν`-eigenspace when `μ ν = -1`, that is, when
`ν = -μ`. -/
@[simp]
theorem eigenProjOfInvolutive_apply_of_mem_neg (hg : Function.Involutive g) {μ ν : k}
    (hμ : μ * μ = 1) (hν : μ * ν = -1) (y : g.eigenspace ν) :
    eigenProjOfInvolutive hg hμ y = 0 := by
  apply Subtype.ext
  rw [coe_eigenProjOfInvolutive_apply, mem_eigenspace_iff.1 y.property, smul_smul, hν, neg_one_smul,
    add_neg_cancel, smul_zero, ZeroMemClass.coe_zero]

/-- The projections onto the `μ`- and `-μ`-eigenspaces of an involution add up to the identity. -/
theorem eigenProjOfInvolutive_add_eigenProjOfInvolutive_neg (hg : Function.Involutive g) {μ : k}
    (hμ : μ * μ = 1) (hμ' : -μ * -μ = 1) (y : Y) :
    (eigenProjOfInvolutive hg hμ y : Y) + eigenProjOfInvolutive hg hμ' y = y := by
  have h := halfOneAdd_add_halfOneAdd_neg k (μ • g)
  rw [← neg_smul] at h
  exact LinearMap.congr_fun h y

/-- On a nontrivial module, an involution has a nonzero eigenvector for one of the
complementary eigenvalues `μ` and `-μ`. -/
theorem hasEigenvalue_or_neg_of_involutive [Nontrivial Y] (hg : Function.Involutive g)
    {μ : k} (hμ : μ * μ = 1) : g.HasEigenvalue μ ∨ g.HasEigenvalue (-μ) := by
  obtain ⟨y, hy⟩ := exists_ne (0 : Y)
  have hμ' := (neg_mul_neg μ μ).trans hμ
  have hsum := eigenProjOfInvolutive_add_eigenProjOfInvolutive_neg hg hμ hμ' y
  by_cases hp : (eigenProjOfInvolutive hg hμ y : Y) = 0
  · right
    rw [hp, zero_add] at hsum
    exact hasEigenvalue_of_hasEigenvector
      ⟨(eigenProjOfInvolutive hg hμ' y).property, hsum.trans_ne hy⟩
  · exact Or.inl <| hasEigenvalue_of_hasEigenvector ⟨(eigenProjOfInvolutive hg hμ y).property, hp⟩

omit [Invertible (2 : k)] in
/-- **An involution without nonzero fixed vectors is `-1`**: if `2` is a non-zero-divisor on `Y`,
the `1`-eigenspace of an involution `g` is trivial exactly when `g = -1`. Each `y + g y` is fixed by
`g`, and a vector fixed by `-1` is killed by `2`. -/
theorem eigenspace_one_eq_bot_iff_eq_neg_one (hg : Function.Involutive g)
    (h2 : IsSMulRegular Y (2 : k)) : g.eigenspace 1 = ⊥ ↔ g = -1 := by
  refine ⟨fun h ↦ LinearMap.ext fun y ↦ ?_, ?_⟩
  · have hfix : y + g y ∈ g.eigenspace 1 := by
      rw [mem_eigenspace_iff, one_smul, map_add, hg y, add_comm]
    rw [h, Submodule.mem_bot] at hfix
    rw [LinearMap.neg_apply, one_apply_eq_self]
    exact eq_neg_of_add_eq_zero_right hfix
  · rintro rfl
    refine (Submodule.eq_bot_iff _).2 fun y hy ↦ h2 ?_
    rw [mem_eigenspace_iff, one_smul, LinearMap.neg_apply, one_apply_eq_self] at hy
    change (2 : k) • y = (2 : k) • 0
    rw [smul_zero, two_smul]
    nth_rw 1 [← hy]
    exact neg_add_cancel y

/-- Over a field in which `2` is invertible, a nonzero functional `φ` that an involution `g`
negates (`φ ∘ g = -φ`) takes the value `1` at a vector `c` with `g c = -c`: project a vector on
which `φ` is `1` onto the `-1`-eigenspace of `g`. -/
theorem exists_apply_eq_one_and_apply_eq_neg_of_involutive {K : Type*} [Field K]
    [Invertible (2 : K)] [Module K Y] {g : Module.End K Y} (hg : Function.Involutive g)
    {φ : Y →ₗ[K] K} (hφg : ∀ y, φ (g y) = -φ y) (hφ0 : φ ≠ 0) :
    ∃ c, φ c = 1 ∧ g c = -c := by
  obtain ⟨y, hy : φ y ≠ 0⟩ := DFunLike.ne_iff.1 hφ0
  have hμ : (-1 : K) * -1 = 1 := by norm_num
  set c := eigenProjOfInvolutive hg hμ ((φ y)⁻¹ • y)
  refine ⟨c, ?_, by simpa using mem_eigenspace_iff.1 c.property⟩
  have h2 : (2 : K) ≠ 0 := Invertible.ne_zero 2
  simp only [c, map_smul, SetLike.val_smul, coe_eigenProjOfInvolutive_apply, map_add, hφg,
    smul_eq_mul, invOf_eq_inv]
  field_simp
  ring

end Module.End
