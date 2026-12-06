/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import TauCeti.RingTheory.Idempotents.SquareRootOne

import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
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
* `Module.End.apply_eigenProjOfInvolutive`: `g` acts by `μ` on its image.
* `Module.End.eigenProjOfInvolutive_apply_of_mem`: it fixes the `μ`-eigenspace.
* `Module.End.eigenProjOfInvolutive_apply_of_mem_neg`: it kills the `ν`-eigenspace for `μ ν = -1`.
* `Module.End.eigenProjOfInvolutive_add_eigenProjOfInvolutive_neg`: the projections for `μ` and
  `-μ` add up to the identity.
* `Module.End.eq_neg_smul_one_of_eigenspace_eq_bot`,
  `Module.End.eigenspace_eq_bot_iff_eq_neg_smul_one`: the `μ`-eigenspace of `g` is trivial only if
  `g = -μ • 1`, and, if `2` is a non-zero-divisor on `Y`, exactly then; for `μ = 1`, an involution
  has no nonzero fixed vector exactly when it is `-1`.
* `Module.End.hasEigenvalue_or_neg_of_involutive`: hence one of these eigenspaces is nonzero if
  `Y` is nontrivial, with no hypothesis on `2`.
* `Module.End.finrank_eigenspace_eq_one_of_involutive_of_finrank_eq_two`: on a plane over a
  field, every `μ`-eigenspace of an involution that is not a scalar is a line, in every
  characteristic.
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

/-- The involution acts by `μ` on the image of the projection onto its `μ`-eigenspace:
`g (½ (y + μ g y)) = μ • ½ (y + μ g y)`. -/
theorem apply_eigenProjOfInvolutive (hg : Function.Involutive g) {μ : k} (hμ : μ * μ = 1)
    (y : Y) : g (eigenProjOfInvolutive hg hμ y) = μ • (eigenProjOfInvolutive hg hμ y : Y) :=
  mem_eigenspace_iff.1 (eigenProjOfInvolutive hg hμ y).property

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

omit [Invertible (2 : k)] in
/-- **An involution with a trivial eigenspace is a scalar**: if `μ * μ = 1` and the `μ`-eigenspace
of an involution `g` is trivial, then `g = -μ • 1`, since each `y + μ g y` is a `μ`-eigenvector. No
hypothesis on `2` is needed. -/
theorem eq_neg_smul_one_of_eigenspace_eq_bot (hg : Function.Involutive g) {μ : k}
    (hμ : μ * μ = 1) (h : g.eigenspace μ = ⊥) : g = -μ • 1 := by
  refine LinearMap.ext fun y ↦ ?_
  have hmem : y + μ • g y ∈ g.eigenspace μ := by
    simp [hg y, smul_smul, hμ, add_comm]
  rw [h, Submodule.mem_bot] at hmem
  -- applying `μ •` to `y + μ g y = 0` gives `μ y + g y = 0`
  have h' := congrArg (μ • ·) hmem
  simp only [smul_add, smul_smul, hμ, one_smul, smul_zero] at h'
  rw [LinearMap.smul_apply, one_apply_eq_self, neg_smul]
  exact eq_neg_of_add_eq_zero_right h'

omit [Invertible (2 : k)] in
/-- **The eigenspaces of an involution that are trivial**: if `μ * μ = 1` and `2` is a
non-zero-divisor on `Y`, the `μ`-eigenspace of an involution `g` is trivial exactly when
`g = -μ • 1`. For `μ = 1`: an involution without nonzero fixed vectors is `-1`. A `μ`-eigenvector
of `-μ • 1` is killed by `2 μ`, which is why `2` must not be a zero divisor. -/
theorem eigenspace_eq_bot_iff_eq_neg_smul_one (hg : Function.Involutive g) {μ : k}
    (hμ : μ * μ = 1) (h2 : IsSMulRegular Y (2 : k)) : g.eigenspace μ = ⊥ ↔ g = -μ • 1 := by
  refine ⟨eq_neg_smul_one_of_eigenspace_eq_bot hg hμ, ?_⟩
  rintro rfl
  refine (Submodule.eq_bot_iff _).2 fun y hy ↦ ?_
  rw [mem_eigenspace_iff, LinearMap.smul_apply, one_apply_eq_self, neg_smul] at hy
  -- `2 μ y = μ y - μ y = 0`, so `μ y = 0` and `y = μ (μ y) = 0`
  have hμy : μ • y = 0 := h2 <| by
    dsimp only
    rw [smul_zero, two_smul]
    exact eq_neg_iff_add_eq_zero.1 (neg_eq_iff_eq_neg.1 hy)
  rw [← one_smul k y, ← hμ, mul_smul, hμy, smul_zero]

omit [Invertible (2 : k)] in
/-- On a nontrivial module, an involution has a nonzero eigenvector for one of the
complementary eigenvalues `μ` and `-μ`: if the `μ`-eigenspace is trivial, the involution is
`-μ • 1` (`Module.End.eq_neg_smul_one_of_eigenspace_eq_bot`). No hypothesis on `2` is needed. -/
theorem hasEigenvalue_or_neg_of_involutive [Nontrivial Y] (hg : Function.Involutive g)
    {μ : k} (hμ : μ * μ = 1) : g.HasEigenvalue μ ∨ g.HasEigenvalue (-μ) := by
  refine or_iff_not_imp_left.2 fun h ↦ ?_
  have hg' : g = -μ • 1 :=
    eq_neg_smul_one_of_eigenspace_eq_bot hg hμ (not_not.1 (mt hasEigenvalue_iff.2 h))
  obtain ⟨y, hy⟩ := exists_ne (0 : Y)
  exact hasEigenvalue_of_hasEigenvector ⟨mem_eigenspace_iff.2 (by simp [hg']), hy⟩

/-- **The eigenspaces of a two-dimensional involution that is not a scalar are lines.** For
`μ * μ = 1`, the `μ`-eigenspace of an involution `g` of a plane is not `⊥`, since then `g = -μ • 1`
(`Module.End.eq_neg_smul_one_of_eigenspace_eq_bot`), and not everything, since then `g = μ • 1`.
This holds in every characteristic; in characteristic `2` the eigenvalues `1` and `-1` agree. -/
theorem finrank_eigenspace_eq_one_of_involutive_of_finrank_eq_two {K : Type*} [Field K]
    [Module K Y] {g : Module.End K Y} (hg : Function.Involutive g) (hY : finrank K Y = 2)
    (hc : ∀ c : K, g ≠ c • 1) {μ : K} (hμ : μ * μ = 1) : finrank K (g.eigenspace μ) = 1 := by
  have := Module.finite_of_finrank_eq_succ hY
  have h0 : g.eigenspace μ ≠ ⊥ := fun hb ↦ hc _ (eq_neg_smul_one_of_eigenspace_eq_bot hg hμ hb)
  have htop : g.eigenspace μ ≠ ⊤ := fun ht ↦ hc μ <| by
    simpa only [eigenspace_def, LinearMap.ker_eq_top, sub_eq_zero,
      Algebra.algebraMap_eq_smul_one] using ht
  have hpos := mt Submodule.finrank_eq_zero.1 h0
  have hlt := Submodule.finrank_lt htop
  omega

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
