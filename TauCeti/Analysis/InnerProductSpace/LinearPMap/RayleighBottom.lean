/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.LinearPMap

/-!
# The Rayleigh infimum of a partial linear map on a subspace

Let `A` be a partial linear map on an inner product space `E` over `ℝ` or `ℂ`, and let `U` be a
subspace of `E`. This file defines the infimum of the Rayleigh quotients of `A` on `U`,

`LinearPMap.rayleighBottom A U = inf {re ⟪A x, x⟫ / ‖x‖² : x ∈ dom A ∩ U, x ≠ 0}`.

It is the meaningful number when the form `re ⟪A x, x⟫` has a lower bound `γ ‖x‖²` on `dom A ∩ U`
and `dom A ∩ U ≠ 0`: then it is the greatest lower bound of the Rayleigh quotients
(`LinearPMap.isGLB_rayleighBottom`), that is, the largest `c` with `c ‖x‖² ≤ re ⟪A x, x⟫` on
`dom A ∩ U` (`LinearPMap.le_rayleighBottom_iff`). Otherwise it is the junk value `0`. The map `A`
need not be symmetric or densely defined, and `U` need not be invariant under `A`.

The case `U = (ker A)ᗮ` measures the spectral gap of a nonnegative self-adjoint `A` above its
kernel. For the bottom of the whole spectrum see `LinearPMap.spectralBottom`.

## Main declarations

* `LinearPMap.rayleighBottom`: the Rayleigh infimum of `A` on `U`.
* `LinearPMap.isGLB_rayleighBottom`: it is the greatest lower bound of the Rayleigh quotients.
* `LinearPMap.le_rayleighBottom_iff`: its variational characterization.
* `LinearPMap.rayleighBottom_le_of_apply_eq_smul`, `LinearPMap.rayleighBottom_eq_of_apply_eq_smul`:
  comparison with an eigenvalue.
* `TauCeti.mem_lowerBounds_div_norm_sq_iff`: lower bounds of Rayleigh quotients, in homogeneous
  form.

## References

* G. Teschl, *Mathematical Methods in Quantum Mechanics*, 2nd ed., AMS (2014), §4.3, Theorem 4.10.
-/

public section

noncomputable section

open scoped InnerProductSpace

/-- **Lower bounds of Rayleigh quotients, in homogeneous form.** A real `c` is a lower bound of the
quotients `f i / ‖v i‖²` over the `i` with `v i` a nonzero element of `S` exactly when
`c ‖v i‖² ≤ f i` for every `i` with `v i ∈ S`, provided that `f` is nonnegative where `v` vanishes.
For a quadratic form `f`, `v` is the inclusion of its domain. -/
theorem TauCeti.mem_lowerBounds_div_norm_sq_iff {ι E : Type*} [NormedAddCommGroup E] {S : Set E}
    {v : ι → E} {f : ι → ℝ} (hf : ∀ i, v i = 0 → 0 ≤ f i) {c : ℝ} :
    c ∈ lowerBounds ((fun i ↦ f i / ‖v i‖ ^ 2) '' {i | v i ∈ S ∧ v i ≠ 0}) ↔
      ∀ i, v i ∈ S → c * ‖v i‖ ^ 2 ≤ f i := by
  rw [mem_lowerBounds, Set.forall_mem_image]
  refine ⟨fun h i hi ↦ ?_, fun h i ⟨hi, hi0⟩ ↦ (le_div_iff₀ (by positivity)).2 (h i hi)⟩
  rcases eq_or_ne (v i) 0 with hi0 | hi0
  · simpa [hi0] using hf i hi0
  · exact (le_div_iff₀ (by positivity)).1 (h ⟨hi, hi0⟩)

namespace LinearPMap

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- **The Rayleigh infimum** of a partial linear map `A` on a subspace `U`: the infimum of the
Rayleigh quotients `re ⟪A x, x⟫ / ‖x‖²` over the nonzero vectors `x` of `U` in the domain of `A`.
It is meaningful when these quotients are bounded below and `U` contains a nonzero vector of the
domain (`LinearPMap.isGLB_rayleighBottom`); otherwise it is the junk value `0`. -/
def rayleighBottom (A : E →ₗ.[𝕜] E) (U : Submodule 𝕜 E) : ℝ :=
  sInf ((fun x : A.domain ↦ RCLike.re ⟪A x, (x : E)⟫_𝕜 / ‖(x : E)‖ ^ 2) ''
    {x | (x : E) ∈ U ∧ (x : E) ≠ 0})

/-- `A.rayleighBottom U` is the infimum of the Rayleigh quotients of `A` over the nonzero vectors
of `U` in its domain. -/
theorem rayleighBottom_def (A : E →ₗ.[𝕜] E) (U : Submodule 𝕜 E) :
    A.rayleighBottom U =
      sInf ((fun x : A.domain ↦ RCLike.re ⟪A x, (x : E)⟫_𝕜 / ‖(x : E)‖ ^ 2) ''
        {x | (x : E) ∈ U ∧ (x : E) ≠ 0}) :=
  (rfl)

variable {A : E →ₗ.[𝕜] E} {U : Submodule 𝕜 E} {γ : ℝ}

/-- A real `c` is a lower bound of the Rayleigh quotients of `A` over the nonzero vectors of `U` in
its domain exactly when `c ‖x‖² ≤ re ⟪A x, x⟫` for every `x` of `U` in the domain. -/
theorem mem_lowerBounds_rayleigh_iff {c : ℝ} :
    c ∈ lowerBounds ((fun x : A.domain ↦ RCLike.re ⟪A x, (x : E)⟫_𝕜 / ‖(x : E)‖ ^ 2) ''
        {x | (x : E) ∈ U ∧ (x : E) ≠ 0}) ↔
      ∀ x : A.domain, (x : E) ∈ U → c * ‖(x : E)‖ ^ 2 ≤ RCLike.re ⟪A x, (x : E)⟫_𝕜 :=
  TauCeti.mem_lowerBounds_div_norm_sq_iff (S := (U : Set E)) fun x hx ↦ by simp [hx]

/-- **The Rayleigh infimum is the greatest lower bound of the Rayleigh quotients**, when the form of
`A` is bounded below on `U` and `U` contains a nonzero vector of the domain. -/
theorem isGLB_rayleighBottom
    (hγ : ∀ x : A.domain, (x : E) ∈ U → γ * ‖(x : E)‖ ^ 2 ≤ RCLike.re ⟪A x, (x : E)⟫_𝕜)
    (hne : ∃ x : A.domain, (x : E) ∈ U ∧ (x : E) ≠ 0) :
    IsGLB ((fun x : A.domain ↦ RCLike.re ⟪A x, (x : E)⟫_𝕜 / ‖(x : E)‖ ^ 2) ''
      {x | (x : E) ∈ U ∧ (x : E) ≠ 0}) (A.rayleighBottom U) :=
  isGLB_csInf (Set.Nonempty.image _ hne) ⟨γ, mem_lowerBounds_rayleigh_iff.2 hγ⟩

/-- **The Rayleigh quotient bound.** If the form of `A` is bounded below on `U`, then the Rayleigh
infimum is at most the Rayleigh quotient of every nonzero vector of `U` in the domain. -/
theorem rayleighBottom_le_re_inner_div
    (hγ : ∀ x : A.domain, (x : E) ∈ U → γ * ‖(x : E)‖ ^ 2 ≤ RCLike.re ⟪A x, (x : E)⟫_𝕜)
    {x : A.domain} (hx : (x : E) ∈ U) (hx0 : (x : E) ≠ 0) :
    A.rayleighBottom U ≤ RCLike.re ⟪A x, (x : E)⟫_𝕜 / ‖(x : E)‖ ^ 2 :=
  (isGLB_rayleighBottom hγ ⟨x, hx, hx0⟩).1 ⟨x, ⟨hx, hx0⟩, rfl⟩

/-- If the form of `A` is nonnegative on `U`, then so is the Rayleigh infimum. -/
theorem rayleighBottom_nonneg
    (h : ∀ x : A.domain, (x : E) ∈ U → 0 ≤ RCLike.re ⟪A x, (x : E)⟫_𝕜) :
    0 ≤ A.rayleighBottom U :=
  Real.sInf_nonneg <| Set.forall_mem_image.2 fun x hx ↦ div_nonneg (h x hx.1) (sq_nonneg _)

/-- **The Rayleigh infimum bounds the form.** If the form of `A` is bounded below on `U`, then
`A.rayleighBottom U * ‖x‖² ≤ re ⟪A x, x⟫` for every `x` of `U` in the domain, including `x = 0`. -/
theorem rayleighBottom_mul_norm_sq_le_re_inner
    (hγ : ∀ x : A.domain, (x : E) ∈ U → γ * ‖(x : E)‖ ^ 2 ≤ RCLike.re ⟪A x, (x : E)⟫_𝕜)
    (x : A.domain) (hx : (x : E) ∈ U) :
    A.rayleighBottom U * ‖(x : E)‖ ^ 2 ≤ RCLike.re ⟪A x, (x : E)⟫_𝕜 := by
  rcases eq_or_ne (x : E) 0 with hx0 | hx0
  · simp [hx0]
  · exact (le_div_iff₀ (by positivity)).1 (rayleighBottom_le_re_inner_div hγ hx hx0)

/-- **The variational characterization of the Rayleigh infimum.** If the form of `A` is bounded
below on `U` and `U` contains a nonzero vector of the domain, then `c ≤ A.rayleighBottom U` exactly
when `c ‖x‖² ≤ re ⟪A x, x⟫` for every `x` of `U` in the domain. -/
theorem le_rayleighBottom_iff
    (hγ : ∀ x : A.domain, (x : E) ∈ U → γ * ‖(x : E)‖ ^ 2 ≤ RCLike.re ⟪A x, (x : E)⟫_𝕜)
    (hne : ∃ x : A.domain, (x : E) ∈ U ∧ (x : E) ≠ 0) {c : ℝ} :
    c ≤ A.rayleighBottom U ↔
      ∀ x : A.domain, (x : E) ∈ U → c * ‖(x : E)‖ ^ 2 ≤ RCLike.re ⟪A x, (x : E)⟫_𝕜 :=
  (le_isGLB_iff (isGLB_rayleighBottom hγ hne)).trans mem_lowerBounds_rayleigh_iff

/-- **An eigenvalue bounds the Rayleigh infimum.** If the form of `A` is bounded below on `U` and a
nonzero vector `x` of `U` in the domain satisfies `A x = μ x` for a real `μ`, then
`A.rayleighBottom U ≤ μ`. -/
theorem rayleighBottom_le_of_apply_eq_smul
    (hγ : ∀ x : A.domain, (x : E) ∈ U → γ * ‖(x : E)‖ ^ 2 ≤ RCLike.re ⟪A x, (x : E)⟫_𝕜)
    {x : A.domain} (hx : (x : E) ∈ U) (hx0 : (x : E) ≠ 0) {μ : ℝ}
    (h : A x = (μ : 𝕜) • (x : E)) : A.rayleighBottom U ≤ μ := by
  have hle := rayleighBottom_mul_norm_sq_le_re_inner hγ x hx
  rw [h, inner_smul_real_left, RCLike.smul_re, inner_self_eq_norm_sq] at hle
  exact le_of_mul_le_mul_right hle (by positivity)

/-- **An eigenvalue that bounds the form is the Rayleigh infimum.** If a nonzero vector `x` of `U`
in the domain satisfies `A x = μ x` for a real `μ`, and `μ ‖y‖² ≤ re ⟪A y, y⟫` for every `y` of `U`
in the domain, then `A.rayleighBottom U = μ`. -/
theorem rayleighBottom_eq_of_apply_eq_smul {x : A.domain} (hx : (x : E) ∈ U) (hx0 : (x : E) ≠ 0)
    {μ : ℝ} (h : A x = (μ : 𝕜) • (x : E))
    (hle : ∀ y : A.domain, (y : E) ∈ U → μ * ‖(y : E)‖ ^ 2 ≤ RCLike.re ⟪A y, (y : E)⟫_𝕜) :
    A.rayleighBottom U = μ :=
  le_antisymm (rayleighBottom_le_of_apply_eq_smul hle hx hx0 h)
    ((le_rayleighBottom_iff hle ⟨x, hx, hx0⟩).2 hle)

end LinearPMap
