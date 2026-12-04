/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
import TauCeti.Analysis.InnerProductSpace.Parseval

/-!
# Singular systems and Picard's criterion

A *singular system* `(σ, e, g)` of a bounded operator `K : X →L[𝕜] Y` between Hilbert spaces
consists of orthonormal families `e` in `X` and `g` in `Y`, indexed by an arbitrary type `ι`, and
positive numbers `σ` with `K eᵢ = σᵢ gᵢ` and `K* gᵢ = σᵢ eᵢ`, complete in the sense that a vector
orthogonal to every `eᵢ` lies in the kernel of `K`. The index type carries no order; a finite
index type is the finite-rank case.

Picard's criterion characterizes the range of `K` in these coordinates: `K x = y` is solvable
exactly when `y` is orthogonal to the kernel of `K*` and `∑ |⟪gᵢ, y⟫|² / σᵢ² < ∞`, and then the
Picard series `∑ σᵢ⁻¹ ⟪gᵢ, y⟫ eᵢ` converges to the solution orthogonal to the kernel of `K`.
Series over `ι` are stated with `HasSum`, since `tsum` of a non-summable family is `0`.

## Main definitions

* `TauCeti.IsSingularSystem K σ e g`: `(σ, e, g)` is a singular system of `K`.

## Main results

* `TauCeti.IsSingularSystem.inner_g_apply`: `⟪gᵢ, K x⟫ = σᵢ ⟪eᵢ, x⟫`.
* `TauCeti.IsSingularSystem.apply_eq_zero_iff`,
  `TauCeti.IsSingularSystem.adjoint_apply_eq_zero_iff`: the kernels of `K` and `K*` are the
  vectors orthogonal to every `eᵢ`, respectively `gᵢ`.
* `TauCeti.IsSingularSystem.hasSum_smul_g`, `TauCeti.IsSingularSystem.hasSum_norm_apply_sq`,
  `TauCeti.IsSingularSystem.hasSum_inner_smul_of_mem_orthogonal_ker`: the singular value
  expansion of `K x`, the norm of `K x`, and the expansion of `x` orthogonal to the kernel.
* `TauCeti.IsSingularSystem.hasSum_apply`: the singular value expansion
  `K x = ∑ σᵢ ⟪eᵢ, x⟫ gᵢ`, with `‖K x‖² = ∑ σᵢ² |⟪eᵢ, x⟫|²`, the kernel of `K` as the
  orthogonal complement of the `eᵢ`, and `x = ∑ ⟪eᵢ, x⟫ eᵢ` for `x` orthogonal to the kernel.
* `TauCeti.IsSingularSystem.adjoint_and_gram`: `(σ, g, e)` is a singular system of `K*`, and
  `(σ², e, e)` one of `K* K`.
* `TauCeti.IsSingularSystem.finiteDimensional_range_iff`: the range of `K` is finite-dimensional
  exactly when the index type is finite.
* `TauCeti.IsSingularSystem.exists_hasSum_picard`: under Picard's condition the Picard series
  converges to a solution orthogonal to the kernel of `K`.
* `TauCeti.IsSingularSystem.exists_eq_image_iff_picard`: Picard's criterion.

## References

* R. Kress, *Linear Integral Equations*, 3rd ed., Springer, 2014, Definition 15.15, p. 309, and
  Theorem 15.18, p. 311.
* H. W. Engl, M. Hanke and A. Neubauer, *Regularization of Inverse Problems*, Kluwer, 1996,
  (2.20)–(2.23), p. 37, and Theorem 2.8, p. 38.

The proof of Picard's criterion is adapted from `exists_eq_image_iff_picard` in
`NASC/Regularization/LinearInverseProblems.lean` of the lean-NASC project
(https://github.com/bjbraams/lean-NASC), which works over `ℝ` with completeness stated on the
side of `g`.
-/

public section

open ContinuousLinearMap
open scoped InnerProductSpace

namespace TauCeti

variable {𝕜 X Y : Type*} [RCLike 𝕜]
  [NormedAddCommGroup X] [InnerProductSpace 𝕜 X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace 𝕜 Y] [CompleteSpace Y]

/-- **A singular system** `(σ, e, g)` of a bounded operator `K`: orthonormal families `e` in `X`
and `g` in `Y` and positive numbers `σ` with `K eᵢ = σᵢ gᵢ` and `K* gᵢ = σᵢ eᵢ`, complete in the
sense that a vector orthogonal to every `eᵢ` lies in the kernel of `K`. The index type is
arbitrary; finite rank is a finite index type. -/
structure IsSingularSystem {ι : Type*} (K : X →L[𝕜] Y) (σ : ι → ℝ) (e : ι → X) (g : ι → Y) :
    Prop where
  /-- The right singular vectors are orthonormal. -/
  orthonormal_e : Orthonormal 𝕜 e
  /-- The left singular vectors are orthonormal. -/
  orthonormal_g : Orthonormal 𝕜 g
  /-- The singular values are positive. -/
  pos : ∀ i, 0 < σ i
  /-- `K eᵢ = σᵢ gᵢ`. -/
  apply_e : ∀ i, K (e i) = (σ i : 𝕜) • g i
  /-- `K* gᵢ = σᵢ eᵢ`. -/
  adjoint_apply_g : ∀ i, adjoint K (g i) = (σ i : 𝕜) • e i
  /-- Completeness: a vector orthogonal to every `eᵢ` lies in the kernel of `K`. -/
  apply_eq_zero : ∀ x, (∀ i, ⟪e i, x⟫_𝕜 = 0) → K x = 0

namespace IsSingularSystem

variable {ι : Type*} {K : X →L[𝕜] Y} {σ : ι → ℝ} {e : ι → X} {g : ι → Y}

/-- The singular values are nonzero as scalars. -/
theorem ofReal_ne_zero (h : IsSingularSystem K σ e g) (i : ι) : (σ i : 𝕜) ≠ 0 :=
  RCLike.ofReal_ne_zero.mpr (h.pos i).ne'

/-- The coordinates of `K x` along the left singular vectors: `⟪gᵢ, K x⟫ = σᵢ ⟪eᵢ, x⟫`. -/
theorem inner_g_apply (h : IsSingularSystem K σ e g) (i : ι) (x : X) :
    ⟪g i, K x⟫_𝕜 = σ i * ⟪e i, x⟫_𝕜 := by
  rw [← adjoint_inner_left, h.adjoint_apply_g, inner_smul_left, RCLike.conj_ofReal]

/-- The coordinates of `K* y` along the right singular vectors: `⟪eᵢ, K* y⟫ = σᵢ ⟪gᵢ, y⟫`. -/
theorem inner_e_adjoint_apply (h : IsSingularSystem K σ e g) (i : ι) (y : Y) :
    ⟪e i, adjoint K y⟫_𝕜 = σ i * ⟪g i, y⟫_𝕜 := by
  rw [adjoint_inner_right, h.apply_e, inner_smul_left, RCLike.conj_ofReal]

/-- Completeness as an equivalence: `K x = 0` exactly when `x` is orthogonal to every right
singular vector. -/
theorem apply_eq_zero_iff (h : IsSingularSystem K σ e g) {x : X} :
    K x = 0 ↔ ∀ i, ⟪e i, x⟫_𝕜 = 0 := by
  refine ⟨fun hx i ↦ ?_, h.apply_eq_zero x⟩
  have h0 := h.inner_g_apply i x
  rw [hx, inner_zero_right, eq_comm, mul_eq_zero] at h0
  exact h0.resolve_left (h.ofReal_ne_zero i)

/-- **The singular system of the adjoint**: `(σ, g, e)` is a singular system of `K*`. -/
protected theorem adjoint (h : IsSingularSystem K σ e g) : IsSingularSystem (adjoint K) σ g e where
  orthonormal_e := h.orthonormal_g
  orthonormal_g := h.orthonormal_e
  pos := h.pos
  apply_e := h.adjoint_apply_g
  adjoint_apply_g i := by rw [adjoint_adjoint, h.apply_e]
  apply_eq_zero y hy := by
    have hK : K (adjoint K y) = 0 :=
      h.apply_eq_zero _ fun i ↦ by rw [h.inner_e_adjoint_apply, hy, mul_zero]
    rw [← inner_self_eq_zero (𝕜 := 𝕜), adjoint_inner_left, hK, inner_zero_right]

/-- `K* y = 0` exactly when `y` is orthogonal to every left singular vector. -/
theorem adjoint_apply_eq_zero_iff (h : IsSingularSystem K σ e g) {y : Y} :
    adjoint K y = 0 ↔ ∀ i, ⟪g i, y⟫_𝕜 = 0 :=
  h.adjoint.apply_eq_zero_iff

/-- The kernel of `K` is the orthogonal complement of the span of the right singular vectors. -/
theorem ker_eq_orthogonal_span (h : IsSingularSystem K σ e g) :
    LinearMap.ker (K : X →ₗ[𝕜] Y) = (Submodule.span 𝕜 (Set.range e))ᗮ := by
  ext x
  rw [LinearMap.mem_ker, coe_coe, h.apply_eq_zero_iff, Submodule.mem_orthogonal]
  refine ⟨fun hx u hu ↦ ?_, fun hx i ↦ hx _ (Submodule.subset_span ⟨i, rfl⟩)⟩
  induction hu using Submodule.span_induction with
  | mem _ hv => obtain ⟨i, rfl⟩ := hv; exact hx i
  | zero => exact inner_zero_left _
  | add _ _ _ _ h₁ h₂ => rw [inner_add_left, h₁, h₂, add_zero]
  | smul a _ _ h₁ => rw [inner_smul_left, h₁, mul_zero]

/-- The sum of a convergent series along the right singular vectors is orthogonal to the kernel
of `K`. -/
theorem mem_orthogonal_ker_of_hasSum (h : IsSingularSystem K σ e g) {c : ι → 𝕜} {x : X}
    (hx : HasSum (fun i ↦ c i • e i) x) : x ∈ (LinearMap.ker (K : X →ₗ[𝕜] Y))ᗮ := by
  refine (Submodule.mem_orthogonal _ _).mpr fun u hu ↦ ((innerSL 𝕜 u).hasSum hx).unique ?_
  rw [LinearMap.mem_ker, coe_coe] at hu
  have hu0 := h.apply_eq_zero_iff.mp hu
  convert hasSum_zero with j
  rw [innerSL_apply_apply, inner_smul_right, ← inner_conj_symm, hu0, map_zero, mul_zero]

/-- The expansion of `x` along the right singular vectors converges to a vector with the same
image under `K`. -/
theorem exists_hasSum_inner_smul (h : IsSingularSystem K σ e g) (x : X) :
    ∃ p, HasSum (fun i ↦ ⟪e i, x⟫_𝕜 • e i) p ∧ K p = K x := by
  obtain ⟨p, hp⟩ :=
    h.orthonormal_e.exists_hasSum_of_summable_norm_sq (h.orthonormal_e.inner_products_summable x)
  have h0 : K (p - x) = 0 := h.apply_eq_zero _ fun i ↦ by
    rw [inner_sub_right, h.orthonormal_e.inner_eq_of_hasSum hp, sub_self]
  exact ⟨p, hp, sub_eq_zero.mp (by rwa [← map_sub])⟩

/-- **The singular value expansion** of `K x`: `K x = ∑ σᵢ ⟪eᵢ, x⟫ gᵢ`. -/
theorem hasSum_smul_g (h : IsSingularSystem K σ e g) (x : X) :
    HasSum (fun i ↦ ((σ i : 𝕜) * ⟪e i, x⟫_𝕜) • g i) (K x) := by
  obtain ⟨p, hp, hKp⟩ := h.exists_hasSum_inner_smul x
  simpa only [map_smul, h.apply_e, smul_smul, mul_comm _ (σ _ : 𝕜), hKp] using K.hasSum hp

/-- The norm of `K x` in singular coordinates: `‖K x‖² = ∑ σᵢ² |⟪eᵢ, x⟫|²`. -/
theorem hasSum_norm_apply_sq (h : IsSingularSystem K σ e g) (x : X) :
    HasSum (fun i ↦ σ i ^ 2 * ‖⟪e i, x⟫_𝕜‖ ^ 2) (‖K x‖ ^ 2) := by
  simpa only [norm_mul, RCLike.norm_ofReal, abs_of_pos (h.pos _), mul_pow] using
    h.orthonormal_g.hasSum_norm_sq_of_hasSum (h.hasSum_smul_g x)

/-- Every `x` orthogonal to the kernel of `K` is the sum of its expansion `∑ ⟪eᵢ, x⟫ eᵢ` along the
right singular vectors. -/
theorem hasSum_inner_smul_of_mem_orthogonal_ker (h : IsSingularSystem K σ e g) {x : X}
    (hx : x ∈ (LinearMap.ker (K : X →ₗ[𝕜] Y))ᗮ) : HasSum (fun i ↦ ⟪e i, x⟫_𝕜 • e i) x := by
  obtain ⟨p, hp, hKp⟩ := h.exists_hasSum_inner_smul x
  have hxp : x - p ∈ LinearMap.ker (K : X →ₗ[𝕜] Y) := by
    rw [LinearMap.mem_ker, coe_coe, map_sub, hKp, sub_self]
  have h0 : x - p = 0 := by
    rw [← Submodule.mem_bot 𝕜, ← Submodule.inf_orthogonal_eq_bot]
    exact ⟨hxp, Submodule.sub_mem _ hx (h.mem_orthogonal_ker_of_hasSum hp)⟩
  rwa [← sub_eq_zero.mp h0] at hp

/-- **The singular value expansion**: `K x = ∑ σᵢ ⟪eᵢ, x⟫ gᵢ` and
`‖K x‖² = ∑ σᵢ² |⟪eᵢ, x⟫|²`; the kernel of `K` is the orthogonal complement of the `eᵢ`, and
every `x` orthogonal to the kernel is `∑ ⟪eᵢ, x⟫ eᵢ`. -/
theorem hasSum_apply (h : IsSingularSystem K σ e g) :
    (∀ x, HasSum (fun i ↦ ((σ i : 𝕜) * ⟪e i, x⟫_𝕜) • g i) (K x)) ∧
    (∀ x, HasSum (fun i ↦ σ i ^ 2 * ‖⟪e i, x⟫_𝕜‖ ^ 2) (‖K x‖ ^ 2)) ∧
    LinearMap.ker (K : X →ₗ[𝕜] Y) = (Submodule.span 𝕜 (Set.range e))ᗮ ∧
    ∀ x ∈ (LinearMap.ker (K : X →ₗ[𝕜] Y))ᗮ, HasSum (fun i ↦ ⟪e i, x⟫_𝕜 • e i) x :=
  ⟨h.hasSum_smul_g, h.hasSum_norm_apply_sq, h.ker_eq_orthogonal_span,
    fun _ ↦ h.hasSum_inner_smul_of_mem_orthogonal_ker⟩

/-- **Singular systems of the adjoint and of the Gram operator**: `(σ, g, e)` is a singular system
of `K*`, and `(σ², e, e)` one of `K* K`. -/
theorem adjoint_and_gram (h : IsSingularSystem K σ e g) :
    IsSingularSystem (adjoint K) σ g e ∧
      IsSingularSystem (adjoint K ∘L K) (fun i ↦ σ i ^ 2) e e := by
  have hgram (i : ι) : (adjoint K ∘L K) (e i) = ((σ i ^ 2 : ℝ) : 𝕜) • e i := by
    rw [comp_apply, h.apply_e, map_smul, h.adjoint_apply_g, smul_smul, RCLike.ofReal_pow, sq]
  refine ⟨h.adjoint, ⟨h.orthonormal_e, h.orthonormal_e, fun i ↦ pow_pos (h.pos i) 2, hgram,
    fun i ↦ ?_, fun x hx ↦ by rw [comp_apply, h.apply_eq_zero x hx, map_zero]⟩⟩
  rw [adjoint_comp, adjoint_adjoint, hgram]

/-- **Finite rank**: the range of `K` is finite-dimensional exactly when the singular system is
finite. -/
theorem finiteDimensional_range_iff (h : IsSingularSystem K σ e g) :
    FiniteDimensional 𝕜 (LinearMap.range (K : X →ₗ[𝕜] Y)) ↔ Finite ι := by
  constructor
  · intro hfin
    have hg (i : ι) : g i ∈ LinearMap.range (K : X →ₗ[𝕜] Y) :=
      ⟨(σ i : 𝕜)⁻¹ • e i, by
        rw [coe_coe, map_smul, h.apply_e, smul_smul,
          inv_mul_cancel₀ (h.ofReal_ne_zero i), one_smul]⟩
    exact LinearIndependent.finite_of_isNoetherian (v := fun i ↦ (⟨g i, hg i⟩ :
      LinearMap.range (K : X →ₗ[𝕜] Y))) <|
      LinearIndependent.of_comp (LinearMap.range (K : X →ₗ[𝕜] Y)).subtype
        h.orthonormal_g.linearIndependent
  · intro hι
    have := Fintype.ofFinite ι
    have hle : LinearMap.range (K : X →ₗ[𝕜] Y) ≤ Submodule.span 𝕜 (Set.range g) := by
      rintro _ ⟨x, rfl⟩
      rw [coe_coe, (h.hasSum_smul_g x).unique (hasSum_fintype _)]
      exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    have := FiniteDimensional.span_of_finite 𝕜 (Set.finite_range g)
    exact Submodule.finiteDimensional_of_le hle

/-- Under Picard's condition the Picard series converges: if `y` is orthogonal to the kernel of
`K*` and `∑ |⟪gᵢ, y⟫|² / σᵢ² < ∞`, then `∑ σᵢ⁻¹ ⟪gᵢ, y⟫ eᵢ` converges to a solution of `K x = y`
orthogonal to the kernel of `K`. -/
theorem exists_hasSum_picard (h : IsSingularSystem K σ e g) {y : Y}
    (hy : y ∈ (LinearMap.ker (adjoint K : Y →ₗ[𝕜] X))ᗮ)
    (hs : Summable fun i ↦ ‖⟪g i, y⟫_𝕜‖ ^ 2 / σ i ^ 2) :
    ∃ x, HasSum (fun i ↦ ((σ i : 𝕜)⁻¹ * ⟪g i, y⟫_𝕜) • e i) x ∧
      K x = y ∧ x ∈ (LinearMap.ker (K : X →ₗ[𝕜] Y))ᗮ := by
  set c : ι → 𝕜 := fun i ↦ (σ i : 𝕜)⁻¹ * ⟪g i, y⟫_𝕜 with hc
  have hcs : Summable fun i ↦ ‖c i‖ ^ 2 := by
    refine hs.congr fun i ↦ ?_
    rw [hc, norm_mul, norm_inv, RCLike.norm_ofReal, abs_of_pos (h.pos i), mul_pow, inv_pow,
      inv_mul_eq_div]
  obtain ⟨x, hx⟩ := h.orthonormal_e.exists_hasSum_of_summable_norm_sq hcs
  set v := y - K x
  have hv : adjoint K v = 0 := h.adjoint_apply_eq_zero_iff.mpr fun i ↦ by
    rw [inner_sub_right, h.inner_g_apply, h.orthonormal_e.inner_eq_of_hasSum hx, hc, ← mul_assoc,
      mul_inv_cancel₀ (h.ofReal_ne_zero i), one_mul, sub_self]
  have hyv : ⟪v, y⟫_𝕜 = 0 :=
    (Submodule.mem_orthogonal _ _).mp hy v (LinearMap.mem_ker.mpr (by rwa [coe_coe]))
  have hKv : ⟪v, K x⟫_𝕜 = 0 := by rw [← adjoint_inner_left, hv, inner_zero_left]
  have hv0 : v = 0 := by rw [← inner_self_eq_zero (𝕜 := 𝕜), inner_sub_right, hyv, hKv, sub_zero]
  exact ⟨x, hx, (sub_eq_zero.mp hv0).symm, h.mem_orthogonal_ker_of_hasSum hx⟩

/-- **Picard's criterion.** For a singular system `(σ, e, g)` of `K`, the equation `K x = y` is
solvable exactly when `y` is orthogonal to the kernel of `K*` and `∑ |⟪gᵢ, y⟫|² / σᵢ² < ∞`; the
Picard series `∑ σᵢ⁻¹ ⟪gᵢ, y⟫ eᵢ` then converges to the solution orthogonal to the kernel of
`K`. -/
theorem exists_eq_image_iff_picard (h : IsSingularSystem K σ e g) (y : Y) :
    ((∃ x, K x = y) ↔ (y ∈ (LinearMap.ker (adjoint K : Y →ₗ[𝕜] X))ᗮ ∧
        Summable fun i ↦ ‖⟪g i, y⟫_𝕜‖ ^ 2 / σ i ^ 2)) ∧
    ((∃ x, K x = y) → ∃ x, HasSum (fun i ↦ ((σ i : 𝕜)⁻¹ * ⟪g i, y⟫_𝕜) • e i) x ∧
        K x = y ∧ x ∈ (LinearMap.ker (K : X →ₗ[𝕜] Y))ᗮ) := by
  have hfwd : (∃ x, K x = y) → y ∈ (LinearMap.ker (adjoint K : Y →ₗ[𝕜] X))ᗮ ∧
      Summable fun i ↦ ‖⟪g i, y⟫_𝕜‖ ^ 2 / σ i ^ 2 := by
    rintro ⟨x, rfl⟩
    refine ⟨(Submodule.mem_orthogonal _ _).mpr fun v hv ↦ ?_, ?_⟩
    · rw [LinearMap.mem_ker, coe_coe] at hv
      rw [← adjoint_inner_left, hv, inner_zero_left]
    · refine (h.orthonormal_e.inner_products_summable x).congr fun i ↦ ?_
      rw [h.inner_g_apply, norm_mul, RCLike.norm_ofReal, abs_of_pos (h.pos i), mul_pow,
        mul_div_cancel_left₀ _ (pow_ne_zero 2 (h.pos i).ne')]
  refine ⟨⟨hfwd, fun hy ↦ ?_⟩, fun hy ↦ h.exists_hasSum_picard (hfwd hy).1 (hfwd hy).2⟩
  obtain ⟨x, -, hx, -⟩ := h.exists_hasSum_picard hy.1 hy.2
  exact ⟨x, hx⟩

end IsSingularSystem

end TauCeti
