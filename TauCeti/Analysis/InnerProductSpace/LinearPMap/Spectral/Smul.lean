/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.LinearPMap.Spectral.FirstPositiveEigenvalue
public import TauCeti.Topology.Algebra.Module.LinearPMap.Resolvent.Smul

/-!
# The Green operator and the first positive eigenvalue of a scalar multiple

Let `A` be a self-adjoint operator with compact resolvent on a complex Hilbert space, such as the
`L²` realization of a Laplace-type operator on a closed manifold. For a nonzero scalar `c`,
`c • A` has the same domain and kernel and compact resolvent
(`LinearPMap.ker_smul`, `LinearPMap.hasCompactResolvent_smul_iff`), and it is self-adjoint when
`c` is real (`IsSelfAdjoint.ofReal_smul`). Its Green operator, which vanishes on the kernel and
inverts `c • A` on the orthogonal complement of the kernel, is

`G(c • A) = c⁻¹ G(A)` (`LinearPMap.greenOperator_smul`; for `c = 0` both sides vanish),

and for a real `r ≥ 0` its first positive eigenvalue is

`λ₁(r • A) = r λ₁(A)` (`LinearPMap.firstPositiveEigenvalue_ofReal_smul`).

These are the identities that move Hodge theory between two normalizations of the principal
symbol of a Laplace-type operator, `c |ξ|²` and `|ξ|²`: for instance the Green operator of the
Dolbeault Laplacian of a Kähler metric, whose symbol is `|ξ|² / 2`, is twice the Green operator of
the operator with symbol `|ξ|²`. The norm `‖G(c • A)‖ = ‖c‖⁻¹ ‖G(A)‖` follows by `norm_smul`.

The first positive eigenvalue does not rescale by a negative factor: for `A = 1` on `ℂ` and
`r = -1`, the operator `-1` has no positive eigenvalue, so `λ₁(-A) = 0 ≠ -1 = r λ₁(A)`.

## Main results

* `LinearPMap.greenOperator_smul`: the Green operator of `c • A` is `c⁻¹` times that of `A`.
* `LinearPMap.firstPositiveEigenvalue_ofReal_smul`: the first positive eigenvalue of `r • A` is `r`
  times that of `A`, for `r ≥ 0`.

## References

* F. W. Warner, *Foundations of Differentiable Manifolds and Lie Groups*, Springer GTM 94,
  §§6.8–6.10.
-/

public section

open scoped Pointwise

namespace LinearPMap

/-! ### The Green operator -/

section Green

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {A : H →ₗ.[ℂ] H}

/-- For `c = 0`, the Green operator of the zero multiple `0 • A` vanishes: its values lie in the
domain of `0 • A`, which is its kernel, and in the orthogonal complement of that kernel. -/
private theorem greenOperator_zero_smul (hcA : IsSelfAdjoint ((0 : ℂ) • A))
    (hcR : ((0 : ℂ) • A).HasCompactResolvent) : ((0 : ℂ) • A).greenOperator hcA hcR = 0 := by
  ext f
  have hk : ((0 : ℂ) • A).greenOperator hcA hcR f ∈ ((0 : ℂ) • A).ker :=
    (coe_mem_ker_iff (f := (0 : ℂ) • A) (x := ⟨_, greenOperator_mem_domain hcA hcR f⟩)).2
      (by rw [smul_apply, zero_smul])
  exact Submodule.disjoint_def.1 (Submodule.orthogonal_disjoint _) _ hk
    (greenOperator_mem_orthogonal_ker hcA hcR f)

/-- **The Green operator of a scalar multiple.** If `A` and `c • A` are self-adjoint with compact
resolvent (for `c ≠ 0` real, `IsSelfAdjoint.ofReal_smul` and
`LinearPMap.hasCompactResolvent_smul_iff` give this from `A`), then the Green operator of `c • A`
is `c⁻¹` times the Green operator of `A`: for `c ≠ 0` both vanish on the common kernel, and
`c⁻¹ G(A) f` solves `(c • A) u = f - Π f` in the orthogonal complement of the kernel; for
`c = 0` both sides vanish. -/
theorem greenOperator_smul {c : ℂ} (hA : IsSelfAdjoint A) (h : A.HasCompactResolvent)
    (hcA : IsSelfAdjoint (c • A)) (hcR : (c • A).HasCompactResolvent) :
    (c • A).greenOperator hcA hcR = c⁻¹ • A.greenOperator hA h := by
  rcases eq_or_ne c 0 with rfl | hc
  · rw [greenOperator_zero_smul, inv_zero, zero_smul]
  have := h.hasOrthogonalProjection_ker
  have := hcR.hasOrthogonalProjection_ker
  have hker : (c • A).ker = A.ker := ker_smul A c hc
  ext f
  have hmem : c⁻¹ • A.greenOperator hA h f ∈ (c • A).domain :=
    A.domain.smul_mem _ (A.greenOperator_mem_domain hA h f)
  refine (c • A).greenOperator_eq_of_apply_eq hcA hcR (u := ⟨_, hmem⟩) ?_ ?_
  · rw [hker]
    exact Submodule.smul_mem _ _ (A.greenOperator_mem_orthogonal_ker hA h f)
  · -- `(c • A).domain` is `A.domain` by definition (`LinearPMap.smul_domain` is `rfl`), so the
    -- element `⟨c⁻¹ G f, _⟩` of the former is the scalar multiple of `⟨G f, _⟩` in the latter.
    have hu : (⟨_, hmem⟩ : (c • A).domain) =
        c⁻¹ • (⟨_, A.greenOperator_mem_domain hA h f⟩ : A.domain) := rfl
    have hproj : (c • A).ker.starProjection f = A.ker.starProjection f := by
      simp only [hker]
    rw [hu, smul_apply, map_smul, smul_inv_smul₀ hc, apply_greenOperator, hproj]

end Green

/-! ### The first positive eigenvalue -/

section FirstPositiveEigenvalue

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- A positive real number is never an eigenvalue of the zero multiple `0 • A`. -/
private theorem ofReal_notMem_pointSpectrum_zero_smul (A : E →ₗ.[𝕜] E) {μ : ℝ} (hμ : 0 < μ) :
    (μ : 𝕜) ∉ ((0 : 𝕜) • A).pointSpectrum := by
  rw [mem_pointSpectrum_iff, not_not]
  intro x y hxy
  simp only [smul_apply, zero_smul, sub_zero] at hxy
  exact Subtype.ext (smul_right_injective E (RCLike.ofReal_ne_zero.2 hμ.ne') hxy)

/-- **Scaling the first positive eigenvalue.** For a real `r ≥ 0`, the first positive eigenvalue of
`r • A` is `r` times that of `A`: the positive eigenvalues of `r • A` are the `r μ` for the
positive eigenvalues `μ` of `A` when `r > 0`, and `0 • A` has no positive eigenvalue. -/
@[simp]
theorem firstPositiveEigenvalue_ofReal_smul (A : E →ₗ.[𝕜] E) {r : ℝ} (hr : 0 ≤ r) :
    ((r : 𝕜) • A).firstPositiveEigenvalue = r * A.firstPositiveEigenvalue := by
  rcases hr.eq_or_lt with rfl | hr
  · rw [zero_mul, RCLike.ofReal_zero]
    exact firstPositiveEigenvalue_eq_zero fun μ hμ ↦ ofReal_notMem_pointSpectrum_zero_smul A hμ
  have hr' : (r : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.2 hr.ne'
  have hset : {μ : ℝ | 0 < μ ∧ (μ : 𝕜) ∈ ((r : 𝕜) • A).pointSpectrum} =
      r • {μ : ℝ | 0 < μ ∧ (μ : 𝕜) ∈ A.pointSpectrum} := by
    ext μ
    rw [Set.mem_smul_set]
    constructor
    · rintro ⟨hμ, hmem⟩
      refine ⟨μ / r, ⟨div_pos hμ hr, ?_⟩, by rw [smul_eq_mul, mul_div_cancel₀ _ hr.ne']⟩
      rwa [← mem_pointSpectrum_smul_iff hr', ← RCLike.ofReal_mul, mul_div_cancel₀ _ hr.ne']
    · rintro ⟨ν, ⟨hν, hmem⟩, rfl⟩
      refine ⟨mul_pos hr hν, ?_⟩
      rw [smul_eq_mul, RCLike.ofReal_mul]
      exact (mem_pointSpectrum_smul_iff hr').2 hmem
  rw [firstPositiveEigenvalue_def, firstPositiveEigenvalue_def, hset,
    Real.sInf_smul_of_nonneg hr.le, smul_eq_mul]

end FirstPositiveEigenvalue

end LinearPMap

end
