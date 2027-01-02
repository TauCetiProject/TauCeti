/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.LinearPMap.Green
public import TauCeti.Topology.Algebra.Module.LinearPMap.Resolvent.SpectrumParts
import TauCeti.Analysis.InnerProductSpace.LinearPMap.Eigenbasis
import TauCeti.Analysis.InnerProductSpace.LinearPMap.Spectral.Cutoff
import TauCeti.Analysis.Normed.Operator.Compact.Spectrum

/-!
# The first positive eigenvalue of a nonnegative operator with compact resolvent

Let `A` be a symmetric operator with compact resolvent on a Hilbert space `H` over `ℝ` or `ℂ`, such
as the realization of a formally self-adjoint elliptic operator on a closed manifold or the
Laplacian of an elliptic complex, and suppose that `A` is nonnegative: `0 ≤ re ⟪A u, u⟫` on its
domain. Its **first positive eigenvalue** `λ₁` (`LinearPMap.firstPositiveEigenvalue`) is the infimum
of its positive eigenvalues, with the value `0` when there is none. This file shows that it controls
`A` on the complement of its kernel, and that the constant is sharp.

* **The eigenvalues.** If `A` is symmetric and `H` has a Hilbert basis `(b k)` of eigenvectors,
  `A (b k) = λ k • b k` with `λ k` real, then the eigenvalues of `A` are exactly the `λ k`
  (`LinearPMap.IsFormalAdjoint.pointSpectrum_eq_range_of_hilbertBasis`, in
  `TauCeti.Analysis.InnerProductSpace.LinearPMap.Spectral.Cutoff`).
* **Attainment.** With compact resolvent, only finitely many eigenvalues lie in any bounded set, so
  the positive ones have a least element, and `λ₁` is the least positive eigenvalue as soon as there
  is one (`LinearPMap.HasCompactResolvent.isLeast_firstPositiveEigenvalue`). This does not use that
  `A` is symmetric. For nonnegative symmetric `A` there is a positive eigenvalue exactly when the
  complement of the kernel is nonzero, that is `ker A ≠ H`
  (`LinearPMap.IsFormalAdjoint.exists_pos_mem_pointSpectrum_iff_ker_ne_top`,
  `LinearPMap.IsFormalAdjoint.firstPositiveEigenvalue_pos_iff`): if every `λ k` vanished, the closed
  kernel would contain the dense span of the basis.
* **The spectral gap.** For nonnegative `A` and `u` in the domain orthogonal to `ker A`,

  `λ₁ ‖u‖² ≤ re ⟪A u, u⟫` and `λ₁ ‖u‖ ≤ ‖A u‖`

  (`LinearPMap.IsFormalAdjoint.firstPositiveEigenvalue_mul_norm_sq_le_re_inner`,
  `LinearPMap.IsFormalAdjoint.firstPositiveEigenvalue_mul_norm_le_norm_apply`): the coefficients of
  `u` vanish on the eigenvectors with eigenvalue `0`, which lie in the kernel, and no eigenvalue
  lies in `(0, λ₁)`. Equality holds on an eigenvector for `λ₁`, so `λ₁` is the minimum of the
  Rayleigh quotient `re ⟪A u, u⟫` on the unit vectors of the domain orthogonal to the kernel
  (`LinearPMap.IsFormalAdjoint.isLeast_firstPositiveEigenvalue_re_inner`).

* **The Green operator.** The Green operator `G` of `A` (`LinearPMap.greenOperator`), which vanishes
  on `ker A` and inverts `A` on its orthogonal complement, has norm exactly `λ₁⁻¹` when `A` is
  nonnegative (`LinearPMap.norm_greenOperator_eq_inv_firstPositiveEigenvalue`): the gap gives
  `‖G‖ ≤ λ₁⁻¹`, and `G` multiplies an eigenvector for `λ₁` by `λ₁⁻¹`. When `ker A = H`, both sides
  are `0`.

Nonnegativity cannot be dropped from the gap: for `A = -1` there is no positive eigenvalue, so
`λ₁ = 0`, while `re ⟪A u, u⟫ = -‖u‖²`.

## Main definitions

* `LinearPMap.firstPositiveEigenvalue A`: the infimum of the positive eigenvalues of `A`.

## Main results

* `LinearPMap.firstPositiveEigenvalue_eq_zero`, `LinearPMap.firstPositiveEigenvalue_le`,
  `LinearPMap.le_firstPositiveEigenvalue`: the value `0` without positive eigenvalues, and the
  bounds from the definition as an infimum.
* `LinearPMap.HasCompactResolvent.isLeast_firstPositiveEigenvalue`: with compact resolvent, `λ₁` is
  the least positive eigenvalue when there is one.
* `LinearPMap.IsFormalAdjoint.firstPositiveEigenvalue_pos_iff`: for nonnegative `A`, `0 < λ₁` iff
  `ker A ≠ H`.
* `LinearPMap.IsFormalAdjoint.firstPositiveEigenvalue_pos_and_mem_pointSpectrum`: for nonnegative
  `A` with `ker A ≠ H`, `λ₁` is a positive eigenvalue.
* `LinearPMap.IsFormalAdjoint.firstPositiveEigenvalue_mul_norm_sq_le_re_inner`,
  `LinearPMap.IsFormalAdjoint.firstPositiveEigenvalue_mul_norm_le_norm_apply`: the spectral gap on
  the complement of the kernel.
* `LinearPMap.IsFormalAdjoint.isLeast_firstPositiveEigenvalue_re_inner`: `λ₁` is the minimum of the
  Rayleigh quotient on the complement of the kernel.
* `LinearPMap.norm_greenOperator_eq_inv_firstPositiveEigenvalue`: the Green operator has norm
  `λ₁⁻¹`.

## References

* M. Reed and B. Simon, *Methods of Modern Mathematical Physics IV: Analysis of Operators*,
  §XIII.1 (the min-max principle) and §XIII.14 (operators with compact resolvent).
* F. W. Warner, *Foundations of Differentiable Manifolds and Lie Groups*, Springer GTM 94,
  Chapter 6 (the Hodge theorem: the Green operator of the Laplacian on the complement of the
  harmonic forms).
-/

public section

open RCLike
open scoped InnerProductSpace

namespace LinearPMap

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  {A : E →ₗ.[𝕜] E}

/-! ### The definition -/

/-- The **first positive eigenvalue** of a partial linear map `A`: the infimum of the positive real
numbers `μ` that are eigenvalues of `A`. It is `0` when `A` has no positive eigenvalue. For an
operator with compact resolvent it is the least positive eigenvalue if there is one
(`LinearPMap.HasCompactResolvent.isLeast_firstPositiveEigenvalue`). -/
noncomputable def firstPositiveEigenvalue (A : E →ₗ.[𝕜] E) : ℝ :=
  sInf {μ : ℝ | 0 < μ ∧ (μ : 𝕜) ∈ A.pointSpectrum}

theorem firstPositiveEigenvalue_def :
    A.firstPositiveEigenvalue = sInf {μ : ℝ | 0 < μ ∧ (μ : 𝕜) ∈ A.pointSpectrum} :=
  (rfl)

theorem firstPositiveEigenvalue_nonneg : 0 ≤ A.firstPositiveEigenvalue :=
  Real.sInf_nonneg fun _ hμ ↦ hμ.1.le

/-- The first positive eigenvalue is at most every positive eigenvalue. -/
theorem firstPositiveEigenvalue_le {μ : ℝ} (hμ : 0 < μ) (hμA : (μ : 𝕜) ∈ A.pointSpectrum) :
    A.firstPositiveEigenvalue ≤ μ :=
  csInf_le ⟨0, fun _ hν ↦ hν.1.le⟩ ⟨hμ, hμA⟩

/-- The first positive eigenvalue is at least every common lower bound of the positive
eigenvalues, when there is a positive eigenvalue. -/
theorem le_firstPositiveEigenvalue {c : ℝ} (hne : ∃ μ : ℝ, 0 < μ ∧ (μ : 𝕜) ∈ A.pointSpectrum)
    (h : ∀ μ : ℝ, 0 < μ → (μ : 𝕜) ∈ A.pointSpectrum → c ≤ μ) :
    c ≤ A.firstPositiveEigenvalue :=
  le_csInf hne fun μ hμ ↦ h μ hμ.1 hμ.2

/-- Without a positive eigenvalue, the first positive eigenvalue takes the value `0`. -/
theorem firstPositiveEigenvalue_eq_zero (h : ∀ μ : ℝ, 0 < μ → (μ : 𝕜) ∉ A.pointSpectrum) :
    A.firstPositiveEigenvalue = 0 := by
  have hempty : {μ : ℝ | 0 < μ ∧ (μ : 𝕜) ∈ A.pointSpectrum} = ∅ :=
    Set.eq_empty_of_forall_notMem fun μ hμ ↦ h μ hμ.1 hμ.2
  rw [firstPositiveEigenvalue_def, hempty, Real.sInf_empty]

/-- An operator vanishing on its whole domain has no positive eigenvalue, so its first positive
eigenvalue takes the value `0`. -/
theorem firstPositiveEigenvalue_eq_zero_of_ker_eq_top (hker : A.ker = ⊤) :
    A.firstPositiveEigenvalue = 0 :=
  firstPositiveEigenvalue_eq_zero fun _ hμ hμA ↦
    hμ.ne' (ofReal_eq_zero.1 (eq_zero_of_mem_pointSpectrum_of_ker_eq_top hker hμA))

/-! ### Operators with compact resolvent -/

/-- **The first positive eigenvalue is attained.** An operator with compact resolvent and a positive
eigenvalue has a least positive eigenvalue, its first positive eigenvalue. Neither symmetry nor
completeness is assumed. -/
theorem HasCompactResolvent.isLeast_firstPositiveEigenvalue (h : A.HasCompactResolvent)
    (hne : ∃ μ : ℝ, 0 < μ ∧ (μ : 𝕜) ∈ A.pointSpectrum) :
    IsLeast {μ : ℝ | 0 < μ ∧ (μ : 𝕜) ∈ A.pointSpectrum} A.firstPositiveEigenvalue := by
  obtain ⟨μ, hμ, hμA⟩ := hne
  obtain ⟨z, hz, hc⟩ := hasCompactResolvent_def.1 h
  -- An eigenvalue `ν ≤ μ` of `A` gives the eigenvalue `(z - ν)⁻¹` of the compact operator `R(z)`,
  -- which is bounded away from `0`. So there are finitely many, and there is a least one.
  have hfin : {ν : ℝ | (0 < ν ∧ (ν : 𝕜) ∈ A.pointSpectrum) ∧ ν ≤ μ}.Finite := by
    refine ((hc.finite_eigenvalues_norm_ge (ε := (‖z‖ + μ + 1)⁻¹) (by positivity)).image
      fun κ ↦ re (z - κ⁻¹)).subset fun ν ⟨⟨hν, hνA⟩, hνμ⟩ ↦ ⟨(z - ν)⁻¹, ⟨?_, ?_⟩, by simp⟩
    · obtain ⟨x, hx0, hx⟩ := mem_pointSpectrum_iff_exists.1 hνA
      exact Module.End.hasEigenvalue_of_hasEigenvector (x := (x : E))
        ⟨Module.End.mem_eigenspace_iff.2 (resolvent_apply_of_apply_eq_smul hz x hx), hx0⟩
    · have hzν : 0 < ‖z - ν‖ := norm_pos_iff.2 <| sub_ne_zero.2 fun hzν ↦
        Set.disjoint_left.1 disjoint_continuousResolventSet_pointSpectrum hz (hzν ▸ hνA)
      rw [norm_inv]
      gcongr
      calc ‖z - ν‖ ≤ ‖z‖ + ‖(ν : 𝕜)‖ := norm_sub_le _ _
        _ ≤ ‖z‖ + μ + 1 := by rw [norm_ofReal, abs_of_pos hν]; linarith
  obtain ⟨ν, hν, hmin⟩ := Set.exists_min_image _ id hfin ⟨μ, ⟨hμ, hμA⟩, le_rfl⟩
  have hleast : IsLeast {μ : ℝ | 0 < μ ∧ (μ : 𝕜) ∈ A.pointSpectrum} ν :=
    ⟨hν.1, fun κ hκ ↦ (le_total κ μ).elim (fun hle ↦ hmin κ ⟨hκ, hle⟩) hν.2.trans⟩
  rwa [firstPositiveEigenvalue_def, hleast.csInf_eq]

/-! ### Symmetric operators with compact resolvent -/

section Symmetric

variable [CompleteSpace E]

/-- A nonnegative symmetric operator with compact resolvent has a positive eigenvalue exactly
when its kernel is not the whole space. -/
theorem IsFormalAdjoint.exists_pos_mem_pointSpectrum_iff_ker_ne_top (hA : A.IsFormalAdjoint A)
    (h : A.HasCompactResolvent) (hpos : ∀ u : A.domain, 0 ≤ re ⟪A u, (u : E)⟫_𝕜) :
    (∃ μ : ℝ, 0 < μ ∧ (μ : 𝕜) ∈ A.pointSpectrum) ↔ A.ker ≠ ⊤ := by
  refine ⟨fun ⟨μ, hμ, hμA⟩ hker ↦ hμ.ne' (ofReal_eq_zero.1
    (eq_zero_of_mem_pointSpectrum_of_ker_eq_top hker hμA)), fun hker ↦ ?_⟩
  obtain ⟨κ, b, lam, hb⟩ := hA.exists_hilbertBasis_forall_apply_eq_smul_of_hasCompactResolvent h
  have hcl : A.IsClosed :=
    isClosed_of_mem_continuousResolventSet h.nonempty_continuousResolventSet.some_mem
  -- Some eigenvalue `λ k` is nonzero: otherwise the closed kernel contains the dense span of `b`.
  obtain ⟨k, hk⟩ : ∃ k, lam k ≠ 0 := by
    by_contra! hzero
    refine hker (eq_top_iff.2 fun x _ ↦ b.apply_mem_of_forall_apply_mem
      hcl.isClosed_ker (ContinuousLinearMap.id 𝕜 E) (fun k ↦ ?_) x)
    obtain ⟨hk', hAk⟩ := hb k
    exact (coe_mem_ker_iff (x := ⟨b k, hk'⟩)).2 (by simp [hAk, hzero k])
  have hmem := mem_pointSpectrum_of_hilbertBasis b hb k
  obtain ⟨_, hAk⟩ := hb k
  exact ⟨lam k, (nonneg_of_apply_eq_smul hpos (b.orthonormal.ne_zero k) hAk).lt_of_ne' hk,
    hmem⟩

/-- The first positive eigenvalue of a nonnegative symmetric operator with compact resolvent
whose kernel is not the whole space is a positive eigenvalue. -/
theorem IsFormalAdjoint.firstPositiveEigenvalue_pos_and_mem_pointSpectrum
    (hA : A.IsFormalAdjoint A) (h : A.HasCompactResolvent)
    (hpos : ∀ u : A.domain, 0 ≤ re ⟪A u, (u : E)⟫_𝕜) (hker : A.ker ≠ ⊤) :
    0 < A.firstPositiveEigenvalue ∧ (A.firstPositiveEigenvalue : 𝕜) ∈ A.pointSpectrum :=
  (h.isLeast_firstPositiveEigenvalue
    ((hA.exists_pos_mem_pointSpectrum_iff_ker_ne_top h hpos).2 hker)).1

/-- The first positive eigenvalue of a nonnegative symmetric operator with compact resolvent is
positive exactly when the kernel is not the whole space. -/
theorem IsFormalAdjoint.firstPositiveEigenvalue_pos_iff (hA : A.IsFormalAdjoint A)
    (h : A.HasCompactResolvent) (hpos : ∀ u : A.domain, 0 ≤ re ⟪A u, (u : E)⟫_𝕜) :
    0 < A.firstPositiveEigenvalue ↔ A.ker ≠ ⊤ :=
  ⟨fun hlt hker ↦ hlt.ne' (firstPositiveEigenvalue_eq_zero_of_ker_eq_top hker), fun hker ↦
    (hA.firstPositiveEigenvalue_pos_and_mem_pointSpectrum h hpos hker).1⟩

/-- **The spectral gap of the quadratic form.** For a nonnegative symmetric operator `A` with
compact resolvent and `u` in its domain orthogonal to its kernel, `λ₁ ‖u‖² ≤ re ⟪A u, u⟫`, where
`λ₁` is the first positive eigenvalue. -/
theorem IsFormalAdjoint.firstPositiveEigenvalue_mul_norm_sq_le_re_inner
    (hA : A.IsFormalAdjoint A) (h : A.HasCompactResolvent)
    (hpos : ∀ u : A.domain, 0 ≤ re ⟪A u, (u : E)⟫_𝕜) (u : A.domain) (hu : (u : E) ∈ A.kerᗮ) :
    A.firstPositiveEigenvalue * ‖(u : E)‖ ^ 2 ≤ re ⟪A u, (u : E)⟫_𝕜 := by
  obtain ⟨κ, b, lam, hb⟩ := hA.exists_hilbertBasis_forall_apply_eq_smul_of_hasCompactResolvent h
  refine hA.mul_norm_sq_le_re_inner_of_hilbertBasis b hb u fun k hk ↦ ?_
  have hmem := mem_pointSpectrum_of_hilbertBasis b hb k
  obtain ⟨hk', hAk⟩ := hb k
  rcases (nonneg_of_apply_eq_smul hpos (b.orthonormal.ne_zero k) hAk).eq_or_lt with h0 | h0
  · -- An eigenvector for the eigenvalue `0` lies in the kernel.
    exact Submodule.inner_right_of_mem_orthogonal
      ((coe_mem_ker_iff (x := ⟨b k, hk'⟩)).2 (by simp [hAk, ← h0])) hu
  · -- No eigenvalue lies in `(0, λ₁)`.
    exact absurd (firstPositiveEigenvalue_le h0 hmem) hk.not_ge

/-- **The spectral gap on the complement of the kernel.** For a nonnegative symmetric operator
`A` with compact resolvent and `u` in its domain orthogonal to its kernel, `λ₁ ‖u‖ ≤ ‖A u‖`, where
`λ₁` is the first positive eigenvalue. -/
theorem IsFormalAdjoint.firstPositiveEigenvalue_mul_norm_le_norm_apply
    (hA : A.IsFormalAdjoint A) (h : A.HasCompactResolvent)
    (hpos : ∀ u : A.domain, 0 ≤ re ⟪A u, (u : E)⟫_𝕜) (u : A.domain) (hu : (u : E) ∈ A.kerᗮ) :
    A.firstPositiveEigenvalue * ‖(u : E)‖ ≤ ‖A u‖ := by
  rcases eq_or_ne (u : E) 0 with hu0 | hu0
  · simp [hu0]
  refine le_of_mul_le_mul_right ?_ (norm_pos_iff.2 hu0)
  calc A.firstPositiveEigenvalue * ‖(u : E)‖ * ‖(u : E)‖
      = A.firstPositiveEigenvalue * ‖(u : E)‖ ^ 2 := by ring
    _ ≤ re ⟪A u, (u : E)⟫_𝕜 := hA.firstPositiveEigenvalue_mul_norm_sq_le_re_inner h hpos u hu
    _ ≤ ‖A u‖ * ‖(u : E)‖ := re_inner_le_norm _ _

/-- **The variational characterization of the first positive eigenvalue.** For a nonnegative
symmetric operator `A` with compact resolvent whose kernel is not the whole space, the first
positive eigenvalue is the minimum of the Rayleigh quotient `re ⟪A u, u⟫` over the unit vectors
`u` of the domain orthogonal to the kernel. -/
theorem IsFormalAdjoint.isLeast_firstPositiveEigenvalue_re_inner (hA : A.IsFormalAdjoint A)
    (h : A.HasCompactResolvent) (hpos : ∀ u : A.domain, 0 ≤ re ⟪A u, (u : E)⟫_𝕜)
    (hker : A.ker ≠ ⊤) :
    IsLeast ((fun u : A.domain ↦ re ⟪A u, (u : E)⟫_𝕜) ''
      {u | (u : E) ∈ A.kerᗮ ∧ ‖(u : E)‖ = 1}) A.firstPositiveEigenvalue := by
  refine ⟨?_, ?_⟩
  · -- A normalized eigenvector for `λ₁` attains the minimum.
    obtain ⟨hlt, hmem⟩ := hA.firstPositiveEigenvalue_pos_and_mem_pointSpectrum h hpos hker
    obtain ⟨x, hx0, hx⟩ := mem_pointSpectrum_iff_exists.1 hmem
    set y : A.domain := ((‖(x : E)‖⁻¹ : ℝ) : 𝕜) • x
    have hy : A y = (A.firstPositiveEigenvalue : 𝕜) • (y : E) := by
      simp only [y, map_smul, hx, Submodule.coe_smul, smul_comm _ (A.firstPositiveEigenvalue : 𝕜)]
    have hy1 : ‖(y : E)‖ = 1 := by
      simp [y, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.2 hx0)]
    have hyK := hA.mem_orthogonal_ker_of_apply_eq_smul y (ofReal_ne_zero.2 hlt.ne') hy
    refine ⟨y, ⟨hyK, hy1⟩, ?_⟩
    dsimp only
    rw [hy, inner_smul_left]
    simp [hy1]
  · rintro _ ⟨u, ⟨huK, hu1⟩, rfl⟩
    simpa [hu1] using hA.firstPositiveEigenvalue_mul_norm_sq_le_re_inner h hpos u huK

end Symmetric

/-- **The norm of the Green operator.** The Green operator of a nonnegative self-adjoint operator
`A` with compact resolvent has norm `λ₁⁻¹`, where `λ₁` is the first positive eigenvalue. When the
kernel is the whole space both sides are `0`. -/
theorem norm_greenOperator_eq_inv_firstPositiveEigenvalue {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    (h : A.HasCompactResolvent) (hpos : ∀ u : A.domain, 0 ≤ re ⟪A u, (u : H)⟫_ℂ) :
    ‖A.greenOperator hA h‖ = A.firstPositiveEigenvalue⁻¹ := by
  by_cases hker : A.ker = ⊤
  · rw [(A.greenOperator_eq_zero_iff hA h).2 hker,
      firstPositiveEigenvalue_eq_zero_of_ker_eq_top hker, norm_zero, inv_zero]
  obtain ⟨hlt, hmem⟩ :=
    hA.isFormalAdjoint.firstPositiveEigenvalue_pos_and_mem_pointSpectrum h hpos hker
  refine le_antisymm (A.norm_greenOperator_le hA h hlt fun u hu ↦
    hA.isFormalAdjoint.firstPositiveEigenvalue_mul_norm_le_norm_apply h hpos u hu) ?_
  -- On an eigenvector for `λ₁` the Green operator is multiplication by `λ₁⁻¹`.
  obtain ⟨x, hx0, hx⟩ := mem_pointSpectrum_iff_exists.1 hmem
  have hGx := A.greenOperator_apply_of_apply_eq_smul hA h x hx
  have hle := (A.greenOperator hA h).le_opNorm x
  simp only [hGx, norm_smul, norm_inv, norm_ofReal, abs_of_pos hlt] at hle
  exact le_of_mul_le_mul_right hle (norm_pos_iff.2 hx0)

end LinearPMap
