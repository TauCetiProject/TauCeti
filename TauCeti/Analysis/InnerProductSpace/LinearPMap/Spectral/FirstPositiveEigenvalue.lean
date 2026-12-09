/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.LinearPMap.Green
public import TauCeti.Topology.Algebra.Module.LinearPMap.Resolvent.SpectrumParts

/-!
# The first positive eigenvalue of a nonnegative operator with compact resolvent

Let `A` be a self-adjoint operator with compact resolvent on a complex Hilbert space `H`, such as
the realization of a formally self-adjoint elliptic operator on a closed manifold or the Laplacian
of an elliptic complex, and suppose that `A` is nonnegative: `0 ≤ re ⟪A u, u⟫` on its domain. Its
**first positive eigenvalue** `λ₁` (`LinearPMap.firstPositiveEigenvalue`) is the infimum of its
positive eigenvalues, with the value `0` when there is none. This file shows that it controls `A`
on the complement of its kernel, and that the constant is sharp.

* **The eigenvalues.** If `A` is symmetric and `H` has a Hilbert basis `(b k)` of eigenvectors,
  `A (b k) = λ k • b k` with `λ k` real, then the eigenvalues of `A` are exactly the `λ k`
  (`LinearPMap.IsFormalAdjoint.pointSpectrum_eq_range_of_hilbertBasis`): an eigenvector for `z`
  has a nonzero coefficient `⟪b k, x⟫`, and symmetry gives `z ⟪b k, x⟫ = λ k ⟪b k, x⟫`.
* **Attainment.** With compact resolvent, only finitely many `λ k` lie in any bounded set, so the
  positive ones have a least element, and `λ₁` is the least positive eigenvalue as soon as there
  is one (`IsSelfAdjoint.isLeast_firstPositiveEigenvalue`). For nonnegative `A` this happens
  exactly when the complement of the kernel is nonzero, that is `ker A ≠ H`
  (`IsSelfAdjoint.exists_pos_mem_pointSpectrum_iff_ker_ne_top`,
  `IsSelfAdjoint.firstPositiveEigenvalue_pos_iff`): if every `λ k` vanished, the closed kernel
  would contain the dense span of the basis.
* **The spectral gap.** For nonnegative `A` and `u` in the domain orthogonal to `ker A`,

  `λ₁ ‖u‖² ≤ re ⟪A u, u⟫` and `λ₁ ‖u‖ ≤ ‖A u‖`

  (`IsSelfAdjoint.firstPositiveEigenvalue_mul_norm_sq_le_re_inner`,
  `IsSelfAdjoint.firstPositiveEigenvalue_mul_norm_le_norm_apply`): the coefficients of `u` vanish
  on the eigenvectors with eigenvalue `0`, which lie in the kernel, and no eigenvalue lies in
  `(0, λ₁)`. Equality holds on an eigenvector for `λ₁`, so `λ₁` is the minimum of the Rayleigh
  quotient `re ⟪A u, u⟫` on the unit vectors of the domain orthogonal to the kernel
  (`IsSelfAdjoint.isLeast_firstPositiveEigenvalue_re_inner`).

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

* `LinearPMap.IsFormalAdjoint.pointSpectrum_eq_range_of_hilbertBasis`: the eigenvalues of a
  symmetric operator with an eigenbasis are the eigenvalues of the basis vectors.
* `IsSelfAdjoint.isLeast_firstPositiveEigenvalue`: with compact resolvent, `λ₁` is the least
  positive eigenvalue when there is one.
* `IsSelfAdjoint.firstPositiveEigenvalue_pos_iff`: for nonnegative `A`, `0 < λ₁` iff
  `ker A ≠ H`.
* `IsSelfAdjoint.firstPositiveEigenvalue_mul_norm_sq_le_re_inner`,
  `IsSelfAdjoint.firstPositiveEigenvalue_mul_norm_le_norm_apply`: the spectral gap on the
  complement of the kernel.
* `IsSelfAdjoint.isLeast_firstPositiveEigenvalue_re_inner`: `λ₁` is the minimum of the Rayleigh
  quotient on the complement of the kernel.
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
numbers `μ` that are eigenvalues of `A`. It is `0` when `A` has no positive eigenvalue. For a
nonnegative self-adjoint operator with compact resolvent it is the least positive eigenvalue
whenever the kernel is not the whole space (`IsSelfAdjoint.isLeast_firstPositiveEigenvalue`). -/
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

/-- An operator vanishing on its whole domain has no positive eigenvalue, so its first positive
eigenvalue takes the value `0`. -/
theorem firstPositiveEigenvalue_eq_zero_of_ker_eq_top (hker : A.ker = ⊤) :
    A.firstPositiveEigenvalue = 0 := by
  have hempty : {μ : ℝ | 0 < μ ∧ (μ : 𝕜) ∈ A.pointSpectrum} = ∅ :=
    Set.eq_empty_of_forall_notMem fun μ hμ ↦
      hμ.1.ne' (ofReal_eq_zero.1 (eq_zero_of_mem_pointSpectrum_of_ker_eq_top hker hμ.2))
  rw [firstPositiveEigenvalue_def, hempty, Real.sInf_empty]

/-! ### Operators with an eigenbasis -/

section HilbertBasis

variable {κ : Type*} (b : HilbertBasis κ 𝕜 E) {lam : κ → ℝ}

/-- The eigenvalues of a symmetric operator `A` with a Hilbert basis `b` of eigenvectors,
`A (b k) = λ k • b k` with `λ k` real, are exactly the `λ k`. -/
theorem IsFormalAdjoint.pointSpectrum_eq_range_of_hilbertBasis (hA : A.IsFormalAdjoint A)
    (hb : ∀ k, ∃ hk : b k ∈ A.domain, A ⟨b k, hk⟩ = (lam k : 𝕜) • b k) :
    A.pointSpectrum = Set.range fun k ↦ (lam k : 𝕜) := by
  ext z
  rw [mem_pointSpectrum_iff_exists]
  refine ⟨fun ⟨x, hx0, hx⟩ ↦ ?_, fun ⟨k, hk⟩ ↦ ?_⟩
  · -- The eigenvector `x` has a nonzero coefficient `⟪b k, x⟫`, and `z ⟪b k, x⟫ = λ k ⟪b k, x⟫`.
    obtain ⟨k, hk⟩ : ∃ k, ⟪b k, (x : E)⟫_𝕜 ≠ 0 := by
      by_contra! hzero
      have h0 : HasSum (fun k ↦ ‖⟪b k, (x : E)⟫_𝕜‖ ^ 2) 0 := by simp [hzero]
      have hsum := (b.hasSum_norm_inner_sq x).unique h0
      exact hx0 (norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 hsum))
    obtain ⟨hk', hAk⟩ := hb k
    have hsymm := hA ⟨b k, hk'⟩ x
    rw [hAk, hx, inner_smul_left, inner_smul_right, conj_ofReal] at hsymm
    exact ⟨k, mul_right_cancel₀ hk hsymm⟩
  · obtain ⟨hk', hAk⟩ := hb k
    exact ⟨⟨b k, hk'⟩, b.orthonormal.ne_zero k, hk ▸ hAk⟩

/-- With compact resolvent, a symmetric operator with a Hilbert basis of eigenvectors with real
eigenvalues `λ k`, one of them positive, has a least positive eigenvalue, which is its first
positive eigenvalue. -/
theorem HasCompactResolvent.isLeast_firstPositiveEigenvalue_of_hilbertBasis
    (h : A.HasCompactResolvent) (hA : A.IsFormalAdjoint A)
    (hb : ∀ k, ∃ hk : b k ∈ A.domain, A ⟨b k, hk⟩ = (lam k : 𝕜) • b k) (hne : ∃ k, 0 < lam k) :
    IsLeast {μ : ℝ | 0 < μ ∧ (μ : 𝕜) ∈ A.pointSpectrum} A.firstPositiveEigenvalue := by
  have := h.northcott_norm_of_orthonormal b.orthonormal hb
  obtain ⟨k₀, hk₀ : 0 < lam k₀, hmin⟩ :=
    Northcott.exists_min_image (fun k ↦ ‖(lam k : 𝕜)‖) {k | 0 < lam k} hne
  have hspec := hA.pointSpectrum_eq_range_of_hilbertBasis b hb
  -- The eigenvalue `λ k₀` is the least positive one.
  have hleast : IsLeast {μ : ℝ | 0 < μ ∧ (μ : 𝕜) ∈ A.pointSpectrum} (lam k₀) := by
    refine ⟨⟨hk₀, hspec ▸ ⟨k₀, rfl⟩⟩, fun μ ⟨hμ, hμA⟩ ↦ ?_⟩
    obtain ⟨k, hk⟩ := hspec ▸ hμA
    obtain rfl : lam k = μ := ofReal_injective hk
    simpa [norm_ofReal, abs_of_pos hk₀, abs_of_pos hμ] using hmin k hμ
  rwa [firstPositiveEigenvalue_def, hleast.csInf_eq]

end HilbertBasis

/-! ### Self-adjoint operators with compact resolvent -/

section SelfAdjoint

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {A : H →ₗ.[ℂ] H}

/-- **The first positive eigenvalue is attained.** A self-adjoint operator with compact resolvent
and a positive eigenvalue has a least positive eigenvalue, its first positive eigenvalue. -/
theorem _root_.IsSelfAdjoint.isLeast_firstPositiveEigenvalue (hA : IsSelfAdjoint A)
    (h : A.HasCompactResolvent) (hne : ∃ μ : ℝ, 0 < μ ∧ (μ : ℂ) ∈ A.pointSpectrum) :
    IsLeast {μ : ℝ | 0 < μ ∧ (μ : ℂ) ∈ A.pointSpectrum} A.firstPositiveEigenvalue := by
  obtain ⟨κ, b, lam, hb⟩ := hA.exists_hilbertBasis_forall_apply_eq_smul_of_hasCompactResolvent h
  refine h.isLeast_firstPositiveEigenvalue_of_hilbertBasis b hA.isFormalAdjoint hb ?_
  obtain ⟨μ, hμ, hμA⟩ := hne
  obtain ⟨k, hk⟩ := hA.isFormalAdjoint.pointSpectrum_eq_range_of_hilbertBasis b hb ▸ hμA
  obtain rfl : lam k = μ := RCLike.ofReal_injective hk
  exact ⟨k, hμ⟩

/-- A nonnegative self-adjoint operator with compact resolvent has a positive eigenvalue exactly
when its kernel is not the whole space. -/
theorem _root_.IsSelfAdjoint.exists_pos_mem_pointSpectrum_iff_ker_ne_top (hA : IsSelfAdjoint A)
    (h : A.HasCompactResolvent) (hpos : ∀ u : A.domain, 0 ≤ re ⟪A u, (u : H)⟫_ℂ) :
    (∃ μ : ℝ, 0 < μ ∧ (μ : ℂ) ∈ A.pointSpectrum) ↔ A.ker ≠ ⊤ := by
  refine ⟨fun ⟨μ, hμ, hμA⟩ hker ↦ hμ.ne' (Complex.ofReal_eq_zero.1
    (eq_zero_of_mem_pointSpectrum_of_ker_eq_top hker hμA)), fun hker ↦ ?_⟩
  obtain ⟨κ, b, lam, hb⟩ := hA.exists_hilbertBasis_forall_apply_eq_smul_of_hasCompactResolvent h
  -- Some eigenvalue `λ k` is nonzero: otherwise the closed kernel contains the dense span of `b`.
  obtain ⟨k, hk⟩ : ∃ k, lam k ≠ 0 := by
    by_contra! hzero
    refine hker (eq_top_iff.2 ?_)
    rw [← b.dense_span]
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.2 ?_)
      (IsClosed.isClosed_ker hA.isClosed)
    rintro _ ⟨k, rfl⟩
    obtain ⟨hk', hAk⟩ := hb k
    exact mem_ker_iff.2 ⟨⟨b k, hk'⟩, rfl, by rw [hAk, hzero k, Complex.ofReal_zero, zero_smul]⟩
  obtain ⟨hk', hAk⟩ := hb k
  refine ⟨lam k, (nonneg_of_apply_eq_smul hpos (b.orthonormal.ne_zero k) hAk).lt_of_ne' hk, ?_⟩
  rw [hA.isFormalAdjoint.pointSpectrum_eq_range_of_hilbertBasis b hb]
  exact ⟨k, rfl⟩

/-- The first positive eigenvalue of a nonnegative self-adjoint operator with compact resolvent is
positive exactly when the kernel is not the whole space. -/
theorem _root_.IsSelfAdjoint.firstPositiveEigenvalue_pos_iff (hA : IsSelfAdjoint A)
    (h : A.HasCompactResolvent) (hpos : ∀ u : A.domain, 0 ≤ re ⟪A u, (u : H)⟫_ℂ) :
    0 < A.firstPositiveEigenvalue ↔ A.ker ≠ ⊤ :=
  ⟨fun hlt hker ↦ hlt.ne' (firstPositiveEigenvalue_eq_zero_of_ker_eq_top hker), fun hker ↦
    (hA.isLeast_firstPositiveEigenvalue h
      ((hA.exists_pos_mem_pointSpectrum_iff_ker_ne_top h hpos).2 hker)).1.1⟩

/-- **The spectral gap of the quadratic form.** For a nonnegative self-adjoint operator `A` with
compact resolvent and `u` in its domain orthogonal to its kernel, `λ₁ ‖u‖² ≤ re ⟪A u, u⟫`, where
`λ₁` is the first positive eigenvalue. -/
theorem _root_.IsSelfAdjoint.firstPositiveEigenvalue_mul_norm_sq_le_re_inner
    (hA : IsSelfAdjoint A) (h : A.HasCompactResolvent)
    (hpos : ∀ u : A.domain, 0 ≤ re ⟪A u, (u : H)⟫_ℂ) (u : A.domain) (hu : (u : H) ∈ A.kerᗮ) :
    A.firstPositiveEigenvalue * ‖(u : H)‖ ^ 2 ≤ re ⟪A u, (u : H)⟫_ℂ := by
  obtain ⟨κ, b, lam, hb⟩ := hA.exists_hilbertBasis_forall_apply_eq_smul_of_hasCompactResolvent h
  refine hA.isFormalAdjoint.mul_norm_sq_le_re_inner_of_hilbertBasis b hb u fun k hk ↦ ?_
  obtain ⟨hk', hAk⟩ := hb k
  rcases (nonneg_of_apply_eq_smul hpos (b.orthonormal.ne_zero k) hAk).eq_or_lt with h0 | h0
  · -- An eigenvector for the eigenvalue `0` lies in the kernel.
    refine Submodule.inner_right_of_mem_orthogonal (mem_ker_iff.2 ⟨⟨b k, hk'⟩, rfl, ?_⟩) hu
    rw [hAk, ← h0, Complex.ofReal_zero, zero_smul]
  · -- No eigenvalue lies in `(0, λ₁)`.
    refine absurd (firstPositiveEigenvalue_le h0 ?_) hk.not_ge
    rw [hA.isFormalAdjoint.pointSpectrum_eq_range_of_hilbertBasis b hb]
    exact ⟨k, rfl⟩

/-- **The spectral gap on the complement of the kernel.** For a nonnegative self-adjoint operator
`A` with compact resolvent and `u` in its domain orthogonal to its kernel, `λ₁ ‖u‖ ≤ ‖A u‖`, where
`λ₁` is the first positive eigenvalue. -/
theorem _root_.IsSelfAdjoint.firstPositiveEigenvalue_mul_norm_le_norm_apply
    (hA : IsSelfAdjoint A) (h : A.HasCompactResolvent)
    (hpos : ∀ u : A.domain, 0 ≤ re ⟪A u, (u : H)⟫_ℂ) (u : A.domain) (hu : (u : H) ∈ A.kerᗮ) :
    A.firstPositiveEigenvalue * ‖(u : H)‖ ≤ ‖A u‖ := by
  rcases eq_or_ne (u : H) 0 with hu0 | hu0
  · simp [hu0]
  refine le_of_mul_le_mul_right ?_ (norm_pos_iff.2 hu0)
  calc A.firstPositiveEigenvalue * ‖(u : H)‖ * ‖(u : H)‖
      = A.firstPositiveEigenvalue * ‖(u : H)‖ ^ 2 := by ring
    _ ≤ re ⟪A u, (u : H)⟫_ℂ := hA.firstPositiveEigenvalue_mul_norm_sq_le_re_inner h hpos u hu
    _ ≤ ‖A u‖ * ‖(u : H)‖ := re_inner_le_norm _ _

/-- **The variational characterization of the first positive eigenvalue.** For a nonnegative
self-adjoint operator `A` with compact resolvent whose kernel is not the whole space, the first
positive eigenvalue is the minimum of the Rayleigh quotient `re ⟪A u, u⟫` over the unit vectors
`u` of the domain orthogonal to the kernel. -/
theorem _root_.IsSelfAdjoint.isLeast_firstPositiveEigenvalue_re_inner (hA : IsSelfAdjoint A)
    (h : A.HasCompactResolvent) (hpos : ∀ u : A.domain, 0 ≤ re ⟪A u, (u : H)⟫_ℂ)
    (hker : A.ker ≠ ⊤) :
    IsLeast ((fun u : A.domain ↦ re ⟪A u, (u : H)⟫_ℂ) ''
      {u | (u : H) ∈ A.kerᗮ ∧ ‖(u : H)‖ = 1}) A.firstPositiveEigenvalue := by
  refine ⟨?_, ?_⟩
  · -- A normalized eigenvector for `λ₁` attains the minimum.
    obtain ⟨hlt, hmem⟩ := (hA.isLeast_firstPositiveEigenvalue h
      ((hA.exists_pos_mem_pointSpectrum_iff_ker_ne_top h hpos).2 hker)).1
    obtain ⟨x, hx0, hx⟩ := mem_pointSpectrum_iff_exists.1 hmem
    set y : A.domain := ((‖(x : H)‖⁻¹ : ℝ) : ℂ) • x
    have hy : A y = (A.firstPositiveEigenvalue : ℂ) • (y : H) := by
      simp only [y, map_smul, hx, Submodule.coe_smul, smul_comm _ (A.firstPositiveEigenvalue : ℂ)]
    have hy1 : ‖(y : H)‖ = 1 := by
      simp [y, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.2 hx0)]
    -- An eigenvector for a nonzero eigenvalue lies in the range, so it is orthogonal to the kernel.
    have hyK : (y : H) ∈ A.kerᗮ := by
      have hne : (A.firstPositiveEigenvalue : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hlt.ne'
      rw [← inv_smul_smul₀ hne (y : H), ← hy]
      exact Submodule.smul_mem _ _ (hA.isFormalAdjoint.apply_mem_orthogonal_ker y)
    refine ⟨y, ⟨hyK, hy1⟩, ?_⟩
    dsimp only
    rw [hy, inner_smul_left, Complex.conj_ofReal, inner_self_eq_norm_sq_to_K, hy1]
    simp
  · rintro _ ⟨u, ⟨huK, hu1⟩, rfl⟩
    simpa [hu1] using hA.firstPositiveEigenvalue_mul_norm_sq_le_re_inner h hpos u huK

/-- **The norm of the Green operator.** The Green operator of a nonnegative self-adjoint operator
`A` with compact resolvent has norm `λ₁⁻¹`, where `λ₁` is the first positive eigenvalue. When the
kernel is the whole space both sides are `0`. -/
theorem norm_greenOperator_eq_inv_firstPositiveEigenvalue (hA : IsSelfAdjoint A)
    (h : A.HasCompactResolvent) (hpos : ∀ u : A.domain, 0 ≤ re ⟪A u, (u : H)⟫_ℂ) :
    ‖A.greenOperator hA h‖ = A.firstPositiveEigenvalue⁻¹ := by
  by_cases hker : A.ker = ⊤
  · rw [(A.greenOperator_eq_zero_iff hA h).2 hker,
      firstPositiveEigenvalue_eq_zero_of_ker_eq_top hker, norm_zero, inv_zero]
  have hlt := (hA.firstPositiveEigenvalue_pos_iff h hpos).2 hker
  refine le_antisymm (A.norm_greenOperator_le hA h hlt fun u hu ↦
    hA.firstPositiveEigenvalue_mul_norm_le_norm_apply h hpos u hu) ?_
  -- On an eigenvector for `λ₁` the Green operator is multiplication by `λ₁⁻¹`.
  obtain ⟨x, hx0, hx⟩ := mem_pointSpectrum_iff_exists.1 (hA.isLeast_firstPositiveEigenvalue h
    ((hA.exists_pos_mem_pointSpectrum_iff_ker_ne_top h hpos).2 hker)).1.2
  have hGx := A.greenOperator_apply_of_apply_eq_smul hA h x (Complex.ofReal_ne_zero.2 hlt.ne') hx
  have hle := (A.greenOperator hA h).le_opNorm x
  rw [hGx, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hlt.le] at hle
  exact le_of_mul_le_mul_right hle (norm_pos_iff.2 hx0)

end SelfAdjoint

end LinearPMap
