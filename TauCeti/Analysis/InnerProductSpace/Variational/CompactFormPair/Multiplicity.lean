/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Variational.CompactFormPair.Constructions
public import TauCeti.Analysis.InnerProductSpace.Variational.Form.Eigenspace
public import TauCeti.Analysis.InnerProductSpace.Variational.Spectrum
import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Dimension
import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Eigenspace
import TauCeti.Analysis.Normed.Operator.Compact.Basic

/-!
# The eigenspaces of a compact form pair in an eigenbasis

Let `P` be a compact form pair over `𝕜 = ℝ` or `ℂ`, with inclusion `j : V → H` and form `a`. An
**eigenbasis** of `P` is a Hilbert basis `b` of `H` with `b k = j (u k)` for variational
eigenvectors `u k`, that is `a(u k, v) = λ k ⟪j (u k), j v⟫` for every `v : V`. Such bases are
constructed in `TauCeti.Analysis.InnerProductSpace.Variational.CompactFormPair.SuccessiveMinima`; a
finite orthonormal basis is a Hilbert basis by `OrthonormalBasis.toHilbertBasis`. This file shows
that an eigenbasis exhausts the eigenspaces, whatever its index type and the order of its
eigenvalues.

* The variational eigenspace at `μ` is the span of the `u k` with `λ k = μ`
  (`TauCeti.CompactFormPair.formEigenspace_eq_span`). So its dimension is the number of indices `k`
  with `λ k = μ` (`TauCeti.CompactFormPair.finrank_formEigenspace_eq_ncard`), and the set of
  eigenvalues is the range of `λ` (`TauCeti.CompactFormPair.setOf_formEigenspace_ne_bot_eq_range`):
  the sequence `λ` lists the eigenvalues with multiplicity, its range without.
* Two eigenbases have the same eigenvalues up to reindexing, and the vectors with a given eigenvalue
  span the same subspace of `H` in both (`TauCeti.CompactFormPair.exists_equiv_eigenvalue_eq` and
  `TauCeti.CompactFormPair.map_inclusion_formEigenspace_eq_span`).
* `H` is separable (`TauCeti.CompactFormPair.separableSpace`). This needs no eigenbasis: the
  range of the compact map `j` is separable and dense.

## The solution operator over `ℝ`

Let `𝕜 = ℝ` and let `α` be a shift for which `a_α(u, v) = a(u, v) + α ⟪j u, j v⟫` is coercive. The
solution operator `S = IsCoercive.formSolutionOperator` of `a_α` and `j` is the compact self-adjoint
operator of `H` whose eigenbases are given by
`IsCoercive.exists_hilbertBasis_forall_apply_eq_smul_inner`. Its eigenspace at `(μ + α)⁻¹` is the
image under `j` of the variational eigenspace at `μ`
(`TauCeti.CompactFormPair.eigenspace_formSolutionOperator_shift`). So the eigenvalues `κ` of `S` in
any of its eigenbases are the numbers `(λ k + α)⁻¹`, up to reindexing and an orthonormal change of
basis inside each block of equal eigenvalues
(`TauCeti.CompactFormPair.exists_equiv_add_eq_inv_eigenvalue_formSolutionOperator`).

## References

* V. Ivrii, *Partial Differential Equations*, Chapter 13, §13.1, Theorem 4 and its proof.
-/

public section

open RCLike Set Submodule
open scoped InnerProductSpace

namespace TauCeti

namespace CompactFormPair

variable {𝕜 V H : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- **The target space of a compact form pair is separable**, since the range of the compact map
`j` is separable and dense. -/
theorem separableSpace (P : CompactFormPair 𝕜 V H) : TopologicalSpace.SeparableSpace H := by
  have h := (IsCompactOperator.isSeparable_range (f := (P.inclusion : V →ₗ[𝕜] H))
    P.isCompactOperator).closure
  rw [ContinuousLinearMap.coe_coe, P.denseRange.closure_range] at h
  exact TopologicalSpace.isSeparable_univ_iff.1 h

/-- Shifting the form of a compact form pair by `α` shifts its eigenvalues by `α`. -/
@[simp]
theorem formEigenspace_shift (P : CompactFormPair 𝕜 V H) (α mu : ℝ) :
    (P.shift α).formEigenspace (mu + α) = P.formEigenspace mu := by
  ext u
  simp only [mem_formEigenspace, shift_form_apply, shift_inclusion, ofReal_add, add_mul,
    add_left_inj]

/-! ### Exhaustion of the eigenspaces -/

section Eigenbasis

variable {P : CompactFormPair 𝕜 V H} {ι : Type*} {b : HilbertBasis ι 𝕜 H} {u : ι → V} {lam : ι → ℝ}
  (hb : ∀ k, P.inclusion (u k) = b k) (heq : ∀ k, u k ∈ P.formEigenspace (lam k))
include hb heq

/-- Each eigenvalue occurs finitely often in an eigenbasis. -/
theorem finite_setOf_eigenvalue_eq (mu : ℝ) : {k | lam k = mu}.Finite :=
  (P.finite_setOf_eigenvalue_le (by simpa only [hb] using b.orthonormal) heq mu).subset
    fun _ hk ↦ le_of_eq hk

/-- **The variational eigenspaces are exhausted by an eigenbasis**: the eigenspace at `μ` is the
span of the vectors `u k` of the eigenbasis with eigenvalue `λ k = μ`. -/
theorem formEigenspace_eq_span (mu : ℝ) :
    P.formEigenspace mu = span 𝕜 (u '' {k | lam k = mu}) := by
  refine le_antisymm (fun w hw ↦ ?_) (span_le.2 ?_)
  · have hS := finite_setOf_eigenvalue_eq hb heq mu
    -- The coordinates of `j w` vanish off the eigenvalue `μ`.
    have hzero : ∀ k ∉ hS.toFinset, b.repr (P.inclusion w) k • b k = 0 := fun k hk ↦ by
      rw [Finite.mem_toFinset, mem_ofPred_eq] at hk
      rw [b.repr_apply_apply, ← hb k,
        inner_inclusion_eq_zero_of_mem_formEigenspace hk (heq k) hw, zero_smul]
    have hsum : P.inclusion w =
        P.inclusion (∑ k ∈ hS.toFinset, b.repr (P.inclusion w) k • u k) := by
      simp only [map_sum, map_smul, hb]
      exact (b.hasSum_repr (P.inclusion w)).unique (hasSum_sum_of_ne_finset_zero hzero)
    rw [P.injective hsum]
    exact sum_mem fun k hk ↦ smul_mem _ _ (subset_span ⟨k, hS.mem_toFinset.1 hk, rfl⟩)
  · rintro _ ⟨k, rfl, rfl⟩
    exact heq k

/-- The image in `H` of the variational eigenspace at `μ` is the span of the vectors of the
eigenbasis with eigenvalue `μ`. In particular two eigenbases have the same spans of vectors with
eigenvalue `μ`. -/
theorem map_inclusion_formEigenspace_eq_span (mu : ℝ) :
    (P.formEigenspace mu).map (P.inclusion : V →ₗ[𝕜] H) = span 𝕜 (b '' {k | lam k = mu}) := by
  rw [formEigenspace_eq_span hb heq, map_span, image_image]
  simp only [ContinuousLinearMap.coe_coe, hb]

/-- **Multiplicities in an eigenbasis**: the dimension of the variational eigenspace at `μ` is the
number of indices `k` with `λ k = μ`. -/
theorem finrank_formEigenspace_eq_ncard (mu : ℝ) :
    Module.finrank 𝕜 (P.formEigenspace mu) = {k | lam k = mu}.ncard := by
  rw [← b.finrank_span_image, ← map_inclusion_formEigenspace_eq_span hb heq]
  exact (LinearEquiv.finrank_eq
    (Submodule.equivMapOfInjective (P.inclusion : V →ₗ[𝕜] H) P.injective _))

/-- **The set of distinct eigenvalues** of a compact form pair is the range of the eigenvalues of
an eigenbasis. -/
theorem setOf_formEigenspace_ne_bot_eq_range : {mu | P.formEigenspace mu ≠ ⊥} = range lam := by
  ext mu
  rw [mem_ofPred_eq, ne_eq, ← Submodule.finrank_eq_zero (R := 𝕜),
    finrank_formEigenspace_eq_ncard hb heq, ncard_eq_zero (finite_setOf_eigenvalue_eq hb heq mu),
    ← ne_eq, ne_empty_iff_nonempty]
  rfl

/-- **The eigenvalues do not depend on the eigenbasis**: two eigenbases, with index types `ι` and
`ι'`, have the same eigenvalues with multiplicity, up to a bijection `ι ≃ ι'`. No order of the
eigenvalues is assumed. By `TauCeti.CompactFormPair.map_inclusion_formEigenspace_eq_span` the basis
vectors in corresponding blocks of equal eigenvalues span the same subspace. -/
theorem exists_equiv_eigenvalue_eq {ι' : Type*} {b' : HilbertBasis ι' 𝕜 H} {u' : ι' → V}
    {lam' : ι' → ℝ} (hb' : ∀ k, P.inclusion (u' k) = b' k)
    (heq' : ∀ k, u' k ∈ P.formEigenspace (lam' k)) :
    ∃ e : ι ≃ ι', ∀ k, lam' (e k) = lam k := by
  have h (mu : ℝ) : Nonempty ({k // lam k = mu} ≃ {k // lam' k = mu}) := by
    have : Finite {k // lam k = mu} := finite_setOf_eigenvalue_eq hb heq mu
    have : Finite {k // lam' k = mu} := finite_setOf_eigenvalue_eq hb' heq' mu
    refine Finite.card_eq.1 ?_
    have h1 := finrank_formEigenspace_eq_ncard hb heq mu
    rw [finrank_formEigenspace_eq_ncard hb' heq' mu] at h1
    exact h1.symm
  exact ⟨Equiv.ofFiberEquiv fun mu ↦ (h mu).some, Equiv.ofFiberEquiv_map _⟩

end Eigenbasis

/-! ### Comparison with the solution operator over `ℝ` -/

section Real

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] {P : CompactFormPair ℝ V H} {α : ℝ}
  (hB : IsCoercive (P.shift α).form)

omit [CompleteSpace V] in
/-- The variational eigenvector equation at `μ`, written for the shifted form. -/
private theorem mem_formEigenspace_iff_shift {mu : ℝ} {w : V} :
    w ∈ P.formEigenspace mu ↔
      ∀ v, (P.shift α).form w v = (mu + α) * ⟪P.inclusion w, P.inclusion v⟫_ℝ := by
  rw [← formEigenspace_shift P α, mem_formEigenspace]
  simp only [shift_inclusion, ofReal_real_eq_id, id]

/-- **The eigenspaces of the solution operator**: for `𝕜 = ℝ` and a coercive shifted form
`a_α = a + α ⟪j ·, j ·⟫`, the eigenspace at `(μ + α)⁻¹` of the solution operator of `a_α` and `j` is
the image under `j` of the variational eigenspace of the pair at `μ`. For `μ = -α` both are `0`. -/
theorem eigenspace_formSolutionOperator_shift (mu : ℝ) :
    Module.End.eigenspace (hB.formSolutionOperator P.inclusion : H →ₗ[ℝ] H) (mu + α)⁻¹ =
      (P.formEigenspace mu).map (P.inclusion : V →ₗ[ℝ] H) := by
  rcases eq_or_ne (mu + α) 0 with h0 | h0
  · rw [h0, inv_zero, hB.eigenspace_formSolutionOperator_zero_eq_bot P.denseRange, eq_comm,
      Submodule.eq_bot_iff]
    rintro _ ⟨w, hw, rfl⟩
    rw [ContinuousLinearMap.coe_coe]
    by_contra hw1
    have hw0 : w ≠ 0 := fun h ↦ hw1 (by rw [h, map_zero])
    exact (hB.pos_of_forall_apply_eq_smul_inner P.inclusion hw0
      (mem_formEigenspace_iff_shift.1 hw)).ne' h0
  ext x
  rw [Module.End.mem_eigenspace_iff, ContinuousLinearMap.coe_coe, Submodule.mem_map]
  constructor
  · intro hx
    refine ⟨(mu + α) • hB.formSolutionMap P.inclusion x, ?_, ?_⟩
    · refine smul_mem _ _ ((mem_formEigenspace_iff_shift (α := α)).2 fun v ↦ ?_)
      rw [hB.apply_formSolutionMap, ← hB.formSolutionOperator_apply, hx, real_inner_smul_left,
        mul_inv_cancel_left₀ h0]
    · rw [ContinuousLinearMap.coe_coe, map_smul, ← hB.formSolutionOperator_apply, hx,
        smul_inv_smul₀ h0]
  · rintro ⟨w, hw, rfl⟩
    exact hB.formSolutionOperator_apply_eq_inv_smul h0 (mem_formEigenspace_iff_shift.1 hw)

/-- **Comparison with the solution operator**: let `𝕜 = ℝ` and let the shifted form
`a_α = a + α ⟪j ·, j ·⟫` be coercive. Let `b` be an eigenbasis of the pair, with eigenvalues `λ k`,
and let `b'` be any Hilbert basis of eigenvectors of the solution operator of `a_α` and `j`, with
eigenvalues `κ i`; such bases are given by
`IsCoercive.exists_hilbertBasis_forall_apply_eq_smul_inner`. Then, up to a bijection `e` of the
index types, `λ k + α = κ⁻¹`, and for every `μ` the vectors of `b` with `λ k = μ` and the vectors of
`b'` with `κ i = (μ + α)⁻¹` are orthonormal bases of the same subspace. -/
theorem exists_equiv_add_eq_inv_eigenvalue_formSolutionOperator {ι ι' : Type*}
    {b : HilbertBasis ι ℝ H} {u : ι → V} {lam : ι → ℝ} (hb : ∀ k, P.inclusion (u k) = b k)
    (heq : ∀ k, u k ∈ P.formEigenspace (lam k)) {b' : HilbertBasis ι' ℝ H} {kappa : ι' → ℝ}
    (hb' : ∀ i, hB.formSolutionOperator P.inclusion (b' i) = kappa i • b' i) :
    ∃ e : ι ≃ ι', (∀ k, lam k + α = (kappa (e k))⁻¹) ∧
      ∀ mu, span ℝ (b '' {k | lam k = mu}) = span ℝ (b' '' {i | kappa i = (mu + α)⁻¹}) := by
  -- Every `b' i` is the image of a variational eigenvector `w i` at `(κ i)⁻¹ - α`.
  have hw (i : ι') : ∃ w ∈ P.formEigenspace ((kappa i)⁻¹ - α), P.inclusion w = b' i := by
    have h : b' i ∈ Module.End.eigenspace (hB.formSolutionOperator P.inclusion : H →ₗ[ℝ] H)
        ((kappa i)⁻¹ - α + α)⁻¹ := by
      rw [sub_add_cancel, inv_inv, Module.End.mem_eigenspace_iff]
      exact hb' i
    rwa [eigenspace_formSolutionOperator_shift] at h
  choose w hw hwb using hw
  obtain ⟨e, he⟩ := exists_equiv_eigenvalue_eq hb heq hwb hw
  refine ⟨e, fun k ↦ by rw [← he, sub_add_cancel], fun mu ↦ ?_⟩
  rw [← map_inclusion_formEigenspace_eq_span hb heq, map_inclusion_formEigenspace_eq_span hwb hw]
  simp only [sub_eq_iff_eq_add, inv_eq_iff_eq_inv]

end Real

end CompactFormPair

end TauCeti
