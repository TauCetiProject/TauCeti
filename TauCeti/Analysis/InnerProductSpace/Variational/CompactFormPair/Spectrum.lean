/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.LinearPMap.Spectral.Diagonal
public import TauCeti.Analysis.InnerProductSpace.Variational.CompactFormPair.Operator

/-!
# The represented operator of a compact form pair in an eigenbasis

Let `P` be a compact form pair over `𝕜 = ℝ` or `ℂ`: a compact injective inclusion `j : V → H` of
dense range and a bounded Hermitian form `a` on `V` whose energy satisfies a shifted coercivity
bound. It represents a partial operator `A` on `H`
(`ContinuousLinearMap.closedFormOperator P.inclusion P.injective P.denseRange P.form`), whose graph
is the set of pairs `(j w, f)` with `a(w, v) = ⟪f, j v⟫` for every `v`. Suppose that `H` has a
Hilbert basis `b` of images `b k = j (u k)` of variational eigenvectors,
`a(u k, v) = λ k ⟪j (u k), j v⟫` for every `v`, with any index type and in any order. This file
describes `A` in the coordinates `⟪b k, x⟫` of `H`.

* **The representative.** If `a(w, v) = ⟪f, j v⟫` for every `v`, then `⟪b k, f⟫ = λ k ⟪b k, j w⟫`
  (`TauCeti.CompactFormPair.inner_eq_mul_inner_of_forall_form_apply_eq`), so
  `f = ∑ λ k ⟪b k, j w⟫ b k` and `‖f‖² = ∑ λ k² |⟪b k, j w⟫|²`
  (`TauCeti.CompactFormPair.hasSum_of_forall_form_apply_eq`,
  `TauCeti.CompactFormPair.hasSum_norm_sq_of_forall_form_apply_eq`).
* **`A` is diagonal.** When `V` is complete, `A` is the diagonal operator `b.diagonalPMap λ`
  (`TauCeti.CompactFormPair.closedFormOperator_eq_diagonalPMap`). In particular `x` lies in the
  domain of `A` exactly when `∑ λ k² |⟪b k, x⟫|²` is finite
  (`TauCeti.CompactFormPair.mem_domain_closedFormOperator_iff_summable`), and `w : V` lies in
  `TauCeti.CompactFormPair.operatorDomainV` exactly when `∑ λ k² |⟪b k, j w⟫|²` is finite
  (`TauCeti.CompactFormPair.mem_operatorDomainV_iff_summable`). The domain of `A` is in general
  smaller than the range of `j`, which is described by the weaker condition
  `∑ λ k |⟪b k, x⟫|² < ∞` (`TauCeti.CompactFormPair.mem_range_inclusion_iff_summable`).
* **The spectrum.** When `V` is complete, `z - A` has a bounded inverse exactly when `z` is none
  of the `λ k` (`TauCeti.CompactFormPair.mem_resolventSet_closedFormOperator_iff`), so the
  spectrum of `A` is exactly the set of the eigenvalues `λ k`
  (`TauCeti.CompactFormPair.spectrum_closedFormOperator`). A diagonal operator has the closure of
  its coefficients as spectrum, and here no other point is in that closure, because only
  finitely many `λ k` lie below any bound (`TauCeti.CompactFormPair.finite_setOf_eigenvalue_le`).
  Off the eigenvalues the resolvent `(z - A)⁻¹` is the coefficient multiplier
  `x ↦ ∑ (z - λ k)⁻¹ ⟪b k, x⟫ b k`
  (`TauCeti.CompactFormPair.inner_resolvent_closedFormOperator`).
* **The weak equation.** When `V` is complete, for real `μ` and `g : H` the weak equation
  `a(w, v) - μ ⟪j w, j v⟫ = ⟪g, j v⟫` for all `v` is solvable exactly when `g` is orthogonal to
  the `b k` with `λ k = μ` (`TauCeti.CompactFormPair.exists_forall_form_apply_sub_eq_iff`): this
  is the Fredholm alternative, with no condition at all when `μ` is not an eigenvalue.

For the Dirichlet form of the Laplacian on `(0, π)`, with `V = H¹₀`, `H = L²` and the
eigenvectors `sin ((k+1) x)` of eigenvalue `(k+1)²`, these say that the Dirichlet Laplacian acts on
sine coefficients by multiplication by `(k+1)²`, that its domain consists of the `x` with
`∑ (k+1)⁴ |x̂ₖ|² < ∞`, that its spectrum is `{(k+1)² | k ∈ ℕ}`, and that `-u'' - (k+1)² u = g`
has a weak solution `u ∈ H¹₀` exactly when `g` is orthogonal to `sin ((k+1) x)`.

No divergence hypothesis `λ k → ∞` is needed: it follows from the compactness of `j`. The
coordinate formulas hold without completeness of `V`, and against any single variational
eigenvector `u` of eigenvalue `λ`: `⟪j u, f⟫ = λ ⟪j u, j w⟫`
(`TauCeti.CompactFormPair.inner_inclusion_eq_mul_inner_of_forall_form_apply_eq`) and
`⟪j u, A x⟫ = λ ⟪j u, x⟫` (`TauCeti.CompactFormPair.inner_closedFormOperator_apply`). The results
that describe the whole domain or the spectrum of `A` assume `V` complete.

## References

* J. K. Hunter, *Notes on Partial Differential Equations*, Chapter 4, §4.8, Theorem 4.25 and the
  Fredholm alternative following it in §4.10.
* M. Reed and B. Simon, *Methods of Modern Mathematical Physics I: Functional Analysis*,
  §VIII.3 (the spectrum of a multiplication operator).
-/

public section

open RCLike
open scoped InnerProductSpace

namespace TauCeti

namespace CompactFormPair

variable {𝕜 V H : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] {P : CompactFormPair 𝕜 V H}

/-! ### Testing against a single eigenvector -/

/-- **The representative against an eigenvector.** If `u` is a variational eigenvector with
eigenvalue `λ` and `a(w, v) = ⟪f, j v⟫` for every `v`, then `⟪j u, f⟫ = λ ⟪j u, j w⟫`. -/
theorem inner_inclusion_eq_mul_inner_of_forall_form_apply_eq {u w : V} {lam : ℝ} {f : H}
    (hu : u ∈ P.formEigenspace lam) (hf : ∀ v, P.form w v = ⟪f, P.inclusion v⟫_𝕜) :
    ⟪P.inclusion u, f⟫_𝕜 = (lam : 𝕜) * ⟪P.inclusion u, P.inclusion w⟫_𝕜 := by
  rw [← inner_conj_symm, ← hf, P.hermitian, mem_formEigenspace.1 hu, star_def, RCLike.conj_conj]

/-- **The represented operator against an eigenvector.** If `u` is a variational eigenvector with
eigenvalue `λ`, then the operator `A` represented by the pair satisfies
`⟪j u, A x⟫ = λ ⟪j u, x⟫` for every `x` in its domain. -/
theorem inner_closedFormOperator_apply {u : V} {lam : ℝ} (hu : u ∈ P.formEigenspace lam)
    (x : (ContinuousLinearMap.closedFormOperator P.inclusion P.injective P.denseRange
      P.form).domain) :
    ⟪P.inclusion u,
        ContinuousLinearMap.closedFormOperator P.inclusion P.injective P.denseRange P.form x⟫_𝕜 =
      (lam : 𝕜) * ⟪P.inclusion u, (x : H)⟫_𝕜 :=
  (ContinuousLinearMap.isFormalAdjoint_closedFormOperator _ _ _ _
    P.hermitian).inner_apply_eq_mul_inner
    (v := ⟨_, inclusion_mem_domain_closedFormOperator_iff.2
      (formEigenspace_le_operatorDomainV _ hu)⟩)
    ((closedFormOperator_apply_eq_smul_iff _).2 ⟨u, hu, rfl⟩) x

variable {ι : Type*} {b : HilbertBasis ι 𝕜 H} {u : ι → V} {lam : ι → ℝ}
  (hb : ∀ k, P.inclusion (u k) = b k) (heq : ∀ k, u k ∈ P.formEigenspace (lam k))
include hb heq

/-! ### The representative in coordinates -/

/-- **Coordinates of the representative.** If the images `j (u k)` of variational eigenvectors
form a Hilbert basis `b` of `H`, with eigenvalues `λ k`, and `a(w, v) = ⟪f, j v⟫` for every `v`,
then `⟪b k, f⟫ = λ k ⟪b k, j w⟫`. -/
theorem inner_eq_mul_inner_of_forall_form_apply_eq {w : V} {f : H}
    (hf : ∀ v, P.form w v = ⟪f, P.inclusion v⟫_𝕜) (k : ι) :
    ⟪b k, f⟫_𝕜 = (lam k : 𝕜) * ⟪b k, P.inclusion w⟫_𝕜 := by
  rw [← hb]
  exact inner_inclusion_eq_mul_inner_of_forall_form_apply_eq (heq k) hf

/-- **Expansion of the representative.** If the images `j (u k)` of variational eigenvectors form
a Hilbert basis `b` of `H`, with eigenvalues `λ k`, and `a(w, v) = ⟪f, j v⟫` for every `v`, then
`f = ∑ λ k ⟪b k, j w⟫ b k`. -/
theorem hasSum_of_forall_form_apply_eq {w : V} {f : H}
    (hf : ∀ v, P.form w v = ⟪f, P.inclusion v⟫_𝕜) :
    HasSum (fun k ↦ ((lam k : 𝕜) * ⟪b k, P.inclusion w⟫_𝕜) • b k) f := by
  simpa only [b.repr_apply_apply, inner_eq_mul_inner_of_forall_form_apply_eq hb heq hf] using
    b.hasSum_repr f

/-- **Parseval's identity for the representative.** If the images `j (u k)` of variational
eigenvectors form a Hilbert basis `b` of `H`, with eigenvalues `λ k`, and `a(w, v) = ⟪f, j v⟫` for
every `v`, then `‖f‖² = ∑ λ k² |⟪b k, j w⟫|²`. -/
theorem hasSum_norm_sq_of_forall_form_apply_eq {w : V} {f : H}
    (hf : ∀ v, P.form w v = ⟪f, P.inclusion v⟫_𝕜) :
    HasSum (fun k ↦ lam k ^ 2 * ‖⟪b k, P.inclusion w⟫_𝕜‖ ^ 2) (‖f‖ ^ 2) := by
  simpa only [inner_eq_mul_inner_of_forall_form_apply_eq hb heq hf, norm_mul, norm_ofReal,
    mul_pow, sq_abs] using b.hasSum_norm_inner_sq f

/-! ### The represented operator is diagonal -/

/-- The basis vector `b k = j (u k)` lies in the domain of the represented operator, which sends it
to `λ k • b k`. -/
private theorem exists_closedFormOperator_apply_eq_smul (k : ι) :
    ∃ hk : b k ∈ (ContinuousLinearMap.closedFormOperator P.inclusion P.injective P.denseRange
        P.form).domain,
      ContinuousLinearMap.closedFormOperator P.inclusion P.injective P.denseRange P.form
        ⟨b k, hk⟩ = (lam k : 𝕜) • b k := by
  have hk := inclusion_mem_domain_closedFormOperator_iff.2
    (formEigenspace_le_operatorDomainV (lam k) (heq k))
  rw [hb] at hk
  exact ⟨hk, (closedFormOperator_apply_eq_smul_iff ⟨b k, hk⟩).2 ⟨u k, heq k, hb k⟩⟩

/-- The eigenvalues `λ k` different from a given `z : 𝕜` stay at a positive distance from it, since
only finitely many of them lie below any bound. -/
private theorem exists_pos_le_norm_sub (z : 𝕜) :
    ∃ δ > 0, ∀ k, (lam k : 𝕜) ≠ z → δ ≤ ‖z - lam k‖ := by
  have : Northcott fun k ↦ ‖z - lam k‖ := ⟨fun t ↦
    (finite_setOf_eigenvalue_le (by simpa only [hb] using b.orthonormal) heq (re z + t)).subset
      fun k (hk : ‖z - lam k‖ ≤ t) ↦ by
        have h := (abs_re_le_norm (z - lam k)).trans hk
        rw [map_sub, ofReal_re] at h
        exact (by linarith [neg_abs_le (re z - lam k)] : lam k ≤ re z + t)⟩
  rcases {k | (lam k : 𝕜) ≠ z}.eq_empty_or_nonempty with h | h
  · exact ⟨1, one_pos, fun k hk ↦ (Set.eq_empty_iff_forall_notMem.1 h k hk).elim⟩
  · obtain ⟨k₀, hk₀, hmin⟩ := Northcott.exists_min_image (fun k ↦ ‖z - lam k‖) _ h
    exact ⟨_, norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm hk₀)), hmin⟩

variable [CompleteSpace V]

/-- **The represented operator is diagonal in an eigenbasis.** If `V` is complete and the images
`j (u k)` of variational eigenvectors form a Hilbert basis `b` of `H`, with eigenvalues `λ k`, then
the operator represented by the pair is the diagonal operator `b.diagonalPMap λ`, which multiplies
the `k`-th coordinate `⟪b k, x⟫` by `λ k`. -/
theorem closedFormOperator_eq_diagonalPMap :
    ContinuousLinearMap.closedFormOperator P.inclusion P.injective P.denseRange P.form =
      b.diagonalPMap fun k ↦ (lam k : 𝕜) := by
  obtain ⟨α, hunit⟩ := P.exists_isUnit_continuousLinearMapOfBilin_shiftedForm
  exact (ContinuousLinearMap.isFormalAdjoint_closedFormOperator _ _ _ _ P.hermitian).eq_diagonalPMap
    (ContinuousLinearMap.isClosed_closedFormOperator _ _ _ _ hunit)
    (exists_closedFormOperator_apply_eq_smul hb heq)

/-- **The operator domain in coordinates.** If `V` is complete and the images `j (u k)` of
variational eigenvectors form a Hilbert basis `b` of `H`, with eigenvalues `λ k`, then `x : H` lies
in the domain of the represented operator exactly when `∑ λ k² |⟪b k, x⟫|²` is finite. -/
theorem mem_domain_closedFormOperator_iff_summable {x : H} :
    x ∈ (ContinuousLinearMap.closedFormOperator P.inclusion P.injective P.denseRange
        P.form).domain ↔
      Summable fun k ↦ lam k ^ 2 * ‖⟪b k, x⟫_𝕜‖ ^ 2 := by
  simp only [closedFormOperator_eq_diagonalPMap hb heq, HilbertBasis.mem_diagonalPMap_domain_iff,
    norm_mul, norm_ofReal, mul_pow, sq_abs]

/-- **The domain expansion.** If `V` is complete and the images `j (u k)` of variational
eigenvectors form a Hilbert basis `b` of `H`, with eigenvalues `λ k`, then `w : V` lies in the
form-domain part of the operator domain, `a(w, ·) = ⟪f, j ·⟫` for some `f : H`, exactly when
`∑ λ k² |⟪b k, j w⟫|²` is finite. The representative is then `f = ∑ λ k ⟪b k, j w⟫ b k`
(`TauCeti.CompactFormPair.hasSum_of_forall_form_apply_eq`). -/
theorem mem_operatorDomainV_iff_summable {w : V} :
    w ∈ P.operatorDomainV ↔ Summable fun k ↦ lam k ^ 2 * ‖⟪b k, P.inclusion w⟫_𝕜‖ ^ 2 := by
  rw [← inclusion_mem_domain_closedFormOperator_iff,
    mem_domain_closedFormOperator_iff_summable hb heq]

/-! ### The spectrum -/

/-- **The resolvent set of the represented operator.** If `V` is complete and the images `j (u k)`
of variational eigenvectors form a Hilbert basis `b` of `H`, with eigenvalues `λ k`, then
`z - A` has a bounded inverse exactly when `z` is none of the `λ k`. -/
theorem mem_resolventSet_closedFormOperator_iff {z : 𝕜} :
    z ∈ (ContinuousLinearMap.closedFormOperator P.inclusion P.injective P.denseRange
      P.form).resolventSet ↔ ∀ k, z ≠ lam k := by
  rw [closedFormOperator_eq_diagonalPMap hb heq, HilbertBasis.mem_resolventSet_diagonalPMap_iff]
  refine ⟨fun ⟨δ, hδ, hz⟩ k hk ↦ ?_, fun hz ↦ ?_⟩
  · simpa [hk, hδ.not_ge] using hz k
  · obtain ⟨δ, hδ, hgap⟩ := exists_pos_le_norm_sub hb heq z
    exact ⟨δ, hδ, fun k ↦ hgap k (hz k).symm⟩

/-- **The spectrum of the represented operator.** If `V` is complete and the images `j (u k)` of
variational eigenvectors form a Hilbert basis `b` of `H`, with eigenvalues `λ k`, then the spectrum
of the operator represented by the pair is the set of the `λ k`. -/
theorem spectrum_closedFormOperator :
    (ContinuousLinearMap.closedFormOperator P.inclusion P.injective P.denseRange
      P.form).spectrum = Set.range fun k ↦ (lam k : 𝕜) := by
  ext z
  simp [LinearPMap.mem_spectrum_iff, mem_resolventSet_closedFormOperator_iff hb heq, eq_comm]

/-- **The resolvent in coordinates.** If `V` is complete and the images `j (u k)` of variational
eigenvectors form a Hilbert basis `b` of `H`, with eigenvalues `λ k`, then at every `z` that is none
of the `λ k` the resolvent `(z - A)⁻¹` multiplies the `k`-th coordinate by `(z - λ k)⁻¹`. -/
theorem inner_resolvent_closedFormOperator {z : 𝕜} (hz : ∀ k, z ≠ lam k) (x : H) (k : ι) :
    ⟪b k, (ContinuousLinearMap.closedFormOperator P.inclusion P.injective P.denseRange
        P.form).resolvent z x⟫_𝕜 = (z - lam k)⁻¹ * ⟪b k, x⟫_𝕜 := by
  have hz' := (mem_resolventSet_closedFormOperator_iff hb heq).2 hz
  rw [closedFormOperator_eq_diagonalPMap hb heq] at hz' ⊢
  exact b.inner_resolvent_diagonalPMap _ hz' x k

/-! ### The weak equation at a real spectral parameter -/

/-- **Solvability of the weak equation.** If `V` is complete and the images `j (u k)` of
variational eigenvectors form a Hilbert basis `b` of `H`, with eigenvalues `λ k`, then for every
real `μ` and every `g : H` the weak equation `a(w, v) - μ ⟪j w, j v⟫ = ⟪g, j v⟫` for all `v` has a
solution `w : V` exactly when `g` is orthogonal to every `b k` with `λ k = μ`. In particular it is
solvable for every `g` when `μ` is none of the `λ k`. -/
theorem exists_forall_form_apply_sub_eq_iff (μ : ℝ) (g : H) :
    (∃ w : V, ∀ v, P.form w v - μ * ⟪P.inclusion w, P.inclusion v⟫_𝕜 = ⟪g, P.inclusion v⟫_𝕜) ↔
      ∀ k, lam k = μ → ⟪b k, g⟫_𝕜 = 0 := by
  constructor
  · -- Testing the equation against an eigenvector `u k` with `λ k = μ` gives `⟪g, b k⟫ = 0`.
    rintro ⟨w, hw⟩ k hk
    have h := inner_eq_mul_inner_of_forall_form_apply_eq hb heq (w := w)
      (f := g + (μ : 𝕜) • P.inclusion w) (fun v ↦ by
        rw [inner_add_left, inner_smul_left, conj_ofReal, ← hw, sub_add_cancel]) k
    rw [inner_add_right, inner_smul_right, hk] at h
    exact add_eq_right.1 h
  · -- Divide the coordinates of `g` by `λ k - μ` off the eigenvalue `μ`: this gives `x` with
    -- `(x, g + μ x)` on the graph of the represented operator.
    intro hg
    classical
    obtain ⟨δ, hδ, hgap⟩ := exists_pos_le_norm_sub hb heq (μ : 𝕜)
    set m : ι → 𝕜 := fun k ↦ if lam k = μ then 0 else ((lam k - μ : ℝ) : 𝕜)⁻¹
    have hm (k : ι) : ‖m k‖ ≤ δ⁻¹ := by
      by_cases hk : lam k = μ
      · simp [m, hk, hδ.le]
      · have h := hgap k (ofReal_injective.ne hk)
        rw [← ofReal_sub, norm_ofReal, abs_sub_comm] at h
        simp only [m, hk, ↓reduceIte, norm_inv, norm_ofReal]
        exact inv_anti₀ hδ h
    have hgm : g ∈ (b.diagonalPMap m).domain := by
      rw [b.diagonalPMap_domain_eq_top m hm]
      exact Submodule.mem_top
    set x := b.diagonalPMap m ⟨g, hgm⟩
    have hgraph : (x, g + (μ : 𝕜) • x) ∈ (ContinuousLinearMap.closedFormOperator P.inclusion
        P.injective P.denseRange P.form).graph := by
      rw [closedFormOperator_eq_diagonalPMap hb heq, b.mem_graph_diagonalPMap_iff]
      intro k
      rw [inner_add_right, inner_smul_right, b.inner_diagonalPMap_apply]
      by_cases hk : lam k = μ
      · simp [m, hk, hg k hk]
      · have hne : ((lam k - μ : ℝ) : 𝕜) ≠ 0 := ofReal_ne_zero.2 (sub_ne_zero.2 hk)
        simp only [m, hk, ↓reduceIte]
        field_simp
        push_cast
        ring
    obtain ⟨w, hw, hf⟩ := (ContinuousLinearMap.mem_graph_closedFormOperator_iff _ _ _ _).1 hgraph
    refine ⟨w, fun v ↦ ?_⟩
    rw [hf, hw, inner_add_left, inner_smul_left, conj_ofReal, add_sub_cancel_right]

end CompactFormPair

end TauCeti
