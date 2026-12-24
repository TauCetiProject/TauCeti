/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.LinearPMap.Spectral.Cutoff
public import TauCeti.LinearAlgebra.LinearPMap.PointSpectralSubspace
import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Dimension
import TauCeti.Analysis.InnerProductSpace.LinearPMap.SelfAdjoint

/-!
# Counting eigenvalues by the min-max principle

Let `A` be a symmetric partial linear map on an inner product space with a Hilbert basis `b` of
eigenvectors, `A (b k) = λ k • b k` with `λ k` real, as for a self-adjoint operator with compact
resolvent. This file counts the eigenvalues of `A` below a level `c`, with multiplicity, by the
quadratic form of `A`: when only finitely many `λ k` are at most `c`, the largest dimension of a
subspace of the domain on which `re ⟪A u, u⟫ ≤ c ‖u‖²` is the number of basis vectors with
`λ k ≤ c`, which is the dimension of the point-spectral subspace
`A.pointSpectralSubspace (Set.Iic c)` spanned by the eigenvectors with eigenvalue at most `c`. This
is the min-max principle in the form used to count eigenvalues through test subspaces, as in
Witten's analytic proof of the Morse inequalities.

* **Coordinates of eigenvectors.** An eigenvector of `A` with eigenvalue `μ` is orthogonal to the
  basis vectors `b k` with `λ k ≠ μ`
  (`LinearPMap.IsFormalAdjoint.inner_eq_zero_of_mem_graph_of_hilbertBasis`), so every vector of the
  point-spectral subspace selected by `Ω` is orthogonal to the `b k` with `λ k ∉ Ω`.
* **Point-spectral subspaces.** The point-spectral subspace selected by `Ω` contains the `b k` with
  `λ k ∈ Ω` (`LinearPMap.mem_pointSpectralSubspace_of_hilbertBasis`). When only finitely many
  `λ k` lie in `Ω`, it is the span of these `b k`
  (`LinearPMap.IsFormalAdjoint.pointSpectralSubspace_eq_span_image_of_hilbertBasis`). In every case
  its dimension is the number of `k` with `λ k ∈ Ω`, both sides being `0` when there are infinitely
  many (`LinearPMap.IsFormalAdjoint.finrank_pointSpectralSubspace_of_hilbertBasis`).
* **The quadratic form below `c`.** On the point-spectral subspace selected by `Set.Iic c`, the
  quadratic form satisfies `re ⟪A u, u⟫ ≤ c ‖u‖²`
  (`IsFormalAdjoint.re_inner_le_of_mem_pointSpectralSubspace_Iic_of_hilbertBasis`), and every
  subspace of the domain on which `re ⟪A u, u⟫ ≤ c ‖u‖²` has dimension at most the number of `k`
  with `λ k ≤ c`, if that number is finite
  (`LinearPMap.IsFormalAdjoint.rank_le_ncard_of_hilbertBasis`). Indeed a vector `u` of such a
  subspace orthogonal to all `b k` with `λ k ≤ c` has
  `0 ≤ ∑ (λ k - c) ‖⟪b k, u⟫‖² = re ⟪A u, u⟫ - c ‖u‖² ≤ 0` with every term nonnegative, so all its
  coordinates vanish (`LinearPMap.IsFormalAdjoint.eq_zero_of_re_inner_le_of_hilbertBasis`).
* **Squeezing.** If the eigenvectors with eigenvalue at most `ε` span a space of dimension at least
  `N` and those with eigenvalue at most `Λ ≥ ε` one of dimension at most `N`, then there are exactly
  `N` eigenvalues at most `ε` and none in `(ε, Λ]`
  (`IsFormalAdjoint.finrank_pointSpectralSubspace_Iic_eq_and_Ioc_eq_bot_of_hilbertBasis`).
* **Distance below a gap.** If moreover the eigenvalues are nonnegative and none lies in
  `(ε, Λ]`, then a vector `u` of the domain and its orthogonal projection `Π u` onto the
  point-spectral subspace selected by `Set.Iic ε` satisfy `Λ ‖u - Π u‖² ≤ re ⟪A u, u⟫`, so for
  `Λ > 0` the vector `u` is within `(re ⟪A u, u⟫ / Λ) ^ (1 / 2)` of `Π u`
  (`IsFormalAdjoint.mul_norm_sub_starProjection_sq_le_re_inner_of_hilbertBasis`). Applied to a
  quasimode, whose quadratic form is small, this places it near the eigenvectors below the gap.

## References

* M. Reed and B. Simon, *Methods of Modern Mathematical Physics IV: Analysis of Operators*,
  §XIII.1 (the min-max principle).
* H. L. Cycon, R. G. Froese, W. Kirsch and B. Simon, *Schrödinger Operators*, Springer, 1987,
  Chapter 11 (counting eigenvalues of the Witten Laplacian through test subspaces).
-/

public section

open Module RCLike
open scoped InnerProductSpace

namespace LinearPMap

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  {A : E →ₗ.[𝕜] E} {κ : Type*} (b : HilbertBasis κ 𝕜 E) {lam : κ → ℝ}

/-! ### Coordinates of eigenvectors -/

/-- Let `A` be symmetric with a Hilbert basis `b` of eigenvectors, `A (b k) = λ k • b k` with
`λ k` real. An eigenvector `x` of `A` with eigenvalue `μ` is orthogonal to every `b k` with
`λ k ≠ μ`. -/
theorem IsFormalAdjoint.inner_eq_zero_of_mem_graph_of_hilbertBasis (hA : A.IsFormalAdjoint A)
    (hb : ∀ k, ∃ hk : b k ∈ A.domain, A ⟨b k, hk⟩ = (lam k : 𝕜) • b k) {μ : ℝ} {x : E}
    (hx : (x, (μ : 𝕜) • x) ∈ A.graph) {k : κ} (hk : lam k ≠ μ) : ⟪b k, x⟫_𝕜 = 0 := by
  obtain ⟨hk', hAk⟩ := hb k
  have hxd := mem_domain_of_mem_graph hx
  exact hA.inner_eq_zero_of_apply_eq_smul (x := ⟨b k, hk'⟩) (y := ⟨x, hxd⟩) hAk
    ((image_iff hxd).2 hx).symm (by exact_mod_cast hk)

/-- Let `A` be symmetric with a Hilbert basis `b` of eigenvectors, `A (b k) = λ k • b k` with
`λ k` real. Every vector of the point-spectral subspace of `A` selected by `Ω` is orthogonal to the
basis vectors `b k` with `λ k ∉ Ω`. -/
theorem IsFormalAdjoint.inner_eq_zero_of_mem_pointSpectralSubspace_of_hilbertBasis
    (hA : A.IsFormalAdjoint A)
    (hb : ∀ k, ∃ hk : b k ∈ A.domain, A ⟨b k, hk⟩ = (lam k : 𝕜) • b k) {Ω : Set ℝ} {x : E}
    (hx : x ∈ A.pointSpectralSubspace Ω) {k : κ} (hk : lam k ∉ Ω) : ⟪b k, x⟫_𝕜 = 0 := by
  have hle : A.pointSpectralSubspace Ω ≤ LinearMap.ker (innerₛₗ 𝕜 (b k)) :=
    pointSpectralSubspace_le_iff.2 fun μ hμ y hy ↦
      hA.inner_eq_zero_of_mem_graph_of_hilbertBasis b hb hy fun h ↦ hk (h ▸ hμ)
  exact hle hx

/-! ### Point-spectral subspaces -/

/-- Let `b` be a Hilbert basis of eigenvectors of `A`, `A (b k) = λ k • b k` with `λ k` real. If
`λ k ∈ Ω`, then `b k` lies in the point-spectral subspace of `A` selected by `Ω`. -/
theorem mem_pointSpectralSubspace_of_hilbertBasis
    (hb : ∀ k, ∃ hk : b k ∈ A.domain, A ⟨b k, hk⟩ = (lam k : 𝕜) • b k) {Ω : Set ℝ} {k : κ}
    (hk : lam k ∈ Ω) : b k ∈ A.pointSpectralSubspace Ω := by
  obtain ⟨hk', hAk⟩ := hb k
  exact mem_pointSpectralSubspace_of_mem_graph hk (hAk ▸ A.mem_graph ⟨b k, hk'⟩)

/-- Let `A` be symmetric with a Hilbert basis `b` of eigenvectors, `A (b k) = λ k • b k` with
`λ k` real. If only finitely many `λ k` lie in `Ω`, the point-spectral subspace of `A` selected by
`Ω` is the span of the basis vectors `b k` with `λ k ∈ Ω`. -/
theorem IsFormalAdjoint.pointSpectralSubspace_eq_span_image_of_hilbertBasis
    (hA : A.IsFormalAdjoint A)
    (hb : ∀ k, ∃ hk : b k ∈ A.domain, A ⟨b k, hk⟩ = (lam k : 𝕜) • b k) {Ω : Set ℝ}
    (hΩ : {k | lam k ∈ Ω}.Finite) :
    A.pointSpectralSubspace Ω = Submodule.span 𝕜 (b '' {k | lam k ∈ Ω}) := by
  refine le_antisymm (fun x hx ↦ (b.mem_span_image_iff hΩ).2 fun k hk ↦
    hA.inner_eq_zero_of_mem_pointSpectralSubspace_of_hilbertBasis b hb hx hk)
    (Submodule.span_le.2 ?_)
  rintro _ ⟨k, hk, rfl⟩
  exact mem_pointSpectralSubspace_of_hilbertBasis b hb hk

/-- **Multiplicities in an eigenbasis.** Let `A` be symmetric with a Hilbert basis `b` of
eigenvectors, `A (b k) = λ k • b k` with `λ k` real. The point-spectral subspace of `A` selected by
`Ω` has dimension the number of `k` with `λ k ∈ Ω`. When there are infinitely many, it is
infinite-dimensional and both sides are `0`. -/
theorem IsFormalAdjoint.finrank_pointSpectralSubspace_of_hilbertBasis (hA : A.IsFormalAdjoint A)
    (hb : ∀ k, ∃ hk : b k ∈ A.domain, A ⟨b k, hk⟩ = (lam k : 𝕜) • b k) (Ω : Set ℝ) :
    finrank 𝕜 (A.pointSpectralSubspace Ω) = {k | lam k ∈ Ω}.ncard := by
  by_cases hΩ : {k | lam k ∈ Ω}.Finite
  · rw [hA.pointSpectralSubspace_eq_span_image_of_hilbertBasis b hb hΩ, b.finrank_span_image]
  rw [Set.Infinite.ncard hΩ, b.finrank_eq_zero_of_image_subset hΩ]
  rintro _ ⟨k, hk, rfl⟩
  exact mem_pointSpectralSubspace_of_hilbertBasis b hb hk

/-! ### The quadratic form below a level -/

/-- **The quadratic form on the point-spectral subspace below `c`.** Let `A` be symmetric with a
Hilbert basis `b` of eigenvectors, `A (b k) = λ k • b k` with `λ k` real. Every `u` in the
point-spectral subspace of `A` selected by `Set.Iic c`, spanned by the eigenvectors with eigenvalue
at most `c`, satisfies `re ⟪A u, u⟫ ≤ c ‖u‖²`. -/
theorem IsFormalAdjoint.re_inner_le_of_mem_pointSpectralSubspace_Iic_of_hilbertBasis
    (hA : A.IsFormalAdjoint A)
    (hb : ∀ k, ∃ hk : b k ∈ A.domain, A ⟨b k, hk⟩ = (lam k : 𝕜) • b k) {c : ℝ} (u : A.domain)
    (hu : (u : E) ∈ A.pointSpectralSubspace (Set.Iic c)) :
    re ⟪A u, (u : E)⟫_𝕜 ≤ c * ‖(u : E)‖ ^ 2 := by
  refine hasSum_le (fun k ↦ ?_) (hA.hasSum_re_inner_of_hilbertBasis b hb u)
    ((b.hasSum_norm_inner_sq u).mul_left c)
  rcases le_or_gt (lam k) c with hk | hk
  · exact mul_le_mul_of_nonneg_right hk (sq_nonneg _)
  · simp [hA.inner_eq_zero_of_mem_pointSpectralSubspace_of_hilbertBasis b hb hu
      (Set.notMem_Iic.2 hk)]

/-- Let `A` be symmetric with a Hilbert basis `b` of eigenvectors, `A (b k) = λ k • b k` with
`λ k` real. If `u` in the domain is orthogonal to every `b k` with `λ k ≤ c` and
`re ⟪A u, u⟫ ≤ c ‖u‖²`, then `u = 0`. -/
theorem IsFormalAdjoint.eq_zero_of_re_inner_le_of_hilbertBasis (hA : A.IsFormalAdjoint A)
    (hb : ∀ k, ∃ hk : b k ∈ A.domain, A ⟨b k, hk⟩ = (lam k : 𝕜) • b k) {c : ℝ} (u : A.domain)
    (hu : ∀ k, lam k ≤ c → ⟪b k, (u : E)⟫_𝕜 = 0) (hc : re ⟪A u, (u : E)⟫_𝕜 ≤ c * ‖(u : E)‖ ^ 2) :
    (u : E) = 0 := by
  -- The terms `(λ k - c) ‖⟪b k, u⟫‖²` are nonnegative and sum to `re ⟪A u, u⟫ - c ‖u‖² ≤ 0`.
  have hsum := (hA.hasSum_re_inner_of_hilbertBasis b hb u).sub
    ((b.hasSum_norm_inner_sq u).mul_left c)
  have hnonneg (k : κ) : 0 ≤ lam k * ‖⟪b k, (u : E)⟫_𝕜‖ ^ 2 - c * ‖⟪b k, (u : E)⟫_𝕜‖ ^ 2 := by
    rcases le_or_gt (lam k) c with hk | hk
    · simp [hu k hk]
    · nlinarith [sq_nonneg ‖⟪b k, (u : E)⟫_𝕜‖]
  refine b.eq_zero_of_forall_inner_eq_zero fun k ↦ inner_eq_zero_symm.1 ?_
  rcases le_or_gt (lam k) c with hk | hk
  · exact hu k hk
  -- A nonnegative term is at most the sum, which is nonpositive.
  have hk' := (le_hasSum hsum k fun j _ ↦ hnonneg j).trans (sub_nonpos.2 hc)
  have h0 : ‖⟪b k, (u : E)⟫_𝕜‖ ^ 2 = 0 := by
    nlinarith [sq_nonneg ‖⟪b k, (u : E)⟫_𝕜‖, sub_pos.2 hk]
  simpa using h0

/-- **The min-max bound.** Let `A` be symmetric with a Hilbert basis `b` of eigenvectors,
`A (b k) = λ k • b k` with `λ k` real, and suppose only finitely many `λ k` are at most `c`. Every
subspace `W` of the domain of `A` on which `re ⟪A u, u⟫ ≤ c ‖u‖²` has dimension at most the number
of `k` with `λ k ≤ c`, the dimension of the point-spectral subspace selected by `Set.Iic c`
(`LinearPMap.IsFormalAdjoint.finrank_pointSpectralSubspace_of_hilbertBasis`), on which this bound
holds (`IsFormalAdjoint.re_inner_le_of_mem_pointSpectralSubspace_Iic_of_hilbertBasis`). -/
theorem IsFormalAdjoint.rank_le_ncard_of_hilbertBasis (hA : A.IsFormalAdjoint A)
    (hb : ∀ k, ∃ hk : b k ∈ A.domain, A ⟨b k, hk⟩ = (lam k : 𝕜) • b k) {c : ℝ}
    (hfin : {k | lam k ≤ c}.Finite) {W : Submodule 𝕜 E} (hW : W ≤ A.domain)
    (hWc : ∀ u (hu : u ∈ W), re ⟪A ⟨u, hW hu⟩, u⟫_𝕜 ≤ c * ‖u‖ ^ 2) :
    Module.rank 𝕜 W ≤ {k | lam k ≤ c}.ncard := by
  have := hfin.fintype
  -- The coordinates along the `b k` with `λ k ≤ c` determine a vector of `W`.
  let φ : W →ₗ[𝕜] {k | lam k ≤ c} → 𝕜 :=
    LinearMap.pi fun k ↦ (innerₛₗ 𝕜 (b k)).comp W.subtype
  have hφ : Function.Injective φ := by
    refine (injective_iff_map_eq_zero φ).2 fun u hu ↦ Subtype.ext ?_
    refine hA.eq_zero_of_re_inner_le_of_hilbertBasis b hb ⟨u, hW u.property⟩ (fun k hk ↦ ?_)
      (hWc u u.property)
    simpa [φ] using congr_fun hu ⟨k, hk⟩
  have : FiniteDimensional 𝕜 W := Module.Finite.of_injective φ hφ
  rw [← finrank_eq_rank, Set.ncard_eq_toFinset_card', Set.toFinset_card]
  exact_mod_cast (LinearMap.finrank_le_finrank_of_injective hφ).trans_eq (by simp)

/-- **Squeezing the eigenvalue count.** Let `A` be symmetric with a Hilbert basis `b` of
eigenvectors, `A (b k) = λ k • b k` with `λ k` real, let `ε ≤ Λ`, and suppose only finitely many
`λ k` are at most `Λ`. If the eigenvectors with eigenvalue at most `ε` span a space of dimension at
least `N` and those with eigenvalue at most `Λ` one of dimension at most `N`, then the former has
dimension exactly `N` and `A` has no eigenvalue in `(ε, Λ]`. -/
theorem IsFormalAdjoint.finrank_pointSpectralSubspace_Iic_eq_and_Ioc_eq_bot_of_hilbertBasis
    (hA : A.IsFormalAdjoint A)
    (hb : ∀ k, ∃ hk : b k ∈ A.domain, A ⟨b k, hk⟩ = (lam k : 𝕜) • b k) {ε Λ : ℝ} (hεΛ : ε ≤ Λ)
    (hfin : {k | lam k ≤ Λ}.Finite) {N : ℕ}
    (hε : N ≤ finrank 𝕜 (A.pointSpectralSubspace (Set.Iic ε)))
    (hΛ : finrank 𝕜 (A.pointSpectralSubspace (Set.Iic Λ)) ≤ N) :
    finrank 𝕜 (A.pointSpectralSubspace (Set.Iic ε)) = N ∧
      A.pointSpectralSubspace (Set.Ioc ε Λ) = ⊥ := by
  simp only [hA.finrank_pointSpectralSubspace_of_hilbertBasis b hb, Set.mem_Iic] at hε hΛ ⊢
  -- The eigenvalues at most `Λ` are exactly the `N` eigenvalues at most `ε`.
  have hsub : {k | lam k ≤ ε} ⊆ {k | lam k ≤ Λ} := fun k hk ↦ le_trans hk hεΛ
  have hle := Set.ncard_le_ncard hsub hfin
  have heq := Set.eq_of_subset_of_ncard_le hsub (by omega) hfin
  refine ⟨by omega, ?_⟩
  have hempty : {k | lam k ∈ Set.Ioc ε Λ} = ∅ :=
    Set.eq_empty_iff_forall_notMem.2 fun k hk ↦ by
      have hk' : k ∈ {k | lam k ≤ Λ} := hk.2
      rw [← heq] at hk'
      exact not_le.2 hk.1 hk'
  rw [hA.pointSpectralSubspace_eq_span_image_of_hilbertBasis b hb (hempty ▸ Set.finite_empty),
    hempty, Set.image_empty, Submodule.span_empty]

/-! ### Distance to the point-spectral subspace below a gap -/

/-- **Distance to the eigenvectors below a spectral gap.** Let `A` be symmetric with a Hilbert
basis `b` of eigenvectors, `A (b k) = λ k • b k` with `λ k ≥ 0`, and suppose that `A` has no
eigenvalue in `(ε, Λ]`. Let `Π` be the orthogonal projection onto the point-spectral subspace
selected by `Set.Iic ε`, spanned by the eigenvectors with eigenvalue at most `ε`. Then every `u`
in the domain satisfies `Λ ‖u - Π u‖² ≤ re ⟪A u, u⟫`: a vector whose quadratic form is small
compared with `Λ ‖u‖²` is close to these eigenvectors. -/
theorem IsFormalAdjoint.mul_norm_sub_starProjection_sq_le_re_inner_of_hilbertBasis
    (hA : A.IsFormalAdjoint A)
    (hb : ∀ k, ∃ hk : b k ∈ A.domain, A ⟨b k, hk⟩ = (lam k : 𝕜) • b k) (hlam : ∀ k, 0 ≤ lam k)
    {ε Λ : ℝ} (hgap : A.pointSpectralSubspace (Set.Ioc ε Λ) = ⊥)
    [(A.pointSpectralSubspace (Set.Iic ε)).HasOrthogonalProjection] (u : A.domain) :
    Λ * ‖(u : E) - (A.pointSpectralSubspace (Set.Iic ε)).starProjection u‖ ^ 2 ≤
      re ⟪A u, (u : E)⟫_𝕜 := by
  set V := A.pointSpectralSubspace (Set.Iic ε)
  have hw : (u : E) - V.starProjection u ∈ Vᗮ := V.sub_starProjection_mem_orthogonal u
  -- Compare the Parseval sums of `Λ ‖u - Π u‖²` and `re ⟪A u, u⟫` coordinate by coordinate.
  refine hasSum_le (fun k ↦ ?_) ((b.hasSum_norm_inner_sq _).mul_left Λ)
    (hA.hasSum_re_inner_of_hilbertBasis b hb u)
  rcases le_or_gt (lam k) ε with hk | hk
  · -- Below `ε`, `b k` lies in `V` and `u - Π u` is orthogonal to it.
    rw [V.inner_right_of_mem_orthogonal (mem_pointSpectralSubspace_of_hilbertBasis b hb hk) hw]
    simpa using mul_nonneg (hlam k) (sq_nonneg ‖⟪b k, (u : E)⟫_𝕜‖)
  -- Above `ε`, `b k` is orthogonal to `V`, and the gap puts `λ k` above `Λ`.
  have hΛ : Λ ≤ lam k := by
    by_contra! h
    have hmem := mem_pointSpectralSubspace_of_hilbertBasis b hb (Ω := Set.Ioc ε Λ) ⟨hk, h.le⟩
    rw [hgap, Submodule.mem_bot] at hmem
    exact b.orthonormal.ne_zero k hmem
  rw [inner_sub_right, hA.inner_eq_zero_of_mem_pointSpectralSubspace_of_hilbertBasis b hb
    (V.starProjection_apply_mem u) (Set.notMem_Iic.2 hk), sub_zero]
  exact mul_le_mul_of_nonneg_right hΛ (sq_nonneg _)

end LinearPMap
