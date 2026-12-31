/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.CompactResolvent
public import TauCeti.LinearAlgebra.LinearPMap.Restrict
import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Dimension
import TauCeti.Analysis.InnerProductSpace.LinearPMap.Spectral.Cutoff
import TauCeti.Analysis.InnerProductSpace.Spectrum

/-!
# Orthonormal eigenbases of self-adjoint operators with compact resolvent

A self-adjoint operator `D` with compact resolvent on a complex Hilbert space `H` has a complete
orthonormal basis of eigenvectors, each in the domain of `D` and with a real eigenvalue. This is
the basis in which the functional calculus of such operators, and in particular of the Dirac
operator of a spectral triple, is written. Because the eigenvalues satisfy the Northcott property,
the index type is countable and `H` is automatically separable
(`IsSelfAdjoint.separableSpace_of_hasCompactResolvent`).

The eigenbasis of a self-adjoint operator `A` with compact resolvent, over `ℝ` or `ℂ`, comes from a
single resolvent. The spectrum of `A` is countable, so there is a real point `z` in the resolvent
set, and the resolvent `R(z)` is a compact self-adjoint injective operator. So it has a Hilbert
basis of eigenvectors with nonzero eigenvalues `ν`
(`ContinuousLinearMap.exists_hilbertBasis_forall_hasEigenvector_ne_zero`), and `R(z) x = ν x` says
exactly that `x` lies in the domain of `A` with `A x = (z - ν⁻¹) x`. This basis is indexed by a set
of vectors. The range of `R(z)` is separable, because `R(z)` is compact, and it is the dense domain
of `A`, so the set is countable; the complex version uses this to index the basis by a type in
`Type`.

A symmetric partial linear map over `ℝ` or `ℂ`, not assumed to have a resolvent, is diagonalized on
finite-dimensional pieces instead: subspaces of its domain which it preserves and which are mutually
orthogonal and span a dense subspace. On each of them it restricts to a symmetric operator on a
finite-dimensional inner product space, so it has an orthonormal eigenbasis with real eigenvalues
(`LinearMap.IsSymmetric.eigenvectorBasis`). Collecting these bases gives an orthonormal family with
dense span, hence a Hilbert basis. This assembly follows the bounded compact symmetric case,
`ContinuousLinearMap.exists_hilbertBasis_forall_hasEigenvector_of_dense_eigenspaces` in
`TauCeti.Analysis.InnerProductSpace.Spectrum`.

## Main results

* `LinearPMap.IsFormalAdjoint.exists_hilbertBasis_forall_apply_eq_smul_of_orthogonalFamily`: a
  symmetric partial linear map which preserves each member of a densely spanning orthogonal family
  of finite-dimensional subspaces of its domain has a Hilbert basis of eigenvectors with real
  eigenvalues.
* `IsSelfAdjoint.exists_hilbertBasis_forall_apply_eq_smul_of_hasCompactResolvent`: a self-adjoint
  operator with compact resolvent has a Hilbert basis of eigenvectors with real eigenvalues.
* `IsSelfAdjoint.exists_hilbertBasis_set_forall_apply_eq_smul_of_hasCompactResolvent`: the same
  over `ℝ` or `ℂ`, with a basis indexed by a set of vectors.
* `IsSelfAdjoint.separableSpace_of_hasCompactResolvent`: a complex Hilbert space admitting a
  self-adjoint operator with compact resolvent is separable.
* `LinearPMap.HasCompactResolvent.countable_of_eigenbasis`: countability of the eigenbasis index
  type.

## References

* M. Reed and B. Simon, *Methods of Modern Mathematical Physics IV: Analysis of Operators*,
  §XIII.14.
* A. Connes, *Noncommutative Geometry*, Chapter IV, §2.
-/

public section

open Module End Submodule

universe u

namespace LinearPMap

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]

/-- **Diagonalization on invariant finite-dimensional pieces.** Let `A` be a symmetric partial
linear map and `V` a family of mutually orthogonal finite-dimensional subspaces of the domain of
`A` whose span is dense. If `A` maps each `V i` into itself, then the Hilbert space has a Hilbert
basis consisting of eigenvectors of `A` with real eigenvalues. -/
theorem IsFormalAdjoint.exists_hilbertBasis_forall_apply_eq_smul_of_orthogonalFamily
    {A : E →ₗ.[𝕜] E} (hA : A.IsFormalAdjoint A) {ι : Type u} (V : ι → Submodule 𝕜 E)
    [∀ i, FiniteDimensional 𝕜 (V i)]
    (hV : OrthogonalFamily 𝕜 (fun i ↦ V i) fun i ↦ (V i).subtypeₗᵢ)
    (hdom : ∀ i, V i ≤ A.domain) (hinv : ∀ i, A.IsInvariant (V i))
    (hspan : (⨆ i, V i)ᗮ = ⊥) :
    ∃ (κ : Type u) (b : HilbertBasis κ 𝕜 E) (lam : κ → ℝ),
      ∀ k, ∃ hk : b k ∈ A.domain, A ⟨b k, hk⟩ = (lam k : 𝕜) • b k := by
  -- As `V i` lies in the domain of `A`, the restriction of `A` to `V i` is an endomorphism of
  -- `V i`, and it is symmetric.
  let T (i : ι) : V i →ₗ[𝕜] V i :=
    (A.toFun ∘ₗ inclusion (hdom i)).codRestrict (V i) fun x ↦ (hinv i).apply_mem _ x.property
  have hT_apply (i : ι) (x : V i) : (T i x : E) = A ⟨x, hdom i x.property⟩ := rfl
  have hT (i : ι) : (T i).IsSymmetric := fun x y ↦ by
    rw [coe_inner, coe_inner, hT_apply, hT_apply]
    exact hA ⟨x, hdom i x.property⟩ ⟨y, hdom i y.property⟩
  -- Collect orthonormal eigenbases of the restrictions into one orthonormal family in `E`.
  let b (i : ι) : OrthonormalBasis (Fin (finrank 𝕜 (V i))) 𝕜 (V i) :=
    (hT i).eigenvectorBasis rfl
  let v : (Σ i, Fin (finrank 𝕜 (V i))) → E := fun p ↦ (V p.1).subtypeₗᵢ (b p.1 p.2)
  have hv : Orthonormal 𝕜 v := hV.orthonormal_sigma_orthonormal fun i ↦ (b i).orthonormal
  -- Each `V i` lies in the span of the family, so the span is dense.
  have hsp : (span 𝕜 (Set.range v))ᗮ = ⊥ := by
    refine eq_bot_iff.2 ((orthogonal_le (iSup_le fun i y hy ↦ ?_)).trans hspan.le)
    have hy' : ∑ j, (b i).repr ⟨y, hy⟩ j • v ⟨i, j⟩ = y := by
      simpa [v] using congrArg Subtype.val ((b i).sum_repr ⟨y, hy⟩)
    rw [← hy']
    exact sum_mem fun j _ ↦ smul_mem _ _ (subset_span ⟨⟨i, j⟩, rfl⟩)
  -- The family consists of eigenvectors of `A`.
  have hev (p : Σ i, Fin (finrank 𝕜 (V i))) : ∃ hk : v p ∈ A.domain,
      A ⟨v p, hk⟩ = ((hT p.1).eigenvalues rfl p.2 : 𝕜) • v p := by
    refine ⟨hdom p.1 (b p.1 p.2).property, ?_⟩
    have h := congrArg Subtype.val ((hT p.1).apply_eigenvectorBasis rfl p.2)
    rw [hT_apply] at h
    simpa [v, b] using h
  refine ⟨_, HilbertBasis.mkOfOrthogonalEqBot hv hsp, fun p ↦ (hT p.1).eigenvalues rfl p.2, ?_⟩
  rw [HilbertBasis.coe_mkOfOrthogonalEqBot]
  exact hev

/-- **Orthonormal eigenbasis from a compact resolvent over `ℝ` or `ℂ`.** A Hilbert space
over `ℝ` or `ℂ` carrying a self-adjoint operator `A` with compact resolvent has a Hilbert basis
consisting of vectors in the domain of `A` which are eigenvectors of `A` with real eigenvalues. The
basis is indexed by a set of vectors, as in `exists_hilbertBasis`. -/
theorem _root_.IsSelfAdjoint.exists_hilbertBasis_set_forall_apply_eq_smul_of_hasCompactResolvent
    {A : E →ₗ.[𝕜] E} (hA : IsSelfAdjoint A) (h : A.HasCompactResolvent) :
    ∃ (s : Set E) (b : HilbertBasis s 𝕜 E) (lam : s → ℝ), ⇑b = ((↑) : s → E) ∧
      ∀ x, ∃ hx : b x ∈ A.domain, A ⟨b x, hx⟩ = (lam x : 𝕜) • b x := by
  -- The spectrum is countable, so there is a real resolvent point `z`.
  obtain ⟨z, hz, him⟩ : ∃ z ∈ A.continuousResolventSet, RCLike.im z = 0 := by
    obtain ⟨t, -, ht⟩ := h.exists_mem_Ioo_ofReal_mem_continuousResolventSet one_pos
    exact ⟨t, ht, RCLike.ofReal_im t⟩
  -- The graph of `A` consists of the pairs `(R(z) y, z R(z) y - y)`.
  have hgraph (y : E) : (A.resolvent z y, z • A.resolvent z y - y) ∈ A.graph :=
    (isResolventAt_iff_forall_mem_graph.1 (isResolventAt_resolvent hz)).1 y
  -- The resolvent `R(z)` is symmetric, since `z` is real, and injective.
  have hs : (A.resolvent z : E →ₗ[𝕜] E).IsSymmetric :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1 (hA.isSelfAdjoint_resolvent him)
  have hker : LinearMap.ker (A.resolvent z : E →ₗ[𝕜] E) = ⊥ :=
    LinearMap.ker_eq_bot'.2 fun y (hy : A.resolvent z y = 0) ↦ by
      simpa [hy] using A.graph_fst_eq_zero_snd (hgraph y) hy
  obtain ⟨s, b, nu, hb, hnu, hev⟩ :=
    ContinuousLinearMap.exists_hilbertBasis_forall_hasEigenvector_ne_zero
      (h.isCompactOperator_resolvent z) hs hker
  refine ⟨s, b, fun x ↦ RCLike.re (z - (nu x)⁻¹), hb, fun x ↦ ?_⟩
  -- The eigenvalue `ν` is real, as `R(z)` is symmetric. Dividing the pair on the graph given by
  -- `R(z) x = ν x` by `ν` puts `(x, (z - ν⁻¹) x)` on the graph.
  have hreal : ((RCLike.re (z - (nu x)⁻¹) : ℝ) : 𝕜) = z - (nu x)⁻¹ := by
    refine RCLike.conj_eq_iff_re.1 ?_
    rw [_root_.map_sub, map_inv₀,
      hs.conj_eigenvalue_eq_self (Module.End.hasEigenvalue_of_hasEigenvector (hev x)),
      RCLike.conj_eq_iff_im.2 him]
  have hRx : A.resolvent z x = nu x • (x : E) := (hev x).apply_eq_smul
  have hx := A.graph.smul_mem (nu x)⁻¹ (hgraph x)
  rw [hRx, Prod.smul_mk, inv_smul_smul₀ (hnu x), smul_sub, smul_comm _ z, inv_smul_smul₀ (hnu x),
    ← sub_smul, ← hreal, ← congrFun hb x] at hx
  simpa only [mem_graph_iff, Subtype.exists, exists_and_left, exists_eq_left] using hx

end LinearPMap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Any index type of an orthonormal eigenbasis of an operator with compact resolvent is
countable. -/
theorem LinearPMap.HasCompactResolvent.countable_of_eigenbasis
    {A : H →ₗ.[ℂ] H} (h : A.HasCompactResolvent) {ι : Type*} (b : HilbertBasis ι ℂ H)
    {lam : ι → ℝ} (hb : ∀ k, ∃ hk : b k ∈ A.domain, A ⟨b k, hk⟩ = (lam k : ℂ) • b k) :
    Countable ι := by
  have hN : Northcott fun k ↦ |lam k| := by
    simpa only [Complex.norm_real, Real.norm_eq_abs] using
      h.northcott_norm_of_orthonormal b.orthonormal hb
  have huniv : (Set.univ : Set ι) = ⋃ n : ℕ, {k | |lam k| ≤ (n : ℝ)} := by
    ext k; simp [exists_nat_ge]
  rw [← Set.countable_univ_iff, huniv]
  exact Set.countable_iUnion fun n ↦ (hN.finite_le (n : ℝ)).countable

variable [CompleteSpace H]

open LinearPMap in
/-- **Orthonormal eigenbasis of a self-adjoint operator with compact resolvent.** A self-adjoint
operator `A` with compact resolvent on a complex Hilbert space has a Hilbert basis consisting of
vectors in its domain which are eigenvectors of `A` with real eigenvalues. -/
theorem IsSelfAdjoint.exists_hilbertBasis_forall_apply_eq_smul_of_hasCompactResolvent
    {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A) (h : A.HasCompactResolvent) :
    ∃ (κ : Type) (b : HilbertBasis κ ℂ H) (lam : κ → ℝ),
      ∀ k, ∃ hk : b k ∈ A.domain, A ⟨b k, hk⟩ = (lam k : ℂ) • b k := by
  obtain ⟨s, b, lam, -, hb⟩ :=
    hA.exists_hilbertBasis_set_forall_apply_eq_smul_of_hasCompactResolvent h
  -- The range of a compact operator is separable, and that of a resolvent is the dense domain of
  -- `A`. So `H` is separable and `s` is countable, hence in bijection with a type in `Type`.
  obtain ⟨z, hz, -⟩ := hasCompactResolvent_def.1 h
  have hdense : DenseRange (A.resolvent z) := hA.dense_domain.mono fun x hx ↦
    ⟨z • x - A ⟨x, hx⟩, resolvent_smul_sub_apply hz ⟨x, hx⟩⟩
  have : TopologicalSpace.SeparableSpace H :=
    (h.isCompactOperator_resolvent z).separableSpace_of_denseRange hdense
  have : Countable s := b.orthonormal.countable_of_separableSpace
  let e := equivShrink.{0} s
  refine ⟨Shrink.{0} s, b.reindex e, lam ∘ e.symm, fun k ↦ ?_⟩
  simpa using hb (e.symm k)

/-- A complex Hilbert space carrying a self-adjoint operator with compact resolvent is
automatically separable: the eigenbasis index type is a countable union of finite sublevel sets
of `|λᵢ|`. -/
theorem IsSelfAdjoint.separableSpace_of_hasCompactResolvent
    {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A) (h : A.HasCompactResolvent) :
    TopologicalSpace.SeparableSpace H := by
  obtain ⟨κ, b, lam, hb⟩ := hA.exists_hilbertBasis_forall_apply_eq_smul_of_hasCompactResolvent h
  have : Countable κ := h.countable_of_eigenbasis b hb
  exact b.separableSpace_iff_countable.2 ‹_›
