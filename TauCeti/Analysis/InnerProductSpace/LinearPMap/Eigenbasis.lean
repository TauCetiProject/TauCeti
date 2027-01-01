/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.LinearPMap
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import TauCeti.LinearAlgebra.LinearPMap.Restrict
public import TauCeti.Topology.Algebra.Module.LinearPMap.Resolvent.Compact
import TauCeti.Analysis.InnerProductSpace.Adjoint
import TauCeti.Analysis.InnerProductSpace.LinearPMap.Resolvent
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Basic
import TauCeti.Analysis.InnerProductSpace.Spectrum
import TauCeti.Analysis.Normed.Operator.Compact.Basic
import TauCeti.Analysis.Normed.Operator.Compact.HilbertAdjoint
import TauCeti.LinearAlgebra.LinearPMap.Basic
import TauCeti.Topology.Algebra.Module.LinearPMap.Resolvent.SmulSub

/-!
# Orthonormal eigenbases of symmetric operators with compact resolvent

A symmetric operator `D` with compact resolvent on a Hilbert space `H` over `ℝ` or `ℂ` has a
complete orthonormal basis of eigenvectors, each in the domain of `D` and with a real eigenvalue.
This is the basis in which the functional calculus of self-adjoint operators with compact resolvent,
and in particular of the Dirac operator of a spectral triple, is written. A Hilbert space `H` that
carries an operator with compact resolvent, symmetric or not, is separable
(`LinearPMap.HasCompactResolvent.separableSpace`), so the index type is countable.

The eigenbasis of `D` comes from a single resolvent. The spectrum of `D` is countable, so there is a
real point `z` in the resolvent set, and the resolvent `R(z)` is a compact self-adjoint injective
operator. So it has a Hilbert basis of eigenvectors with nonzero eigenvalues `ν`
(`ContinuousLinearMap.exists_hilbertBasis_forall_hasEigenvector_ne_zero`), and `R(z) x = ν x` says
exactly that `x` lies in the domain of `D` with `D x = (z - ν⁻¹) x`. This basis is indexed by a set
of vectors. The set is countable because the space is separable, so the basis can also be indexed by
a type in `Type`.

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
* `LinearPMap.IsFormalAdjoint.exists_hilbertBasis_forall_apply_eq_smul_of_hasCompactResolvent`: a
  symmetric operator with compact resolvent on a Hilbert space over `ℝ` or `ℂ` has a Hilbert basis
  of eigenvectors with real eigenvalues, indexed by a type in `Type`.
* `LinearPMap.IsFormalAdjoint.exists_hilbertBasis_set_forall_apply_eq_smul_of_hasCompactResolvent`:
  the same, with a basis indexed by a set of vectors.
* `LinearPMap.HasCompactResolvent.separableSpace`: a Hilbert space over `ℝ` or `ℂ` carrying an
  operator with compact resolvent is separable.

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

omit [CompleteSpace E] in
/-- The resolvent at a resolvent point is injective: it is a linear equivalence onto the domain. -/
private theorem resolvent_injective {A : E →ₗ.[𝕜] E} {z : 𝕜} (hz : z ∈ A.continuousResolventSet) :
    Function.Injective (A.resolvent z) := by
  have h := Subtype.val_injective.comp (resolventEquivDomain hz).injective
  simpa only [Function.comp_def, coe_resolventEquivDomain_apply] using h

/-- **Orthonormal eigenbasis from a compact resolvent over `ℝ` or `ℂ`.** A Hilbert space
over `ℝ` or `ℂ` carrying a symmetric partial linear map `A` with compact resolvent has a Hilbert
basis consisting of vectors in the domain of `A` which are eigenvectors of `A` with real
eigenvalues. The basis is indexed by a set of vectors, as in `exists_hilbertBasis`. -/
theorem IsFormalAdjoint.exists_hilbertBasis_set_forall_apply_eq_smul_of_hasCompactResolvent
    {A : E →ₗ.[𝕜] E} (hA : A.IsFormalAdjoint A) (h : A.HasCompactResolvent) :
    ∃ (s : Set E) (b : HilbertBasis s 𝕜 E) (lam : s → ℝ), ⇑b = ((↑) : s → E) ∧
      ∀ x, ∃ hx : b x ∈ A.domain, A ⟨b x, hx⟩ = (lam x : 𝕜) • b x := by
  -- The spectrum is countable, so there is a real resolvent point `z`.
  obtain ⟨z, hz, him⟩ : ∃ z ∈ A.continuousResolventSet, RCLike.im z = 0 := by
    obtain ⟨t, -, ht⟩ := h.exists_mem_Ioo_ofReal_mem_continuousResolventSet one_pos
    exact ⟨t, ht, RCLike.ofReal_im t⟩
  -- The resolvent `R(z)` is symmetric, since `z` is real, and injective.
  have hs : (A.resolvent z : E →ₗ[𝕜] E).IsSymmetric :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1 (hA.isSelfAdjoint_resolvent him)
  have hker : LinearMap.ker (A.resolvent z : E →ₗ[𝕜] E) = ⊥ :=
    LinearMap.ker_eq_bot.2 (by
      rw [ContinuousLinearMap.coe_coe]
      exact resolvent_injective hz)
  obtain ⟨s, b, nu, hb, hnu, hev⟩ :=
    ContinuousLinearMap.exists_hilbertBasis_forall_hasEigenvector_ne_zero
      (h.isCompactOperator_resolvent z) hs hker
  refine ⟨s, b, fun x ↦ RCLike.re (z - (nu x)⁻¹), hb, fun x ↦ ?_⟩
  -- The eigenvalue `ν` is real, as `R(z)` is symmetric.
  have hreal : ((RCLike.re (z - (nu x)⁻¹) : ℝ) : 𝕜) = z - (nu x)⁻¹ := by
    refine RCLike.conj_eq_iff_re.1 ?_
    rw [_root_.map_sub, map_inv₀,
      hs.conj_eigenvalue_eq_self (Module.End.hasEigenvalue_of_hasEigenvector (hev x)),
      RCLike.conj_eq_iff_im.2 him]
  -- Dividing the pair `(R(z) x, z R(z) x - x)` on the graph by `ν` gives `(x, (z - ν⁻¹) x)`.
  have hRx : A.resolvent z x = nu x • (x : E) := by
    simpa only [ContinuousLinearMap.coe_coe] using (hev x).apply_eq_smul
  have hgraph : ((x : E), (z - (nu x)⁻¹) • (x : E)) ∈ A.graph := by
    have hx := A.graph.smul_mem (nu x)⁻¹
      ((isResolventAt_iff_forall_mem_graph.1 (isResolventAt_resolvent hz)).1 (x : E))
    rw [hRx] at hx
    convert hx using 1
    ext
    · exact (inv_smul_smul₀ (hnu x) (x : E)).symm
    · rw [Prod.smul_snd, smul_sub, smul_comm _ z, inv_smul_smul₀ (hnu x), sub_smul]
  rw [A.exists_apply_eq_iff_mem_graph, congrFun hb x, hreal]
  exact hgraph

/-- A Hilbert space over `ℝ` or `ℂ` carrying a partial linear map with compact resolvent is
separable. Neither symmetry nor a dense domain is assumed. -/
theorem HasCompactResolvent.separableSpace {A : E →ₗ.[𝕜] E} (h : A.HasCompactResolvent) :
    TopologicalSpace.SeparableSpace E := by
  -- The adjoint of an injective compact resolvent is compact and has dense range.
  obtain ⟨z, hz, hc⟩ := hasCompactResolvent_def.1 h
  have hR : DenseRange (A.resolvent z).adjoint := by
    rw [← ContinuousLinearMap.adjoint_injective_iff_denseRange, ContinuousLinearMap.adjoint_adjoint]
    exact resolvent_injective hz
  exact IsCompactOperator.separableSpace_of_denseRange
    (f := ((A.resolvent z).adjoint : E →ₗ[𝕜] E))
    (by simpa only [ContinuousLinearMap.coe_coe] using hc.adjoint)
    (by rwa [ContinuousLinearMap.coe_coe])

/-- **Orthonormal eigenbasis of a symmetric operator with compact resolvent.** A symmetric partial
linear map `A` with compact resolvent on a Hilbert space over `ℝ` or `ℂ` has a Hilbert basis
consisting of vectors in its domain which are eigenvectors of `A` with real eigenvalues. The index
type of the basis lies in `Type`, whatever the universe of the space. -/
theorem IsFormalAdjoint.exists_hilbertBasis_forall_apply_eq_smul_of_hasCompactResolvent
    {A : E →ₗ.[𝕜] E} (hA : A.IsFormalAdjoint A) (h : A.HasCompactResolvent) :
    ∃ (κ : Type) (b : HilbertBasis κ 𝕜 E) (lam : κ → ℝ),
      ∀ k, ∃ hk : b k ∈ A.domain, A ⟨b k, hk⟩ = (lam k : 𝕜) • b k := by
  obtain ⟨s, b, lam, -, hb⟩ :=
    hA.exists_hilbertBasis_set_forall_apply_eq_smul_of_hasCompactResolvent h
  -- The space is separable, so `s` is countable and is in bijection with a type in `Type`.
  have := h.separableSpace
  have : Countable s := b.orthonormal.countable_of_separableSpace
  let e := equivShrink.{0} s
  refine ⟨Shrink.{0} s, b.reindex e, lam ∘ e.symm, fun k ↦ ?_⟩
  simpa using hb (e.symm k)

end LinearPMap
