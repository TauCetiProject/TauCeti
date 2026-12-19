/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Northcott
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.HermitianDilation
import TauCeti.Analysis.InnerProductSpace.LinearPMap.Spectral.Cutoff
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Spectrum

/-!
# The eigenvectors of `[[0, P*], [P, 0]]` are pairs of smooth sections

Let `M` be a compact manifold modelled on `ℝⁿ`, `μ` a finite measure on `M` with a smooth positive
density, and `E`, `F` smooth complex vector bundles with Hermitian fibres. Let `P : Γ(E) → Γ(F)` be
an elliptic classical pseudodifferential operator of order `m > 0` with an elliptic classical
formal adjoint `Q : Γ(F) → Γ(E)` of order `m`, and `D_P = [[0, T†], [T, 0]]` the Hermitian dilation
of the realization `T` of `P` in `L²`, a self-adjoint operator with compact resolvent on
`L²(E, μ) ⊕ L²(F, μ)` (`isSelfAdjoint_hermitianDilation_sectionChartSobolevRealization` and
`hasCompactResolvent_hermitianDilation_sectionChartSobolevRealization`, in the namespace
`TauCeti.IsSectionClassicalElliptic`). This file shows that its eigenvectors are pairs of classes
of smooth sections.

* **Eigenvectors are smooth.** Every eigenvector of `D_P`, for any complex eigenvalue `z`, is the
  pair of classes of smooth sections `u`, `v` with `Q v = z u` and `P u = z v`
  (`exists_toLp_eq_of_hermitianDilation_sectionChartSobolevRealization_eq_smul`). Its components
  `x ∈ H^m(M; E)` and `y ∈ H^m(M; F)` satisfy `P x = z y` and `Q y = z x` in `L²`, and Sobolev
  solutions of these coupled equations are smooth
  (`exists_toSectionChartSobolevSpace_eq_of_sectionChartSobolevExtension_eq_smul_of_eq_smul`, in
  the namespace `TauCeti.IsSectionClassicalElliptic`, file
  `TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Spectrum`). The operators `Q P` and
  `P Q` are not used: only `P` and `Q`, both of order `m`, are assumed elliptic.
* **The eigenbasis.** `L²(E, μ) ⊕ L²(F, μ)` has a Hilbert basis of eigenvectors of `D_P` with real
  eigenvalues `λₖ`, each the pair of classes of smooth sections `uₖ`, `vₖ` with `P uₖ = λₖ vₖ` and
  `Q vₖ = λₖ uₖ`, and only finitely many of the `λₖ` lie in any bounded set
  (`exists_hilbertBasis_toLp_eq_hermitianDilation_sectionChartSobolevRealization`).

The operator `D_P ⊗ 1 + Γ ⊗ D_Q` of the external product of two elliptic operators is built from
eigenbases of `D_P` and `D_Q`
(`TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.GradedTensorSum`). The pairs of smooth
sections found here are the input to a later step, which reads the product eigenvectors on the
external tensor bundles of the components of `E ⊕ F` and of the second pair of bundles.

## Main results

All declarations are in the namespace `TauCeti.IsSectionClassicalElliptic`.

* `exists_toLp_eq_of_hermitianDilation_sectionChartSobolevRealization_eq_smul`: eigenvectors of
  `D_P` are pairs of smooth sections.
* `exists_hilbertBasis_toLp_eq_hermitianDilation_sectionChartSobolevRealization`: `D_P` has a
  Hilbert basis of such eigenvectors, with discrete real eigenvalues.

## References

* M. F. Atiyah and I. M. Singer, *The index of elliptic operators: I*, Ann. of Math. 87 (1968),
  484–530, §9 (the operators `[[0, P*], [P, 0]]` and the eigenspace decomposition of the
  external product).
* H. B. Lawson and M.-L. Michelsohn, *Spin Geometry*, Princeton University Press, 1989,
  Chapter III, Theorem 5.8 (the spectral decomposition of a self-adjoint elliptic operator on a
  vector bundle).
-/

public section

noncomputable section

open Bundle MeasureTheory OpenPartialHomeomorph
open scoped ContDiff Manifold Distributions InnerProductSpace LinearPMap

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [CompactSpace M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)]
  {ι κ ι' κ' : Type*} [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ'] {m : ℝ}

/-! ### Eigenvectors of the Hermitian dilation -/

section Dilation

variable [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M] {μ : Measure M}
  [IsFiniteMeasure μ] (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℂ (E x)] [FiberBundle V E]
  [VectorBundle ℝ V E] [VectorBundle ℂ V E] [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  [ContinuousFiberNorm V E]
  [∀ x, NormedAddCommGroup (F x)] [∀ x, InnerProductSpace ℂ (F x)] [FiberBundle W F]
  [VectorBundle ℝ W F] [VectorBundle ℂ W F] [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)]
  [ContinuousFiberNorm W F]
  {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
  (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
  (ψ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ))
  (t : ι → Trivialization V (π V E)) [∀ i, MemTrivializationAtlas (t i)]
  (ρ : ι → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (hρ : ∀ i, tsupport (ρ i) ⊆ (t i).baseSet)
  (b : Module.Basis κ ℂ V)
  (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
  (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1)
  {e' : ι' → OpenPartialHomeomorph M (CoordinateSpace n)}
  (he' : ∀ j, e' j ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
  (φ : ∀ j, 𝓓(⟨(e' j).target, (e' j).open_target⟩, ℝ))
  (t' : ι' → Trivialization W (π W F)) [∀ j, MemTrivializationAtlas (t' j)]
  (χ : ι' → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (hχ : ∀ j, tsupport (χ j) ⊆ (t' j).baseSet)
  (b' : Module.Basis κ' ℂ W)
  (hφ : ∀ x, ∑ j, (e' j).cutoffPullback (he' j) (φ j) 1 x = 1)
  (hχφ : ∀ j, ∀ y ∈ tsupport (φ j), χ j ((e' j).symm y) = 1)
  {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
  {Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}

namespace IsSectionClassicalElliptic

/-- **Eigenvectors of `[[0, P*], [P, 0]]` are pairs of smooth sections.** On a compact manifold,
let `E` carry a smooth Hermitian metric, let `P : Γ(E) → Γ(F)` be an elliptic classical
pseudodifferential operator of order `m > 0`, and let `Q : Γ(F) → Γ(E)` be an elliptic classical
formal adjoint of `P` of order `m`. If an element `f` of the domain of the Hermitian dilation of the
realization of `P` in `L²` satisfies `D_P f = z f`, then the components of `f` are the classes of
smooth sections `u` of `E` and `v` of `F` with `Q v = z u` and `P u = z v`. -/
theorem exists_toLp_eq_of_hermitianDilation_sectionChartSobolevRealization_eq_smul
    (hE : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E)
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m) (hQe : IsSectionClassicalElliptic m Q)
    (hPQ : ∀ u v, ∫ x, ⟪P u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, Q v x⟫_ℂ ∂μ) (hm : 0 < m) {z : ℂ}
    {f : (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ P
      hm.le).hermitianDilation.domain}
    (hf : (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ P
      hm.le).hermitianDilation f =
        z • (f : WithLp 2 (LpSection ℂ V E 2 μ × LpSection ℂ W F 2 μ))) :
    ∃ u v, Q v = z • u ∧ P u = z • v ∧
      ContMDiffSection.toLp 2 μ u = (f : WithLp 2 (LpSection ℂ V E 2 μ × LpSection ℂ W F 2 μ)).fst ∧
      ContMDiffSection.toLp 2 μ v =
        (f : WithLp 2 (LpSection ℂ V E 2 μ × LpSection ℂ W F 2 μ)).snd := by
  -- The components of `f` are the images of `x ∈ H^m(M; E)` and `y ∈ H^m(M; F)`, and
  -- `D_P f = (Q y, P x)`.
  obtain ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ :=
    (hQe.mem_domain_hermitianDilation_sectionChartSobolevRealization_iff hμ he ψ t ρ hρ b hψ hρψ
      he' φ t' χ hχ b' hφ hχφ hm.le hE hP hQ hPQ).1 f.property
  rw [hermitianDilation_sectionChartSobolevRealization_apply hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ
    b' hφ hχφ hm.le hP hQ hPQ hx hy] at hf
  -- So `Q y = z x` and `P x = z y` in `H⁰`.
  have hfst := congrArg WithLp.fst hf
  have hsnd := congrArg WithLp.snd hf
  rw [WithLp.smul_fst, ← hx, sectionChartSobolevToLpSection_apply, ← map_smul] at hfst
  rw [WithLp.smul_snd, ← hy, sectionChartSobolevToLpSection_apply, ← map_smul] at hsnd
  obtain ⟨u, v, hPu, hQv, rfl, rfl⟩ :=
    hPe.exists_toSectionChartSobolevSpace_eq_of_sectionChartSobolevExtension_eq_smul_of_eq_smul he
      ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ hP hQ hQe hm (zero_add m).le
      ((sectionChartSobolevSpaceZeroEquivLpSection μ he' φ t' χ hχ b' hμ hφ hχφ).injective hsnd)
      ((sectionChartSobolevSpaceZeroEquivLpSection μ he ψ t ρ hρ b hμ hψ hρψ).injective hfst)
  exact ⟨u, v, hQv, hPu, by rw [← hx, sectionChartSobolevToLpSection_toSectionChartSobolevSpace],
    by rw [← hy, sectionChartSobolevToLpSection_toSectionChartSobolevSpace]⟩

/-- **The eigenbasis of `[[0, P*], [P, 0]]`.** On a compact manifold, let `E` carry a smooth
Hermitian metric, let `P : Γ(E) → Γ(F)` be an elliptic classical pseudodifferential operator of
order `m > 0`, and let `Q : Γ(F) → Γ(E)` be an elliptic classical formal adjoint of `P` of order
`m`. Then `L²(E, μ) ⊕ L²(F, μ)` has a Hilbert basis of eigenvectors of the Hermitian dilation `D_P`
of the realization of `P`, with real eigenvalues `λₖ`. Each basis vector is the pair of classes of
smooth sections `uₖ` of `E` and `vₖ` of `F` with `P uₖ = λₖ vₖ` and `Q vₖ = λₖ uₖ`, and only
finitely many of the `λₖ` lie in any bounded set. -/
theorem exists_hilbertBasis_toLp_eq_hermitianDilation_sectionChartSobolevRealization
    (hE : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E)
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m) (hQe : IsSectionClassicalElliptic m Q)
    (hPQ : ∀ u v, ∫ x, ⟪P u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, Q v x⟫_ℂ ∂μ) (hm : 0 < m) :
    ∃ (ι'' : Type) (B : HilbertBasis ι'' ℂ (WithLp 2 (LpSection ℂ V E 2 μ × LpSection ℂ W F 2 μ)))
      (lam : ι'' → ℝ) (u : ι'' → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯)
      (v : ι'' → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯),
      (∀ k, ∃ hk : B k ∈ (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b'
          hφ hχφ P hm.le).hermitianDilation.domain,
        (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ P
          hm.le).hermitianDilation ⟨B k, hk⟩ = (lam k : ℂ) • B k) ∧
      (∀ k, B k = WithLp.toLp 2 (ContMDiffSection.toLp 2 μ (u k), ContMDiffSection.toLp 2 μ (v k)) ∧
        P (u k) = (lam k : ℂ) • v k ∧ Q (v k) = (lam k : ℂ) • u k) ∧
      Northcott fun k ↦ |lam k| := by
  have hK := hasCompactResolvent_hermitianDilation_sectionChartSobolevRealization hμ he ψ t ρ hρ b
    hψ hρψ he' φ t' χ hχ b' hφ hχφ hE hP hPe hQ hQe hPQ hm
  -- The self-adjoint operator `D_P` with compact resolvent has an eigenbasis with real eigenvalues.
  obtain ⟨ι'', B, lam, hB⟩ :=
    IsSelfAdjoint.exists_hilbertBasis_forall_apply_eq_smul_of_hasCompactResolvent
      (hPe.isSelfAdjoint_hermitianDilation_sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ
        he' φ t' χ hχ b' hφ hχφ hm.le hP) hK
  -- Its vectors are pairs of smooth sections.
  choose hBk hBD using hB
  choose u v hQv hPu hu hv using fun k ↦
    hPe.exists_toLp_eq_of_hermitianDilation_sectionChartSobolevRealization_eq_smul hμ he ψ t ρ hρ
      b hψ hρψ he' φ t' χ hχ b' hφ hχφ hE hP hQ hQe hPQ hm (f := ⟨B k, hBk k⟩) (hBD k)
  refine ⟨ι'', B, lam, u, v, fun k ↦ ⟨hBk k, hBD k⟩, fun k ↦ ⟨?_, hPu k, hQv k⟩, ?_⟩
  · exact WithLp.ofLp_injective 2 (Prod.ext (by simp [hu k]) (by simp [hv k]))
  · simpa only [Complex.norm_real, Real.norm_eq_abs] using
      hK.northcott_norm_of_orthonormal B.orthonormal fun k ↦ ⟨hBk k, hBD k⟩

end IsSectionClassicalElliptic

end Dilation

end TauCeti
