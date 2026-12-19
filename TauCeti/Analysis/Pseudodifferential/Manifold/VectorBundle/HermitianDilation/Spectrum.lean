/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Northcott
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.HermitianDilation
import TauCeti.Analysis.InnerProductSpace.LinearPMap.Eigenbasis
import TauCeti.Analysis.InnerProductSpace.LinearPMap.Spectral.Cutoff
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Fredholm
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Smooth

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

* **Eigenvectors are smooth.** If `x ∈ H^s(M; E)` and `y ∈ H^s(M; F)` satisfy `P x = z y` and
  `Q y = z x` in Sobolev orders `r` with `r + m ≤ s`, then `x` and `y` are smooth sections `u` and
  `v` with `P u = z v` and `Q v = z u`
  (`exists_toSectionChartSobolevSpace_eq_of_sectionChartSobolevExtension_eq_smul_of_eq_smul`, in
  the namespace `TauCeti.IsSectionClassicalElliptic`). This needs no Hermitian metrics on `E` and
  `F`. Elliptic regularity on the Sobolev scale
  (`TauCeti.IsSectionClassicalElliptic.exists_sectionChartSobolevInclusion_eq`), applied to `P`
  and to `Q` in turn, raises the Sobolev order of the pair `(x, y)` by `m` at each step. In
  particular every eigenvector of `D_P`, for any complex eigenvalue `z`, is the pair of classes of
  smooth sections `u`, `v` with `Q v = z u` and `P u = z v`
  (`exists_toLp_eq_of_hermitianDilation_sectionChartSobolevRealization_eq_smul`).
  The operators `Q P` and `P Q` are not used: only `P` and `Q`, both of order `m`, are assumed
  elliptic. The proof adapts that of
  `exists_toSectionChartSobolevSpace_eq_of_sectionChartSobolevExtension_eq_smul` (in the namespace
  `TauCeti.IsSectionClassicalElliptic`, file
  `TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Spectrum`), which treats one equation
  `P x = z x` on one bundle, to the coupled equations: it lowers the target order to `s - m`
  (`TauCeti.sectionChartSobolevExtension_sub_eq_smul_of_eq_smul`), bootstraps along `s + k m`, and
  reads off smooth representatives in the same way.
* **The eigenbasis.** `L²(E, μ) ⊕ L²(F, μ)` has a Hilbert basis of eigenvectors of `D_P` with real
  eigenvalues `λₖ`, each the pair of classes of smooth sections `uₖ`, `vₖ` with `P uₖ = λₖ vₖ` and
  `Q vₖ = λₖ uₖ`, and only finitely many of the `λₖ` lie in any bounded set
  (`exists_hilbertBasis_toLp_eq_hermitianDilation_sectionChartSobolevRealization`).

The operator `D_P ⊗ 1 + Γ ⊗ D_Q` of the external product of two elliptic operators is built from
eigenbases of `D_P` and `D_Q`
(`TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.GradedTensorSum`). By the first result,
the vectors of any such product eigenbasis are tensor products of smooth sections. So an operator
`T` that sends finitely many of them to smooth sections, composed with the projection onto those
vectors, is smoothing on the product manifold
(`TauCeti.exists_mem_sectionSmoothingPseudodifferentialOperators_toLp_eq_comp_projection_prod`).

## Main results

All declarations are in the namespace `TauCeti.IsSectionClassicalElliptic`.

* `exists_toSectionChartSobolevSpace_eq_of_sectionChartSobolevExtension_eq_smul_of_eq_smul`:
  Sobolev solutions of `P x = z y`, `Q y = z x` are smooth.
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

/-! ### Sobolev solutions of the coupled equations are smooth -/

section Sobolev

variable [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] [∀ x, Module ℂ (E x)]
  [∀ x, TopologicalSpace (E x)] [FiberBundle V E] [VectorBundle ℝ V E] [VectorBundle ℂ V E]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  [∀ x, AddCommGroup (F x)] [∀ x, Module ℝ (F x)] [∀ x, Module ℂ (F x)]
  [∀ x, TopologicalSpace (F x)] [FiberBundle W F] [VectorBundle ℝ W F] [VectorBundle ℂ W F]
  [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)]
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

include hψ hρψ hφ hχφ in
/-- If `x ∈ H^s(M; E)` and `y ∈ H^s(M; F)` satisfy `P x = z y` and `Q y = z x` in `H^{s - m}`, for
elliptic `P` and `Q` of order `m > 0`, then `x` and `y` lie in every `H^{s + k m}`. -/
private theorem exists_sectionChartSobolevInclusion_eq_and_eq_of_eq_smul
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m) (hQe : IsSectionClassicalElliptic m Q)
    (hm : 0 < m) {s : ℝ} {z : ℂ}
    {x : sectionChartSobolevSpace he ψ t ρ hρ b s} {y : sectionChartSobolevSpace he' φ t' χ hχ b' s}
    (hx : sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' P s (s - m) x =
      z • sectionChartSobolevInclusion he' φ t' χ hχ b' (sub_le_self s hm.le) y)
    (hy : sectionChartSobolevExtension he' φ t' χ hχ b' he ψ t ρ hρ b Q s (s - m) y =
      z • sectionChartSobolevInclusion he ψ t ρ hρ b (sub_le_self s hm.le) x) (k : ℕ) :
    ∃ (x' : sectionChartSobolevSpace he ψ t ρ hρ b (s + k * m))
      (y' : sectionChartSobolevSpace he' φ t' χ hχ b' (s + k * m)),
      sectionChartSobolevInclusion he ψ t ρ hρ b
          (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hm.le)) x' = x ∧
        sectionChartSobolevInclusion he' φ t' χ hχ b'
          (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hm.le)) y' = y := by
  induction k with
  | zero =>
    exact ⟨sectionChartSobolevInclusion he ψ t ρ hρ b (by simp) x,
      sectionChartSobolevInclusion he' φ t' χ hχ b' (by simp) y, by simp, by simp⟩
  | succ k ih =>
    -- If `x, y ∈ H^{s + k m}`, then `P x = z y` and `Q y = z x` lie in `H^{s + k m}`, so
    -- `x, y ∈ H^{s + (k + 1) m}` by elliptic regularity for `P` and for `Q`.
    obtain ⟨x', y', hx', hy'⟩ := ih
    have hk : s + (k + 1 : ℕ) * m - m ≤ s + k * m := by push_cast; linarith
    have hsk : s ≤ s + (k + 1 : ℕ) * m :=
      le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hm.le)
    obtain ⟨x'', hx''⟩ := hPe.exists_sectionChartSobolevInclusion_eq hP hψ hρψ hφ hχφ hsk
      (y := sectionChartSobolevInclusion he' φ t' χ hχ b' hk (z • y')) (by rw [hx, ← hy']; simp)
    obtain ⟨y'', hy''⟩ := hQe.exists_sectionChartSobolevInclusion_eq hQ hφ hχφ hψ hρψ hsk
      (y := sectionChartSobolevInclusion he ψ t ρ hρ b hk (z • x')) (by rw [hy, ← hx']; simp)
    exact ⟨x'', y'', hx'', hy''⟩

include hψ hρψ hφ hχφ in
/-- **Sobolev solutions of `P x = z y`, `Q y = z x` are smooth.** On a compact manifold, let
`P : Γ(E) → Γ(F)` and `Q : Γ(F) → Γ(E)` be elliptic classical pseudodifferential operators of the
same order `m > 0`, and let `r + m ≤ s`. If `x ∈ H^s(M; E)` and `y ∈ H^s(M; F)` satisfy `P x = z y`
in `H^r(M; F)` and `Q y = z x` in `H^r(M; E)` for some `z ∈ ℂ`, then `x` and `y` are smooth
sections `u` and `v` with `P u = z v` and `Q v = z u`. -/
theorem exists_toSectionChartSobolevSpace_eq_of_sectionChartSobolevExtension_eq_smul_of_eq_smul
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m) (hQe : IsSectionClassicalElliptic m Q)
    (hm : 0 < m) {r s : ℝ} (hrs : r + m ≤ s) {z : ℂ}
    {x : sectionChartSobolevSpace he ψ t ρ hρ b s} {y : sectionChartSobolevSpace he' φ t' χ hχ b' s}
    (hx : sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' P s r x =
      z • sectionChartSobolevInclusion he' φ t' χ hχ b' (by linarith) y)
    (hy : sectionChartSobolevExtension he' φ t' χ hχ b' he ψ t ρ hρ b Q s r y =
      z • sectionChartSobolevInclusion he ψ t ρ hρ b (by linarith) x) :
    ∃ u v, P u = z • v ∧ Q v = z • u ∧ toSectionChartSobolevSpace he ψ t ρ hρ b s u = x ∧
      toSectionChartSobolevSpace he' φ t' χ hχ b' s v = y := by
  -- Both equations already hold in Sobolev order `s - m`.
  replace hx := sectionChartSobolevExtension_sub_eq_smul_of_eq_smul hP hψ hρψ hm.le hrs hx
  replace hy := sectionChartSobolevExtension_sub_eq_smul_of_eq_smul hQ hφ hχφ hm.le hrs hy
  -- `x` and `y` lie in every `H^{s + k m}`.
  have hxyk := exists_sectionChartSobolevInclusion_eq_and_eq_of_eq_smul he ψ t ρ hρ b hψ hρψ he' φ
    t' χ hχ b' hφ hχφ hP hPe hQ hQe hm hx hy
  -- So `x` and `y` lie in every Sobolev space, hence are smooth.
  have hka {a : ℝ} : ∃ k : ℕ, a ≤ s + k * m := by
    obtain ⟨k, hk⟩ := exists_nat_ge ((a - s) / m)
    exact ⟨k, by rw [div_le_iff₀ hm] at hk; linarith⟩
  obtain ⟨u, rfl⟩ := (mem_range_toSectionChartSobolevSpace_iff hψ hρψ x).2 fun a _ ↦ by
    obtain ⟨k, hk⟩ := hka (a := a)
    obtain ⟨x', -, rfl, -⟩ := hxyk k
    exact ⟨sectionChartSobolevInclusion he ψ t ρ hρ b hk x',
      sectionChartSobolevInclusion_sectionChartSobolevInclusion_apply ..⟩
  obtain ⟨v, rfl⟩ := (mem_range_toSectionChartSobolevSpace_iff hφ hχφ y).2 fun a _ ↦ by
    obtain ⟨k, hk⟩ := hka (a := a)
    obtain ⟨-, y', -, rfl⟩ := hxyk k
    exact ⟨sectionChartSobolevInclusion he' φ t' χ hχ b' hk y',
      sectionChartSobolevInclusion_sectionChartSobolevInclusion_apply ..⟩
  refine ⟨u, v, toSectionChartSobolevSpace_injective he' φ t' χ hχ b' hφ hχφ (s - m) ?_,
    toSectionChartSobolevSpace_injective he ψ t ρ hρ b hψ hρψ (s - m) ?_, rfl, rfl⟩
  · rw [← sectionChartSobolevExtension_toSectionChartSobolevSpace_of_mem (t := t) (hρ := hρ)
      (b := b) (he' := he') (φ := φ) (t' := t') (hχ := hχ) (b' := b') hP hψ hρψ le_rfl, hx,
      map_smul]
    simp
  · rw [← sectionChartSobolevExtension_toSectionChartSobolevSpace_of_mem (t := t') (hρ := hχ)
      (b := b') (he' := he) (φ := ψ) (t' := t) (hχ := hρ) (b' := b) hQ hφ hχφ le_rfl, hy,
      map_smul]
    simp

end IsSectionClassicalElliptic

end Sobolev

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
