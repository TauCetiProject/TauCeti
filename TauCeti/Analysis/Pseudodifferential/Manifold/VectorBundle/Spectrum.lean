/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Northcott
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.Eigenbasis
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.L2
import TauCeti.Analysis.InnerProductSpace.LinearPMap.Resolvent
import TauCeti.Analysis.InnerProductSpace.LinearPMap.Spectral.Cutoff
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Hermitian
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Smooth

/-!
# The spectrum of an elliptic operator on a vector bundle over a compact manifold

Let `M` be a compact manifold modelled on `ℝⁿ`, `μ` a finite measure on `M` with a smooth positive
density (`TauCeti.HasSmoothPositiveDensity`), and `E` a smooth complex vector bundle with
finite-dimensional model fibre whose fibres carry Hermitian inner products with continuous norms.
Let `P : Γ(E) → Γ(E)` be a classical pseudodifferential operator of order `m > 0`, with realization
`A` in `L²(E, μ)` of domain `H^m(M; E)` (`TauCeti.sectionChartSobolevRealization`). If the
Hermitian metric of `E` is smooth and `P` is elliptic and formally self-adjoint, `A` is
self-adjoint with compact resolvent
(`TauCeti.IsSectionClassicalElliptic.hasCompactResolvent_sectionChartSobolevRealization`). This
file shows that `L²(E, μ)` then has a Hilbert basis of **smooth eigensections** of `P` with real
eigenvalues, only finitely many of which lie in any bounded set. This is the eigensection expansion
through which functions of such an operator, its powers and its Green operator among them, act on
sections of `E`.

* **Eigensections are smooth.** If `P` is elliptic of order `m > 0` and `x ∈ H^s(M; E)` satisfies
  `P x = z x` in `H^r(M; E)` for some `z ∈ ℂ`, in any Sobolev orders with `r + m ≤ s`, then `x` is
  a smooth section
  (`exists_toSectionChartSobolevSpace_eq_of_sectionChartSobolevExtension_eq_smul`, in the namespace
  `TauCeti.IsSectionClassicalElliptic`).
  Elliptic regularity on the Sobolev scale
  (`TauCeti.IsSectionClassicalElliptic.exists_sectionChartSobolevInclusion_eq`) turns
  `x ∈ H^t(M; E)` into `P x = z x ∈ H^t(M; E)`, hence `x ∈ H^{t + m}(M; E)`; starting from `t = s`
  this puts `x` in every `H^{s + k m}(M; E)`, and an element of every Sobolev space is smooth
  (`TauCeti.mem_range_toSectionChartSobolevSpace_iff`). The operator `P - z` is not used: for a
  non-integer `m` it is not a classical operator of order `m` in general. In particular the
  eigenvectors of `A` are the classes of smooth eigensections
  (`TauCeti.IsSectionClassicalElliptic.exists_toLp_eq_of_sectionChartSobolevRealization_eq_smul`).
  The same bootstrap applies to a pair of elliptic operators `P : Γ(E) → Γ(F)` and
  `Q : Γ(F) → Γ(E)` of order `m > 0`: if `Q y = z x` and `P x = z y`, then `x` and `y` are smooth
  (`exists_toSectionChartSobolevSpace_eq_of_sectionChartSobolevExtension_eq_smul_of_eq_smul`, in
  the namespace `TauCeti.IsSectionClassicalElliptic`), which gives the single-operator statement
  for `F = E`, `Q = P` and `y = x`. This needs no Hermitian metrics on `E` and `F`.
* **The kernel is smooth.** For an elliptic `Q : Γ(E) → Γ(F)` of order `m ≥ 0` between two
  bundles, the kernel of its realization lies in every `H^s(M; E)`
  (`ker_sectionChartSobolevRealization_subset_range_sectionChartSobolevToLpSection`, in the
  namespace `TauCeti.IsSectionClassicalElliptic`), so it consists of smooth sections
  (`TauCeti.IsSectionClassicalElliptic.exists_toLp_eq_of_mem_ker_sectionChartSobolevRealization`):
  it is the image of the smooth kernel of `Q`, of the same dimension
  (`TauCeti.IsSectionClassicalElliptic.finrank_ker_sectionChartSobolevRealization`).
* **The eigenbasis.** A self-adjoint operator with compact resolvent has a Hilbert basis of
  eigenvectors with real eigenvalues
  (`IsSelfAdjoint.exists_hilbertBasis_forall_apply_eq_smul_of_hasCompactResolvent`). For a
  formally self-adjoint elliptic `P` of positive order and a smooth Hermitian metric, these
  eigenvectors are smooth eigensections of `P`
  (`TauCeti.IsSectionClassicalElliptic.exists_hilbertBasis_toLp_eq`). For any orthonormal family
  of eigensections, the eigenvalues in a bounded set are finitely many
  (`TauCeti.northcott_norm_of_orthonormal_contMDiffSection_toLp`), since the compact resolvent
  at a point `ζ` multiplies the eigensection for `λ` by `(ζ - λ)⁻¹` and sends an orthonormal
  family to a relatively compact set. So each eigenvalue has finite multiplicity, and the
  eigenvalues of `P` form a discrete subset of `ℂ`
  (`TauCeti.IsSectionClassicalElliptic.finite_inter_setOf_exists_ne_zero_eq_smul`). An operator
  `S : Γ(F) → Γ(E)` with a formal adjoint `S'` is determined by the action of `S'` on the
  eigensections, as `S'` gives the coefficients of each `S u` in the eigenbasis
  (`TauCeti.IsSectionClassicalElliptic.eq_of_forall_apply_eq_of_apply_eq_smul`).
* **The spectrum on smooth sections.** Let `P` be elliptic of order `m > 0`. If `z f - P f` is
  smooth for some `f` in the domain of `A`, then `f` is smooth, by the same bootstrap
  (`exists_toLp_eq_of_smul_sub_sectionChartSobolevRealization_eq`, in the namespace
  `TauCeti.IsSectionClassicalElliptic`). So if `A` has a resolvent point, its spectrum is that of
  `P` as an element of the algebra of linear operators on the smooth sections: `z - P` is bijective
  on them exactly when `z` is a resolvent point of `A`
  (`TauCeti.IsSectionClassicalElliptic.spectrum_eq_spectrum_sectionChartSobolevRealization`). For a
  formally self-adjoint `P` and a smooth Hermitian metric, `z - P` is therefore bijective on the
  smooth sections unless `z` is an eigenvalue
  (`TauCeti.IsSectionClassicalElliptic.hasEigenvalue_iff_mem_spectrum`), which for
  `0 ≤ ∫ ⟪P u, u⟫ dμ` forces `z ∈ [0, ∞)`
  (`TauCeti.IsSectionClassicalElliptic.spectrum_subset_Ici_zero_of_nonneg`).

The proofs of `TauCeti.IsSectionClassicalElliptic.exists_hilbertBasis_toLp_eq` and of the results on
the spectrum of a formally self-adjoint operator on smooth sections choose chart and
frame data internally (`TauCeti.exists_sum_cutoffPullback_eq_one_and_baseSet_cutoff`).
For `TauCeti.northcott_norm_of_orthonormal_contMDiffSection_toLp`, the caller supplies the data
and assumes that the corresponding realization has compact resolvent. This is the bundle form of
`TauCeti.Analysis.Pseudodifferential.Manifold.Spectrum`, for operators on functions.

## Main results

* `exists_toSectionChartSobolevSpace_eq_of_sectionChartSobolevExtension_eq_smul` in the namespace
  `TauCeti.IsSectionClassicalElliptic`, and
  `TauCeti.IsSectionClassicalElliptic.exists_toLp_eq_of_sectionChartSobolevRealization_eq_smul`:
  eigensections of an elliptic operator of positive order in any Sobolev space, and in `L²`, are
  smooth.
* `exists_toSectionChartSobolevSpace_eq_of_sectionChartSobolevExtension_eq_smul_of_eq_smul` in
  the namespace `TauCeti.IsSectionClassicalElliptic`: solutions of `Q y = z x` and `P x = z y`
  for elliptic operators `P : Γ(E) → Γ(F)` and `Q : Γ(F) → Γ(E)` of positive order are smooth.
* `TauCeti.IsSectionClassicalElliptic.exists_toLp_eq_of_mem_ker_sectionChartSobolevRealization`:
  the kernel of the realization of an elliptic operator between bundles consists of smooth
  sections.
* `TauCeti.IsSectionClassicalElliptic.ker_sectionChartSobolevRealization_eq_map`,
  `TauCeti.IsSectionClassicalElliptic.kerSectionChartSobolevRealizationEquiv`,
  `TauCeti.IsSectionClassicalElliptic.finrank_ker_sectionChartSobolevRealization`: it is the image
  of the smooth kernel, to which it is isomorphic, so it has the dimension of the smooth kernel.
* `TauCeti.IsSectionClassicalElliptic.kerAdjointSectionChartSobolevRealizationEquiv`: the kernel of
  the adjoint of the realization is the smooth kernel of the formal adjoint.
* `TauCeti.northcott_norm_of_orthonormal_contMDiffSection_toLp`: if the realization has compact
  resolvent, the eigenvalues of an orthonormal family of smooth eigensections lie in a bounded
  set only finitely often.
* `TauCeti.IsSectionClassicalElliptic.exists_hilbertBasis_toLp_eq`: `L²(E, μ)` has a Hilbert
  basis of smooth eigensections of a formally self-adjoint elliptic operator of positive order,
  with real eigenvalues, when the Hermitian metric is smooth.
* `TauCeti.IsSectionClassicalElliptic.eq_of_forall_apply_eq_of_apply_eq_smul`: operators into
  the smooth sections of `E` are determined by the action of their formal adjoints on the
  eigensections of such an operator.
* `TauCeti.pos_of_forall_re_integral_inner_nonneg_of_apply_eq_smul`: the real eigenvalues of an
  operator that is nonnegative and injective on smooth sections are positive.
* `TauCeti.IsSectionClassicalElliptic.finite_inter_setOf_exists_ne_zero_eq_smul`: a formally
  self-adjoint elliptic operator of positive order on a bundle with smooth Hermitian metric
  has only finitely many eigenvalues in a bounded set.
* `TauCeti.IsSectionClassicalElliptic.spectrum_eq_spectrum_sectionChartSobolevRealization`,
  `TauCeti.IsSectionClassicalElliptic.resolvent_sectionChartSobolevRealization_toLp`: if the
  realization in `L²` of an elliptic operator of positive order has a resolvent point, the operator
  has the same spectrum on smooth sections as the realization, and at each resolvent point of the
  realization the two resolvents agree on smooth sections.
* `TauCeti.IsSectionClassicalElliptic.hasEigenvalue_iff_mem_spectrum`,
  `TauCeti.IsSectionClassicalElliptic.spectrum_subset_range_ofReal`,
  `TauCeti.IsSectionClassicalElliptic.finite_inter_spectrum`: for a formally self-adjoint elliptic
  operator of positive order on a bundle with smooth Hermitian metric, the spectrum on smooth
  sections consists of eigenvalues, is real, and is discrete.
* `TauCeti.IsSectionClassicalElliptic.spectrum_subset_Ici_zero_of_nonneg`: the spectrum on
  smooth sections of an elliptic operator of positive order on a bundle with smooth Hermitian metric
  lies in `[0, ∞)` if the operator is nonnegative, which makes it formally self-adjoint
  (`ContMDiffSection.integral_inner_eq_of_forall_im_integral_inner_eq_zero`).

## References

* M. A. Shubin, *Pseudodifferential Operators and Spectral Theory*, 2nd ed., Springer, 2001,
  Chapter I, §8 (the spectrum of an elliptic operator on a compact manifold, Theorem 8.3, and the
  eigenbasis of a self-adjoint elliptic operator, Theorem 8.4).
* H. B. Lawson and M.-L. Michelsohn, *Spin Geometry*, Princeton University Press, 1989,
  Chapter III, Theorem 5.8 (the spectral decomposition of a self-adjoint elliptic operator on a
  vector bundle).
-/

public section

noncomputable section

open Bundle MeasureTheory OpenPartialHomeomorph
open scoped ComplexOrder ContDiff Manifold Distributions InnerProductSpace

namespace TauCeti

/-! ### Sobolev solutions of coupled eigenvalue equations are smooth -/

section Coupled

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [CompactSpace M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)]
  {ι κ ι' κ' : Type*} [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ'] {m : ℝ}
  [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] [∀ x, Module ℂ (E x)]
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
/-- **Coupled eigensections of elliptic operators are smooth.** On a compact manifold, let
`P : Γ(E) → Γ(F)` and `Q : Γ(F) → Γ(E)` be elliptic classical pseudodifferential operators of the
same order `m > 0`, and let `r + m ≤ s`. If `x ∈ H^s(M; E)` and `y ∈ H^s(M; F)` satisfy `Q y = z x`
in `H^r(M; E)` and `P x = z y` in `H^r(M; F)` for some `z ∈ ℂ`, then `x` and `y` are smooth
sections `u` and `v` with `Q v = z u` and `P u = z v`. No Hermitian metrics on `E` and `F` are
needed. For `F = E`, `Q = P` and `y = x` these are the eigensections of `P`
(`exists_toSectionChartSobolevSpace_eq_of_sectionChartSobolevExtension_eq_smul`). -/
theorem exists_toSectionChartSobolevSpace_eq_of_sectionChartSobolevExtension_eq_smul_of_eq_smul
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m) (hQe : IsSectionClassicalElliptic m Q)
    (hm : 0 < m) {r s : ℝ} (hrs : r + m ≤ s) {z : ℂ}
    {x : sectionChartSobolevSpace he ψ t ρ hρ b s} {y : sectionChartSobolevSpace he' φ t' χ hχ b' s}
    (hQy : sectionChartSobolevExtension he' φ t' χ hχ b' he ψ t ρ hρ b Q s r y =
      z • sectionChartSobolevInclusion he ψ t ρ hρ b (by linarith) x)
    (hPx : sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' P s r x =
      z • sectionChartSobolevInclusion he' φ t' χ hχ b' (by linarith) y) :
    ∃ u v, Q v = z • u ∧ P u = z • v ∧ toSectionChartSobolevSpace he ψ t ρ hρ b s u = x ∧
      toSectionChartSobolevSpace he' φ t' χ hχ b' s v = y := by
  -- Both equations already hold in Sobolev order `s - m`.
  have hx := sectionChartSobolevExtension_sub_eq_smul_of_eq_smul hP hψ hρψ hm.le hrs hPx
  have hy := sectionChartSobolevExtension_sub_eq_smul_of_eq_smul hQ hφ hχφ hm.le hrs hQy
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
  refine ⟨u, v, toSectionChartSobolevSpace_injective he ψ t ρ hρ b hψ hρψ (s - m) ?_,
    toSectionChartSobolevSpace_injective he' φ t' χ hχ b' hφ hχφ (s - m) ?_, rfl, rfl⟩
  · rw [← sectionChartSobolevExtension_toSectionChartSobolevSpace_of_mem (t := t') (hρ := hχ)
      (b := b') (he' := he) (φ := ψ) (t' := t) (hχ := hρ) (b' := b) hQ hφ hχφ le_rfl, hy,
      map_smul]
    simp
  · rw [← sectionChartSobolevExtension_toSectionChartSobolevSpace_of_mem (t := t) (hρ := hρ)
      (b := b) (he' := he') (φ := φ) (t' := t') (hχ := hχ) (b' := b') hP hψ hρψ le_rfl, hx,
      map_smul]
    simp

end IsSectionClassicalElliptic

end Coupled

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [CompactSpace M]
  [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M] {μ : Measure M}
  [IsFiniteMeasure μ] (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℂ (E x)] [FiberBundle V E] [VectorBundle ℝ V E] [VectorBundle ℂ V E]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)] [ContinuousFiberNorm V E]
  {ι κ : Type*} [Fintype ι] [Fintype κ] {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
  (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
  (ψ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ))
  (t : ι → Trivialization V (π V E)) [∀ i, MemTrivializationAtlas (t i)]
  (ρ : ι → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (hρ : ∀ i, tsupport (ρ i) ⊆ (t i).baseSet)
  (b : Module.Basis κ ℂ V)
  (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
  (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1)
  {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯} {m : ℝ}
variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, NormedAddCommGroup (F x)]
  [∀ x, InnerProductSpace ℂ (F x)] [FiberBundle W F] [VectorBundle ℝ W F] [VectorBundle ℂ W F]
  [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)] [ContinuousFiberNorm W F]
  {ι' κ' : Type*} [Fintype ι'] [Fintype κ'] {e' : ι' → OpenPartialHomeomorph M (CoordinateSpace n)}
  (he' : ∀ j, e' j ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
  (φ : ∀ j, 𝓓(⟨(e' j).target, (e' j).open_target⟩, ℝ))
  (t' : ι' → Trivialization W (π W F)) [∀ j, MemTrivializationAtlas (t' j)]
  (χ : ι' → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (hχ : ∀ j, tsupport (χ j) ⊆ (t' j).baseSet)
  (b' : Module.Basis κ' ℂ W)
  (hφ : ∀ x, ∑ j, (e' j).cutoffPullback (he' j) (φ j) 1 x = 1)
  (hχφ : ∀ j, ∀ y ∈ tsupport (φ j), χ j ((e' j).symm y) = 1)

/-! ### Smoothness of eigensections -/

namespace IsSectionClassicalElliptic

omit [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M] [ContinuousFiberNorm V E] in
include hψ hρψ in
/-- **Eigensections of an elliptic operator are smooth.** On a compact manifold, let
`P : Γ(E) → Γ(E)` be an elliptic classical pseudodifferential operator of order `m > 0`, and let
`r + m ≤ s`. If `x ∈ H^s(M; E)` satisfies `P x = z x` in `H^r(M; E)` for some `z ∈ ℂ`, then `x` is
a smooth section `u` with `P u = z u`. -/
theorem exists_toSectionChartSobolevSpace_eq_of_sectionChartSobolevExtension_eq_smul
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    (hm : 0 < m) {r s : ℝ} (hrs : r + m ≤ s) {z : ℂ}
    {x : sectionChartSobolevSpace he ψ t ρ hρ b s}
    (hx : sectionChartSobolevExtension he ψ t ρ hρ b he ψ t ρ hρ b P s r x =
      z • sectionChartSobolevInclusion he ψ t ρ hρ b (by linarith) x) :
    ∃ u, P u = z • u ∧ toSectionChartSobolevSpace he ψ t ρ hρ b s u = x := by
  obtain ⟨u, v, -, hPu, hu, hv⟩ :=
    hPe.exists_toSectionChartSobolevSpace_eq_of_sectionChartSobolevExtension_eq_smul_of_eq_smul he
      ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ hP hP hPe hm hrs hx hx
  obtain rfl := toSectionChartSobolevSpace_injective he ψ t ρ hρ b hψ hρψ s (hv.trans hu.symm)
  exact ⟨v, hPu, hu⟩

end IsSectionClassicalElliptic

/-- **Eigenvectors of the realization are smooth eigensections.** On a compact manifold, let
`P : Γ(E) → Γ(E)` be an elliptic classical pseudodifferential operator of order `m > 0`. If an
element `f` of the domain of its realization in `L²(E, μ)` satisfies `P f = z f`, then `f` is the
class of a smooth section `u` with `P u = z u`. -/
theorem IsSectionClassicalElliptic.exists_toLp_eq_of_sectionChartSobolevRealization_eq_smul
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    (hm : 0 < m) {z : ℂ}
    {f : (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P
      hm.le).domain}
    (hf : sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P hm.le f =
      z • (f : LpSection ℂ V E 2 μ)) :
    ∃ u, P u = z • u ∧ ContMDiffSection.toLp 2 μ u = f := by
  obtain ⟨x, hx⟩ := (mem_domain_sectionChartSobolevRealization_iff hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ
    hρ b hψ hρψ P hm.le).1 f.property
  rw [sectionChartSobolevRealization_apply hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P hm.le hx,
    ← hx, sectionChartSobolevToLpSection_apply, ← map_smul] at hf
  obtain ⟨u, hPu, rfl⟩ :=
    hPe.exists_toSectionChartSobolevSpace_eq_of_sectionChartSobolevExtension_eq_smul he ψ t ρ hρ b
      hψ hρψ hP hm (zero_add m).le
      ((sectionChartSobolevSpaceZeroEquivLpSection μ he ψ t ρ hρ b hμ hψ hρψ).injective hf)
  exact ⟨u, hPu, by rw [← hx, sectionChartSobolevToLpSection_toSectionChartSobolevSpace]⟩

/-! ### Smoothness of the kernel -/

section Kernel

/-- **The kernel of the realization consists of smooth sections.** On a compact manifold, let
`Q : Γ(E) → Γ(F)` be an elliptic classical pseudodifferential operator of order `m ≥ 0`. Every
element of the kernel of its realization from `L²(E, μ)` to `L²(F, μ)` is the class of a smooth
section of `E`. -/
theorem IsSectionClassicalElliptic.exists_toLp_eq_of_mem_ker_sectionChartSobolevRealization
    {Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m) (hQe : IsSectionClassicalElliptic m Q)
    (hm : 0 ≤ m) {f : LpSection ℂ V E 2 μ}
    (hf : f ∈ (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ Q
      hm).ker) :
    ∃ u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯, ContMDiffSection.toLp 2 μ u = f :=
  (exists_toLp_eq_iff_forall_mem_range_sectionChartSobolevToLpSection he ψ t ρ hρ b hμ hψ hρψ
    f).2 fun _ hs ↦
      hQe.ker_sectionChartSobolevRealization_subset_range_sectionChartSobolevToLpSection hμ he ψ t
        ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ hm hQ hs hf

/-- **The kernel of the realization is the smooth kernel.** On a compact manifold, let
`Q : Γ(E) → Γ(F)` be an elliptic classical pseudodifferential operator of order `m ≥ 0`. The
kernel of its realization from `L²(E, μ)` to `L²(F, μ)` is the image in `L²(E, μ)` of the space of
smooth solutions of `Q u = 0`. -/
theorem IsSectionClassicalElliptic.ker_sectionChartSobolevRealization_eq_map
    {Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m) (hQe : IsSectionClassicalElliptic m Q)
    (hm : 0 ≤ m) :
    (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ Q hm).ker =
      (LinearMap.ker Q).map (ContMDiffSection.toLp 2 μ) := by
  have := hμ.isPositiveDensityMeasure.isOpenPosMeasure
  ext f
  refine ⟨fun hf ↦ ?_, ?_⟩
  · obtain ⟨u, rfl⟩ := hQe.exists_toLp_eq_of_mem_ker_sectionChartSobolevRealization hμ he ψ t ρ
      hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ hQ hm hf
    obtain ⟨y, hy, hTy⟩ := LinearPMap.mem_ker_iff.1 hf
    refine ⟨u, ContMDiffSection.toLp_injective (p := 2) (μ := μ) ?_, rfl⟩
    rw [map_zero, ← sectionChartSobolevRealization_toLp hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ
      hχφ Q hm hQ u, ← hTy]
    exact congrArg _ (Subtype.ext hy)
  · rintro ⟨u, hu, rfl⟩
    refine LinearPMap.mem_ker_iff.2 ⟨⟨_, toLp_mem_domain_sectionChartSobolevRealization hμ he ψ
      t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ Q hm u⟩, rfl, ?_⟩
    rw [sectionChartSobolevRealization_toLp hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ Q hm hQ
      u, LinearMap.mem_ker.1 hu, map_zero]

/-- **The kernel of the realization, as smooth sections.** On a compact manifold, let
`Q : Γ(E) → Γ(F)` be an elliptic classical pseudodifferential operator of order `m ≥ 0`. The kernel
of the realization of `Q` is the space of smooth solutions of `Q u = 0`, a smooth solution
corresponding to its class in `L²(E, μ)`
(`TauCeti.IsSectionClassicalElliptic.coe_kerSectionChartSobolevRealizationEquiv_symm_apply`). -/
def IsSectionClassicalElliptic.kerSectionChartSobolevRealizationEquiv
    {Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m) (hQe : IsSectionClassicalElliptic m Q)
    (hm : 0 ≤ m) :
    (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ Q hm).ker ≃ₗ[ℂ]
      LinearMap.ker Q :=
  have := hμ.isPositiveDensityMeasure.isOpenPosMeasure
  (LinearEquiv.ofEq _ _ (hQe.ker_sectionChartSobolevRealization_eq_map hμ he ψ t ρ hρ b hψ hρψ he'
      φ t' χ hχ b' hφ hχφ hQ hm)).trans
    (Submodule.equivMapOfInjective _ (ContMDiffSection.toLp_injective 2 μ) _).symm

/-- The inverse of `TauCeti.IsSectionClassicalElliptic.kerSectionChartSobolevRealizationEquiv`
sends a smooth solution of `Q u = 0` to its class in `L²(E, μ)`. -/
@[simp]
theorem IsSectionClassicalElliptic.coe_kerSectionChartSobolevRealizationEquiv_symm_apply
    {Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m) (hQe : IsSectionClassicalElliptic m Q)
    (hm : 0 ≤ m) (u : LinearMap.ker Q) :
    ((hQe.kerSectionChartSobolevRealizationEquiv hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ hQ
      hm).symm u : LpSection ℂ V E 2 μ) =
      ContMDiffSection.toLp 2 μ (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) := by
  have := hμ.isPositiveDensityMeasure.isOpenPosMeasure
  rw [kerSectionChartSobolevRealizationEquiv, LinearEquiv.trans_symm, LinearEquiv.symm_symm,
    LinearEquiv.trans_apply, LinearEquiv.ofEq_symm, LinearEquiv.coe_ofEq_apply,
    Submodule.coe_equivMapOfInjective_apply]

/-- **The kernel of the adjoint of the realization, as smooth sections.** On a compact manifold,
let `Q : Γ(E) → Γ(F)` be a classical pseudodifferential operator of order `m ≥ 0` whose formal
adjoint `Q' : Γ(F) → Γ(E)` is elliptic classical of order `m`, the Hermitian metric of `E` being
smooth. The kernel of the adjoint of the realization of `Q` is the space of smooth solutions of
`Q' u = 0`, a smooth solution corresponding to its class in `L²(F, μ)`
(`TauCeti.IsSectionClassicalElliptic.coe_kerAdjointSectionChartSobolevRealizationEquiv_symm_apply`).
When the realization of `Q` has closed range, combining this with
`LinearPMap.cokerEquivKerAdjoint` identifies its cokernel with the smooth kernel of `Q'`. -/
def IsSectionClassicalElliptic.kerAdjointSectionChartSobolevRealizationEquiv
    {Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
    {Q' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}
    (hE : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E)
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m)
    (hQ' : Q' ∈ sectionClassicalPseudodifferentialOperators m)
    (hQ'e : IsSectionClassicalElliptic m Q')
    (hQQ' : ∀ u v, ∫ x, ⟪Q u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, Q' v x⟫_ℂ ∂μ) (hm : 0 ≤ m) :
    (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ Q
      hm).adjoint.ker ≃ₗ[ℂ] LinearMap.ker Q' :=
  (LinearEquiv.ofEq _ _ (congrArg LinearPMap.ker
    (hQ'e.adjoint_sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ
      hm hE hQ hQ' hQQ'))).trans
    (hQ'e.kerSectionChartSobolevRealizationEquiv hμ he' φ t' χ hχ b' hφ hχφ he ψ t ρ hρ b hψ hρψ
      hQ' hm)

/-- The inverse of
`TauCeti.IsSectionClassicalElliptic.kerAdjointSectionChartSobolevRealizationEquiv` sends a smooth
solution of `Q' u = 0` to its class in `L²(F, μ)`. -/
@[simp]
theorem IsSectionClassicalElliptic.coe_kerAdjointSectionChartSobolevRealizationEquiv_symm_apply
    {Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
    {Q' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}
    (hE : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E)
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m)
    (hQ' : Q' ∈ sectionClassicalPseudodifferentialOperators m)
    (hQ'e : IsSectionClassicalElliptic m Q')
    (hQQ' : ∀ u v, ∫ x, ⟪Q u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, Q' v x⟫_ℂ ∂μ) (hm : 0 ≤ m)
    (u : LinearMap.ker Q') :
    ((hQ'e.kerAdjointSectionChartSobolevRealizationEquiv hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b'
      hφ hχφ hE hQ hQ' hQQ' hm).symm u : LpSection ℂ W F 2 μ) =
      ContMDiffSection.toLp 2 μ (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯) := by
  rw [kerAdjointSectionChartSobolevRealizationEquiv, LinearEquiv.trans_symm,
    LinearEquiv.trans_apply, LinearEquiv.ofEq_symm, LinearEquiv.coe_ofEq_apply,
    coe_kerSectionChartSobolevRealizationEquiv_symm_apply]

/-- **The kernel of the realization has the dimension of the smooth kernel.** On a compact
manifold, the kernel of the realization in `L²` of an elliptic classical pseudodifferential
operator `Q : Γ(E) → Γ(F)` of order `m ≥ 0` has the dimension of the space of smooth solutions of
`Q u = 0`. -/
theorem IsSectionClassicalElliptic.finrank_ker_sectionChartSobolevRealization
    {Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m) (hQe : IsSectionClassicalElliptic m Q)
    (hm : 0 ≤ m) :
    Module.finrank ℂ
        (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ Q hm).ker =
      Module.finrank ℂ (LinearMap.ker Q) :=
  (hQe.kerSectionChartSobolevRealizationEquiv hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ hQ
    hm).finrank_eq

end Kernel

/-! ### The eigenbasis -/

/-- **The eigenvalues of orthonormal eigensections are discrete.** If the realization in
`L²(E, μ)` of a classical pseudodifferential operator `P : Γ(E) → Γ(E)` of order `m ≥ 0` has
compact resolvent, for instance if the Hermitian metric of `E` is smooth and `P` is formally
self-adjoint and elliptic of positive order
(`TauCeti.IsSectionClassicalElliptic.hasCompactResolvent_sectionChartSobolevRealization`), then for
any smooth sections `uₖ` orthonormal in `L²(E, μ)` with `P uₖ = λₖ uₖ`, only finitely many of the
`λₖ` lie in any bounded set. -/
theorem northcott_norm_of_orthonormal_contMDiffSection_toLp (hm : 0 ≤ m)
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (h : (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P
      hm).HasCompactResolvent) {κ' : Type*}
    {u : κ' → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}
    (hu : Orthonormal ℂ fun k ↦ ContMDiffSection.toLp 2 μ (u k)) {lam : κ' → ℂ}
    (hPu : ∀ k, P (u k) = lam k • u k) :
    Northcott fun k ↦ ‖lam k‖ :=
  h.northcott_norm_of_orthonormal hu
    (exists_mem_domain_sectionChartSobolevRealization_eq_smul (u := u)
      (fun k ↦ ⟨rfl, hPu k⟩) hP)

include hμ in
/-- Chart and frame data of `E` in which the realization of a formally self-adjoint elliptic
operator of positive order is self-adjoint with compact resolvent. -/
private theorem IsSectionClassicalElliptic.exists_sectionChartSobolevRealization
    (hE : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E)
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    (hm : 0 < m) (hPP : ∀ u v, ∫ x, ⟪P u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, P v x⟫_ℂ ∂μ) :
    ∃ (N : ℕ) (c : Fin N → OpenPartialHomeomorph M (CoordinateSpace n))
      (hc : ∀ i, c i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
      (ψ : ∀ i, 𝓓(⟨(c i).target, (c i).open_target⟩, ℝ))
      (t : Fin N → Trivialization V (π V E)) (_ : ∀ i, MemTrivializationAtlas (t i))
      (ρ : Fin N → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (hρ : ∀ i, tsupport (ρ i) ⊆ (t i).baseSet)
      (hψ : ∀ x, ∑ i, (c i).cutoffPullback (hc i) (ψ i) 1 x = 1)
      (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((c i).symm y) = 1),
      let b := Module.finBasis ℂ V
      IsSelfAdjoint (sectionChartSobolevRealization hμ hc ψ t ρ hρ b hψ hρψ hc ψ t ρ hρ b hψ hρψ P
          hm.le) ∧
        (sectionChartSobolevRealization hμ hc ψ t ρ hρ b hψ hρψ hc ψ t ρ hρ b hψ hρψ P
          hm.le).HasCompactResolvent := by
  obtain ⟨N, x, ψ, ρ, hψ, hρ, hρψ⟩ :=
    exists_sum_cutoffPullback_eq_one_and_baseSet_cutoff (EM := CoordinateSpace n) (M := M)
      (F := V) (V := E)
  have hc (i : Fin N) := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, CoordinateSpace n))
    (n := ∞) (x i)
  exact ⟨N, _, hc, ψ, fun i ↦ trivializationAt V E (x i), fun _ ↦ inferInstance, ρ, hρ, hψ, hρψ,
    hPe.isSelfAdjoint_sectionChartSobolevRealization hμ hc ψ _ ρ hρ _ hψ hρψ hm.le hE hP hPP,
    hPe.hasCompactResolvent_sectionChartSobolevRealization hμ hc ψ _ ρ hρ _ hψ hρψ hE hP hm hPP⟩

include hμ in
/-- **The eigensection basis of a self-adjoint elliptic operator.** On a compact manifold modelled
on `ℝⁿ`, with a finite measure `μ` that has a smooth positive density, let `E` be a bundle with a
smooth Hermitian metric and `P : Γ(E) → Γ(E)` a formally self-adjoint elliptic classical
pseudodifferential operator of order `m > 0`. Then `L²(E, μ)` has a Hilbert basis consisting of the
classes of smooth sections `uₖ` with `P uₖ = λₖ uₖ` for real numbers `λₖ`, and only finitely many
of the `λₖ` lie in any bounded set. -/
theorem IsSectionClassicalElliptic.exists_hilbertBasis_toLp_eq
    (hE : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E)
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    (hm : 0 < m) (hPP : ∀ u v, ∫ x, ⟪P u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, P v x⟫_ℂ ∂μ) :
    ∃ (κ : Type) (B : HilbertBasis κ ℂ (LpSection ℂ V E 2 μ))
      (u : κ → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) (lam : κ → ℝ),
      (∀ k, B k = ContMDiffSection.toLp 2 μ (u k) ∧ P (u k) = (lam k : ℂ) • u k) ∧
        Northcott fun k ↦ |lam k| := by
  -- Chart and frame data of `E`, defining the realization of `P` in `L²(E, μ)`.
  obtain ⟨N, c, hc, ψ, t, _, ρ, hρ, hψ, hρψ, hA, hK⟩ :=
    hPe.exists_sectionChartSobolevRealization hμ hE hP hm hPP
  -- Its eigenbasis consists of smooth eigensections.
  obtain ⟨κ, B, lam, hB⟩ := hA.exists_hilbertBasis_forall_apply_eq_smul_of_hasCompactResolvent hK
  choose hBk hBP using hB
  choose u hPu hu using fun k ↦
    hPe.exists_toLp_eq_of_sectionChartSobolevRealization_eq_smul hμ hc ψ t ρ hρ _ hψ hρψ hP hm
      (f := ⟨B k, hBk k⟩) (hBP k)
  have huB : (fun k ↦ ContMDiffSection.toLp 2 μ (u k)) = B := funext hu
  refine ⟨κ, B, u, lam, fun k ↦ ⟨(hu k).symm, hPu k⟩, ?_⟩
  simpa only [Complex.norm_real, Real.norm_eq_abs] using
    northcott_norm_of_orthonormal_contMDiffSection_toLp hμ hc ψ t ρ hρ _ hψ hρψ hm.le hP hK
      (huB ▸ B.orthonormal) hPu

omit [SecondCountableTopology M] [ContinuousFiberNorm V E] [FiniteDimensional ℂ W]
  [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)] [ContinuousFiberNorm W F] in
include hμ in
/-- **Operators with formal adjoints are determined by the eigensections of `P`.** Let
`P : Γ(E) → Γ(E)` be a formally self-adjoint elliptic classical pseudodifferential operator of order
`m > 0` on a bundle with a smooth Hermitian metric over a compact manifold, and let `F` be a second
bundle with fibrewise Hermitian inner products. If `S` and `T` are linear operators `Γ(F) → Γ(E)`
with formal adjoints `S'` and `T'`, and `S'` and `T'` agree on the eigensections of `P` with real
eigenvalues, then `S = T`. In particular a formally self-adjoint operator on `Γ(E)` is determined
by its action on the eigensections of `P`. -/
theorem IsSectionClassicalElliptic.eq_of_forall_apply_eq_of_apply_eq_smul
    (hE : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E)
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    (hm : 0 < m) (hPP : ∀ u v, ∫ x, ⟪P u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, P v x⟫_ℂ ∂μ)
    {S T : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}
    {S' T' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
    (hS : ∀ u v, ∫ x, ⟪S u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, S' v x⟫_ℂ ∂μ)
    (hT : ∀ u v, ∫ x, ⟪T u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, T' v x⟫_ℂ ∂μ)
    (h : ∀ (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) (lam : ℝ), P u = (lam : ℂ) • u →
      S' u = T' u) : S = T := by
  have : SecondCountableTopology M :=
    ChartedSpace.secondCountable_of_sigmaCompact (CoordinateSpace n) M
  have := ContinuousFiberNorm.of_isContMDiffRiemannianBundle_rclikeToReal hE
  have := hμ.isPositiveDensityMeasure.isOpenPosMeasure
  -- `S u` and `T u` have the same coefficients in the eigenbasis of `P`.
  obtain ⟨κ, B, w, lam, hB, -⟩ := hPe.exists_hilbertBasis_toLp_eq hμ hE hP hm hPP
  refine LinearMap.ext fun u ↦ ContMDiffSection.toLp_injective 2 μ <| B.repr.injective <|
    lp.ext <| funext fun k ↦ ?_
  rw [B.repr_apply_apply, B.repr_apply_apply, (hB k).1, ← inner_conj_symm,
    ← inner_conj_symm _ (ContMDiffSection.toLp 2 μ (T u)), ContMDiffSection.inner_toLp,
    ContMDiffSection.inner_toLp, hS, hT, h _ _ (hB k).2]

omit [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [SecondCountableTopology M] [FiniteDimensional ℂ V]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)] in
/-- **The eigenvalues of a nonnegative injective operator are positive.** Let `P : Γ(E) → Γ(E)`
satisfy `0 ≤ re ∫ ⟪P u, u⟫ dμ` for every smooth section `u`, and be injective, where `μ` charges
every nonempty open set. If `P u = λ u` for a nonzero smooth section `u` and a real number `λ`, then
`0 < λ`. -/
theorem pos_of_forall_re_integral_inner_nonneg_of_apply_eq_smul [μ.IsOpenPosMeasure]
    (hPnn : ∀ u, 0 ≤ RCLike.re (∫ x, ⟪P u x, u x⟫_ℂ ∂μ)) (hker : Function.Injective P)
    {u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯} (hu0 : u ≠ 0) {lam : ℝ}
    (hu : P u = (lam : ℂ) • u) : 0 < lam := by
  have : SecondCountableTopology M :=
    ChartedSpace.secondCountable_of_sigmaCompact (CoordinateSpace n) M
  have h0 : 0 < ‖ContMDiffSection.toLp 2 μ u‖ ^ 2 := by
    have := (map_ne_zero_iff _ (ContMDiffSection.toLp_injective (F := V) (E := E)
      (I := 𝓘(ℝ, CoordinateSpace n)) 2 μ)).2 hu0
    positivity
  have h := hPnn u
  rw [← ContMDiffSection.inner_toLp, hu] at h
  replace h : 0 ≤ lam * ‖ContMDiffSection.toLp 2 μ u‖ ^ 2 := by
    simpa [-Complex.coe_smul, inner_smul_left, inner_self_eq_norm_sq_to_K, ← Complex.ofReal_pow]
      using h
  refine lt_of_le_of_ne (nonneg_of_mul_nonneg_left h h0) fun hlam ↦ hu0 (hker ?_)
  rw [hu, ← hlam, Complex.ofReal_zero, map_zero]
  exact zero_smul ℂ u

/-! ### The spectrum on smooth sections -/

/-- **Solutions of `(z - P) f = v` with smooth `v` are smooth.** On a compact manifold, let
`P : Γ(E) → Γ(E)` be an elliptic classical pseudodifferential operator of order `m > 0` and `v` a
smooth section. If an element `f` of the domain of the realization of `P` in `L²(E, μ)` satisfies
`z f - P f = v`, then `f` is the class of a smooth section `u` with `z u - P u = v`. For a
non-integer `m` the operator `z - P` is not a classical operator of order `m` in general, so this
is not a case of the regularity for elliptic operators; for `v = 0` it is
`TauCeti.IsSectionClassicalElliptic.exists_toLp_eq_of_sectionChartSobolevRealization_eq_smul`. -/
theorem IsSectionClassicalElliptic.exists_toLp_eq_of_smul_sub_sectionChartSobolevRealization_eq
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    (hm : 0 < m) {z : ℂ} {v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}
    {f : (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P
      hm.le).domain}
    (hf : z • (f : LpSection ℂ V E 2 μ) -
      sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P hm.le f =
      ContMDiffSection.toLp 2 μ v) :
    ∃ u, z • u - P u = v ∧ ContMDiffSection.toLp 2 μ u = f := by
  have := hμ.isPositiveDensityMeasure.isOpenPosMeasure
  have hv := (exists_toLp_eq_iff_forall_mem_range_sectionChartSobolevToLpSection he ψ t ρ hρ b hμ
    hψ hρψ (ContMDiffSection.toLp 2 μ v)).1 ⟨v, rfl⟩
  -- If `f ∈ H^{k m}(M; E)`, then `P f = z f - v ∈ H^{k m}(M; E)`, so `f ∈ H^{(k + 1) m}(M; E)`.
  have hk (k : ℕ) : (f : LpSection ℂ V E 2 μ) ∈ Set.range (sectionChartSobolevToLpSection μ he ψ t
      ρ hρ b hμ hψ hρψ (mul_nonneg k.cast_nonneg hm.le : 0 ≤ k * m)) := by
    induction k with
    | zero =>
      obtain ⟨x, hx⟩ := (mem_domain_sectionChartSobolevRealization_iff hμ he ψ t ρ hρ b hψ hρψ he ψ
        t ρ hρ b hψ hρψ P hm.le).1 f.property
      exact range_sectionChartSobolevToLpSection_subset he ψ t ρ hρ b hμ hψ hρψ _
        (by simpa using hm.le) ⟨x, hx⟩
    | succ k ih =>
      have hkm : 0 ≤ k * m := mul_nonneg k.cast_nonneg hm.le
      obtain ⟨x, hx⟩ := ih
      obtain ⟨y, hy⟩ := hv _ hkm
      refine range_sectionChartSobolevToLpSection_subset he ψ t ρ hρ b hμ hψ hρψ _ ?_
        ((hPe.sectionChartSobolevRealization_apply_mem_range_iff hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ
          b hψ hρψ hm.le hP hkm f).1
            ⟨z • x - y, by rw [map_sub, map_smul, hx, hy, ← hf, sub_sub_cancel]⟩)
      rw [Nat.cast_succ, add_one_mul]
  -- So `f` lies in every Sobolev space, hence is smooth.
  obtain ⟨u, hu⟩ := (exists_toLp_eq_iff_forall_mem_range_sectionChartSobolevToLpSection he ψ t ρ
    hρ b hμ hψ hρψ (f : LpSection ℂ V E 2 μ)).2 fun s hs ↦ by
      obtain ⟨k, hk'⟩ := exists_nat_ge (s / m)
      exact range_sectionChartSobolevToLpSection_subset he ψ t ρ hρ b hμ hψ hρψ hs
        ((div_le_iff₀ hm).1 hk') (hk k)
  refine ⟨u, ContMDiffSection.toLp_injective 2 μ ?_, hu⟩
  obtain rfl : f = ⟨_, toLp_mem_domain_sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ
    t ρ hρ b hψ hρψ P hm.le u⟩ := Subtype.ext hu.symm
  rw [← hf, map_sub, map_smul, sectionChartSobolevRealization_toLp hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ
    hρ b hψ hρψ P hm.le hP u]

/-- An eigenvalue of the realization of an elliptic operator of positive order is an eigenvalue on
the smooth sections. -/
private theorem IsSectionClassicalElliptic.hasEigenvalue_of_ker_subScalar_ne_bot
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    (hm : 0 < m) {z : ℂ}
    (hz : ((sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P
      hm.le).subScalar z).ker ≠ ⊥) : Module.End.HasEigenvalue P z := by
  obtain ⟨f, hf, hf0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hz
  obtain ⟨hfd, hAf⟩ := LinearPMap.mem_ker_subScalar_iff.1 hf
  obtain ⟨u, hPu, rfl⟩ := hPe.exists_toLp_eq_of_sectionChartSobolevRealization_eq_smul hμ he ψ t
    ρ hρ b hψ hρψ hP hm hAf
  exact Module.End.hasEigenvalue_of_hasEigenvector
    ⟨Module.End.mem_eigenspace_iff.2 hPu, fun h ↦ hf0 (by rw [h, map_zero])⟩

/-- **The spectrum on smooth sections is the spectrum in `L²`.** On a compact manifold, let
`P : Γ(E) → Γ(E)` be an elliptic classical pseudodifferential operator of order `m > 0` whose
realization in `L²(E, μ)` has a resolvent point. Then `z - P` is bijective on the smooth sections
exactly when `z` is a resolvent point of the realization. -/
theorem IsSectionClassicalElliptic.spectrum_eq_spectrum_sectionChartSobolevRealization
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    (hm : 0 < m)
    (h₀ : (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P
      hm.le).continuousResolventSet.Nonempty) :
    spectrum ℂ P = (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P
      hm.le).spectrum := by
  have := hμ.isPositiveDensityMeasure.isOpenPosMeasure
  ext z
  refine not_iff_not.1 ⟨fun hz hzA ↦ ?_, fun hz ↦ ?_⟩
  · exact hz (hPe.hasEigenvalue_of_ker_subScalar_ne_bot hμ he ψ t ρ hρ b hψ hρψ hP hm
      ((mem_spectrum_sectionChartSobolevRealization_iff hμ he ψ t ρ hρ b hψ hρψ P hm h₀).1
        hzA)).mem_spectrum
  · rw [LinearPMap.mem_spectrum_iff, not_not] at hz
    rw [spectrum.notMem_iff, Module.End.isUnit_iff]
    refine ⟨(injective_iff_map_eq_zero _).2 fun u hu ↦ ?_, fun v ↦ ?_⟩
    · have h := LinearPMap.eq_zero_of_apply_eq_smul hz
        ⟨_, toLp_mem_domain_sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ
          hρψ P hm.le u⟩
        (sectionChartSobolevRealization_toLp_of_eq_smul hμ he ψ t ρ hρ b hψ hρψ hm.le hP
          (by simpa [Module.algebraMap_end_apply, sub_eq_zero, eq_comm (a := P u)] using hu))
      refine ContMDiffSection.toLp_injective 2 μ ?_
      rw [map_zero]
      exact congrArg Subtype.val h
    · obtain ⟨f, hf⟩ := (LinearPMap.smul_sub_bijective hz).2 (ContMDiffSection.toLp 2 μ v)
      obtain ⟨u, hu, -⟩ :=
        hPe.exists_toLp_eq_of_smul_sub_sectionChartSobolevRealization_eq hμ he ψ t ρ hρ b hψ hρψ hP
          hm hf
      exact ⟨u, by simpa [Module.algebraMap_end_apply] using hu⟩

/-- **The resolvent in `L²` preserves smoothness.** On a compact manifold, let `P : Γ(E) → Γ(E)` be
an elliptic classical pseudodifferential operator of order `m > 0`. At a resolvent point `z` of its
realization in `L²(E, μ)`, the resolvent of the realization acts on the smooth sections as the
algebraic inverse of `z - P`. -/
theorem IsSectionClassicalElliptic.resolvent_sectionChartSobolevRealization_toLp
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    (hm : 0 < m) {z : ℂ}
    (hz : z ∈ (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P
      hm.le).continuousResolventSet) (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) :
    (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P hm.le).resolvent
        z (ContMDiffSection.toLp 2 μ u) = ContMDiffSection.toLp 2 μ (_root_.resolvent P z u) := by
  have hzP : IsUnit (algebraMap ℂ (Module.End ℂ _) z - P) := by
    rw [← spectrum.notMem_iff,
      hPe.spectrum_eq_spectrum_sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ hP hm ⟨z, hz⟩,
      LinearPMap.mem_spectrum_iff, not_not]
    exact hz
  have h := LinearPMap.resolvent_smul_sub_apply hz
    ⟨_, toLp_mem_domain_sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ
      hρψ P hm.le (_root_.resolvent P z u)⟩
  rw [sectionChartSobolevRealization_toLp hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P hm.le hP,
    ← map_smul, ← map_sub] at h
  -- `(z - P) (z - P)⁻¹ = 1` in the algebra of operators on smooth sections, evaluated at `u`.
  have hu : z • _root_.resolvent P z u - P (_root_.resolvent P z u) = u := by
    have h := congr($((spectrum.resolvent_eq_iff_mul_left_eq_one
      (spectrum.mem_resolventSet_iff.2 hzP)).1 rfl) u)
    simpa only [mul_apply_eq_comp, LinearMap.sub_apply, Module.algebraMap_end_apply,
      one_apply_eq_self] using h
  rwa [hu] at h

section SelfAdjoint

variable (hE : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
    IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E)
  (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
  (hm : 0 < m)
  (hPP : ∀ u v, ∫ x, ⟪P u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, P v x⟫_ℂ ∂μ)

include hμ hE hP hPe hm hPP

/-- Chart and frame data of `E` in which the realization of a formally self-adjoint elliptic
operator of positive order is self-adjoint, has a resolvent point, and has the same spectrum as the
operator on smooth sections. -/
private theorem
    IsSectionClassicalElliptic.exists_spectrum_eq_spectrum_sectionChartSobolevRealization :
    ∃ (N : ℕ) (c : Fin N → OpenPartialHomeomorph M (CoordinateSpace n))
      (hc : ∀ i, c i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
      (ψ : ∀ i, 𝓓(⟨(c i).target, (c i).open_target⟩, ℝ))
      (t : Fin N → Trivialization V (π V E)) (_ : ∀ i, MemTrivializationAtlas (t i))
      (ρ : Fin N → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (hρ : ∀ i, tsupport (ρ i) ⊆ (t i).baseSet)
      (hψ : ∀ x, ∑ i, (c i).cutoffPullback (hc i) (ψ i) 1 x = 1)
      (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((c i).symm y) = 1),
      let b := Module.finBasis ℂ V
      IsSelfAdjoint (sectionChartSobolevRealization hμ hc ψ t ρ hρ b hψ hρψ hc ψ t ρ hρ b hψ hρψ P
          hm.le) ∧
        (sectionChartSobolevRealization hμ hc ψ t ρ hρ b hψ hρψ hc ψ t ρ hρ b hψ hρψ P
          hm.le).continuousResolventSet.Nonempty ∧
        spectrum ℂ P = (sectionChartSobolevRealization hμ hc ψ t ρ hρ b hψ hρψ hc ψ t ρ hρ b hψ hρψ
          P hm.le).spectrum := by
  obtain ⟨N, c, hc, ψ, t, _, ρ, hρ, hψ, hρψ, hA, -⟩ :=
    hPe.exists_sectionChartSobolevRealization hμ hE hP hm hPP
  exact ⟨N, c, hc, ψ, t, inferInstance, ρ, hρ, hψ, hρψ, hA, ⟨_, hA.I_mem_continuousResolventSet⟩,
    hPe.spectrum_eq_spectrum_sectionChartSobolevRealization hμ hc ψ t ρ hρ _ hψ hρψ hP hm
      ⟨_, hA.I_mem_continuousResolventSet⟩⟩

/-- **The spectrum of a self-adjoint elliptic operator consists of eigenvalues.** On a compact
manifold, let `E` be a bundle with a smooth Hermitian metric and `P : Γ(E) → Γ(E)` a formally
self-adjoint elliptic classical pseudodifferential operator of order `m > 0`. If `z` is not an
eigenvalue of `P`, then `z - P` is bijective on the smooth sections of `E`. -/
theorem IsSectionClassicalElliptic.hasEigenvalue_iff_mem_spectrum {z : ℂ} :
    Module.End.HasEigenvalue P z ↔ z ∈ spectrum ℂ P := by
  refine ⟨Module.End.HasEigenvalue.mem_spectrum, fun hz ↦ ?_⟩
  obtain ⟨N, c, hc, ψ, t, _, ρ, hρ, hψ, hρψ, -, h₀, hPA⟩ :=
    hPe.exists_spectrum_eq_spectrum_sectionChartSobolevRealization hμ hE hP hm hPP
  rw [hPA, mem_spectrum_sectionChartSobolevRealization_iff hμ hc ψ t ρ hρ _ hψ hρψ P hm h₀] at hz
  exact hPe.hasEigenvalue_of_ker_subScalar_ne_bot hμ hc ψ t ρ hρ _ hψ hρψ hP hm hz

/-- **The spectrum of a self-adjoint elliptic operator is real.** On a compact manifold, let `E` be
a bundle with a smooth Hermitian metric and `P : Γ(E) → Γ(E)` a formally self-adjoint elliptic
classical pseudodifferential operator of order `m > 0`. Then `z - P` is bijective on the smooth
sections of `E` for every `z ∉ ℝ`. -/
theorem IsSectionClassicalElliptic.spectrum_subset_range_ofReal :
    spectrum ℂ P ⊆ Set.range Complex.ofReal := by
  obtain ⟨N, c, hc, ψ, t, _, ρ, hρ, hψ, hρψ, hA, -, hPA⟩ :=
    hPe.exists_spectrum_eq_spectrum_sectionChartSobolevRealization hμ hE hP hm hPP
  rw [hPA]
  exact hA.spectrum_subset_range_ofReal

/-- **The spectrum of a self-adjoint elliptic operator is discrete.** On a compact manifold, let `E`
be a bundle with a smooth Hermitian metric and `P : Γ(E) → Γ(E)` a formally self-adjoint elliptic
classical pseudodifferential operator of order `m > 0`. Then `z - P` fails to be bijective on the
smooth sections of `E` for only finitely many `z` in any bounded set. -/
theorem IsSectionClassicalElliptic.finite_inter_spectrum {s : Set ℂ} (hs : Bornology.IsBounded s) :
    (s ∩ spectrum ℂ P).Finite := by
  obtain ⟨N, c, hc, ψ, t, _, ρ, hρ, hψ, hρψ, -, h₀, hPA⟩ :=
    hPe.exists_spectrum_eq_spectrum_sectionChartSobolevRealization hμ hE hP hm hPP
  rw [hPA]
  exact finite_inter_spectrum_sectionChartSobolevRealization hμ hc ψ t ρ hρ _ hψ hρψ P hm h₀ hs

/-- **The eigenvalues of a self-adjoint elliptic operator are discrete.** On a compact manifold
modelled on `ℝⁿ`, with a finite measure `μ` that has a smooth positive density, let `E` be a
bundle with a smooth Hermitian metric and `P : Γ(E) → Γ(E)` a formally self-adjoint elliptic
classical pseudodifferential operator of order `m > 0`. Then a bounded set `s ⊆ ℂ` contains only
finitely many eigenvalues of `P`, the `z` with `P u = z u` for some nonzero smooth section `u`. -/
theorem IsSectionClassicalElliptic.finite_inter_setOf_exists_ne_zero_eq_smul {s : Set ℂ}
    (hs : Bornology.IsBounded s) :
    (s ∩ {z | ∃ u, u ≠ 0 ∧ P u = z • u}).Finite := by
  refine (hPe.finite_inter_spectrum hμ hE hP hm hPP hs).subset
    (Set.inter_subset_inter_right _ fun z ⟨u, hu, hPu⟩ ↦ ?_)
  exact (Module.End.hasEigenvalue_of_hasEigenvector
    ⟨Module.End.mem_eigenspace_iff.2 hPu, hu⟩).mem_spectrum

end SelfAdjoint

include hμ in
/-- **The spectrum of a nonnegative elliptic operator lies in `[0, ∞)`.** On a compact manifold, let
`E` be a bundle with a smooth Hermitian metric and `P : Γ(E) → Γ(E)` an elliptic classical
pseudodifferential operator of order `m > 0` with `0 ≤ ∫ ⟪P u, u⟫ dμ` for every smooth section `u`.
Then `z - P` is bijective on the smooth sections of `E` for every `z ∉ [0, ∞)`. -/
theorem IsSectionClassicalElliptic.spectrum_subset_Ici_zero_of_nonneg
    (hE : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E)
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    (hm : 0 < m) (hnonneg : ∀ u, 0 ≤ ∫ x, ⟪P u x, u x⟫_ℂ ∂μ) : spectrum ℂ P ⊆ Set.Ici 0 := by
  have := hμ.isPositiveDensityMeasure.isOpenPosMeasure
  have hPP := ContMDiffSection.integral_inner_eq_of_forall_im_integral_inner_eq_zero (μ := μ)
    (P := P) fun u ↦ (Complex.nonneg_iff.1 (hnonneg u)).2.symm
  intro z hz
  obtain ⟨u, hu⟩ :=
    ((hPe.hasEigenvalue_iff_mem_spectrum hμ hE hP hm hPP).2 hz).exists_hasEigenvector
  -- For an eigensection `u`, `0 ≤ ⟪u, P u⟫ = z ‖u‖²`.
  have h : 0 ≤ ⟪ContMDiffSection.toLp 2 μ u, ContMDiffSection.toLp 2 μ (P u)⟫_ℂ := by
    rw [ContMDiffSection.inner_toLp, ← hPP]
    exact hnonneg u
  rw [hu.apply_eq_smul, map_smul, inner_smul_right, inner_self_eq_norm_sq_to_K] at h
  have hpos : (0 : ℂ) < ((‖ContMDiffSection.toLp 2 μ u‖ : ℝ) : ℂ) ^ 2 := by
    exact_mod_cast pow_pos (norm_pos_iff.2
      (((ContMDiffSection.toLp_injective 2 μ).ne_iff' (map_zero _)).2 hu.2)) 2
  exact le_of_mul_le_mul_right (by rwa [zero_mul]) hpos

end TauCeti
