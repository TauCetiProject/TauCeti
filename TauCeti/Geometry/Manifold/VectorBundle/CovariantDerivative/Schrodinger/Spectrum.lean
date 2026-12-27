/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Schrodinger.Regularity
import TauCeti.Analysis.InnerProductSpace.Variational.CompactFormPair.Index
import TauCeti.Analysis.InnerProductSpace.Variational.CompactFormPair.SuccessiveMinima
import TauCeti.Geometry.Manifold.ModelWithCorners.Perfect
import TauCeti.Geometry.Manifold.VectorBundle.Section.InfiniteDimensional

/-!
# Spectrum and Morse index of a Schrödinger operator on a vector bundle

Let `V` be a smooth real vector bundle of finite rank with a smooth fibre metric over a closed
Riemannian manifold `M`, let `∇` be a metric connection on `V` and `K` a smooth field of symmetric
endomorphisms of `V`. This file describes the eigenvalues of the Schrödinger operator
`L = ∇*∇ + K` (`CovariantDerivative.smoothSchrodinger`) on the smooth sections of `V`, and its Morse
index, the largest dimension of a space of smooth sections on which the form
`Q_K(σ, σ) = ∫ |∇σ|² + ⟪K σ, σ⟫ dV` is negative. For `V` the trivial line bundle these are the
statements of `TauCeti.Geometry.Manifold.Riemannian.Schrodinger.Spectrum`.

## Main results

* `CovariantDerivative.exists_hilbertBasis_smoothSchrodinger_eq_smul`: if `M` is modelled on `ℝⁿ`,
  then `L²(V)` has a Hilbert basis of smooth eigensections.
* `CovariantDerivative.exists_ordered_eigenbasis_smoothSchrodinger`: if moreover `M` is nonempty of
  positive dimension and `V` has positive rank, then `L²(V)` has a Hilbert basis of smooth
  eigensections `L σ k = μ k σ k`, `k : ℕ`, with `μ` nondecreasing and tending to `+∞`.
* `CovariantDerivative.finite_setOf_eigenvalue_smoothSchrodinger_le` and
  `CovariantDerivative.finiteDimensional_eigenspace_smoothSchrodinger`: only finitely many
  eigenvalues lie below any bound, and the eigenspaces are finite dimensional.
* `CovariantDerivative.isLeast_isGreatest_rayleigh_smoothSchrodinger`: the **min-max formula**. In
  such a basis `μ m` is the least of the maxima of the Rayleigh quotient
  `(∫ |∇σ|² + ⟪K σ, σ⟫) / ∫ |σ|²` over the nonzero elements of an `(m + 1)`-dimensional space of
  smooth sections.
* `CovariantDerivative.negativeIndex_smoothSchrodingerForm_eq_encard`: the **index theorem**. The
  Morse index is the number of negative eigenvalues in an eigenbasis, that is counted with
  multiplicity. It is finite (`CovariantDerivative.negativeIndex_smoothSchrodingerForm_lt_top`), and
  it is the same on smooth sections and on `H¹(V)`
  (`CovariantDerivative.negativeIndex_energyForm_add_endomorphismForm`).

## The argument

By Green's identity smooth eigensections are variational eigenvectors of the compact form pair of
`L` (`CovariantDerivative.SobolevH1.schrodingerFormPair`), so the abstract finiteness, min-max and
index theorems for form pairs apply on the space of smooth sections itself. This works for any model
of `M` without boundary. When `M` is modelled on `ℝⁿ`, elliptic regularity
(`CovariantDerivative.eigenspaceSmoothSchrodingerEquiv`) gives the converse: variational
eigenvectors are smooth, so the smooth sections contain an eigenbasis.

## References

* H. B. Lawson, Jr. and M.-L. Michelsohn, *Spin Geometry*, Princeton University Press, 1989,
  Chapter III, §5 (the spectral decomposition of a self-adjoint elliptic operator on a compact
  manifold).
-/

public section

noncomputable section

open Bundle Filter MeasureTheory Module TauCeti
open scoped ContDiff Manifold InnerProductSpace

namespace CovariantDerivative

open SobolevH1

/-! ### Results over any manifold without boundary -/

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  [IsContMDiffRiemannianBundle I ∞ F V] [IsContinuousRiemannianBundle F V]
  [CompactSpace M] [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
  {cov : CovariantDerivative I F V} [ContMDiffCovariantDerivative cov ∞]
  {K : Cₛ^∞⟮I; F →L[ℝ] F, fun x ↦ V x →L[ℝ] V x⟯}

/-- A smooth metric on the tangent bundle is continuous. -/
local instance instIsContinuousRiemannianBundleTangentSpaceSchrodingerSpectrumGeneral :
    IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x)

/-! #### Finiteness -/

/-- In a Hilbert basis of `L²(V)` formed by smooth eigensections of `∇*∇ + K`, only finitely many
eigenvalues lie below any bound. -/
theorem finite_setOf_eigenvalue_smoothSchrodinger_le (hcov : cov.IsMetricCompatible)
    (hK : ∀ x, (K x).toLinearMap.IsSymmetric) {ι : Type*}
    (b : HilbertBasis ι ℝ (LpSection ℝ F V 2 (riemannianVolume I M)))
    {σ : ι → Cₛ^∞⟮I; F, V⟯} {μ : ι → ℝ} (hσ : ∀ i, toLp cov (ofSmooth cov (σ i)) = b i)
    (hμ : ∀ i, cov.smoothSchrodinger K (σ i) = μ i • σ i) (C : ℝ) : {i | μ i ≤ C}.Finite :=
  (schrodingerFormPair K hcov hK).finite_setOf_eigenvalue_le
    (CompactFormPair.linearIndependent_of_orthonormal_inclusion
      (P := schrodingerFormPair K hcov hK)
      (CompactFormPair.orthonormal_inclusion_of_hilbertBasis b fun i ↦ by
        rw [schrodingerFormPair_inclusion, hσ]))
    (fun i ↦ ofSmooth_mem_formEigenspace_schrodingerFormPair K hcov hK (hμ i)) C

/-- The eigenspaces of `∇*∇ + K` on the smooth sections are finite dimensional. -/
theorem finiteDimensional_eigenspace_smoothSchrodinger (hcov : cov.IsMetricCompatible)
    (hK : ∀ x, (K x).toLinearMap.IsSymmetric) (ν : ℝ) :
    FiniteDimensional ℝ (End.eigenspace (cov.smoothSchrodinger K) ν) :=
  have := CompactFormPair.finiteDimensional_formEigenspace
    (P := schrodingerFormPair K hcov hK) (lam := ν)
  .of_injective ((ofSmooth cov).restrict fun _ hσ ↦
      ofSmooth_mem_formEigenspace_schrodingerFormPair K hcov hK (End.mem_eigenspace_iff.1 hσ))
    fun _ _ h ↦ Subtype.ext (ofSmooth_injective (congrArg Subtype.val h))

/-! #### The min-max formula -/

/-- **The min-max formula on smooth sections.** Let `σ k`, `k : ℕ`, be smooth eigensections of
`∇*∇ + K` with nondecreasing eigenvalues `μ k` whose classes form a Hilbert basis of `L²(V)`. Then
`μ m` is the least, over the `(m + 1)`-dimensional spaces `W` of smooth sections, of the maximum
over nonzero `τ ∈ W` of the Rayleigh quotient `(∫ |∇τ|² + ⟪K τ, τ⟫ dV) / ∫ |τ|² dV`. -/
theorem isLeast_isGreatest_rayleigh_smoothSchrodinger (hcov : cov.IsMetricCompatible)
    (hK : ∀ x, (K x).toLinearMap.IsSymmetric)
    (b : HilbertBasis ℕ ℝ (LpSection ℝ F V 2 (riemannianVolume I M)))
    {σ : ℕ → Cₛ^∞⟮I; F, V⟯} {μ : ℕ → ℝ} (hσ : ∀ k, toLp cov (ofSmooth cov (σ k)) = b k)
    (hμ : ∀ k, cov.smoothSchrodinger K (σ k) = μ k • σ k) (hmono : Monotone μ) (m : ℕ) :
    IsLeast {C | ∃ W : Submodule ℝ Cₛ^∞⟮I; F, V⟯, finrank ℝ W = m + 1 ∧
      IsGreatest ((fun τ : Cₛ^∞⟮I; F, V⟯ ↦
        (∫ x, cov.innerCovariantDerivative τ τ x + ⟪K x (τ x), τ x⟫_ℝ ∂riemannianVolume I M) /
          ∫ x, ‖τ x‖ ^ 2 ∂riemannianVolume I M) '' {τ | τ ∈ W ∧ τ ≠ 0}) C} (μ m) := by
  have h := CompactFormPair.isLeast_isGreatest_rayleigh (P := schrodingerFormPair K hcov hK)
    (ofSmooth cov) ofSmooth_injective b
    (fun k ↦ by rw [schrodingerFormPair_inclusion, hσ]) hmono
    (fun k ↦ ofSmooth_mem_formEigenspace_schrodingerFormPair K hcov hK (hμ k)) m
  simpa only [schrodingerFormPair_energy, schrodingerFormPair_inclusion,
    energyForm_add_endomorphismForm_ofSmooth, smoothSchrodingerForm_apply,
    ← real_inner_self_eq_norm_sq, inner_toLp_ofSmooth] using h

/-! #### The index theorem -/

/-- **The index theorem in an eigenbasis.** If a Hilbert basis of `L²(V)` consists of the classes of
smooth eigensections of `∇*∇ + K` with eigenvalues `μ i`, then the Morse index of `∇*∇ + K`, the
largest dimension of a space of smooth sections `σ` on which `∫ |∇σ|² + ⟪K σ, σ⟫ dV` is negative
definite, is the number of negative `μ i`. This number is finite
(`CovariantDerivative.finite_setOf_eigenvalue_smoothSchrodinger_le`). -/
theorem negativeIndex_smoothSchrodingerForm_eq_encard (hcov : cov.IsMetricCompatible)
    (hK : ∀ x, (K x).toLinearMap.IsSymmetric) {ι : Type*}
    (b : HilbertBasis ι ℝ (LpSection ℝ F V 2 (riemannianVolume I M)))
    {σ : ι → Cₛ^∞⟮I; F, V⟯} {μ : ι → ℝ} (hσ : ∀ i, toLp cov (ofSmooth cov (σ i)) = b i)
    (hμ : ∀ i, cov.smoothSchrodinger K (σ i) = μ i • σ i) :
    (smoothSchrodingerForm cov K).negativeIndex = {i | μ i < 0}.encard :=
  (schrodingerFormPair K hcov hK).negativeIndex_eq_encard (ofSmooth cov)
    (fun _ _ ↦ by rw [schrodingerFormPair_form_apply, energyForm_add_endomorphismForm_ofSmooth])
    b (fun i ↦ by rw [schrodingerFormPair_inclusion, hσ])
    (fun i ↦ ofSmooth_mem_formEigenspace_schrodingerFormPair K hcov hK (hμ i))

/-- The Morse index of `∇*∇ + K` is finite. -/
theorem negativeIndex_smoothSchrodingerForm_lt_top (hcov : cov.IsMetricCompatible)
    (hK : ∀ x, (K x).toLinearMap.IsSymmetric) :
    (smoothSchrodingerForm cov K).negativeIndex < ⊤ := by
  let P := schrodingerFormPair K hcov hK
  obtain ⟨ι, b, w, μ, hb, hw⟩ := P.exists_hilbertBasis_formEigenspace
  -- The index on smooth sections is at most the index on `H¹(V)`, where an eigenbasis exists.
  have hQ : smoothSchrodingerForm cov K =
      LinearMap.BilinForm.comp P.form.toLinearMap₁₂ (ofSmooth cov) (ofSmooth cov) := by
    ext σ τ
    exact (energyForm_add_endomorphismForm_ofSmooth σ τ).symm.trans
      (schrodingerFormPair_form_apply _ _).symm
  rw [hQ]
  refine (LinearMap.BilinForm.negativeIndex_comp_le _ _).trans_lt ?_
  rw [P.negativeIndex_eq_encard LinearMap.id (fun _ _ ↦ rfl) b hb hw, Set.encard_lt_top_iff]
  exact (P.finite_setOf_eigenvalue_le (CompactFormPair.linearIndependent_of_orthonormal_inclusion
    (CompactFormPair.orthonormal_inclusion_of_hilbertBasis b hb)) hw 0).subset
      fun i (hi : μ i < 0) ↦ hi.le

end General

/-! ### Results from elliptic regularity, over a manifold modelled on `ℝⁿ` -/

section EuclideanModel

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [T2Space M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
    (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, CoordinateSpace n)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ F V] [IsContinuousRiemannianBundle F V]
  [CompactSpace M] [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
  {cov : CovariantDerivative 𝓘(ℝ, CoordinateSpace n) F V} [ContMDiffCovariantDerivative cov ∞]
  {K : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F →L[ℝ] F, fun x ↦ V x →L[ℝ] V x⟯}

local notation "I₀" => 𝓘(ℝ, CoordinateSpace n)

/-- A smooth metric on the tangent bundle is continuous. -/
local instance instIsContinuousRiemannianBundleTangentSpaceSchrodingerSpectrum :
    IsContinuousRiemannianBundle (CoordinateSpace n)
      (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := 𝓘(ℝ, CoordinateSpace n)) (n := ∞) (F := CoordinateSpace n)
    (V := fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)

/-! #### Existence of an eigenbasis -/

/-- **The ordered spectral theorem for Schrödinger operators on bundles.** For a bundle of positive
rank over a nonempty closed manifold of positive dimension, `L²(V)` has a Hilbert basis of classes
of smooth eigensections `∇*∇ (σ k) + K σ k = μ k σ k`, `k : ℕ`, whose eigenvalues are nondecreasing
and tend to `+∞`. -/
theorem exists_ordered_eigenbasis_smoothSchrodinger [Nonempty M] [NeZero n] [Nontrivial F]
    (hcov : cov.IsMetricCompatible) (hK : ∀ x, (K x).toLinearMap.IsSymmetric) :
    ∃ (b : HilbertBasis ℕ ℝ (LpSection ℝ F V 2 (riemannianVolume I₀ M))) (μ : ℕ → ℝ)
      (σ : ℕ → Cₛ^∞⟮I₀; F, V⟯), (∀ k, toLp cov (ofSmooth cov (σ k)) = b k) ∧
        (∀ k, cov.smoothSchrodinger K (σ k) = μ k • σ k) ∧ Monotone μ ∧ Tendsto μ atTop atTop := by
  have hinf : ¬ FiniteDimensional ℝ (LpSection ℝ F V 2 (riemannianVolume I₀ M)) := fun _ ↦
    have : Infinite M := (I₀).infinite_of_nontrivial
    ContMDiffSection.not_finiteDimensional (I := I₀) (F := F) (V := V) ∞ <|
      .of_injective ((toLp cov).toLinearMap ∘ₗ ofSmooth cov)
        ((toLp_injective hcov).comp ofSmooth_injective)
  obtain ⟨b, w, μ, hb, hmono, hlim, hw⟩ :=
    (schrodingerFormPair K hcov hK).exists_ordered_eigenbasis hinf
  refine ⟨b, μ, fun k ↦ (eigenspaceSmoothSchrodingerEquiv K hcov hK _).symm ⟨w k, hw k⟩,
    fun k ↦ ?_, fun k ↦ End.mem_eigenspace_iff.1 (Subtype.property _), hmono, hlim⟩
  rw [ofSmooth_eigenspaceSmoothSchrodingerEquiv_symm_apply, ← hb, schrodingerFormPair_inclusion]

/-- **The spectral theorem for Schrödinger operators on bundles.** `L²(V)` has a Hilbert basis of
classes of smooth eigensections of `∇*∇ + K`. Here `M` may be empty or of dimension zero, and `V`
may have rank zero. The statement with the eigenvalues in nondecreasing order is
`CovariantDerivative.exists_ordered_eigenbasis_smoothSchrodinger`. -/
theorem exists_hilbertBasis_smoothSchrodinger_eq_smul (hcov : cov.IsMetricCompatible)
    (hK : ∀ x, (K x).toLinearMap.IsSymmetric) :
    ∃ (ι : Type) (b : HilbertBasis ι ℝ (LpSection ℝ F V 2 (riemannianVolume I₀ M))) (μ : ι → ℝ)
      (σ : ι → Cₛ^∞⟮I₀; F, V⟯), (∀ i, toLp cov (ofSmooth cov (σ i)) = b i) ∧
        ∀ i, cov.smoothSchrodinger K (σ i) = μ i • σ i := by
  obtain ⟨ι, b, w, μ, hb, hw⟩ := (schrodingerFormPair K hcov hK).exists_hilbertBasis_formEigenspace
  refine ⟨ι, b, μ, fun i ↦ (eigenspaceSmoothSchrodingerEquiv K hcov hK _).symm ⟨w i, hw i⟩,
    fun i ↦ ?_, fun i ↦ End.mem_eigenspace_iff.1 (Subtype.property _)⟩
  rw [ofSmooth_eigenspaceSmoothSchrodingerEquiv_symm_apply, ← hb, schrodingerFormPair_inclusion]

/-! #### Comparison with the index on `H¹(V)` -/

/-- **The index on `H¹(V)` is the index on smooth sections.** The form
`Q_K(w, v) = ∫ ⟪∇w, ∇v⟫ + ⟪K w, v⟫ dV` has the same negative index on `H¹(V)` and on the smooth
sections. -/
theorem negativeIndex_energyForm_add_endomorphismForm (hcov : cov.IsMetricCompatible)
    (hK : ∀ x, (K x).toLinearMap.IsSymmetric) :
    LinearMap.BilinForm.negativeIndex
      (energyForm + endomorphismForm cov K :
        cov.SobolevH1 →L[ℝ] cov.SobolevH1 →L[ℝ] ℝ).toLinearMap₁₂ =
        (smoothSchrodingerForm cov K).negativeIndex := by
  obtain ⟨ι, b, μ, σ, hσ, hμ⟩ := exists_hilbertBasis_smoothSchrodinger_eq_smul hcov hK
  rw [negativeIndex_smoothSchrodingerForm_eq_encard hcov hK b hσ hμ]
  exact (schrodingerFormPair K hcov hK).negativeIndex_eq_encard LinearMap.id
    (fun _ _ ↦ (schrodingerFormPair_form_apply _ _).symm) b
    (fun i ↦ (congrArg (· (ofSmooth cov (σ i))) schrodingerFormPair_inclusion).trans (hσ i))
    (fun i ↦ ofSmooth_mem_formEigenspace_schrodingerFormPair K hcov hK (hμ i))

end EuclideanModel

end CovariantDerivative
