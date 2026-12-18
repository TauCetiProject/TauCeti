/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fredholm.DeterminantLine.Regularity
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Fredholm
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Sobolev.Real

/-!
# The kernel, cokernel and determinant line of the real realization of a real elliptic operator

Let `M` be a compact manifold modelled on `ℝⁿ`, `E` and `E'` smooth real vector bundles over `M`,
and `D : Γ(E) → Γ(E')` a real operator whose complexification `D_ℂ` is an elliptic classical
pseudodifferential operator of order `m`. Its real realization
`H^s(M; E) → H^(s - m)(M; E')` (`TauCeti.sectionChartRealSobolevExtension`) is the restriction of
the extension of `D_ℂ` to the real Sobolev spaces, the fixed points of conjugation; it is a real
Fredholm operator, on whose determinant line orientations are defined and transported. This file
identifies its kernel, its cokernel and its determinant line with those of `D` acting on smooth
sections, a purely algebraic object with no choice of Sobolev order or chart data.

The smooth real sections `1 ⊗ u` form a dense subspace of the real Sobolev space `H^s(M; E)`
(`TauCeti.toSectionChartRealSobolevSpace`, `TauCeti.denseRange_toSectionChartRealSobolevSpace`), and
a smooth section of `ℂ ⊗ E` lying in `H^s(M; E)` is real
(`TauCeti.exists_oneTmulLinearMap_eq_and_toSectionChartRealSobolevSpace_eq`).

* **Regularity.** The real realization agrees with `D` on smooth sections
  (`TauCeti.sectionChartRealSobolevExtension_toSectionChartRealSobolevSpace`), and if it maps
  `x ∈ H^s(M; E)` to a smooth section `f`, then `x` is a smooth solution of `D u = f`
  (`TauCeti.IsSectionClassicalElliptic.exists_toSectionChartRealSobolevSpace_eq`): elliptic
  regularity for `D_ℂ` (`TauCeti.IsSectionClassicalElliptic.exists_toSectionChartSobolevSpace_eq`)
  makes `x` a smooth section of `ℂ ⊗ E`, which is then real.
* **Kernel, cokernel and determinant line.** Consequently the inclusion of smooth sections
  identifies the kernel of `D` with that of the realization
  (`TauCeti.IsSectionClassicalElliptic.sectionChartRealSobolevKerEquiv`) and the cokernel
  `Γ(E') ⧸ D Γ(E)` with that of the realization
  (`TauCeti.IsSectionClassicalElliptic.sectionChartRealSobolevCokerEquiv`), the latter because
  the range of the Fredholm realization is closed of finite codimension and the smooth sections
  are dense. Together they identify the determinant line `det (ker D) ⊗ (det (Γ(E') ⧸ D Γ(E)))^*`
  of `D` with the determinant line of the realization
  (`TauCeti.IsSectionClassicalElliptic.sectionChartRealSobolevDetLineEquiv`, an instance of
  `ContinuousLinearMap.IsFredholm.detLineEquivOfRegularity`), and the index of the realization
  with the index of `D` on smooth sections
  (`TauCeti.IsSectionClassicalElliptic.index_sectionChartRealSobolevExtension_eq_index`).
* **The Sobolev scale.** For `s ≤ u`, if the realization at the order `s` maps `x` into
  `H^(u - m)(M; E') ⊆ H^(s - m)(M; E')`, then `x` lies in `H^u(M; E) ⊆ H^s(M; E)`
  (`TauCeti.IsSectionClassicalElliptic.exists_sectionChartRealSobolevInclusion_eq`), by elliptic
  regularity for `D_ℂ` and because a fixed point of conjugation stays one under the injective
  inclusion. So the realizations at the orders `u` and `s` and the inclusions form a regularity
  square, and the identification of the determinant line of `D` on smooth sections with that of
  the realization at the order `s` factors through the order `u`
  (`TauCeti.IsSectionClassicalElliptic.sectionChartRealSobolevDetLineEquiv_eq_trans`).
  An orientation read on smooth sections therefore does not depend on the Sobolev order as soon as
  the orientations of the realizations correspond under the inclusions.

These are the real counterparts of
`TauCeti.IsSectionClassicalElliptic.map_ker_sectionChartSobolevExtension`,
`TauCeti.IsSectionClassicalElliptic.sectionChartSobolevCokerEquiv` and
`TauCeti.IsSectionClassicalElliptic.index_sectionChartSobolevExtension_eq_index` for complex
operators. Through them an orientation of the determinant line of the real realization, such as
the canonical orientation of a compact perturbation of a complex-linear elliptic operator
(`TauCeti.IsComplexLinearMap.canonicalDetLineOrientation`), is read on the smooth kernel and on a
complement of the smooth range, for instance on harmonic forms.

## Main definitions

* `TauCeti.IsSectionClassicalElliptic.sectionChartRealSobolevKerEquiv`: `ker D ≃ ker` of the
  realization.
* `TauCeti.IsSectionClassicalElliptic.sectionChartRealSobolevCokerEquiv`:
  `Γ(E') ⧸ D Γ(E) ≃ coker` of the realization.
* `TauCeti.IsSectionClassicalElliptic.sectionChartRealSobolevDetLineEquiv`: `det D ≃ det` of the
  realization.

## Main results

* `TauCeti.IsSectionClassicalElliptic.exists_toSectionChartRealSobolevSpace_eq`: elliptic
  regularity for the real realization.
* `TauCeti.IsSectionClassicalElliptic.index_sectionChartRealSobolevExtension_eq_index`: the index
  of the real realization is the index of `D` on smooth sections.
* `TauCeti.IsSectionClassicalElliptic.exists_sectionChartRealSobolevInclusion_eq`: elliptic
  regularity for the real realization on the Sobolev scale.
* `TauCeti.IsSectionClassicalElliptic.sectionChartRealSobolevDetLineEquiv_eq_trans`: the
  identifications of the determinant line on smooth sections at two Sobolev orders are related by
  the inclusions.
-/

public section

noncomputable section

open Bundle TauCeti OpenPartialHomeomorph ContMDiffSection Module
open scoped ContDiff Manifold Distributions TensorProduct

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {E : M → Type*} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)] [FiberBundle F E]
  [VectorBundle ℝ F E] [ContMDiffVectorBundle ∞ F E 𝓘(ℝ, CoordinateSpace n)]
  [∀ x, TopologicalSpace (ℂ ⊗[ℝ] E x)] [∀ x, IsComplexificationTopology (E x)]
  {ι κ : Type*} [Fintype ι] [Fintype κ] {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
  (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
  (ψ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ))
  (t : ι → Trivialization F (π F E)) [∀ i, MemTrivializationAtlas (t i)]
  (ρ : ι → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯)
  (hρ : ∀ i, tsupport (ρ i) ⊆ (t i).complexification.baseSet)
  (b : Module.Basis κ ℂ (Complexification F))
  (hb : ∀ k, Complexification.conj F (b k) = b k)

/-! ### The real realization of a real elliptic operator -/

section Realization

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  {E' : M → Type*} [∀ x, AddCommGroup (E' x)] [∀ x, Module ℝ (E' x)]
  [TopologicalSpace (TotalSpace G E')] [∀ x, TopologicalSpace (E' x)] [FiberBundle G E']
  [VectorBundle ℝ G E'] [ContMDiffVectorBundle ∞ G E' 𝓘(ℝ, CoordinateSpace n)]
  [∀ x, TopologicalSpace (ℂ ⊗[ℝ] E' x)] [∀ x, IsComplexificationTopology (E' x)]
  {ι' κ' : Type*} [Fintype ι'] [Fintype κ'] {e' : ι' → OpenPartialHomeomorph M (CoordinateSpace n)}
  (he' : ∀ j, e' j ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
  (φ : ∀ j, 𝓓(⟨(e' j).target, (e' j).open_target⟩, ℝ))
  (t' : ι' → Trivialization G (π G E')) [∀ j, MemTrivializationAtlas (t' j)]
  (χ : ι' → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯)
  (hχ : ∀ j, tsupport (χ j) ⊆ (t' j).complexification.baseSet)
  (b' : Module.Basis κ' ℂ (Complexification G))
  (hb' : ∀ k, Complexification.conj G (b' k) = b' k)
  {D : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, E⟯ →ₗ[ℝ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); G, E'⟯}
  {m : ℝ}

variable [CompactSpace M]

/-- **Elliptic regularity for the real realization.** On a compact manifold, let `D` be a real
operator whose complexification is an elliptic classical pseudodifferential operator of order `m`.
If the real realization of `D` maps `x ∈ H^s(M; E)` to a smooth section `f` of `E'`, then `x` is a
smooth section `u` of `E` with `D u = f`. -/
theorem IsSectionClassicalElliptic.exists_toSectionChartRealSobolevSpace_eq
    (hD : complexifyLinearMap D ∈ sectionClassicalPseudodifferentialOperators m)
    (hDe : IsSectionClassicalElliptic m (complexifyLinearMap D))
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1)
    (hφ : ∀ x, ∑ j, (e' j).cutoffPullback (he' j) (φ j) 1 x = 1)
    (hχφ : ∀ j, ∀ y ∈ tsupport (φ j), χ j ((e' j).symm y) = 1) {s : ℝ}
    {x : sectionChartRealSobolevSpace he ψ t ρ hρ b hb s}
    {f : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); G, E'⟯}
    (hx : (sectionChartRealSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' hb hb'
        (complexifyLinearMap_conjEquiv D)
        (sectionChartSobolevExtension_toSectionChartSobolevSpace_of_mem hD hψ hρψ
          (le_refl (s - m)))) x = toSectionChartRealSobolevSpace he' φ t' χ hχ b' hb' (s - m) f) :
    ∃ u, toSectionChartRealSobolevSpace he ψ t ρ hρ b hb s u = x ∧ D u = f := by
  -- Elliptic regularity for the complexification makes `x` a smooth section `σ` of `ℂ ⊗ E`.
  obtain ⟨σ, hσx, hσ⟩ := hDe.exists_toSectionChartSobolevSpace_eq hD hψ hρψ hφ hχφ
    (by simpa using congrArg Subtype.val hx)
  -- It is real, `σ = 1 ⊗ u`, and then `1 ⊗ D u = D_ℂ σ = 1 ⊗ f`.
  obtain ⟨u, rfl, hu⟩ :=
    exists_oneTmulLinearMap_eq_and_toSectionChartRealSobolevSpace_eq he ψ t ρ hρ b hb hψ hρψ hσx
  refine ⟨u, hu, ?_⟩
  rw [complexifyLinearMap_oneTmulLinearMap] at hσ
  simpa using congrArg (realPartLinearMap 𝓘(ℝ, CoordinateSpace n) G ∞ E') hσ

/-- **The regularity hypothesis of the real realization.** On a compact manifold, let `D` be a
real operator whose complexification is an elliptic classical pseudodifferential operator of order
`m`. Every `x ∈ H^s(M; E)` that the real realization of `D` maps to a smooth section of `E'` is a
smooth section of `E`; this is the hypothesis `hreg` of `LinearMap.kerEquivOfRegularity` and
`LinearMap.cokerEquivOfRegularity` for the regularity square formed by `D`, its realization and
the inclusions of smooth real sections. -/
theorem IsSectionClassicalElliptic.exists_toSectionChartRealSobolevSpace_eq_of_apply_eq
    (hD : complexifyLinearMap D ∈ sectionClassicalPseudodifferentialOperators m)
    (hDe : IsSectionClassicalElliptic m (complexifyLinearMap D))
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1)
    (hφ : ∀ x, ∑ j, (e' j).cutoffPullback (he' j) (φ j) 1 x = 1)
    (hχφ : ∀ j, ∀ y ∈ tsupport (φ j), χ j ((e' j).symm y) = 1) (s : ℝ)
    (x : sectionChartRealSobolevSpace he ψ t ρ hρ b hb s)
    (f : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); G, E'⟯)
    (hx : (sectionChartRealSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' hb hb'
        (complexifyLinearMap_conjEquiv D)
        (sectionChartSobolevExtension_toSectionChartSobolevSpace_of_mem hD hψ hρψ
          (le_refl (s - m)))) x = toSectionChartRealSobolevSpace he' φ t' χ hχ b' hb' (s - m) f) :
    ∃ u, toSectionChartRealSobolevSpace he ψ t ρ hρ b hb s u = x :=
  (hDe.exists_toSectionChartRealSobolevSpace_eq he ψ t ρ hρ b hb he' φ t' χ hχ b' hb' hD hψ hρψ
    hφ hχφ hx).imp fun _ h ↦ h.1

/-- **The range of the real realization and the smooth sections span.** On a compact manifold,
let `D` be a real operator whose complexification is an elliptic classical pseudodifferential
operator of order `m`. The range of the real realization `H^s(M; E) → H^(s - m)(M; E')`, which is
closed of finite codimension, and the dense subspace of smooth real sections of `E'` together span
`H^(s - m)(M; E')`. -/
theorem IsSectionClassicalElliptic.range_sectionChartRealSobolevExtension_sup_range_eq_top
    (hD : complexifyLinearMap D ∈ sectionClassicalPseudodifferentialOperators m)
    (hDe : IsSectionClassicalElliptic m (complexifyLinearMap D))
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1)
    (hφ : ∀ x, ∑ j, (e' j).cutoffPullback (he' j) (φ j) 1 x = 1)
    (hχφ : ∀ j, ∀ y ∈ tsupport (φ j), χ j ((e' j).symm y) = 1) (s : ℝ) :
    LinearMap.range (sectionChartRealSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' hb hb'
        (complexifyLinearMap_conjEquiv D)
        (sectionChartSobolevExtension_toSectionChartSobolevSpace_of_mem hD hψ hρψ
          (le_refl (s - m)))).toLinearMap ⊔
      LinearMap.range (toSectionChartRealSobolevSpace he' φ t' χ hχ b' hb' (s - m)) = ⊤ :=
  (isFredholm_sectionChartRealSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' hb hb' _ _
    (hDe.isFredholm_sectionChartSobolevExtension hD hψ hρψ hφ hχφ s)).range_sup_range_eq_top
      (denseRange_toSectionChartRealSobolevSpace he' φ t' χ hχ b' hb' (s - m))

/-- **The kernel of the real realization.** On a compact manifold, let `D` be a real operator
whose complexification is an elliptic classical pseudodifferential operator of order `m`. The
inclusion of smooth real sections identifies the kernel of `D` on smooth sections with the kernel
of its real realization `H^s(M; E) → H^(s - m)(M; E')`, for every real `s`. -/
def IsSectionClassicalElliptic.sectionChartRealSobolevKerEquiv
    (hD : complexifyLinearMap D ∈ sectionClassicalPseudodifferentialOperators m)
    (hDe : IsSectionClassicalElliptic m (complexifyLinearMap D))
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1)
    (hφ : ∀ x, ∑ j, (e' j).cutoffPullback (he' j) (φ j) 1 x = 1)
    (hχφ : ∀ j, ∀ y ∈ tsupport (φ j), χ j ((e' j).symm y) = 1) (s : ℝ) :
    LinearMap.ker D ≃ₗ[ℝ]
      LinearMap.ker (sectionChartRealSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' hb hb'
        (complexifyLinearMap_conjEquiv D)
        (sectionChartSobolevExtension_toSectionChartSobolevSpace_of_mem hD hψ hρψ
          (le_refl (s - m)))).toLinearMap :=
  LinearMap.kerEquivOfRegularity
    (sectionChartRealSobolevExtension_toSectionChartRealSobolevSpace he ψ t ρ hρ b hb he' φ t' χ hχ
      b' hb' hD hψ hρψ s)
    (toSectionChartRealSobolevSpace_injective he ψ t ρ hρ b hb hψ hρψ s)
    (toSectionChartRealSobolevSpace_injective he' φ t' χ hχ b' hb' hφ hχφ (s - m))
    (hDe.exists_toSectionChartRealSobolevSpace_eq_of_apply_eq he ψ t ρ hρ b hb he' φ t' χ hχ b'
      hb' hD hψ hρψ hφ hχφ s)

/-- `TauCeti.IsSectionClassicalElliptic.sectionChartRealSobolevKerEquiv` is the inclusion of
smooth real sections. -/
@[simp]
theorem IsSectionClassicalElliptic.coe_sectionChartRealSobolevKerEquiv_apply
    (hD : complexifyLinearMap D ∈ sectionClassicalPseudodifferentialOperators m)
    (hDe : IsSectionClassicalElliptic m (complexifyLinearMap D))
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1)
    (hφ : ∀ x, ∑ j, (e' j).cutoffPullback (he' j) (φ j) 1 x = 1)
    (hχφ : ∀ j, ∀ y ∈ tsupport (φ j), χ j ((e' j).symm y) = 1) (s : ℝ) (u : LinearMap.ker D) :
    (hDe.sectionChartRealSobolevKerEquiv he ψ t ρ hρ b hb he' φ t' χ hχ b' hb' hD hψ hρψ hφ hχφ s
        u : sectionChartRealSobolevSpace he ψ t ρ hρ b hb s) =
      toSectionChartRealSobolevSpace he ψ t ρ hρ b hb s u :=
  LinearMap.coe_kerEquivOfRegularity_apply _ _ _ _ u

/-- **The cokernel of the real realization.** On a compact manifold, let `D` be a real operator
whose complexification is an elliptic classical pseudodifferential operator of order `m`. The
inclusion of smooth real sections of `E'` induces a linear equivalence from the cokernel
`Γ(E') ⧸ D Γ(E)` of `D` on smooth sections onto the cokernel of its real realization
`H^s(M; E) → H^(s - m)(M; E')`, for every real `s`. -/
def IsSectionClassicalElliptic.sectionChartRealSobolevCokerEquiv
    (hD : complexifyLinearMap D ∈ sectionClassicalPseudodifferentialOperators m)
    (hDe : IsSectionClassicalElliptic m (complexifyLinearMap D))
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1)
    (hφ : ∀ x, ∑ j, (e' j).cutoffPullback (he' j) (φ j) 1 x = 1)
    (hχφ : ∀ j, ∀ y ∈ tsupport (φ j), χ j ((e' j).symm y) = 1) (s : ℝ) :
    (Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); G, E'⟯ ⧸ LinearMap.range D) ≃ₗ[ℝ]
      sectionChartRealSobolevSpace he' φ t' χ hχ b' hb' (s - m) ⧸
        LinearMap.range (sectionChartRealSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' hb hb'
        (complexifyLinearMap_conjEquiv D)
        (sectionChartSobolevExtension_toSectionChartSobolevSpace_of_mem hD hψ hρψ
          (le_refl (s - m)))).toLinearMap :=
  LinearMap.cokerEquivOfRegularity
    (sectionChartRealSobolevExtension_toSectionChartRealSobolevSpace he ψ t ρ hρ b hb he' φ t' χ hχ
      b' hb' hD hψ hρψ s)
    (toSectionChartRealSobolevSpace_injective he' φ t' χ hχ b' hb' hφ hχφ (s - m))
    (hDe.exists_toSectionChartRealSobolevSpace_eq_of_apply_eq he ψ t ρ hρ b hb he' φ t' χ hχ b'
      hb' hD hψ hρψ hφ hχφ s)
    (hDe.range_sectionChartRealSobolevExtension_sup_range_eq_top he ψ t ρ hρ b hb he' φ t' χ hχ b'
      hb' hD hψ hρψ hφ hχφ s)

/-- `TauCeti.IsSectionClassicalElliptic.sectionChartRealSobolevCokerEquiv` sends the class of a
smooth section `f` of `E'` to the class of `1 ⊗ f` in `H^(s - m)(M; E')`. -/
@[simp]
theorem IsSectionClassicalElliptic.sectionChartRealSobolevCokerEquiv_mk
    (hD : complexifyLinearMap D ∈ sectionClassicalPseudodifferentialOperators m)
    (hDe : IsSectionClassicalElliptic m (complexifyLinearMap D))
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1)
    (hφ : ∀ x, ∑ j, (e' j).cutoffPullback (he' j) (φ j) 1 x = 1)
    (hχφ : ∀ j, ∀ y ∈ tsupport (φ j), χ j ((e' j).symm y) = 1) (s : ℝ)
    (f : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); G, E'⟯) :
    hDe.sectionChartRealSobolevCokerEquiv he ψ t ρ hρ b hb he' φ t' χ hχ b' hb' hD hψ hρψ hφ hχφ s
        (Submodule.Quotient.mk f) =
      Submodule.Quotient.mk (toSectionChartRealSobolevSpace he' φ t' χ hχ b' hb' (s - m) f) := by
  simp only [sectionChartRealSobolevCokerEquiv, LinearMap.cokerEquivOfRegularity_mk]

/-- **The determinant line of the real realization.** On a compact manifold, let `D` be a real
operator whose complexification is an elliptic classical pseudodifferential operator of order `m`.
The inclusions of smooth real sections identify the determinant line
`det (ker D) ⊗ (det (Γ(E') ⧸ D Γ(E)))^*` of `D` on smooth sections with the determinant line of its
real realization `H^s(M; E) → H^(s - m)(M; E')`, through
`TauCeti.IsSectionClassicalElliptic.sectionChartRealSobolevKerEquiv` on kernels and
`TauCeti.IsSectionClassicalElliptic.sectionChartRealSobolevCokerEquiv` on cokernels. It is the
identification of the regularity square formed by `D`, its realization and the inclusions
(`ContinuousLinearMap.IsFredholm.detLineEquivOfRegularity`). -/
def IsSectionClassicalElliptic.sectionChartRealSobolevDetLineEquiv
    (hD : complexifyLinearMap D ∈ sectionClassicalPseudodifferentialOperators m)
    (hDe : IsSectionClassicalElliptic m (complexifyLinearMap D))
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1)
    (hφ : ∀ x, ∑ j, (e' j).cutoffPullback (he' j) (φ j) 1 x = 1)
    (hχφ : ∀ j, ∀ y ∈ tsupport (φ j), χ j ((e' j).symm y) = 1) (s : ℝ) :
    D.detLine ≃ₗ[ℝ] (sectionChartRealSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' hb hb'
        (complexifyLinearMap_conjEquiv D)
        (sectionChartSobolevExtension_toSectionChartSobolevSpace_of_mem hD hψ hρψ
          (le_refl (s - m)))).toLinearMap.detLine :=
  (isFredholm_sectionChartRealSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' hb hb'
    (complexifyLinearMap_conjEquiv D)
    (sectionChartSobolevExtension_toSectionChartSobolevSpace_of_mem hD hψ hρψ (le_refl (s - m)))
    (hDe.isFredholm_sectionChartSobolevExtension hD hψ hρψ hφ hχφ s)).detLineEquivOfRegularity
    (sectionChartRealSobolevExtension_toSectionChartRealSobolevSpace he ψ t ρ hρ b hb he' φ t' χ hχ
      b' hb' hD hψ hρψ s)
    (toSectionChartRealSobolevSpace_injective he ψ t ρ hρ b hb hψ hρψ s)
    (toSectionChartRealSobolevSpace_injective he' φ t' χ hχ b' hb' hφ hχφ (s - m))
    (denseRange_toSectionChartRealSobolevSpace he' φ t' χ hχ b' hb' (s - m))
    (hDe.exists_toSectionChartRealSobolevSpace_eq_of_apply_eq he ψ t ρ hρ b hb he' φ t' χ hχ b'
      hb' hD hψ hρψ hφ hχφ s)

/-- `TauCeti.IsSectionClassicalElliptic.sectionChartRealSobolevDetLineEquiv` is the
identification of determinant lines of the regularity square formed by `D`, its real realization
and the inclusions of smooth real sections
(`ContinuousLinearMap.IsFredholm.detLineEquivOfRegularity`). -/
theorem IsSectionClassicalElliptic.sectionChartRealSobolevDetLineEquiv_def
    (hD : complexifyLinearMap D ∈ sectionClassicalPseudodifferentialOperators m)
    (hDe : IsSectionClassicalElliptic m (complexifyLinearMap D))
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1)
    (hφ : ∀ x, ∑ j, (e' j).cutoffPullback (he' j) (φ j) 1 x = 1)
    (hχφ : ∀ j, ∀ y ∈ tsupport (φ j), χ j ((e' j).symm y) = 1) (s : ℝ) :
    hDe.sectionChartRealSobolevDetLineEquiv he ψ t ρ hρ b hb he' φ t' χ hχ b' hb' hD hψ hρψ hφ hχφ
        s =
      (isFredholm_sectionChartRealSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' hb hb'
        (complexifyLinearMap_conjEquiv D)
        (sectionChartSobolevExtension_toSectionChartSobolevSpace_of_mem hD hψ hρψ
          (le_refl (s - m)))
        (hDe.isFredholm_sectionChartSobolevExtension hD hψ hρψ hφ hχφ s)).detLineEquivOfRegularity
        (sectionChartRealSobolevExtension_toSectionChartRealSobolevSpace he ψ t ρ hρ b hb he' φ t'
          χ hχ b' hb' hD hψ hρψ s)
        (toSectionChartRealSobolevSpace_injective he ψ t ρ hρ b hb hψ hρψ s)
        (toSectionChartRealSobolevSpace_injective he' φ t' χ hχ b' hb' hφ hχφ (s - m))
        (denseRange_toSectionChartRealSobolevSpace he' φ t' χ hχ b' hb' (s - m))
        (hDe.exists_toSectionChartRealSobolevSpace_eq_of_apply_eq he ψ t ρ hρ b hb he' φ t' χ hχ b'
          hb' hD hψ hρψ hφ hχφ s) :=
  (rfl)

/-- `TauCeti.IsSectionClassicalElliptic.sectionChartRealSobolevDetLineEquiv` is the isomorphism of
determinant lines induced by the isomorphisms of kernels and cokernels. -/
theorem IsSectionClassicalElliptic.sectionChartRealSobolevDetLineEquiv_eq_detLineCongrKerCoker
    (hD : complexifyLinearMap D ∈ sectionClassicalPseudodifferentialOperators m)
    (hDe : IsSectionClassicalElliptic m (complexifyLinearMap D))
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1)
    (hφ : ∀ x, ∑ j, (e' j).cutoffPullback (he' j) (φ j) 1 x = 1)
    (hχφ : ∀ j, ∀ y ∈ tsupport (φ j), χ j ((e' j).symm y) = 1) (s : ℝ) :
    hDe.sectionChartRealSobolevDetLineEquiv he ψ t ρ hρ b hb he' φ t' χ hχ b' hb' hD hψ hρψ hφ hχφ
        s =
      LinearMap.detLineCongrKerCoker
        (hDe.sectionChartRealSobolevKerEquiv he ψ t ρ hρ b hb he' φ t' χ hχ b' hb' hD hψ hρψ hφ
          hχφ s)
        (hDe.sectionChartRealSobolevCokerEquiv he ψ t ρ hρ b hb he' φ t' χ hχ b' hb' hD hψ hρψ hφ
          hχφ s) :=
  (hDe.sectionChartRealSobolevDetLineEquiv_def he ψ t ρ hρ b hb he' φ t' χ hχ b' hb' hD hψ hρψ hφ
    hχφ s).trans (ContinuousLinearMap.IsFredholm.detLineEquivOfRegularity_def _ _ _ _ _ _)

/-- **The index of the real realization is the index on smooth sections.** On a compact manifold,
the real realization `H^s(M; E) → H^(s - m)(M; E')` of a real operator `D` whose complexification
is an elliptic classical pseudodifferential operator of order `m` has the index
`dim ker D - dim (Γ(E') ⧸ D Γ(E))` of `D` acting on smooth sections, for every real `s`. -/
theorem IsSectionClassicalElliptic.index_sectionChartRealSobolevExtension_eq_index
    (hD : complexifyLinearMap D ∈ sectionClassicalPseudodifferentialOperators m)
    (hDe : IsSectionClassicalElliptic m (complexifyLinearMap D))
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1)
    (hφ : ∀ x, ∑ j, (e' j).cutoffPullback (he' j) (φ j) 1 x = 1)
    (hχφ : ∀ j, ∀ y ∈ tsupport (φ j), χ j ((e' j).symm y) = 1) (s : ℝ) :
    (sectionChartRealSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' hb hb'
        (complexifyLinearMap_conjEquiv D)
        (sectionChartSobolevExtension_toSectionChartSobolevSpace_of_mem hD hψ hρψ
          (le_refl (s - m)))).toLinearMap.index = D.index :=
  (LinearMap.index_eq_of_regularity
    (sectionChartRealSobolevExtension_toSectionChartRealSobolevSpace he ψ t ρ hρ b hb he' φ t' χ hχ
      b' hb' hD hψ hρψ s)
    (toSectionChartRealSobolevSpace_injective he ψ t ρ hρ b hb hψ hρψ s)
    (toSectionChartRealSobolevSpace_injective he' φ t' χ hχ b' hb' hφ hχφ (s - m))
    (hDe.exists_toSectionChartRealSobolevSpace_eq_of_apply_eq he ψ t ρ hρ b hb he' φ t' χ hχ b'
      hb' hD hψ hρψ hφ hχφ s)
    (hDe.range_sectionChartRealSobolevExtension_sup_range_eq_top he ψ t ρ hρ b hb he' φ t' χ hχ b'
      hb' hD hψ hρψ hφ hχφ s)).symm

/-! ### Independence of the Sobolev order -/

/-- **Elliptic regularity for the real realization on the Sobolev scale.** On a compact manifold,
let `D` be a real operator whose complexification is an elliptic classical pseudodifferential
operator of order `m`, and let `s ≤ u`. If the real realization `H^s(M; E) → H^(s - m)(M; E')` of
`D` maps `x` into `H^(u - m)(M; E') ⊆ H^(s - m)(M; E')`, then `x` lies in
`H^u(M; E) ⊆ H^s(M; E)`. -/
theorem IsSectionClassicalElliptic.exists_sectionChartRealSobolevInclusion_eq
    (hD : complexifyLinearMap D ∈ sectionClassicalPseudodifferentialOperators m)
    (hDe : IsSectionClassicalElliptic m (complexifyLinearMap D))
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1)
    (hφ : ∀ x, ∑ j, (e' j).cutoffPullback (he' j) (φ j) 1 x = 1)
    (hχφ : ∀ j, ∀ y ∈ tsupport (φ j), χ j ((e' j).symm y) = 1) {s u : ℝ} (hsu : s ≤ u)
    (x : sectionChartRealSobolevSpace he ψ t ρ hρ b hb s)
    (y : sectionChartRealSobolevSpace he' φ t' χ hχ b' hb' (u - m))
    (hxy : sectionChartRealSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' hb hb'
        (complexifyLinearMap_conjEquiv D)
        (sectionChartSobolevExtension_toSectionChartSobolevSpace_of_mem hD hψ hρψ
          (le_refl (s - m))) x =
      sectionChartRealSobolevInclusion he' φ t' χ hχ b' hb' (by linarith : s - m ≤ u - m) y) :
    ∃ x', sectionChartRealSobolevInclusion he ψ t ρ hρ b hb hsu x' = x := by
  -- Elliptic regularity for the complexification places `x` in `H^u(M; ℂ ⊗ E)`.
  obtain ⟨z, hz⟩ := hDe.exists_sectionChartSobolevInclusion_eq hD hψ hρψ hφ hχφ hsu
    (x := x.val) (y := y.val) (by simpa using congrArg Subtype.val hxy)
  -- Conjugation commutes with the injective inclusion and fixes `x`, so it fixes `z`.
  have hzr : z ∈ sectionChartRealSobolevSpace he ψ t ρ hρ b hb u := by
    rw [mem_sectionChartRealSobolevSpace_iff]
    refine sectionChartSobolevInclusion_injective he ψ (fun i ↦ (t i).complexification) ρ hρ b hsu
      ?_
    have h := DFunLike.congr_fun
      (sectionChartSobolevInclusion_comp_sectionChartSobolevConj he ψ t ρ hρ b hb hsu) z
    simp only [ContinuousLinearMap.coe_comp, Function.comp_apply,
      ContinuousLinearMap.coe_restrictScalars'] at h
    rw [h, hz]
    exact (mem_sectionChartRealSobolevSpace_iff he ψ t ρ hρ b hb).1 x.property
  exact ⟨⟨z, hzr⟩, Subtype.ext (by rw [coe_sectionChartRealSobolevInclusion_apply]; exact hz)⟩

/-- **The regularity hypothesis across Sobolev orders.** On a compact manifold, let `D` be a real
operator whose complexification is an elliptic classical pseudodifferential operator of order `m`,
and let `s ≤ u`. This is
`TauCeti.IsSectionClassicalElliptic.exists_sectionChartRealSobolevInclusion_eq` in the form of the
hypothesis `hreg` of `ContinuousLinearMap.IsFredholm.detLineEquivOfRegularity`, for the regularity
square formed by the real realizations of `D` at the orders `u` and `s` and the inclusions. -/
theorem IsSectionClassicalElliptic.exists_sectionChartRealSobolevInclusion_eq_of_apply_eq
    (hD : complexifyLinearMap D ∈ sectionClassicalPseudodifferentialOperators m)
    (hDe : IsSectionClassicalElliptic m (complexifyLinearMap D))
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1)
    (hφ : ∀ x, ∑ j, (e' j).cutoffPullback (he' j) (φ j) 1 x = 1)
    (hχφ : ∀ j, ∀ y ∈ tsupport (φ j), χ j ((e' j).symm y) = 1) {s u : ℝ} (hsu : s ≤ u)
    (x : sectionChartRealSobolevSpace he ψ t ρ hρ b hb s)
    (y : sectionChartRealSobolevSpace he' φ t' χ hχ b' hb' (u - m))
    (hxy : sectionChartRealSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' hb hb'
        (complexifyLinearMap_conjEquiv D)
        (sectionChartSobolevExtension_toSectionChartSobolevSpace_of_mem hD hψ hρψ
          (le_refl (s - m))) x =
      (sectionChartRealSobolevInclusion he' φ t' χ hχ b' hb'
        (by linarith : s - m ≤ u - m)).toLinearMap y) :
    ∃ x', (sectionChartRealSobolevInclusion he ψ t ρ hρ b hb hsu).toLinearMap x' = x :=
  hDe.exists_sectionChartRealSobolevInclusion_eq he ψ t ρ hρ b hb he' φ t' χ hχ b' hb' hD hψ hρψ
    hφ hχφ hsu x y hxy

/-- **The determinant line on smooth sections across Sobolev orders.** On a compact manifold, let
`D` be a real operator whose complexification is an elliptic classical pseudodifferential operator
of order `m`, and let `s ≤ u`. The identification of the determinant line of `D` on smooth sections
with that of its real realization at the order `s`
(`TauCeti.IsSectionClassicalElliptic.sectionChartRealSobolevDetLineEquiv`) is the identification
at the order `u`, followed by the identification of the regularity square formed by the real
realizations at the orders `u` and `s` and the inclusions `H^u ⊆ H^s`, `H^(u - m) ⊆ H^(s - m)`
(`ContinuousLinearMap.IsFredholm.detLineEquivOfRegularity`): the composite square is the regularity
square of the order `s` (`ContinuousLinearMap.IsFredholm.detLineEquivOfRegularity_trans`). -/
theorem IsSectionClassicalElliptic.sectionChartRealSobolevDetLineEquiv_eq_trans
    (hD : complexifyLinearMap D ∈ sectionClassicalPseudodifferentialOperators m)
    (hDe : IsSectionClassicalElliptic m (complexifyLinearMap D))
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1)
    (hφ : ∀ x, ∑ j, (e' j).cutoffPullback (he' j) (φ j) 1 x = 1)
    (hχφ : ∀ j, ∀ y ∈ tsupport (φ j), χ j ((e' j).symm y) = 1) {s u : ℝ} (hsu : s ≤ u) :
    hDe.sectionChartRealSobolevDetLineEquiv he ψ t ρ hρ b hb he' φ t' χ hχ b' hb' hD hψ hρψ hφ hχφ
        s =
      (hDe.sectionChartRealSobolevDetLineEquiv he ψ t ρ hρ b hb he' φ t' χ hχ b' hb' hD hψ hρψ hφ
          hχφ u).trans
        ((isFredholm_sectionChartRealSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' hb hb'
          (complexifyLinearMap_conjEquiv D)
          (sectionChartSobolevExtension_toSectionChartSobolevSpace_of_mem hD hψ hρψ
            (le_refl (s - m)))
          (hDe.isFredholm_sectionChartSobolevExtension hD hψ hρψ hφ hχφ
            s)).detLineEquivOfRegularity
          (i := (sectionChartRealSobolevInclusion he ψ t ρ hρ b hb hsu).toLinearMap)
          (j := (sectionChartRealSobolevInclusion he' φ t' χ hχ b' hb'
            (by linarith : s - m ≤ u - m)).toLinearMap)
          (sectionChartRealSobolevExtension_sectionChartRealSobolevInclusion he ψ t ρ hρ b hb he' φ
            t' χ hχ b' hb' hD hψ hρψ hsu)
          (sectionChartRealSobolevInclusion_injective he ψ t ρ hρ b hb hsu)
          (sectionChartRealSobolevInclusion_injective he' φ t' χ hχ b' hb' _)
          (denseRange_sectionChartRealSobolevInclusion he' φ t' χ hχ b' hb' _)
          (hDe.exists_sectionChartRealSobolevInclusion_eq_of_apply_eq he ψ t ρ hρ b hb he' φ t' χ
            hχ b' hb' hD hψ hρψ hφ hχφ hsu)) :=
  Eq.symm <| ContinuousLinearMap.IsFredholm.detLineEquivOfRegularity_trans _ _ _ _ _ _ _ _ _ _ _ _
    (fun u ↦ sectionChartRealSobolevInclusion_toSectionChartRealSobolevSpace he ψ t ρ hρ b hb hsu u)
    (fun f ↦ sectionChartRealSobolevInclusion_toSectionChartRealSobolevSpace he' φ t' χ hχ b' hb'
      _ f) _ _ _ _ _

end Realization

end TauCeti
