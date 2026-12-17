/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Fredholm
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Sobolev.Real
public import TauCeti.LinearAlgebra.Determinant.Line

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

* **Smooth real sections in the real Sobolev space.** A smooth section `u` of `E` gives the element
  `1 ⊗ u` of the real Sobolev space `H^s(M; E)`
  (`TauCeti.toSectionChartRealSobolevSpace`), injectively. These elements are dense
  (`TauCeti.denseRange_toSectionChartRealSobolevSpace`): the real part `(x + conj x) / 2` is a
  continuous projection onto `H^s(M; E)` (`ContinuousLinearMap.equivEigenspaceProd`), and it
  carries the dense smooth sections of `ℂ ⊗ E` to the real parts of those sections. A smooth
  section of `ℂ ⊗ E` which lies in `H^s(M; E)` is the complexification of a smooth section of `E`
  (`TauCeti.exists_oneTmulLinearMap_eq_and_toSectionChartRealSobolevSpace_eq`), since
  the inclusion of smooth sections commutes with conjugation and is injective.
* **Regularity.** The real realization agrees with `D` on smooth sections
  (`TauCeti.sectionChartRealSobolevExtension_toSectionChartRealSobolevSpace`), and if it maps
  `x ∈ H^s(M; E)` to a smooth section `f`, then `x` is a smooth solution of `D u = f`
  (`TauCeti.IsSectionClassicalElliptic.exists_toSectionChartRealSobolevSpace_eq`): elliptic
  regularity for `D_ℂ` (`TauCeti.IsSectionClassicalElliptic.exists_toSectionChartSobolevSpace_eq`)
  makes `x` a smooth section of `ℂ ⊗ E`, which is real by the previous point.
* **Kernel, cokernel and determinant line.** Consequently the inclusion of smooth sections
  identifies the kernel of `D` with that of the realization
  (`TauCeti.IsSectionClassicalElliptic.kerRealSobolevEquiv`) and the cokernel
  `Γ(E') ⧸ D Γ(E)` with that of the realization
  (`TauCeti.IsSectionClassicalElliptic.cokerRealSobolevEquiv`), the latter because the range of
  the Fredholm realization is closed of finite codimension and the smooth sections are dense.
  Together they identify the determinant line `det (ker D) ⊗ (det (Γ(E') ⧸ D Γ(E)))^*` of `D` with
  the determinant line of the realization
  (`TauCeti.IsSectionClassicalElliptic.detLineRealSobolevEquiv`), and the index of the realization
  with the index of `D` on smooth sections
  (`TauCeti.IsSectionClassicalElliptic.index_sectionChartRealSobolevExtension_eq_index`).

These are the real counterparts of
`TauCeti.IsSectionClassicalElliptic.map_ker_sectionChartSobolevExtension`,
`TauCeti.IsSectionClassicalElliptic.sectionChartSobolevCokerEquiv` and
`TauCeti.IsSectionClassicalElliptic.index_sectionChartSobolevExtension_eq_index` for complex
operators. Through them an orientation of the determinant line of the real realization, such as
the canonical orientation of a compact perturbation of a complex-linear elliptic operator
(`TauCeti.IsComplexLinearMap.canonicalDetLineOrientation`), is read on the smooth kernel and on a
complement of the smooth range, for instance on harmonic forms.

## Main definitions

* `TauCeti.toSectionChartRealSobolevSpace`: a smooth section of `E` in the real Sobolev space.
* `TauCeti.IsSectionClassicalElliptic.kerRealSobolevEquiv`: `ker D ≃ ker` of the realization.
* `TauCeti.IsSectionClassicalElliptic.cokerRealSobolevEquiv`: `Γ(E') ⧸ D Γ(E) ≃ coker` of the
  realization.
* `TauCeti.IsSectionClassicalElliptic.detLineRealSobolevEquiv`: `det D ≃ det` of the realization.

## Main results

* `TauCeti.denseRange_toSectionChartRealSobolevSpace`: smooth real sections are dense in the real
  Sobolev space.
* `TauCeti.IsSectionClassicalElliptic.exists_toSectionChartRealSobolevSpace_eq`: elliptic
  regularity for the real realization.
* `TauCeti.IsSectionClassicalElliptic.index_sectionChartRealSobolevExtension_eq_index`: the index
  of the real realization is the index of `D` on smooth sections.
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

/-! ### Smooth real sections in the real Sobolev space -/

/-- **A smooth real section in the real Sobolev space**: the smooth section `1 ⊗ u` of `ℂ ⊗ E`,
an element of `H^s(M; ℂ ⊗ E)` fixed by conjugation, that is an element of the real Sobolev space
`H^s(M; E)` (`TauCeti.sectionChartRealSobolevSpace`). -/
def toSectionChartRealSobolevSpace (s : ℝ) :
    Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, E⟯ →ₗ[ℝ] sectionChartRealSobolevSpace he ψ t ρ hρ b hb s :=
  LinearMap.codRestrict _
    ((toSectionChartSobolevSpace he ψ (fun i ↦ (t i).complexification) ρ hρ b s).restrictScalars
      ℝ ∘ₗ oneTmulLinearMap 𝓘(ℝ, CoordinateSpace n) F ∞ E)
    (toSectionChartSobolevSpace_oneTmulLinearMap_mem_sectionChartRealSobolevSpace he ψ t ρ hρ b hb
      s)

omit [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] in
@[simp]
theorem coe_toSectionChartRealSobolevSpace_apply (s : ℝ)
    (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, E⟯) :
    (toSectionChartRealSobolevSpace he ψ t ρ hρ b hb s u :
        sectionChartSobolevSpace he ψ (fun i ↦ (t i).complexification) ρ hρ b s) =
      toSectionChartSobolevSpace he ψ (fun i ↦ (t i).complexification) ρ hρ b s
        (oneTmulLinearMap 𝓘(ℝ, CoordinateSpace n) F ∞ E u) :=
  (rfl)

omit [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] in
/-- The inclusion of smooth real sections into the real Sobolev space is injective: the inclusion
of smooth sections of `ℂ ⊗ E` is injective, and `1 ⊗ u` determines `u` as its real part. -/
theorem toSectionChartRealSobolevSpace_injective
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1) (s : ℝ) :
    Function.Injective (toSectionChartRealSobolevSpace he ψ t ρ hρ b hb s) := by
  intro u v huv
  have h := toSectionChartSobolevSpace_injective he ψ (fun i ↦ (t i).complexification) ρ hρ b hψ
    hρψ s (congrArg Subtype.val huv)
  simpa using congrArg (realPartLinearMap 𝓘(ℝ, CoordinateSpace n) F ∞ E) h

omit [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] in
/-- **Smooth sections of `ℂ ⊗ E` in the real Sobolev space are real.** If the smooth section `σ` of
`ℂ ⊗ E`, as an element of `H^s(M; ℂ ⊗ E)`, is an element `x` of the real Sobolev space, then it is
`1 ⊗ u` for a smooth section `u` of `E` (its real part), and `x` is the inclusion of `u`. -/
theorem exists_oneTmulLinearMap_eq_and_toSectionChartRealSobolevSpace_eq
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1) {s : ℝ}
    {x : sectionChartRealSobolevSpace he ψ t ρ hρ b hb s}
    {σ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); Complexification F, fun x ↦ ℂ ⊗[ℝ] E x⟯}
    (hσ : toSectionChartSobolevSpace he ψ (fun i ↦ (t i).complexification) ρ hρ b s σ = x) :
    ∃ u, oneTmulLinearMap 𝓘(ℝ, CoordinateSpace n) F ∞ E u = σ ∧
      toSectionChartRealSobolevSpace he ψ t ρ hρ b hb s u = x := by
  -- Conjugation commutes with the inclusion and fixes `x`, so `conj σ = σ`.
  have hconj : conjEquiv 𝓘(ℝ, CoordinateSpace n) F ∞ E σ = σ := by
    refine toSectionChartSobolevSpace_injective he ψ (fun i ↦ (t i).complexification) ρ hρ b hψ
      hρψ s ?_
    rw [← sectionChartSobolevConj_toSectionChartSobolevSpace he ψ t ρ hρ b hb, hσ]
    exact (mem_sectionChartRealSobolevSpace_iff he ψ t ρ hρ b hb).1 x.property
  have hre := oneTmulLinearMap_realPartLinearMap_of_conjEquiv_eq hconj
  exact ⟨_, hre, Subtype.ext (by rw [coe_toSectionChartRealSobolevSpace_apply, hre, hσ])⟩

omit [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] in
/-- **Smooth real sections are dense in the real Sobolev space** `H^s(M; E)`: the projection
`x ↦ (x + conj x) / 2` of `H^s(M; ℂ ⊗ E)` onto its `1`-eigenspace for conjugation
(`ContinuousLinearMap.equivEigenspaceProd`) is continuous and onto `H^s(M; E)`, and it maps the
dense smooth sections of `ℂ ⊗ E` to the inclusions of their real parts. -/
theorem denseRange_toSectionChartRealSobolevSpace (s : ℝ) :
    DenseRange (toSectionChartRealSobolevSpace he ψ t ρ hρ b hb s) := by
  set σ := sectionChartSobolevConj he ψ t ρ hρ b hb s
  have hσ := sectionChartSobolevConj_involutive he ψ t ρ hρ b hb s
  set P := ContinuousLinearMap.fst ℝ _ _ ∘L
    (ContinuousLinearMap.equivEigenspaceProd σ hσ).toContinuousLinearMap
  have hP (x) : (P x : sectionChartSobolevSpace he ψ (fun i ↦ (t i).complexification) ρ hρ b s) =
      (2⁻¹ : ℝ) • (x + σ x) :=
    ContinuousLinearMap.coe_equivEigenspaceProd_fst σ hσ x
  -- `P` fixes the real Sobolev space, so it is onto.
  have hsurj : Function.Surjective P := fun x ↦
    ⟨x, Subtype.ext <| by
      rw [hP, (mem_sectionChartRealSobolevSpace_iff he ψ t ρ hρ b hb).1 x.property, ← two_smul ℝ,
        smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]⟩
  refine (hsurj.denseRange.comp
    (denseRange_toSectionChartSobolevSpace he ψ (fun i ↦ (t i).complexification) ρ hρ b s)
    P.continuous).mono ?_
  rintro _ ⟨u, rfl⟩
  refine ⟨realPartLinearMap 𝓘(ℝ, CoordinateSpace n) F ∞ E u, Subtype.ext ?_⟩
  -- `u + conj u = 1 ⊗ (2 re u)`, as the real and imaginary parts show.
  have h : u + conjEquiv 𝓘(ℝ, CoordinateSpace n) F ∞ E u =
      oneTmulLinearMap 𝓘(ℝ, CoordinateSpace n) F ∞ E
        (realPartLinearMap 𝓘(ℝ, CoordinateSpace n) F ∞ E u +
          realPartLinearMap 𝓘(ℝ, CoordinateSpace n) F ∞ E u) := by
    apply (ContMDiffSection.complexificationEquivProd 𝓘(ℝ, CoordinateSpace n) F ∞ E).injective
    simp only [map_add, ContMDiffSection.complexificationEquivProd_apply,
      realPartLinearMap_conjEquiv, imaginaryPartLinearMap_conjEquiv,
      realPartLinearMap_oneTmulLinearMap, imaginaryPartLinearMap_oneTmulLinearMap, Prod.mk_add_mk,
      add_neg_cancel, add_zero]
  rw [Function.comp_apply, hP, coe_toSectionChartRealSobolevSpace_apply,
    sectionChartSobolevConj_toSectionChartSobolevSpace, ← map_add, h, ← two_smul ℝ, map_smul,
    LinearMap.map_smul_of_tower, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]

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

/-- **The real realization agrees with `D` on smooth sections.** -/
@[simp]
theorem sectionChartRealSobolevExtension_toSectionChartRealSobolevSpace
    (hD : complexifyLinearMap D ∈ sectionClassicalPseudodifferentialOperators m)
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1) (s : ℝ)
    (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, E⟯) :
    (sectionChartRealSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' hb hb'
        (complexifyLinearMap_conjEquiv D)
        (sectionChartSobolevExtension_toSectionChartSobolevSpace_of_mem hD hψ hρψ
          (le_refl (s - m))))
      (toSectionChartRealSobolevSpace he ψ t ρ hρ b hb s u) =
      toSectionChartRealSobolevSpace he' φ t' χ hχ b' hb' (s - m) (D u) := by
  apply Subtype.ext
  rw [coe_sectionChartRealSobolevExtension_apply, coe_toSectionChartRealSobolevSpace_apply,
    coe_toSectionChartRealSobolevSpace_apply,
    sectionChartSobolevExtension_toSectionChartSobolevSpace_of_mem hD hψ hρψ (le_refl (s - m)),
    complexifyLinearMap_oneTmulLinearMap]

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

/-- **The kernel of the real realization.** On a compact manifold, let `D` be a real operator
whose complexification is an elliptic classical pseudodifferential operator of order `m`. The
inclusion of smooth real sections identifies the kernel of `D` on smooth sections with the kernel
of its real realization `H^s(M; E) → H^(s - m)(M; E')`, for every real `s`. -/
def IsSectionClassicalElliptic.kerRealSobolevEquiv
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
    fun _ _ h ↦ (hDe.exists_toSectionChartRealSobolevSpace_eq he ψ t ρ hρ b hb he' φ t' χ hχ b' hb'
      hD hψ hρψ hφ hχφ h).imp fun _ h ↦ h.1

/-- `TauCeti.IsSectionClassicalElliptic.kerRealSobolevEquiv` is the inclusion of smooth real
sections. -/
@[simp]
theorem IsSectionClassicalElliptic.coe_kerRealSobolevEquiv_apply
    (hD : complexifyLinearMap D ∈ sectionClassicalPseudodifferentialOperators m)
    (hDe : IsSectionClassicalElliptic m (complexifyLinearMap D))
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1)
    (hφ : ∀ x, ∑ j, (e' j).cutoffPullback (he' j) (φ j) 1 x = 1)
    (hχφ : ∀ j, ∀ y ∈ tsupport (φ j), χ j ((e' j).symm y) = 1) (s : ℝ) (u : LinearMap.ker D) :
    (hDe.kerRealSobolevEquiv he ψ t ρ hρ b hb he' φ t' χ hχ b' hb' hD hψ hρψ hφ hχφ s u :
        sectionChartRealSobolevSpace he ψ t ρ hρ b hb s) =
      toSectionChartRealSobolevSpace he ψ t ρ hρ b hb s u :=
  LinearMap.coe_kerEquivOfRegularity_apply _ _ _ _ u

/-- The range of the real realization and the smooth real sections of `E'` span
`H^(s - m)(M; E')`: the range is closed of finite codimension, and the smooth real sections are
dense. -/
private theorem range_sup_range_toSectionChartRealSobolevSpace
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

/-- **The cokernel of the real realization.** On a compact manifold, let `D` be a real operator
whose complexification is an elliptic classical pseudodifferential operator of order `m`. The
inclusion of smooth real sections of `E'` induces a linear equivalence from the cokernel
`Γ(E') ⧸ D Γ(E)` of `D` on smooth sections onto the cokernel of its real realization
`H^s(M; E) → H^(s - m)(M; E')`, for every real `s`. -/
def IsSectionClassicalElliptic.cokerRealSobolevEquiv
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
    (fun _ _ h ↦ (hDe.exists_toSectionChartRealSobolevSpace_eq he ψ t ρ hρ b hb he' φ t' χ hχ b'
      hb' hD hψ hρψ hφ hχφ h).imp fun _ h ↦ h.1)
    (range_sup_range_toSectionChartRealSobolevSpace he ψ t ρ hρ b hb he' φ t' χ hχ b' hb' hD hDe
      hψ hρψ hφ hχφ s)

/-- `TauCeti.IsSectionClassicalElliptic.cokerRealSobolevEquiv` sends the class of a smooth section
`f` of `E'` to the class of `1 ⊗ f` in `H^(s - m)(M; E')`. -/
@[simp]
theorem IsSectionClassicalElliptic.cokerRealSobolevEquiv_mk
    (hD : complexifyLinearMap D ∈ sectionClassicalPseudodifferentialOperators m)
    (hDe : IsSectionClassicalElliptic m (complexifyLinearMap D))
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1)
    (hφ : ∀ x, ∑ j, (e' j).cutoffPullback (he' j) (φ j) 1 x = 1)
    (hχφ : ∀ j, ∀ y ∈ tsupport (φ j), χ j ((e' j).symm y) = 1) (s : ℝ)
    (f : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); G, E'⟯) :
    hDe.cokerRealSobolevEquiv he ψ t ρ hρ b hb he' φ t' χ hχ b' hb' hD hψ hρψ hφ hχφ s
        (Submodule.Quotient.mk f) =
      Submodule.Quotient.mk (toSectionChartRealSobolevSpace he' φ t' χ hχ b' hb' (s - m) f) := by
  simp only [cokerRealSobolevEquiv, LinearMap.cokerEquivOfRegularity_mk]

/-- **The determinant line of the real realization.** On a compact manifold, let `D` be a real
operator whose complexification is an elliptic classical pseudodifferential operator of order `m`.
The inclusions of smooth real sections identify the determinant line
`det (ker D) ⊗ (det (Γ(E') ⧸ D Γ(E)))^*` of `D` on smooth sections with the determinant line of its
real realization `H^s(M; E) → H^(s - m)(M; E')`, through
`TauCeti.IsSectionClassicalElliptic.kerRealSobolevEquiv` on kernels and
`TauCeti.IsSectionClassicalElliptic.cokerRealSobolevEquiv` on cokernels. -/
def IsSectionClassicalElliptic.detLineRealSobolevEquiv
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
  LinearMap.detLineCongrKerCoker
    (hDe.kerRealSobolevEquiv he ψ t ρ hρ b hb he' φ t' χ hχ b' hb' hD hψ hρψ hφ hχφ s)
    (hDe.cokerRealSobolevEquiv he ψ t ρ hρ b hb he' φ t' χ hχ b' hb' hD hψ hρψ hφ hχφ s)

/-- `TauCeti.IsSectionClassicalElliptic.detLineRealSobolevEquiv` is the isomorphism of
determinant lines induced by the isomorphisms of kernels and cokernels. -/
theorem IsSectionClassicalElliptic.detLineRealSobolevEquiv_def
    (hD : complexifyLinearMap D ∈ sectionClassicalPseudodifferentialOperators m)
    (hDe : IsSectionClassicalElliptic m (complexifyLinearMap D))
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1)
    (hφ : ∀ x, ∑ j, (e' j).cutoffPullback (he' j) (φ j) 1 x = 1)
    (hχφ : ∀ j, ∀ y ∈ tsupport (φ j), χ j ((e' j).symm y) = 1) (s : ℝ) :
    hDe.detLineRealSobolevEquiv he ψ t ρ hρ b hb he' φ t' χ hχ b' hb' hD hψ hρψ hφ hχφ s =
      LinearMap.detLineCongrKerCoker
        (hDe.kerRealSobolevEquiv he ψ t ρ hρ b hb he' φ t' χ hχ b' hb' hD hψ hρψ hφ hχφ s)
        (hDe.cokerRealSobolevEquiv he ψ t ρ hρ b hb he' φ t' χ hχ b' hb' hD hψ hρψ hφ hχφ s) :=
  (rfl)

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
    (fun _ _ h ↦ (hDe.exists_toSectionChartRealSobolevSpace_eq he ψ t ρ hρ b hb he' φ t' χ hχ b'
      hb' hD hψ hρψ hφ hχφ h).imp fun _ h ↦ h.1)
    (range_sup_range_toSectionChartRealSobolevSpace he ψ t ρ hρ b hb he' φ t' χ hχ b' hb' hD hDe
      hψ hρψ hφ hχφ s)).symm

end Realization

end TauCeti
