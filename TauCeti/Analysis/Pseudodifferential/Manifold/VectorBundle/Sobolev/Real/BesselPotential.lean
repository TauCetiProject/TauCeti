/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.BesselPotential.ChartSobolev
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Sobolev.Real
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.DifferentialOperator.ComplexStructure

/-!
# The real chart Sobolev space is the distributional Sobolev space

Let `E` be a real vector bundle on a closed manifold `M`. Its Sobolev space of order `s` has two
constructions in this library.

* The real chart Sobolev space `H^s(M; E)` (`TauCeti.sectionChartRealSobolevSpace`) is the space of
  fixed points of conjugation in the chart Sobolev space of the complexification `ℂ ⊗ E`. It is
  built from charts, trivializations, a basis of the fibre and cutoff functions.
* The space `H^s(A)` (`TauCeti.SquareChartPartition.sobolevSpace`) is a space of distributional
  sections of `E`, built from a square chart partition `A`.

This file identifies them, by an isomorphism which is the identity on smooth sections
(`TauCeti.SquareChartPartition.sectionChartRealSobolevSpaceEquiv`). For the complex bundle `ℂ ⊗ E`
the two constructions are identified by
`TauCeti.SquareChartPartition.sectionChartSobolevSpaceEquiv`. The inclusion `u ↦ 1 ⊗ u` of `E` in
`ℂ ⊗ E` and the real part `ℂ ⊗ E → E` are differential operators of order zero, so they act on the
distributional Sobolev spaces, and they restrict to mutually inverse maps between `H^s(A)` and the
fixed points of conjugation, because they do so on smooth sections, which are dense.

An isomorphism of `E` with another bundle `E'` then identifies `H^s(M; E)` with a distributional
Sobolev space of `E'`, and the identification is complex linear when the isomorphism of bundles is.
This compares two realizations of an elliptic operator written in different models of its bundles.

## Main definitions

* `TauCeti.SquareChartPartition.sectionChartRealSobolevSpaceEquiv`: the isomorphism
  `H^s(M; E) ≃ H^s(A)`.
* `TauCeti.SquareChartPartition.sectionChartRealSobolevSpaceMapEquiv`: the isomorphism
  `H^s(M; E) ≃ H^s(A')` given by an isomorphism of `E` with the bundle `E'` of `A'`.

## Main results

* `TauCeti.SquareChartPartition.`
  `sectionChartRealSobolevSpaceMapEquiv_sectionChartRealSobolevComplexStructure`: if the isomorphism
  of bundles intertwines almost complex structures of order zero, the isomorphism of Sobolev spaces
  intertwines their extensions.

## References

* M. E. Taylor, *Partial Differential Equations I: Basic Theory*, second edition, Applied
  Mathematical Sciences 115, Springer, 2011, Chapter 4.
-/

public section

noncomputable section

open Bundle Set TauCeti OpenPartialHomeomorph ContMDiffSection Module
open scoped ContDiff Manifold Distributions TensorProduct

namespace TauCeti.SquareChartPartition

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {E : M → Type*} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)] [FiberBundle F E]
  [VectorBundle ℝ F E] [ContMDiffVectorBundle ∞ F E 𝓘(ℝ, CoordinateSpace n)]
  [∀ x, TopologicalSpace (ℂ ⊗[ℝ] E x)] [∀ x, IsComplexificationTopology (E x)]

section BundleMaps

omit [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [FiniteDimensional ℝ F]
  [ContMDiffVectorBundle ∞ F E 𝓘(ℝ, CoordinateSpace n)]

/-- The inclusion `u ↦ 1 ⊗ u` of the sections of `E` in those of `ℂ ⊗ E` has order zero. -/
private theorem oneTmulLinearMap_mem_differentialOperators_zero :
    oneTmulLinearMap 𝓘(ℝ, CoordinateSpace n) F ∞ E ∈
      differentialOperators ℝ C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯ _ _ 0 :=
  mem_differentialOperators_zero_iff.2 fun f u ↦ by
    ext x
    simp

/-- The real part of sections of `ℂ ⊗ E` has order zero. -/
private theorem realPartLinearMap_mem_differentialOperators_zero :
    realPartLinearMap 𝓘(ℝ, CoordinateSpace n) F ∞ E ∈
      differentialOperators ℝ C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯ _ _ 0 :=
  mem_differentialOperators_zero_iff.2 fun f u ↦ by
    ext x
    simp

end BundleMaps

variable [CompactSpace M]
  {ι κ : Type*} [Fintype ι] [Fintype κ] {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
  (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
  (ψ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ))
  (t : ι → Trivialization F (π F E)) [∀ i, MemTrivializationAtlas (t i)]
  (ρ : ι → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯)
  (hρ : ∀ i, tsupport (ρ i) ⊆ (t i).complexification.baseSet)
  (b : Module.Basis κ ℂ (Complexification F))
  (hb : ∀ k, Complexification.conj F (b k) = b k)
  (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
  (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1)
  {ν μ : Type*} [Fintype ν] [Fintype μ]
  (A : SquareChartPartition ν 𝓘(ℝ, CoordinateSpace n) (F →L[ℝ] ℝ)
    (fun x ↦ E x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x))

/-- A square chart partition of the dual-density bundle of `ℂ ⊗ E`. -/
local notation "PartitionC" μ => SquareChartPartition μ 𝓘(ℝ, CoordinateSpace n)
  (Complexification F →L[ℝ] ℝ)
  (fun x : M ↦ (ℂ ⊗[ℝ] E x) →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x)

/-- The map `H^s(M; E) → H^s(A)`: the comparison of the Sobolev spaces of `ℂ ⊗ E`, followed by the
real part. -/
private def ofChartReal (C : PartitionC μ) (s : ℝ) :
    sectionChartRealSobolevSpace he ψ t ρ hρ b hb s →L[ℝ] A.sobolevSpace s :=
  C.sobolevDifferentialOperatorCLM A realPartLinearMap_mem_differentialOperators_zero
      (t := s) (s := s) (by simp) ∘L
    (C.sectionChartSobolevSpaceEquiv he ψ (fun i ↦ (t i).complexification) ρ hρ b hψ hρψ
      s).toContinuousLinearMap ∘L
    (sectionChartRealSobolevSpace he ψ t ρ hρ b hb s).subtypeL

private theorem ofChartReal_toSectionChartRealSobolevSpace (C : PartitionC μ) (s : ℝ)
    (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, E⟯) :
    A.ofChartReal he ψ t ρ hρ b hb hψ hρψ C s
        (toSectionChartRealSobolevSpace he ψ t ρ hρ b hb s u) = A.ofContMDiffSection s u := by
  simp [ofChartReal]

/-- The map `H^s(A) → H^s(M; ℂ ⊗ E)`, `u ↦ 1 ⊗ u`. -/
private def toChart (C : PartitionC μ) (s : ℝ) :
    A.sobolevSpace s →L[ℝ]
      sectionChartSobolevSpace he ψ (fun i ↦ (t i).complexification) ρ hρ b s :=
  (C.sectionChartSobolevSpaceEquiv he ψ (fun i ↦ (t i).complexification) ρ hρ b hψ hρψ
      s).symm.toContinuousLinearMap ∘L
    A.sobolevDifferentialOperatorCLM C oneTmulLinearMap_mem_differentialOperators_zero
      (t := s) (s := s) (by simp)

private theorem toChart_ofContMDiffSection (C : PartitionC μ) (s : ℝ)
    (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, E⟯) :
    A.toChart he ψ t ρ hρ b hψ hρψ C s (A.ofContMDiffSection s u) =
      toSectionChartRealSobolevSpace he ψ t ρ hρ b hb s u := by
  simp [toChart]

/-- The map `H^s(A) → H^s(M; ℂ ⊗ E)` takes its values in the fixed points of conjugation, since it
does so on smooth sections. -/
private theorem toChart_mem (C : PartitionC μ) (s : ℝ) (x : A.sobolevSpace s) :
    A.toChart he ψ t ρ hρ b hψ hρψ C s x ∈ sectionChartRealSobolevSpace he ψ t ρ hρ b hb s := by
  rw [mem_sectionChartRealSobolevSpace_iff]
  refine (A.denseRange_ofContMDiffSection s).induction_on x
    (isClosed_eq (by fun_prop) (by fun_prop)) fun u ↦ ?_
  rw [A.toChart_ofContMDiffSection he ψ t ρ hρ b hb hψ hρψ C s u]
  exact (mem_sectionChartRealSobolevSpace_iff he ψ t ρ hρ b hb).1 (Subtype.property _)

/-- The comparison of `H^s(M; E)` with `H^s(A)` built from a square chart partition for `ℂ ⊗ E`. -/
private def realEquiv (C : PartitionC μ) (s : ℝ) :
    sectionChartRealSobolevSpace he ψ t ρ hρ b hb s ≃L[ℝ] A.sobolevSpace s :=
  .ofContinuousLinearMap (A.ofChartReal he ψ t ρ hρ b hb hψ hρψ C s)
    ((A.toChart he ψ t ρ hρ b hψ hρψ C s).codRestrict _
      (A.toChart_mem he ψ t ρ hρ b hb hψ hρψ C s))
    (DFunLike.coe_injective <| (A.denseRange_ofContMDiffSection s).equalizer (map_continuous _)
      (map_continuous _) <| funext fun u ↦ by
        have h : (A.toChart he ψ t ρ hρ b hψ hρψ C s).codRestrict _
            (A.toChart_mem he ψ t ρ hρ b hb hψ hρψ C s) (A.ofContMDiffSection s u) =
              toSectionChartRealSobolevSpace he ψ t ρ hρ b hb s u :=
          Subtype.ext (A.toChart_ofContMDiffSection he ψ t ρ hρ b hb hψ hρψ C s u)
        simp [h, ofChartReal_toSectionChartRealSobolevSpace])
    (DFunLike.coe_injective <| (denseRange_toSectionChartRealSobolevSpace he ψ t ρ hρ b hb
      s).equalizer (map_continuous _) (map_continuous _) <| funext fun u ↦ Subtype.ext <| by
        simp [ofChartReal_toSectionChartRealSobolevSpace, -coe_toSectionChartRealSobolevSpace_apply,
          A.toChart_ofContMDiffSection he ψ t ρ hρ b hb hψ hρψ C s u])

/-- **The real chart Sobolev space of a bundle is its distributional Sobolev space.** The
isomorphism from the fixed points `H^s(M; E)` of conjugation in the chart Sobolev space of `ℂ ⊗ E`
to the space `H^s(A)` of distributional sections of `E`. It is the identity on smooth sections
(`TauCeti.SquareChartPartition.`
`sectionChartRealSobolevSpaceEquiv_toSectionChartRealSobolevSpace`), which determines it, since
these are dense. -/
def sectionChartRealSobolevSpaceEquiv (s : ℝ) :
    sectionChartRealSobolevSpace he ψ t ρ hρ b hb s ≃L[ℝ] A.sobolevSpace s :=
  A.realEquiv he ψ t ρ hρ b hb hψ hρψ
    (exists_squareChartPartition (I := 𝓘(ℝ, CoordinateSpace n)) (M := M)
      (F := Complexification F →L[ℝ] ℝ)
      (V := fun x : M ↦ (ℂ ⊗[ℝ] E x) →L[ℝ]
        DensityBundle 𝓘(ℝ, CoordinateSpace n) M x)).choose_spec.some s

/-- The equivalence `H^s(M; E) ≃ H^s(A)` sends a smooth section to its distributional section. -/
@[simp]
theorem sectionChartRealSobolevSpaceEquiv_toSectionChartRealSobolevSpace (s : ℝ)
    (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, E⟯) :
    A.sectionChartRealSobolevSpaceEquiv he ψ t ρ hρ b hb hψ hρψ s
        (toSectionChartRealSobolevSpace he ψ t ρ hρ b hb s u) = A.ofContMDiffSection s u :=
  A.ofChartReal_toSectionChartRealSobolevSpace he ψ t ρ hρ b hb hψ hρψ _ s u

/-- The inverse of the equivalence `H^s(M; E) ≃ H^s(A)` sends the distributional section of a smooth
section to its chart readings. -/
@[simp]
theorem sectionChartRealSobolevSpaceEquiv_symm_ofContMDiffSection (s : ℝ)
    (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, E⟯) :
    (A.sectionChartRealSobolevSpaceEquiv he ψ t ρ hρ b hb hψ hρψ s).symm
        (A.ofContMDiffSection s u) = toSectionChartRealSobolevSpace he ψ t ρ hρ b hb s u := by
  rw [ContinuousLinearEquiv.symm_apply_eq,
    sectionChartRealSobolevSpaceEquiv_toSectionChartRealSobolevSpace]

/-! ### Comparison along an isomorphism of bundles -/

section MapEquiv

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  {E' : M → Type*} [∀ x, AddCommGroup (E' x)] [∀ x, Module ℝ (E' x)]
  [TopologicalSpace (TotalSpace G E')] [∀ x, TopologicalSpace (E' x)] [FiberBundle G E']
  [VectorBundle ℝ G E'] [ContMDiffVectorBundle ∞ G E' 𝓘(ℝ, CoordinateSpace n)]
  (A' : SquareChartPartition μ 𝓘(ℝ, CoordinateSpace n) (G →L[ℝ] ℝ)
    (fun x ↦ E' x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x))
  (W : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, E⟯ ≃ₗ[C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯]
    Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); G, E'⟯)

/-- **The real chart Sobolev space of `E` as a distributional Sobolev space of an isomorphic
bundle.** An isomorphism `W : Γ(E) ≃ Γ(E')` of modules over the smooth functions, that is an
isomorphism of bundles, extends to an isomorphism `H^s(M; E) ≃ H^s(A')`, where `A'` is a square
chart partition for the distributional sections of `E'`. On smooth sections it is `W`
(`TauCeti.SquareChartPartition.`
`sectionChartRealSobolevSpaceMapEquiv_toSectionChartRealSobolevSpace`). -/
def sectionChartRealSobolevSpaceMapEquiv (s : ℝ) :
    sectionChartRealSobolevSpace he ψ t ρ hρ b hb s ≃L[ℝ] A'.sobolevSpace s :=
  let A : SquareChartPartition _ 𝓘(ℝ, CoordinateSpace n) (F →L[ℝ] ℝ)
      (fun x : M ↦ E x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x) :=
    exists_squareChartPartition.choose_spec.some
  (A.sectionChartRealSobolevSpaceEquiv he ψ t ρ hρ b hb hψ hρψ s).trans
    (A.sobolevSpaceMapEquiv A' W s)

/-- On smooth sections the isomorphism `H^s(M; E) ≃ H^s(A')` of an isomorphism `W` of bundles
is `W`. -/
@[simp]
theorem sectionChartRealSobolevSpaceMapEquiv_toSectionChartRealSobolevSpace (s : ℝ)
    (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, E⟯) :
    A'.sectionChartRealSobolevSpaceMapEquiv he ψ t ρ hρ b hb hψ hρψ W s
        (toSectionChartRealSobolevSpace he ψ t ρ hρ b hb s u) = A'.ofContMDiffSection s (W u) := by
  simp [sectionChartRealSobolevSpaceMapEquiv]

/-- **The isomorphism of an isomorphism of bundles is complex linear.** Let `K` and `J'` be almost
complex structures of the smooth sections of `E` and `E'`, of order zero, which `W` intertwines.
Then `H^s(M; E) ≃ H^s(A')` intertwines their extensions
(`TauCeti.sectionChartRealSobolevComplexStructure`,
`TauCeti.SquareChartPartition.sobolevSpaceComplexStructure`). -/
theorem sectionChartRealSobolevSpaceMapEquiv_sectionChartRealSobolevComplexStructure
    {K : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, E⟯ →ₗ[ℝ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, E⟯}
    (hK : complexifyLinearMap K ∈ sectionClassicalPseudodifferentialOperators 0)
    (hKK : K ∘ₗ K = -LinearMap.id)
    {J' : AlmostComplexStructure Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); G, E'⟯}
    (hJ' : J'.toLinearMap ∈ differentialOperators ℝ C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯ _ _ 0)
    (hW : ∀ u, W (K u) = J' (W u)) (s : ℝ) (x : sectionChartRealSobolevSpace he ψ t ρ hρ b hb s) :
    A'.sectionChartRealSobolevSpaceMapEquiv he ψ t ρ hρ b hb hψ hρψ W s
        (sectionChartRealSobolevComplexStructure he ψ t ρ hρ b hb hK hKK hψ hρψ s x) =
      A'.sobolevSpaceComplexStructure hJ' s
        (A'.sectionChartRealSobolevSpaceMapEquiv he ψ t ρ hρ b hb hψ hρψ W s x) := by
  have hc : Continuous (sectionChartRealSobolevComplexStructure he ψ t ρ hρ b hb hK hKK hψ hρψ s) :=
    continuous_induced_rng.2 <| by
      simp only [Function.comp_def, coe_sectionChartRealSobolevComplexStructure_apply]
      fun_prop
  refine (denseRange_toSectionChartRealSobolevSpace he ψ t ρ hρ b hb s).induction_on x
    (isClosed_eq ((map_continuous _).comp hc)
      ((A'.continuous_sobolevSpaceComplexStructure hJ' s).comp (map_continuous _))) fun u ↦ ?_
  rw [sectionChartRealSobolevComplexStructure_toSectionChartRealSobolevSpace,
    sectionChartRealSobolevSpaceMapEquiv_toSectionChartRealSobolevSpace,
    sectionChartRealSobolevSpaceMapEquiv_toSectionChartRealSobolevSpace,
    sobolevSpaceComplexStructure_ofContMDiffSection, hW]

end MapEquiv

end TauCeti.SquareChartPartition
