/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.BesselPotential.ChartSobolev
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Sobolev.Real
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Density.BesselPotential.Smooth.Form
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

* `TauCeti.SquareChartPartition.sectionChartRealSobolevSpaceEquiv_eq_ofSmoothForm`: on smooth
  `k`-forms the isomorphism `H^s(M; Λᵏ T*M) ≃ H^s(P)` is the inclusion
  `TauCeti.SquareChartPartition.ofSmoothForm`.
* `TauCeti.SquareChartPartition.inclusion_sectionChartRealSobolevSpaceEquiv`,
  `TauCeti.SquareChartPartition.sectionChartRealSobolevSpaceEquiv_trans_sobolevSpaceCongr`: the
  isomorphism `H^s(M; E) ≃ H^s(A)` commutes with the inclusions of orders and with the change of the
  square chart partition `A`.
* `TauCeti.SquareChartPartition.`
  `sobolevDifferentialOperatorCLM_sectionChartRealSobolevSpaceMapEquiv`: if isomorphisms of bundles
  carry an operator to a differential operator, the isomorphisms of Sobolev spaces carry the
  realization of the first to that of the second.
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

/-- The equivalence `H^s(M; Λᵏ T*M) ≃ H^s(P)` sends a smooth `k`-form to its image under the
inclusion `TauCeti.SquareChartPartition.ofSmoothForm` of the smooth forms. -/
theorem sectionChartRealSobolevSpaceEquiv_eq_ofSmoothForm {k : ℕ}
    [∀ x : M, TopologicalSpace
      (ℂ ⊗[ℝ] (TangentSpace 𝓘(ℝ, CoordinateSpace n) x [⋀^Fin k]→L[ℝ] Trivial M ℝ x))]
    [∀ x : M, IsComplexificationTopology
      (TangentSpace 𝓘(ℝ, CoordinateSpace n) x [⋀^Fin k]→L[ℝ] Trivial M ℝ x)]
    (P : SquareChartPartition ν 𝓘(ℝ, CoordinateSpace n)
      ((CoordinateSpace n [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] ℝ)
      fun x : M ↦ (TangentSpace 𝓘(ℝ, CoordinateSpace n) x [⋀^Fin k]→L[ℝ] Trivial M ℝ x) →L[ℝ]
        DensityBundle 𝓘(ℝ, CoordinateSpace n) M x)
    (t : ι → Trivialization (CoordinateSpace n [⋀^Fin k]→L[ℝ] ℝ)
      (π (CoordinateSpace n [⋀^Fin k]→L[ℝ] ℝ)
        (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x [⋀^Fin k]→L[ℝ] Trivial M ℝ x)))
    [∀ i, MemTrivializationAtlas (t i)] (ρ : ι → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯)
    (hρ : ∀ i, tsupport (ρ i) ⊆ (t i).complexification.baseSet)
    (b : Module.Basis κ ℂ (Complexification (CoordinateSpace n [⋀^Fin k]→L[ℝ] ℝ)))
    (hb : ∀ j, Complexification.conj _ (b j) = b j)
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1) (s : ℝ)
    (θ : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ k) :
    P.sectionChartRealSobolevSpaceEquiv he ψ t ρ hρ b hb hψ hρψ s
        (toSectionChartRealSobolevSpace he ψ t ρ hρ b hb s
          (SmoothBundleForm.toContMDiffSection θ)) =
      P.ofSmoothForm s θ := by
  simp

/-- The isomorphisms `H^s(M; E) ≃ H^s(A)` of different orders are compatible with the inclusions
`H^s ⊆ H^r` of the two scales. -/
@[simp]
theorem inclusion_sectionChartRealSobolevSpaceEquiv {r s : ℝ} (h : r ≤ s)
    (x : sectionChartRealSobolevSpace he ψ t ρ hρ b hb s) :
    A.inclusion h (A.sectionChartRealSobolevSpaceEquiv he ψ t ρ hρ b hb hψ hρψ s x) =
      A.sectionChartRealSobolevSpaceEquiv he ψ t ρ hρ b hb hψ hρψ r
        (sectionChartRealSobolevInclusion he ψ t ρ hρ b hb h x) := by
  refine (denseRange_toSectionChartRealSobolevSpace he ψ t ρ hρ b hb s).induction_on x
    (isClosed_eq (by fun_prop) (by fun_prop)) fun u ↦ ?_
  simp

section Congr

variable {ν' : Type*} [Fintype ν']
  (B : SquareChartPartition ν' 𝓘(ℝ, CoordinateSpace n) (F →L[ℝ] ℝ)
    (fun x ↦ E x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x))

/-- The isomorphisms `H^s(M; E) ≃ H^s(A)` and `H^s(M; E) ≃ H^s(B)` for two square chart partitions
`A` and `B` are related by the identification `H^s(A) ≃ H^s(B)` of
`TauCeti.SquareChartPartition.sobolevSpaceCongr`. -/
@[simp]
theorem sectionChartRealSobolevSpaceEquiv_trans_sobolevSpaceCongr (s : ℝ) :
    (A.sectionChartRealSobolevSpaceEquiv he ψ t ρ hρ b hb hψ hρψ s).trans
        (A.sobolevSpaceCongr B s) =
      B.sectionChartRealSobolevSpaceEquiv he ψ t ρ hρ b hb hψ hρψ s :=
  DFunLike.coe_injective <| (denseRange_toSectionChartRealSobolevSpace he ψ t ρ hρ b hb s).equalizer
    (map_continuous _) (map_continuous _) <| funext fun u ↦ by simp

/-- The identification `H^s(A) ≃ H^s(B)` of `TauCeti.SquareChartPartition.sobolevSpaceCongr` sends
the image of `x ∈ H^s(M; E)` in `H^s(A)` to its image in `H^s(B)`. -/
@[simp]
theorem sobolevSpaceCongr_sectionChartRealSobolevSpaceEquiv_apply (s : ℝ)
    (x : sectionChartRealSobolevSpace he ψ t ρ hρ b hb s) :
    A.sobolevSpaceCongr B s (A.sectionChartRealSobolevSpaceEquiv he ψ t ρ hρ b hb hψ hρψ s x) =
      B.sectionChartRealSobolevSpaceEquiv he ψ t ρ hρ b hb hψ hρψ s x := by
  rw [← ContinuousLinearEquiv.trans_apply,
    sectionChartRealSobolevSpaceEquiv_trans_sobolevSpaceCongr]

/-- The inverses of the isomorphisms `H^s(M; E) ≃ H^s(A)` and `H^s(M; E) ≃ H^s(B)` agree through
the identification `H^s(A) ≃ H^s(B)` of `TauCeti.SquareChartPartition.sobolevSpaceCongr`. -/
@[simp]
theorem sectionChartRealSobolevSpaceEquiv_symm_sobolevSpaceCongr_apply (s : ℝ)
    (y : A.sobolevSpace s) :
    (B.sectionChartRealSobolevSpaceEquiv he ψ t ρ hρ b hb hψ hρψ s).symm
        (A.sobolevSpaceCongr B s y) =
      (A.sectionChartRealSobolevSpaceEquiv he ψ t ρ hρ b hb hψ hρψ s).symm y := by
  rw [ContinuousLinearEquiv.symm_apply_eq,
    ← A.sobolevSpaceCongr_sectionChartRealSobolevSpaceEquiv_apply he ψ t ρ hρ b hb hψ hρψ B s,
    ContinuousLinearEquiv.apply_symm_apply]

end Congr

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

/-- The inverse of the isomorphism `H^s(M; E) ≃ H^s(A')` of an isomorphism `W` of bundles is `W⁻¹`
on smooth sections. -/
@[simp]
theorem sectionChartRealSobolevSpaceMapEquiv_symm_ofContMDiffSection (s : ℝ)
    (w : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); G, E'⟯) :
    (A'.sectionChartRealSobolevSpaceMapEquiv he ψ t ρ hρ b hb hψ hρψ W s).symm
        (A'.ofContMDiffSection s w) =
      toSectionChartRealSobolevSpace he ψ t ρ hρ b hb s (W.symm w) := by
  rw [ContinuousLinearEquiv.symm_apply_eq,
    sectionChartRealSobolevSpaceMapEquiv_toSectionChartRealSobolevSpace,
    LinearEquiv.apply_symm_apply]

/-- The isomorphism `H^s(M; E) ≃ H^s(A')` of an isomorphism `W` of bundles is the isomorphism
`H^s(M; E) ≃ H^s(A)`, for any square chart partition `A` for `E`, followed by the action of `W` on
distributional sections. -/
@[simp]
theorem sectionChartRealSobolevSpaceEquiv_trans_sobolevSpaceMapEquiv (s : ℝ) :
    (A.sectionChartRealSobolevSpaceEquiv he ψ t ρ hρ b hb hψ hρψ s).trans
        (A.sobolevSpaceMapEquiv A' W s) =
      A'.sectionChartRealSobolevSpaceMapEquiv he ψ t ρ hρ b hb hψ hρψ W s :=
  DFunLike.coe_injective <| (denseRange_toSectionChartRealSobolevSpace he ψ t ρ hρ b hb s).equalizer
    (map_continuous _) (map_continuous _) <| funext fun u ↦ by simp

/-- The action of an isomorphism `W` of bundles on distributional sections sends the image of
`x ∈ H^s(M; E)` in `H^s(A)` to its image under the isomorphism `H^s(M; E) ≃ H^s(A')` of `W`. -/
@[simp]
theorem sobolevSpaceMapEquiv_sectionChartRealSobolevSpaceEquiv_apply (s : ℝ)
    (x : sectionChartRealSobolevSpace he ψ t ρ hρ b hb s) :
    A.sobolevSpaceMapEquiv A' W s
        (A.sectionChartRealSobolevSpaceEquiv he ψ t ρ hρ b hb hψ hρψ s x) =
      A'.sectionChartRealSobolevSpaceMapEquiv he ψ t ρ hρ b hb hψ hρψ W s x := by
  rw [← ContinuousLinearEquiv.trans_apply,
    sectionChartRealSobolevSpaceEquiv_trans_sobolevSpaceMapEquiv]

/-- The isomorphisms `H^s(M; E) ≃ H^s(A')` of an isomorphism `W` of bundles, for different orders,
are compatible with the inclusions `H^s ⊆ H^r` of the two scales. -/
@[simp]
theorem inclusion_sectionChartRealSobolevSpaceMapEquiv {r s : ℝ} (h : r ≤ s)
    (x : sectionChartRealSobolevSpace he ψ t ρ hρ b hb s) :
    A'.inclusion h (A'.sectionChartRealSobolevSpaceMapEquiv he ψ t ρ hρ b hb hψ hρψ W s x) =
      A'.sectionChartRealSobolevSpaceMapEquiv he ψ t ρ hρ b hb hψ hρψ W r
        (sectionChartRealSobolevInclusion he ψ t ρ hρ b hb h x) := by
  refine (denseRange_toSectionChartRealSobolevSpace he ψ t ρ hρ b hb s).induction_on x
    (isClosed_eq (by fun_prop) (by fun_prop)) fun u ↦ ?_
  simp

/-- The isomorphism of the identity of `E` is the isomorphism `H^s(M; E) ≃ H^s(A)`. -/
@[simp]
theorem sectionChartRealSobolevSpaceMapEquiv_refl (s : ℝ) :
    A.sectionChartRealSobolevSpaceMapEquiv he ψ t ρ hρ b hb hψ hρψ (.refl _ _) s =
      A.sectionChartRealSobolevSpaceEquiv he ψ t ρ hρ b hb hψ hρψ s := by
  rw [← A.sectionChartRealSobolevSpaceEquiv_trans_sobolevSpaceMapEquiv he ψ t ρ hρ b hb hψ hρψ A,
    sobolevSpaceMapEquiv_refl]
  exact ContinuousLinearEquiv.ext rfl

/-! ### Realizations of an operator on the two scales -/

section Realization

variable {F₁ : Type*} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [FiniteDimensional ℝ F₁]
  {E₁ : M → Type*} [∀ x, AddCommGroup (E₁ x)] [∀ x, Module ℝ (E₁ x)]
  [TopologicalSpace (TotalSpace F₁ E₁)] [∀ x, TopologicalSpace (E₁ x)] [FiberBundle F₁ E₁]
  [VectorBundle ℝ F₁ E₁] [ContMDiffVectorBundle ∞ F₁ E₁ 𝓘(ℝ, CoordinateSpace n)]
  [∀ x, TopologicalSpace (ℂ ⊗[ℝ] E₁ x)] [∀ x, IsComplexificationTopology (E₁ x)]
  {ι₁ κ₁ : Type*} [Fintype ι₁] [Fintype κ₁]
  {e₁ : ι₁ → OpenPartialHomeomorph M (CoordinateSpace n)}
  (he₁ : ∀ j, e₁ j ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
  (φ : ∀ j, 𝓓(⟨(e₁ j).target, (e₁ j).open_target⟩, ℝ))
  (t₁ : ι₁ → Trivialization F₁ (π F₁ E₁)) [∀ j, MemTrivializationAtlas (t₁ j)]
  (χ : ι₁ → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯)
  (hχ : ∀ j, tsupport (χ j) ⊆ (t₁ j).complexification.baseSet)
  (b₁ : Module.Basis κ₁ ℂ (Complexification F₁))
  (hb₁ : ∀ k, Complexification.conj F₁ (b₁ k) = b₁ k)
  (hφ : ∀ x, ∑ j, (e₁ j).cutoffPullback (he₁ j) (φ j) 1 x = 1)
  (hχφ : ∀ j, ∀ y ∈ tsupport (φ j), χ j ((e₁ j).symm y) = 1)
  {G₁ : Type*} [NormedAddCommGroup G₁] [NormedSpace ℝ G₁] [FiniteDimensional ℝ G₁]
  {E₁' : M → Type*} [∀ x, AddCommGroup (E₁' x)] [∀ x, Module ℝ (E₁' x)]
  [TopologicalSpace (TotalSpace G₁ E₁')] [∀ x, TopologicalSpace (E₁' x)] [FiberBundle G₁ E₁']
  [VectorBundle ℝ G₁ E₁'] [ContMDiffVectorBundle ∞ G₁ E₁' 𝓘(ℝ, CoordinateSpace n)]
  {ν₁ : Type*} [Fintype ν₁]
  (B' : SquareChartPartition ν₁ 𝓘(ℝ, CoordinateSpace n) (G₁ →L[ℝ] ℝ)
    (fun x ↦ E₁' x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x))
  (W₁ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F₁, E₁⟯ ≃ₗ[C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯]
    Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); G₁, E₁'⟯)
  {D : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, E⟯ →ₗ[ℝ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F₁, E₁⟯}
  {D' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); G, E'⟯ →ₗ[ℝ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); G₁, E₁'⟯}

/-- **The two realizations of an operator correspond.** Let `D : Γ(E) → Γ(E₁)` be a real operator
whose complexification is a classical pseudodifferential operator of order `m`, and
`D' : Γ(E') → Γ(E₁')` a differential operator of order at most `k`. Suppose that isomorphisms `W`
and `W₁` of bundles carry `D` to `D'`. Then the isomorphisms `H^s(M; E) ≃ H^s(A')` of `W` and
`H^q(M; E₁) ≃ H^q(B')` of `W₁` carry the real realization `H^s(M; E) → H^q(M; E₁)` of `D`
(`TauCeti.sectionChartRealSobolevExtension`) to the realization `H^s(A') → H^q(B')` of `D'`
(`TauCeti.SquareChartPartition.sobolevDifferentialOperatorCLM`). -/
theorem sobolevDifferentialOperatorCLM_sectionChartRealSobolevSpaceMapEquiv {m s q : ℝ} {k : ℕ}
    (hD : complexifyLinearMap D ∈ sectionClassicalPseudodifferentialOperators m)
    (hD' : D' ∈ differentialOperators ℝ C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯ _ _ k)
    (hDD' : ∀ u, D' (W u) = W₁ (D u)) (hq : q ≤ s - m) (h : q + k ≤ s)
    (x : sectionChartRealSobolevSpace he ψ t ρ hρ b hb s) :
    A'.sobolevDifferentialOperatorCLM B' hD' h
        (A'.sectionChartRealSobolevSpaceMapEquiv he ψ t ρ hρ b hb hψ hρψ W s x) =
      B'.sectionChartRealSobolevSpaceMapEquiv he₁ φ t₁ χ hχ b₁ hb₁ hφ hχφ W₁ q
        (sectionChartRealSobolevExtension he ψ t ρ hρ b he₁ φ t₁ χ hχ b₁ hb hb₁
          (complexifyLinearMap_conjEquiv D)
          (sectionChartSobolevExtension_toSectionChartSobolevSpace_of_mem hD hψ hρψ hq) x) := by
  refine (denseRange_toSectionChartRealSobolevSpace he ψ t ρ hρ b hb s).induction_on x
    (isClosed_eq (by fun_prop) (by fun_prop)) fun u ↦ ?_
  rw [sectionChartRealSobolevExtension_toSectionChartRealSobolevSpace_of_le he ψ t ρ hρ b hb he₁ φ
      t₁ χ hχ b₁ hb₁ hD hψ hρψ s hq,
    sectionChartRealSobolevSpaceMapEquiv_toSectionChartRealSobolevSpace,
    sectionChartRealSobolevSpaceMapEquiv_toSectionChartRealSobolevSpace,
    sobolevDifferentialOperatorCLM_ofContMDiffSection, hDD']

end Realization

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
  -- Both almost complex structures are the realizations of operators of order zero.
  have hx : sectionChartRealSobolevComplexStructure he ψ t ρ hρ b hb hK hKK hψ hρψ s x =
      sectionChartRealSobolevExtension he ψ t ρ hρ b he ψ t ρ hρ b hb hb
        (complexifyLinearMap_conjEquiv K)
        (sectionChartSobolevExtension_toSectionChartSobolevSpace_of_mem hK hψ hρψ
          (sub_zero s).ge) x :=
    Subtype.ext <| by
      rw [coe_sectionChartRealSobolevComplexStructure_apply,
        coe_sectionChartRealSobolevExtension_apply]
  rw [hx, A'.sobolevSpaceComplexStructure_apply hJ' (by simp)]
  exact (A'.sobolevDifferentialOperatorCLM_sectionChartRealSobolevSpaceMapEquiv he ψ t ρ hρ b hb hψ
    hρψ W he ψ t ρ hρ b hb hψ hρψ A' W hK hJ' (fun u ↦ (hW u).symm) (sub_zero s).ge (by simp)
    x).symm

/-- **The isomorphism `H^s(M; E) ≃ H^s(A)` is complex linear** for the extensions of an almost
complex structure `J` of the smooth sections of `E`, of order zero. -/
theorem sectionChartRealSobolevSpaceEquiv_sectionChartRealSobolevComplexStructure
    {J : AlmostComplexStructure Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, E⟯}
    (hK : complexifyLinearMap J.toLinearMap ∈ sectionClassicalPseudodifferentialOperators 0)
    (hJ : J.toLinearMap ∈ differentialOperators ℝ C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯ _ _ 0)
    (s : ℝ) (x : sectionChartRealSobolevSpace he ψ t ρ hρ b hb s) :
    A.sectionChartRealSobolevSpaceEquiv he ψ t ρ hρ b hb hψ hρψ s
        (sectionChartRealSobolevComplexStructure he ψ t ρ hρ b hb hK J.square_neg hψ hρψ s x) =
      A.sobolevSpaceComplexStructure hJ s
        (A.sectionChartRealSobolevSpaceEquiv he ψ t ρ hρ b hb hψ hρψ s x) := by
  rw [← A.sectionChartRealSobolevSpaceMapEquiv_refl he ψ t ρ hρ b hb hψ hρψ]
  exact A.sectionChartRealSobolevSpaceMapEquiv_sectionChartRealSobolevComplexStructure he ψ t ρ hρ b
    hb hψ hρψ (.refl _ _) hK J.square_neg hJ (fun _ ↦ rfl) s x

end MapEquiv

end TauCeti.SquareChartPartition
