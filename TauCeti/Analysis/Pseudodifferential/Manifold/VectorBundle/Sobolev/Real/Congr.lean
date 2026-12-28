/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Sobolev.Real

/-!
# Real Sobolev spaces do not depend on the chart and frame data

Let `E → M` be a smooth real vector bundle over a manifold modelled on `ℝⁿ`. Its real Sobolev
space `H^s(M; E)` (`TauCeti.sectionChartRealSobolevSpace`) is built from chart and frame data
`(eᵢ, ψᵢ, tᵢ, ρᵢ, b)`: charts with cutoffs adding up to `1`, trivializations of `E` with cutoffs
equal to `1` over the chart cutoffs, and a real basis of the complexified model fibre. It is the
fixed-point set of conjugation on the Sobolev space `H^s(M; ℂ ⊗ E)` of the complexified data.

The Sobolev spaces `H^s(M; ℂ ⊗ E)` of two such data are isomorphic through the isomorphism that is
the identity on smooth sections (`TauCeti.sectionChartSobolevSpaceCongr`). This file shows that it
commutes with conjugation
(`TauCeti.sectionChartSobolevSpaceCongr_comp_sectionChartSobolevConj`), and so restricts to an
isomorphism of the real Sobolev spaces of the two data
(`TauCeti.sectionChartRealSobolevSpaceCongr`), again the identity on smooth real sections
(`TauCeti.sectionChartRealSobolevSpaceCongr_toSectionChartRealSobolevSpace`). These isomorphisms
intertwine

* the real realizations `H^s(M; E) → H^q(M; E')` of a real operator whose complexification is a
  classical pseudodifferential operator
  (`TauCeti.sectionChartRealSobolevExtension_sectionChartRealSobolevSpaceCongr`), and
* the almost complex structures of bundle maps on the real Sobolev spaces
  (`TauCeti.sectionChartRealSobolevComplexStructure_sectionChartRealSobolevSpaceCongr`).

They are therefore the maps of regularity squares between the realizations of one operator built
from two families of data, through which orientations of determinant lines read on smooth
sections are compared.

## Main definitions

* `TauCeti.sectionChartRealSobolevSpaceCongr`: the isomorphism between the real Sobolev spaces of
  two families of chart and frame data.

## Main results

* `TauCeti.sectionChartRealSobolevSpaceCongr_toSectionChartRealSobolevSpace`: it is the identity
  on smooth real sections.
* `TauCeti.sectionChartRealSobolevExtension_sectionChartRealSobolevSpaceCongr`: it intertwines the
  real realizations of an operator.
* `TauCeti.sectionChartRealSobolevComplexStructure_sectionChartRealSobolevSpaceCongr`: it
  intertwines the almost complex structures of a bundle map.
-/

public section

noncomputable section

open Bundle Set TauCeti OpenPartialHomeomorph ContMDiffSection Module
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
  {ι₂ κ₂ : Type*} [Fintype ι₂] [Fintype κ₂] {e₂ : ι₂ → OpenPartialHomeomorph M (CoordinateSpace n)}
  (he₂ : ∀ i, e₂ i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
  (ψ₂ : ∀ i, 𝓓(⟨(e₂ i).target, (e₂ i).open_target⟩, ℝ))
  (t₂ : ι₂ → Trivialization F (π F E)) [∀ i, MemTrivializationAtlas (t₂ i)]
  (ρ₂ : ι₂ → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯)
  (hρ₂ : ∀ i, tsupport (ρ₂ i) ⊆ (t₂ i).complexification.baseSet)
  (b₂ : Module.Basis κ₂ ℂ (Complexification F))
  (hb₂ : ∀ k, Complexification.conj F (b₂ k) = b₂ k)
  (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
  (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1)
  (hψ₂ : ∀ x, ∑ i, (e₂ i).cutoffPullback (he₂ i) (ψ₂ i) 1 x = 1)
  (hρψ₂ : ∀ i, ∀ y ∈ tsupport (ψ₂ i), ρ₂ i ((e₂ i).symm y) = 1)

/-! ### The isomorphism of real Sobolev spaces -/

/-- **The change of chart and frame data commutes with conjugation.** The isomorphism
`H^s(M; ℂ ⊗ E) ≃ H^s(M; ℂ ⊗ E)` between the Sobolev spaces of two families of complexified chart
and frame data with real bases (`TauCeti.sectionChartSobolevSpaceCongr`) commutes with conjugation,
since both composites are continuous and agree on the dense smooth sections. -/
theorem sectionChartSobolevSpaceCongr_comp_sectionChartSobolevConj (s : ℝ) :
    ((sectionChartSobolevSpaceCongr he ψ (fun i ↦ (t i).complexification) ρ hρ b
        he₂ ψ₂ (fun i ↦ (t₂ i).complexification) ρ₂ hρ₂ b₂ hψ hρψ hψ₂ hρψ₂ s :
          _ →L[ℂ] _).restrictScalars ℝ).comp (sectionChartSobolevConj he ψ t ρ hρ b hb s) =
      (sectionChartSobolevConj he₂ ψ₂ t₂ ρ₂ hρ₂ b₂ hb₂ s).comp
        ((sectionChartSobolevSpaceCongr he ψ (fun i ↦ (t i).complexification) ρ hρ b
          he₂ ψ₂ (fun i ↦ (t₂ i).complexification) ρ₂ hρ₂ b₂ hψ hρψ hψ₂ hρψ₂ s :
            _ →L[ℂ] _).restrictScalars ℝ) := by
  ext1 x
  refine (LinearMap.denseRange_toRangeClosure _).induction_on x
    (isClosed_eq (by fun_prop) (by fun_prop)) fun u ↦ ?_
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply,
    ContinuousLinearMap.coe_restrictScalars', ContinuousLinearEquiv.coe_coe]
  rw [← toSectionChartSobolevSpace, sectionChartSobolevConj_toSectionChartSobolevSpace,
    LinearMap.rangeClosureCongr_toRangeClosure, LinearMap.rangeClosureCongr_toRangeClosure,
    ← toSectionChartSobolevSpace, sectionChartSobolevConj_toSectionChartSobolevSpace]

/-- **Independence of the charts, frames and cutoffs for real Sobolev spaces.** The real Sobolev
spaces `H^s(M; E)` of two families of chart and frame data, whose chart cutoffs add up to `1` and
whose frame cutoffs equal `1` over the chart cutoffs, are isomorphic Banach spaces: the isomorphism
of the Sobolev spaces of the complexified data (`TauCeti.sectionChartSobolevSpaceCongr`) commutes
with conjugation
(`TauCeti.sectionChartSobolevSpaceCongr_comp_sectionChartSobolevConj`), and so restricts to the
fixed points. It is the identity on smooth real sections
(`TauCeti.sectionChartRealSobolevSpaceCongr_toSectionChartRealSobolevSpace`). -/
def sectionChartRealSobolevSpaceCongr (s : ℝ) :
    sectionChartRealSobolevSpace he ψ t ρ hρ b hb s ≃L[ℝ]
      sectionChartRealSobolevSpace he₂ ψ₂ t₂ ρ₂ hρ₂ b₂ hb₂ s :=
  let C := sectionChartSobolevSpaceCongr he ψ (fun i ↦ (t i).complexification) ρ hρ b
    he₂ ψ₂ (fun i ↦ (t₂ i).complexification) ρ₂ hρ₂ b₂ hψ hρψ hψ₂ hρψ₂ s
  have hC := sectionChartSobolevSpaceCongr_comp_sectionChartSobolevConj he ψ t ρ hρ b hb he₂ ψ₂ t₂
    ρ₂ hρ₂ b₂ hb₂ hψ hρψ hψ₂ hρψ₂ s
  -- The inverse commutes with conjugation as well.
  have hC' : ((C.symm : _ →L[ℂ] _).restrictScalars ℝ).comp
      (sectionChartSobolevConj he₂ ψ₂ t₂ ρ₂ hρ₂ b₂ hb₂ s) =
        (sectionChartSobolevConj he ψ t ρ hρ b hb s).comp
          ((C.symm : _ →L[ℂ] _).restrictScalars ℝ) :=
    ContinuousLinearMap.ext <| Function.Semiconj.inverse_left (f := C) (fun x ↦ congr($hC x))
      C.symm_apply_apply C.apply_symm_apply
  ContinuousLinearEquiv.ofContinuousLinearMap
    (((C : _ →L[ℂ] _).restrictScalars ℝ).restrictEigenspace hC 1)
    (((C.symm : _ →L[ℂ] _).restrictScalars ℝ).restrictEigenspace hC' 1)
    (ContinuousLinearMap.ext fun x ↦ Subtype.ext <| by simp)
    (ContinuousLinearMap.ext fun x ↦ Subtype.ext <| by simp)

/-- The isomorphism of real Sobolev spaces acts as the isomorphism of the Sobolev spaces of the
complexified data. -/
@[simp]
theorem coe_sectionChartRealSobolevSpaceCongr_apply {s : ℝ}
    (x : sectionChartRealSobolevSpace he ψ t ρ hρ b hb s) :
    (sectionChartRealSobolevSpaceCongr he ψ t ρ hρ b hb he₂ ψ₂ t₂ ρ₂ hρ₂ b₂ hb₂ hψ hρψ hψ₂ hρψ₂ s
        x : sectionChartSobolevSpace he₂ ψ₂ (fun i ↦ (t₂ i).complexification) ρ₂ hρ₂ b₂ s) =
      sectionChartSobolevSpaceCongr he ψ (fun i ↦ (t i).complexification) ρ hρ b
        he₂ ψ₂ (fun i ↦ (t₂ i).complexification) ρ₂ hρ₂ b₂ hψ hρψ hψ₂ hρψ₂ s x :=
  ContinuousLinearMap.coe_restrictEigenspace_apply _ _ _ x

/-- The inverse of the isomorphism of real Sobolev spaces is the isomorphism with the two
families of data swapped. -/
@[simp]
theorem sectionChartRealSobolevSpaceCongr_symm (s : ℝ) :
    (sectionChartRealSobolevSpaceCongr he ψ t ρ hρ b hb he₂ ψ₂ t₂ ρ₂ hρ₂ b₂ hb₂ hψ hρψ hψ₂ hρψ₂
        s).symm =
      sectionChartRealSobolevSpaceCongr he₂ ψ₂ t₂ ρ₂ hρ₂ b₂ hb₂ he ψ t ρ hρ b hb hψ₂ hρψ₂ hψ hρψ
        s :=
  ContinuousLinearEquiv.ext <| funext fun y ↦ by
    refine (ContinuousLinearEquiv.symm_apply_eq _).2 <| Subtype.ext ?_
    rw [coe_sectionChartRealSobolevSpaceCongr_apply, coe_sectionChartRealSobolevSpaceCongr_apply]
    generalize (y : sectionChartSobolevSpace he₂ ψ₂ (fun i ↦ (t₂ i).complexification) ρ₂ hρ₂ b₂
      s) = z
    refine (LinearMap.denseRange_toRangeClosure _).induction_on z
      (isClosed_eq (by fun_prop) (by fun_prop)) fun u ↦ ?_
    rw [LinearMap.rangeClosureCongr_toRangeClosure, LinearMap.rangeClosureCongr_toRangeClosure]

/-- **The isomorphism of real Sobolev spaces is the identity on smooth real sections.** -/
@[simp]
theorem sectionChartRealSobolevSpaceCongr_toSectionChartRealSobolevSpace (s : ℝ)
    (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, E⟯) :
    sectionChartRealSobolevSpaceCongr he ψ t ρ hρ b hb he₂ ψ₂ t₂ ρ₂ hρ₂ b₂ hb₂ hψ hρψ hψ₂ hρψ₂ s
        (toSectionChartRealSobolevSpace he ψ t ρ hρ b hb s u) =
      toSectionChartRealSobolevSpace he₂ ψ₂ t₂ ρ₂ hρ₂ b₂ hb₂ s u :=
  Subtype.ext <| by
    rw [coe_sectionChartRealSobolevSpaceCongr_apply, coe_toSectionChartRealSobolevSpace_apply,
      coe_toSectionChartRealSobolevSpace_apply, LinearMap.rangeClosureCongr_toRangeClosure]

/-! ### Operators and almost complex structures -/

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
  {ι₂' κ₂' : Type*} [Fintype ι₂'] [Fintype κ₂']
  {e₂' : ι₂' → OpenPartialHomeomorph M (CoordinateSpace n)}
  (he₂' : ∀ j, e₂' j ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
  (φ₂ : ∀ j, 𝓓(⟨(e₂' j).target, (e₂' j).open_target⟩, ℝ))
  (t₂' : ι₂' → Trivialization G (π G E')) [∀ j, MemTrivializationAtlas (t₂' j)]
  (χ₂ : ι₂' → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯)
  (hχ₂ : ∀ j, tsupport (χ₂ j) ⊆ (t₂' j).complexification.baseSet)
  (b₂' : Module.Basis κ₂' ℂ (Complexification G))
  (hb₂' : ∀ k, Complexification.conj G (b₂' k) = b₂' k)
  (hφ : ∀ x, ∑ j, (e' j).cutoffPullback (he' j) (φ j) 1 x = 1)
  (hχφ : ∀ j, ∀ y ∈ tsupport (φ j), χ j ((e' j).symm y) = 1)
  (hφ₂ : ∀ x, ∑ j, (e₂' j).cutoffPullback (he₂' j) (φ₂ j) 1 x = 1)
  (hχφ₂ : ∀ j, ∀ y ∈ tsupport (φ₂ j), χ₂ j ((e₂' j).symm y) = 1)
  {D : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, E⟯ →ₗ[ℝ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); G, E'⟯}
  {m s q : ℝ}

/-- **Real realizations do not depend on the chart and frame data.** Let `D : Γ(E) → Γ(E')` be a
real operator whose complexification is a classical pseudodifferential operator of order `m`, and
`q ≤ s - m`. The isomorphisms `H^s(M; E) ≃ H^s(M; E)` and `H^q(M; E') ≃ H^q(M; E')` between the
real Sobolev spaces of two families of chart and frame data for `E` and for `E'`
(`TauCeti.sectionChartRealSobolevSpaceCongr`) intertwine the real realizations of `D` built from
the two families (`TauCeti.sectionChartRealSobolevExtension`): the extensions of the
complexification of `D` are related by the isomorphisms of the complexified Sobolev spaces
(`TauCeti.sectionChartSobolevExtension_eq_sectionChartSobolevSpaceCongr_comp`). -/
theorem sectionChartRealSobolevExtension_sectionChartRealSobolevSpaceCongr
    (hD : complexifyLinearMap D ∈ sectionClassicalPseudodifferentialOperators m) (hq : q ≤ s - m)
    (x : sectionChartRealSobolevSpace he ψ t ρ hρ b hb s) :
    sectionChartRealSobolevExtension he₂ ψ₂ t₂ ρ₂ hρ₂ b₂ he₂' φ₂ t₂' χ₂ hχ₂ b₂' hb₂ hb₂'
        (complexifyLinearMap_conjEquiv D)
        (sectionChartSobolevExtension_toSectionChartSobolevSpace_of_mem hD hψ₂ hρψ₂ hq)
        (sectionChartRealSobolevSpaceCongr he ψ t ρ hρ b hb he₂ ψ₂ t₂ ρ₂ hρ₂ b₂ hb₂ hψ hρψ hψ₂ hρψ₂
          s x) =
      sectionChartRealSobolevSpaceCongr he' φ t' χ hχ b' hb' he₂' φ₂ t₂' χ₂ hχ₂ b₂' hb₂' hφ hχφ hφ₂
        hχφ₂ q
        (sectionChartRealSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' hb hb'
          (complexifyLinearMap_conjEquiv D)
          (sectionChartSobolevExtension_toSectionChartSobolevSpace_of_mem hD hψ hρψ hq) x) := by
  apply Subtype.ext
  rw [coe_sectionChartRealSobolevExtension_apply, coe_sectionChartRealSobolevSpaceCongr_apply,
    coe_sectionChartRealSobolevSpaceCongr_apply, coe_sectionChartRealSobolevExtension_apply,
    sectionChartSobolevExtension_eq_sectionChartSobolevSpaceCongr_comp hψ hρψ hψ₂ hρψ₂ hφ hχφ hφ₂
      hχφ₂ (exists_norm_sectionChartReading_apply_le (t := fun i ↦ (t i).complexification)
      (hρ := hρ) (b := b) (he' := he') (φ := φ) (t' := fun j ↦ (t' j).complexification) (χ := χ)
      (hχ := hχ) (b' := b') hD hψ hρψ hq)]
  simp

end Realization

section ComplexStructure

variable {K : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, E⟯ →ₗ[ℝ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, E⟯}

/-- **The almost complex structure of a bundle map does not depend on the chart and frame data.**
The isomorphism between the real Sobolev spaces of two families of chart and frame data
(`TauCeti.sectionChartRealSobolevSpaceCongr`) intertwines the almost complex structures of a real
operator `K` of order `0` with `K ∘ K = -1` (`TauCeti.sectionChartRealSobolevComplexStructure`),
since the extensions of its complexification are related by the isomorphisms of the complexified
Sobolev spaces. -/
theorem sectionChartRealSobolevComplexStructure_sectionChartRealSobolevSpaceCongr
    (hK : complexifyLinearMap K ∈ sectionClassicalPseudodifferentialOperators 0)
    (hKK : K ∘ₗ K = -LinearMap.id) {s : ℝ} (x : sectionChartRealSobolevSpace he ψ t ρ hρ b hb s) :
    sectionChartRealSobolevComplexStructure he₂ ψ₂ t₂ ρ₂ hρ₂ b₂ hb₂ hK hKK hψ₂ hρψ₂ s
        (sectionChartRealSobolevSpaceCongr he ψ t ρ hρ b hb he₂ ψ₂ t₂ ρ₂ hρ₂ b₂ hb₂ hψ hρψ hψ₂ hρψ₂
          s x) =
      sectionChartRealSobolevSpaceCongr he ψ t ρ hρ b hb he₂ ψ₂ t₂ ρ₂ hρ₂ b₂ hb₂ hψ hρψ hψ₂ hρψ₂ s
        (sectionChartRealSobolevComplexStructure he ψ t ρ hρ b hb hK hKK hψ hρψ s x) := by
  apply Subtype.ext
  rw [coe_sectionChartRealSobolevComplexStructure_apply,
    coe_sectionChartRealSobolevSpaceCongr_apply, coe_sectionChartRealSobolevSpaceCongr_apply,
    coe_sectionChartRealSobolevComplexStructure_apply,
    sectionChartSobolevExtension_eq_sectionChartSobolevSpaceCongr_comp hψ hρψ hψ₂ hρψ₂ hψ hρψ hψ₂
      hρψ₂ (exists_norm_sectionChartReading_apply_le (t := fun i ↦ (t i).complexification)
      (hρ := hρ) (b := b) (he' := he) (φ := ψ) (t' := fun i ↦ (t i).complexification) (χ := ρ)
      (hχ := hρ) (b' := b) hK hψ hρψ (by simp))]
  simp

end ComplexStructure

end TauCeti
