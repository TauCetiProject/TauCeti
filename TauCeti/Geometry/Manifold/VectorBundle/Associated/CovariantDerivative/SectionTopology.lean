/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.DegreeOne.WeakWhitney
public import TauCeti.Geometry.Manifold.VectorBundle.Associated.CovariantDerivative.Exterior
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Topology
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.BundleDistribution.FrameTopology
import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Comp
import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.OperatorBasis
import TauCeti.Geometry.Manifold.VectorBundle.Section.FrameCover
import TauCeti.Geometry.Manifold.VectorBundle.Trivialization
import TauCeti.Topology.DenseRange

/-!
# The weak Whitney topology on tensorial one-forms and the topology on sections

Let `P → B` be a smooth principal `G`-bundle. A tensorial one-form `η` on `P` descends to a smooth
section of `Hom(TB, ad P)`. The space of one-forms on `P` has the weak Whitney topology, of uniform
convergence of all derivatives on compact subsets of `P`, and the space of sections has the frame
topology, of uniform convergence of all derivatives of the coordinates of a section in local
trivializations. This file proves that descent is continuous for these topologies. In particular
functionals which are continuous on sections, such as Sobolev norms, are continuous functions of the
connection form.

## Main results

* `TauCeti.AssociatedBundle.continuous_adTensorialOneFormsEquivSection`: descent of tensorial
  one-forms to sections is continuous.
* `TauCeti.AssociatedBundle.continuous_ofContMDiffSection_adTensorialOneFormsEquivSection`: over a
  compact base, tensorial one-forms map continuously into every Sobolev space `H^s(T*B ⊗ ad P)`.
* `TauCeti.AssociatedBundle.denseRange_ofContMDiffSection_adTensorialOneFormsEquivSection`: over a
  σ-compact base, tensorial one-forms are dense in every Sobolev space `H^s(T*B ⊗ ad P)`.

## Implementation notes

The coordinates of the section at `y` are the values of `η` on the vectors `dσ(eᵢ(y))`, where `σ` is
a local section of `P` and `eᵢ` is a local frame of `TB`. These vectors depend smoothly on `y`, so
the coordinates are the composite of `η`, as a function on the tangent bundle of `P`, with a fixed
smooth map. It is enough to use one trivialization at each point, since the frame topology of any
family of trivializations is coarser than that of a covering family.

## References

* M. W. Hirsch, *Differential Topology*, Springer, 1976, §2.1 (the weak topology on smooth maps).
-/

public section

noncomputable section

open Bundle FiberBundle Manifold Set TopologicalSpace
open scoped ContDiff Manifold Topology TauCeti.ManifoldWeakWhitney
open TauCeti.Lie (AdjointModule)

namespace TauCeti.AssociatedBundle

variable {B G : Type*}
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  [TopologicalSpace B] [ChartedSpace HB B]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [FiniteDimensional ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  [Group G] [TopologicalSpace G] [ChartedSpace HG G]
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]
  [IsManifold IB ∞ B] [LieGroup IG ∞ G] [ContMDiffFiberBundle ∞ G P IB IG]

open PrincipalBundle

omit [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P] [FiniteDimensional ℝ EB]
  [FiniteDimensional ℝ EG] [LieGroup IG ∞ G] in
/-- A smooth local section `σ` of `P` sends a coordinate vector field `e` of the base to the smooth
map `y ↦ dσ(e(y))` into the tangent bundle of `P`. -/
private theorem contMDiffOn_tangentMap_preferredSection [IsManifold IG ∞ G] (x : B) (u : EB) :
    ContMDiffOn IB (IB.prod IG).tangent ∞
      (fun y ↦ (⟨preferredSection G P x y, mfderiv IB (IB.prod IG) (preferredSection G P x) y
        ((trivializationAt EB (TangentSpace IB) x).symmL ℝ y u)⟩ :
          TangentBundle (IB.prod IG) (ManifoldTotalSpace G P)))
      ((trivializationAt EB (TangentSpace IB) x).baseSet ∩ (trivializationAt G P x).baseSet) := by
  have ho := (trivializationAt G P x).open_baseSet
  have hs := (contMDiffOn_preferredSection (n := ∞) (IB := IB) (IG := IG) (G := G) (P := P)
    x).contMDiffOn_tangentMapWithin (m := ∞) (by simp) ho.uniqueMDiffOn
  refine (hs.comp (((trivializationAt EB (TangentSpace IB) x).contMDiffOn_section_symmL
    inter_subset_left (contMDiffOn_const (c := u)))) fun y hy ↦ hy.2).congr fun y hy ↦ ?_
  simp [tangentMapWithin, mfderivWithin_of_isOpen ho hy.2]

omit [FiniteDimensional ℝ EB] in
/-- The coordinates of the section defined by `η` in the preferred trivializations are the values of
`η` on the images of the coordinate vectors under the preferred local section of `P`. -/
private theorem hom_trivializationAt_adTensorialOneFormsEquivSection
    (η : adTensorialForms G P IB IG 1) {x y : B}
    (hy : y ∈ (trivializationAt G P x).baseSet) (u : EB) :
    (trivializationAt (EB →L[ℝ] AdjointModule IG G)
        (fun z : B ↦ TangentSpace IB z →L[ℝ] AdjointBundle IG G P z) x
          ⟨y, adTensorialOneFormsEquivSection η y⟩).2 u =
      AdjointModule.of (I := IG) (G := G) (η.val.tangentBundleMap
        ⟨preferredSection G P x y, mfderiv IB (IB.prod IG) (preferredSection G P x) y
          ((trivializationAt EB (TangentSpace IB) x).symmL ℝ y u)⟩) := by
  have := fun b ↦ nonempty_fiber_of_nonempty G P b
  rw [hom_trivializationAt, Trivialization.continuousLinearMap_apply]
  simp only [ContinuousLinearMap.comp_apply]
  rw [Trivialization.continuousLinearMapAt_apply_of_mem _ _ (by simpa using hy)]
  have h := adTensorialOneFormsEquivSection_apply_mfderiv_of_eq η
    ((trivializationAt G P x).symm y 1) (congrFun (preferredSection_def x) y)
    (mfderiv IB (IB.prod IG) (preferredSection G P x) y
      ((trivializationAt EB (TangentSpace IB) x).symmL ℝ y u))
  rw [mfderiv_proj_mfderiv_preferredSection hy] at h
  rw [h, trivializationAt_mk_symm_one_snd hy, SmoothForm.tangentBundleMap_apply]

variable {ι : Type*} (e : ι → Trivialization (EB →L[ℝ] AdjointModule IG G)
    (π (EB →L[ℝ] AdjointModule IG G)
      fun x : B ↦ TangentSpace IB x →L[ℝ] AdjointBundle IG G P x))
  [∀ i, MemTrivializationAtlas (e i)]
  (U : ι → Opens B) (hU : ∀ i, (U i : Set B) ⊆ (e i).baseSet)

/-- **Tensorial one-forms descend continuously to sections**: the map from tensorial one-forms on
`P`, with the weak Whitney topology, to smooth sections of `Hom(TB, ad P)`, with the topology of
uniform convergence of all derivatives of the coordinates on compact sets, is continuous. The
trivializations `e i` over the open sets `U i` need not cover the base. -/
theorem continuous_adTensorialOneFormsEquivSection
    [ContMDiffVectorBundle ∞ (AdjointModule IG G) (AdjointBundle IG G P) IB] :
    let _ := ContMDiffSection.frameTopology (I := IB) (n := ∞) e U hU
    Continuous (adTensorialOneFormsEquivSection : adTensorialForms G P IB IG 1 → _) := by
  have := FiniteDimensional.proper_real EB
  have := FiniteDimensional.proper_real (EB × EG)
  let F := EB →L[ℝ] AdjointModule IG G
  let V := fun x : B ↦ TangentSpace IB x →L[ℝ] AdjointBundle IG G P x
  let e' (x : B) := trivializationAt F V x
  let U' (x : B) : Opens B := ⟨(e' x).baseSet, (e' x).open_baseSet⟩
  have hcover (x : B) : ∃ i, x ∈ U' i := ⟨x, mem_baseSet_trivializationAt F V x⟩
  refine continuous_le_rng (ContMDiffSection.frameTopology_le_of_cover (I := IB) (n := ∞) e' U'
    (fun _ ↦ subset_rfl) hcover e U hU) ?_
  let _ := ContMDiffSection.frameTopology (I := IB) (n := ∞) e' U' (fun _ ↦ subset_rfl)
  refine (ContMDiffSection.continuous_frameTopology_iff_frameCoordinates e' U' _).2 fun x ↦ ?_
  have hU' {y : B} (hy : y ∈ U' x) : y ∈ (trivializationAt EB (TangentSpace IB) x).baseSet ∩
      (trivializationAt G P x).baseSet := by
    simpa [U', e', F, V] using hy
  -- The coordinates of a form are its values on the lifts of a local frame of the base.
  let φ (u : EB) : C^∞⟮IB, U' x; (IB.prod IG).tangent,
      TangentBundle (IB.prod IG) (ManifoldTotalSpace G P)⟯ :=
    ⟨fun y ↦ _, (contMDiffOn_tangentMap_preferredSection (G := G) (P := P) (IG := IG) x
      u).comp_contMDiff contMDiff_subtypeVal fun y ↦ hU' y.property⟩
  let L₀ : EG →L[ℝ] AdjointModule IG G :=
    (AdjointModule.of (I := IG) (G := G)).toContinuousLinearMap
  let L : C^∞⟮𝓘(ℝ, EG), EG; 𝓘(ℝ, AdjointModule IG G), AdjointModule IG G⟯ :=
    ⟨L₀, L₀.contMDiff⟩
  refine ContMDiffMap.continuous_manifoldWeakWhitney_of_forall_apply_basis
    (Module.finBasis ℝ EB)
    (g := fun i η ↦ L.comp (η.val.tangentBundleMap.comp (φ (Module.finBasis ℝ EB i))))
    (fun i ↦ (ContMDiffMap.continuous_postcomp_manifoldWeakWhitney L).comp
      (ContMDiffMap.continuous_comp_manifoldWeakWhitney.comp
        ((SmoothForm.isEmbedding_tangentBundleMap.continuous.comp
          continuous_subtypeVal).prodMk continuous_const))) fun i η y ↦ ?_
  rw [Trivialization.frameCoordinates_apply]
  exact hom_trivializationAt_adTensorialOneFormsEquivSection η (hU' y.property).2
    (Module.finBasis ℝ EB i)

section Sobolev

variable {κ : Type*} [Fintype κ]
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [CompactSpace M]
  {Q : M → Type*} [TopologicalSpace (TotalSpace G Q)] [∀ x, TopologicalSpace (Q x)]
  [FiberBundle G Q] [∀ x, MulAction Gᵐᵒᵖ (Q x)] [PrincipalBundle G Q]
  [ContMDiffFiberBundle ∞ G Q 𝓘(ℝ, E) IG]
  [ContMDiffVectorBundle ∞ (AdjointModule IG G) (AdjointBundle IG G Q) 𝓘(ℝ, E)]
  (S : SquareChartPartition κ 𝓘(ℝ, E) ((E →L[ℝ] AdjointModule IG G) →L[ℝ] ℝ)
    (fun x : M ↦ (TangentSpace 𝓘(ℝ, E) x →L[ℝ] AdjointBundle IG G Q x) →L[ℝ]
      DensityBundle 𝓘(ℝ, E) M x))

/-- **Smooth tensorial one-forms map continuously into the Sobolev spaces.** Over a compact base
`M`, the map sending a tensorial one-form on `Q`, with the weak Whitney topology, to the class in
`H^s(T*M ⊗ ad Q)` of the section of `Hom(TM, ad Q)` it descends to is continuous, for every real
order `s`. -/
theorem continuous_ofContMDiffSection_adTensorialOneFormsEquivSection (s : ℝ) :
    Continuous fun η : adTensorialForms G Q 𝓘(ℝ, E) IG 1 ↦
      S.ofContMDiffSection s (adTensorialOneFormsEquivSection η) := by
  let F := E →L[ℝ] AdjointModule IG G
  let V := fun x : M ↦ TangentSpace 𝓘(ℝ, E) x →L[ℝ] AdjointBundle IG G Q x
  let e (x : M) := trivializationAt F V x
  let U (x : M) : Opens M := ⟨(e x).baseSet, (e x).open_baseSet⟩
  let _ := ContMDiffSection.frameTopology (I := 𝓘(ℝ, E)) (n := ∞) e U fun _ ↦ subset_rfl
  exact (S.continuous_ofContMDiffSection e U (fun _ ↦ subset_rfl)
    (fun x ↦ ⟨x, mem_baseSet_trivializationAt F V x⟩) s).comp
      (continuous_adTensorialOneFormsEquivSection e U fun _ ↦ subset_rfl)

omit [CompactSpace M] in
/-- **Smooth tensorial one-forms are dense in the Sobolev spaces.** Over a σ-compact base `M`, the
classes in `H^s(T*M ⊗ ad Q)` of the sections descended from tensorial one-forms on `Q` are dense,
for every real order `s`. -/
theorem denseRange_ofContMDiffSection_adTensorialOneFormsEquivSection [SigmaCompactSpace M]
    (s : ℝ) :
    DenseRange fun η : adTensorialForms G Q 𝓘(ℝ, E) IG 1 ↦
      S.ofContMDiffSection s (adTensorialOneFormsEquivSection η) :=
  (adTensorialOneFormsEquivSection.surjective.denseRange_comp_iff _).2
    (S.denseRange_ofContMDiffSection s)

end Sobolev

end TauCeti.AssociatedBundle
