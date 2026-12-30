/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Section.FrameCover
public import TauCeti.Geometry.Symplectic.Manifold.TwoForm
import TauCeti.Geometry.Manifold.ChartedSpace
import TauCeti.Geometry.Symplectic.Manifold.Flat
import TauCeti.Topology.VectorBundle.Bilinear
import TauCeti.Topology.VectorBundle.Hom

/-!
# The `C^∞` topology on smooth almost complex structures

A smooth almost complex structure is a smooth section of the tangent endomorphism bundle
`End(TM)` squaring to `-1`. `TauCeti.SmoothAlmostComplexStructure.frameTopology` is the subspace
topology induced by `ContMDiffSection.frameTopology` on these sections: convergence of every
derivative of the frame coefficients, uniformly on compact coordinate sets. This is the `C^∞`
topology on compact sources used for spaces of almost complex structures in symplectic topology.

As for sections, the topology is supplied explicitly, since the frame domains of `End(TM)` are
parameters. For a covering frame system the topology is Hausdorff, the endomorphism section is a
closed embedding (the identity `J² = -1` is a closed condition on sections), and, for a locally
compact model space (in particular a finite-dimensional one), the topology does not depend on the
covering frames. Point evaluation is continuous, and so, for a locally compact model, is applying
an almost complex structure to a tangent vector, jointly in both. A family of smooth almost
complex structures that is jointly smooth in a parameter and the point of `M`, such as a family
built by a smooth construction with parameters, is continuous for this topology
(`TauCeti.SmoothAlmostComplexStructure.continuous_frameTopology_of_contMDiff`).

For a smooth two-form `ω`, the spaces of `ω`-tame and of `ω`-compatible smooth almost complex
structures are the subtypes `{J // ω.Tames J}` and `{J // ω.Compatible J}` with the subspace
topology. Invariance of `ω` is a closed condition, so the compatible structures form a closed
subspace of the tame ones. For a finite-dimensional model, positivity of `ω(v, J v)` on the nonzero
tangent vectors over a compact set of base points is an open condition, since `C^∞` convergence is
uniform on compact sets. So tameness is open on a compact manifold, and a `G_δ` condition on a
Lindelöf manifold, which is exhausted by countably many compact sets. Nonemptiness of these spaces
for a
nondegenerate form on a Hausdorff σ-compact manifold is
`TauCeti.SmoothTwoForm.IsNondegenerate.exists_compatible`.

These conditions are pointwise conditions on the endomorphism section, closed, open or `G_δ` among
the `Cⁿ` sections of `End(TM)` for every regularity `n`
(`TauCeti.isClosed_setOf_forall_comp_self_eq_neg_contMDiffSection_frameTopology`,
`TauCeti.SmoothTwoForm.isClosed_setOf_forall_eval₂_eq_contMDiffSection_frameTopology`,
`TauCeti.SmoothTwoForm.isOpen_setOf_forall_mem_eval₂_pos_contMDiffSection_frameTopology`,
`TauCeti.SmoothTwoForm.isGδ_setOf_forall_eval₂_pos_contMDiffSection_frameTopology`); the same
statements for almost complex structures of finite regularity are in
`TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.ContMDiff.Topology`.

## Main declarations

* `TauCeti.SmoothAlmostComplexStructure.frameTopology`: the `C^∞` topology on smooth almost complex
  structures in specified frames of `End(TM)`.
* `TauCeti.SmoothAlmostComplexStructure.isClosedEmbedding_toEndomorphism_frameTopology`: for a
  covering frame system, the endomorphism section is a closed embedding.
* `TauCeti.SmoothAlmostComplexStructure.continuous_frameTopology_of_contMDiff`: jointly smooth
  families of smooth almost complex structures are continuous.
* `TauCeti.SmoothAlmostComplexStructure.frameTopology_eq_of_covers`: for a locally compact model
  space, independence of the covering frames.
* `TauCeti.SmoothAlmostComplexStructure.continuous_apply_frameTopology`: for a locally compact
  model space, applying an almost complex structure to a tangent vector is jointly continuous.
* `TauCeti.SmoothAlmostComplexStructure.exists_mem_nhds_forall_of_pairwise_disjoint`: a change of
  the structure that can be made near each of finitely many disjoint compact sets separately can
  be made near all of them at once.
* `TauCeti.SmoothTwoForm.isOpen_setOf_tames_frameTopology`,
  `TauCeti.SmoothTwoForm.isGδ_setOf_tames_frameTopology`: for a finite-dimensional model,
  tameness is open on a compact manifold and `G_δ` on a Lindelöf manifold.
* `TauCeti.SmoothTwoForm.isClosed_setOf_invariant_frameTopology`: invariance of a smooth two-form
  is a closed condition.
* `TauCeti.SmoothTwoForm.isClosed_setOf_invariant_tames_frameTopology`: compatible structures
  form a closed subspace of the tame structures.

## References

* D. McDuff, D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., Section 3.2.
* M. Hirsch, *Differential Topology*, GTM 33, Chapter 2, §1.
-/

public section

noncomputable section

open Bundle Set Filter Topology TopologicalSpace
open scoped ContDiff Manifold

namespace TauCeti

variable {E H M : Type*}
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable {ι : Type*}
  (e : ι → Trivialization (E →L[ℝ] E)
    (π (E →L[ℝ] E) (fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)))
  [∀ i, MemTrivializationAtlas (e i)]
  (U : ι → Opens M) (hU : ∀ i, (U i : Set M) ⊆ (e i).baseSet)

/-! ### Pointwise conditions on sections of `End(TM)` -/

section Sections

variable {n : ℕ∞}

/-- For a covering frame system, the `Cⁿ` sections of `End(TM)` squaring to `-1` at every point,
the endomorphism sections of the `Cⁿ` almost complex structures, form a closed set in the compact
derivative topology. -/
theorem isClosed_setOf_forall_comp_self_eq_neg_contMDiffSection_frameTopology
    (hcover : ∀ x, ∃ i, x ∈ U i) :
    let _ := ContMDiffSection.frameTopology (I := I) (n := n) e U hU
    IsClosed {s : Cₛ^n⟮I; E →L[ℝ] E, fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x⟯ |
      ∀ x, (s x : E →L[ℝ] E).comp (s x) = -ContinuousLinearMap.id ℝ E} := by
  let _ := ContMDiffSection.frameTopology (I := I) (n := n) e U hU
  simp only [ofPred_forall]
  refine isClosed_iInter fun x ↦ ?_
  -- The fibre `TangentSpace I x →L[ℝ] TangentSpace I x` is by definition `E →L[ℝ] E`, whose
  -- normed structure gives continuity of composition.
  let ev : Cₛ^n⟮I; E →L[ℝ] E, fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x⟯ →
      (E →L[ℝ] E) := fun s ↦ s x
  have hx : Continuous ev :=
    ContMDiffSection.continuous_eval_const (I := I) (n := n) e U hU hcover x
  exact isClosed_eq (f := fun s ↦ (ev s).comp (ev s))
    (isBoundedBilinearMap_comp.continuous.comp (hx.prodMk hx)) continuous_const

/-- For a covering frame system, the `Cⁿ` sections `s` of `End(TM)` preserving a smooth two-form,
`ω(s v, s w) = ω(v, w)`, form a closed set in the compact derivative topology. -/
theorem SmoothTwoForm.isClosed_setOf_forall_eval₂_eq_contMDiffSection_frameTopology
    (hcover : ∀ x, ∃ i, x ∈ U i) (form : SmoothTwoForm I M) :
    let _ := ContMDiffSection.frameTopology (I := I) (n := n) e U hU
    IsClosed {s : Cₛ^n⟮I; E →L[ℝ] E, fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x⟯ |
      ∀ (x : M) (v w : TangentSpace I x), form.eval₂ x (s x v) (s x w) = form.eval₂ x v w} := by
  let _ := ContMDiffSection.frameTopology (I := I) (n := n) e U hU
  simp only [ofPred_forall]
  refine isClosed_iInter fun x ↦ isClosed_iInter fun v ↦ isClosed_iInter fun w ↦ ?_
  have hx := ContMDiffSection.continuous_eval_const (I := I) (n := n) e U hU hcover x
  refine isClosed_eq ?_ continuous_const
  have hv := (continuous_eval_const v).comp hx
  have hw := (continuous_eval_const w).comp hx
  simp only [SmoothBundleForm.eval₂_apply]
  exact (form.val x).coe_continuous.comp (hv.matrixVecCons (hw.matrixVecCons continuous_const))

/-- For a covering frame system and a finite-dimensional model, positivity of `ω(v, s v)` on the
nonzero tangent vectors over a compact set `K` of base points is an open condition on `Cⁿ`
sections `s` of `End(TM)` in the compact derivative topology. -/
theorem SmoothTwoForm.isOpen_setOf_forall_mem_eval₂_pos_contMDiffSection_frameTopology
    [FiniteDimensional ℝ E] (hcover : ∀ x, ∃ i, x ∈ U i) (form : SmoothTwoForm I M) {K : Set M}
    (hK : IsCompact K) :
    let _ := ContMDiffSection.frameTopology (I := I) (n := n) e U hU
    IsOpen {s : Cₛ^n⟮I; E →L[ℝ] E, fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x⟯ |
      ∀ x ∈ K, ∀ v : TangentSpace I x, v ≠ 0 → 0 < form.eval₂ x v (s x v)} := by
  let _ := ContMDiffSection.frameTopology (I := I) (n := n) e U hU
  have hs := ContMDiffSection.continuous_totalSpace_eval (I := I) (n := n) e U hU hcover
  have hω : Continuous fun p : Cₛ^n⟮I; E →L[ℝ] E,
      fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x⟯ × M ↦
      TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) p.2
        ((-form).flat p.2) :=
    (-form).contMDiff_flat.continuous.comp continuous_snd
  -- The bilinear form `(v, w) ↦ -ω(s v, w)` has diagonal `v ↦ ω(v, s v)`.
  have key (s : Cₛ^n⟮I; E →L[ℝ] E, fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x⟯) (x : M)
      (v : TangentSpace I x) : ((-form).flat x).comp (s x) v v = form.eval₂ x v (s x v) := by
    rw [ContinuousLinearMap.comp_apply, SmoothTwoForm.flat_apply, SmoothBundleForm.eval₂_neg,
      SmoothBundleForm.eval₂_swap, neg_neg]
  have hc := Continuous.clm_bundle_comp (F₃ := E →L[ℝ] ℝ)
    (E₃ := fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) hω hs
  simpa only [key] using hK.isOpen_setOf_forall_mem_forall_bilinear_apply_self_pos
    (fun (s : Cₛ^n⟮I; E →L[ℝ] E, fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x⟯) x ↦
      ((-form).flat x).comp (s x)) hc

/-- On a Lindelöf manifold with finite-dimensional model, for a covering frame system, positivity of
`ω(v, s v)` on all nonzero tangent vectors is a `G_δ` condition on `Cⁿ` sections `s` of `End(TM)` in
the compact derivative topology: the manifold is exhausted by countably many compact sets. -/
theorem SmoothTwoForm.isGδ_setOf_forall_eval₂_pos_contMDiffSection_frameTopology
    [FiniteDimensional ℝ E] [LindelofSpace M] (hcover : ∀ x, ∃ i, x ∈ U i)
    (form : SmoothTwoForm I M) :
    let _ := ContMDiffSection.frameTopology (I := I) (n := n) e U hU
    IsGδ {s : Cₛ^n⟮I; E →L[ℝ] E, fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x⟯ |
      ∀ (x : M) (v : TangentSpace I x), v ≠ 0 → 0 < form.eval₂ x v (s x v)} := by
  let _ := ContMDiffSection.frameTopology (I := I) (n := n) e U hU
  have : SecondCountableTopology H := I.secondCountableTopology
  have : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  have : SecondCountableTopology M := ChartedSpace.secondCountable_of_lindelof H M
  have hset : {s : Cₛ^n⟮I; E →L[ℝ] E, fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x⟯ |
      ∀ (x : M) (v : TangentSpace I x), v ≠ 0 → 0 < form.eval₂ x v (s x v)} =
      ⋂ k, {s | ∀ x ∈ compactCovering M k, ∀ v : TangentSpace I x, v ≠ 0 →
        0 < form.eval₂ x v (s x v)} := by
    ext s
    simp only [mem_ofPred_eq, mem_iInter]
    exact ⟨fun h _ x _ ↦ h x, fun h x ↦ h _ x (exists_mem_compactCovering x).choose_spec⟩
  rw [hset]
  exact IsGδ.iInter_of_isOpen fun k ↦
    isOpen_setOf_forall_mem_eval₂_pos_contMDiffSection_frameTopology e U hU hcover form
      (isCompact_compactCovering M k)

end Sections

namespace SmoothAlmostComplexStructure

/-- The `C^∞` topology on smooth almost complex structures: the topology induced by the compact
derivative topology `ContMDiffSection.frameTopology` on sections of `End(TM)`, in the specified
frames. -/
@[instance_reducible]
def frameTopology : TopologicalSpace (SmoothAlmostComplexStructure I M) :=
  .induced toEndomorphism (ContMDiffSection.frameTopology (I := I) (n := ∞) e U hU)

/-- The endomorphism section is an embedding for the `C^∞` topology. -/
theorem isEmbedding_toEndomorphism_frameTopology :
    let _ := ContMDiffSection.frameTopology (I := I) (n := ∞) e U hU
    let _ := frameTopology e U hU
    IsEmbedding (toEndomorphism : SmoothAlmostComplexStructure I M → _) := by
  let _ := ContMDiffSection.frameTopology (I := I) (n := ∞) e U hU
  let _ := frameTopology e U hU
  exact ⟨.induced _, toEndomorphism_injective⟩

/-- A family of smooth almost complex structures is continuous exactly when its family of
endomorphism sections is continuous. -/
theorem continuous_frameTopology_iff {P : Type*} [TopologicalSpace P]
    {J : P → SmoothAlmostComplexStructure I M} :
    let _ := ContMDiffSection.frameTopology (I := I) (n := ∞) e U hU
    let _ := frameTopology e U hU
    Continuous J ↔ Continuous (fun p ↦ (J p).toEndomorphism) := by
  let _ := ContMDiffSection.frameTopology (I := I) (n := ∞) e U hU
  let _ := frameTopology e U hU
  exact (isEmbedding_toEndomorphism_frameTopology e U hU).isInducing.continuous_iff

/-- **Jointly smooth families of almost complex structures are continuous.** A family `J p` of
smooth almost complex structures on `M`, indexed by a smooth manifold `P`, such that
`(p, x) ↦ J p x` is smooth from `P × M` to the total space of `End(TM)`, depends continuously on
`p` for the `C^∞` topology of any frame system. -/
theorem continuous_frameTopology_of_contMDiff {E' H' P : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace P]
    [ChartedSpace H' P] [IsManifold I' ∞ P] {J : P → SmoothAlmostComplexStructure I M}
    (hJ : ContMDiff (I'.prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞ fun z : P × M ↦
      TotalSpace.mk' (E →L[ℝ] E) (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) z.2
        ((J z.1).toEndomorphism z.2)) :
    let _ := frameTopology e U hU
    Continuous J := by
  let _ := ContMDiffSection.frameTopology (I := I) (n := ∞) e U hU
  let _ := frameTopology e U hU
  exact (continuous_frameTopology_iff e U hU).2
    (ContMDiffSection.continuous_frameTopology_of_contMDiff e U hU hJ)

/-- Convergence of smooth almost complex structures is convergence of their endomorphism
sections. -/
theorem tendsto_frameTopology_iff {P : Type*} {l : Filter P}
    {J : P → SmoothAlmostComplexStructure I M} {J₀ : SmoothAlmostComplexStructure I M} :
    let _ := ContMDiffSection.frameTopology (I := I) (n := ∞) e U hU
    let _ := frameTopology e U hU
    Tendsto J l (𝓝 J₀) ↔ Tendsto (fun p ↦ (J p).toEndomorphism) l (𝓝 J₀.toEndomorphism) := by
  let _ := ContMDiffSection.frameTopology (I := I) (n := ∞) e U hU
  let _ := frameTopology e U hU
  exact (isEmbedding_toEndomorphism_frameTopology e U hU).isInducing.tendsto_nhds_iff

/-- For a covering frame system, evaluating a smooth almost complex structure at a point is
continuous into the endomorphisms of that tangent space. -/
theorem continuous_toEndomorphism_apply_frameTopology (hcover : ∀ x, ∃ i, x ∈ U i) (x : M) :
    let _ := frameTopology e U hU
    Continuous (fun J : SmoothAlmostComplexStructure I M ↦ J.toEndomorphism x) := by
  let _ := ContMDiffSection.frameTopology (I := I) (n := ∞) e U hU
  let _ := frameTopology e U hU
  exact (ContMDiffSection.continuous_eval_const (I := I) (n := ∞) e U hU hcover x).comp
    (isEmbedding_toEndomorphism_frameTopology e U hU).continuous

/-- For a covering frame system and a locally compact model space, applying a smooth almost complex
structure to a tangent vector is jointly continuous in the structure, for the `C^∞` topology, and
the tangent vector. -/
theorem continuous_apply_frameTopology [LocallyCompactSpace E] (hcover : ∀ x, ∃ i, x ∈ U i) :
    let _ := frameTopology e U hU
    Continuous fun p : SmoothAlmostComplexStructure I M × TangentBundle I M ↦
      TotalSpace.mk' E (E := TangentSpace I) p.2.proj (p.1 p.2.proj p.2.snd) := by
  let _ := ContMDiffSection.frameTopology (I := I) (n := ∞) e U hU
  let _ := frameTopology e U hU
  have hϕ : Continuous fun p : SmoothAlmostComplexStructure I M × TangentBundle I M ↦
      TotalSpace.mk' (E →L[ℝ] E) (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
        p.2.proj (p.1.toEndomorphism p.2.proj) :=
    (ContMDiffSection.continuous_totalSpace_eval (I := I) (n := ∞) e U hU hcover).comp
      (((isEmbedding_toEndomorphism_frameTopology e U hU).continuous.comp continuous_fst).prodMk
        ((FiberBundle.continuous_proj E (TangentSpace I)).comp continuous_snd))
  exact hϕ.clm_bundle_apply (v := fun p ↦ p.2.snd) continuous_snd

/-- For a covering frame system and a locally compact model space, the endomorphisms `J p x` of a
family `p ↦ J p` of smooth almost complex structures that is continuous for the `C^∞` topology
vary continuously in `(p, x)`, as points of the total space of `End(TM)`. -/
theorem continuous_totalSpace_toEndomorphism_of_continuous_frameTopology
    [LocallyCompactSpace E] (hcover : ∀ x, ∃ i, x ∈ U i) {P : Type*} [TopologicalSpace P]
    {J : P → SmoothAlmostComplexStructure I M} :
    let _ := frameTopology e U hU
    Continuous J → Continuous fun q : P × M ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) q.2
        ((J q.1).toEndomorphism q.2) := by
  let _ := ContMDiffSection.frameTopology (I := I) (n := ∞) e U hU
  intro _ hJ
  exact (ContMDiffSection.continuous_totalSpace_eval (I := I) (n := ∞) e U hU hcover).comp
    (((isEmbedding_toEndomorphism_frameTopology e U hU).continuous.comp
      (hJ.comp continuous_fst)).prodMk continuous_snd)

/-- For a covering frame system, the sections of `End(TM)` squaring to `-1` form a closed set, so
the endomorphism section is a closed embedding for the `C^∞` topology. -/
theorem isClosedEmbedding_toEndomorphism_frameTopology (hcover : ∀ x, ∃ i, x ∈ U i) :
    let _ := ContMDiffSection.frameTopology (I := I) (n := ∞) e U hU
    let _ := frameTopology e U hU
    IsClosedEmbedding (toEndomorphism : SmoothAlmostComplexStructure I M → _) := by
  let _ := ContMDiffSection.frameTopology (I := I) (n := ∞) e U hU
  let _ := frameTopology e U hU
  refine ⟨isEmbedding_toEndomorphism_frameTopology e U hU, ?_⟩
  have hrange : range (toEndomorphism : SmoothAlmostComplexStructure I M → _) =
      {s | ∀ x, (s x : E →L[ℝ] E).comp (s x) = -ContinuousLinearMap.id ℝ E} := by
    ext s
    exact ⟨fun ⟨J, hJ⟩ ↦ hJ ▸ J.square_neg, fun h ↦ ⟨⟨s, h⟩, rfl⟩⟩
  rw [hrange]
  exact isClosed_setOf_forall_comp_self_eq_neg_contMDiffSection_frameTopology (n := ⊤) e U hU
    hcover

/-- A covering frame system gives a Hausdorff `C^∞` topology on smooth almost complex
structures. -/
theorem t2Space_frameTopology (hcover : ∀ x, ∃ i, x ∈ U i) :
    let _ := frameTopology e U hU
    T2Space (SmoothAlmostComplexStructure I M) := by
  let _ := ContMDiffSection.frameTopology (I := I) (n := ∞) e U hU
  let _ := frameTopology e U hU
  let _ := ContMDiffSection.t2Space_frameTopology (I := I) (n := ∞) e U hU hcover
  exact (isEmbedding_toEndomorphism_frameTopology e U hU).t2Space

/-- For a locally compact model space `E` (in particular a finite-dimensional one), the `C^∞`
topology on smooth almost complex structures does not depend on the covering frames of `End(TM)`. -/
theorem frameTopology_eq_of_covers [LocallyCompactSpace E] (hcover : ∀ x, ∃ i, x ∈ U i)
    {κ : Type*}
    (e' : κ → Trivialization (E →L[ℝ] E)
      (π (E →L[ℝ] E) (fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)))
    [∀ j, MemTrivializationAtlas (e' j)]
    (U' : κ → Opens M) (hU' : ∀ j, (U' j : Set M) ⊆ (e' j).baseSet)
    (hcover' : ∀ x, ∃ j, x ∈ U' j) :
    frameTopology e U hU = frameTopology e' U' hU' := by
  unfold frameTopology
  rw [ContMDiffSection.frameTopology_eq_of_covers e U hU hcover e' U' hU' hcover']

/-- Negation of smooth almost complex structures is continuous for the `C^∞` topology. -/
theorem continuous_neg_frameTopology :
    let _ := frameTopology e U hU
    Continuous (fun J : SmoothAlmostComplexStructure I M ↦ -J) := by
  let _ := ContMDiffSection.frameTopology (I := I) (n := ∞) e U hU
  let _ := frameTopology e U hU
  let _ := ContMDiffSection.isTopologicalAddGroup_frameTopology (I := I) (n := ∞) e U hU
  refine (continuous_frameTopology_iff e U hU).mpr ?_
  simp only [neg_toEndomorphism]
  exact continuous_neg.comp (isEmbedding_toEndomorphism_frameTopology e U hU).continuous

/-! ### Changing a structure near finitely many disjoint compact sets -/

section Disjoint

open Function

variable [T2Space M] [TopologicalSpace (SmoothAlmostComplexStructure I M)]
  {J : SmoothAlmostComplexStructure I M} {κ : Type*} {S : κ → Set M}
  {p : SmoothAlmostComplexStructure I M → Prop} {Q : κ → SmoothAlmostComplexStructure I M → Prop}
  {O : Set M}

/-- The induction behind `exists_mem_nhds_forall_of_pairwise_disjoint`, for the sets indexed by a
finite set `s`. The structure equals `J` near the other sets. -/
private theorem exists_mem_forall_mem_of_pairwise_disjoint [Finite κ] (hS : ∀ i, IsCompact (S i))
    (hd : Pairwise (Disjoint on S))
    (hQ : ∀ i J₁ J₂, (∀ᶠ z in 𝓝ˢ (S i), J₂.toEndomorphism z = J₁.toEndomorphism z) →
      Q i J₁ → Q i J₂)
    (hstep : ∀ i J₁, p J₁ → (∀ᶠ z in 𝓝ˢ (S i), J₁.toEndomorphism z = J.toEndomorphism z) →
      ∀ V, IsOpen V → S i ⊆ V → ∀ 𝒰 ∈ 𝓝 J₁, ∃ J₂ ∈ 𝒰, p J₂ ∧
        (∀ z ∉ V, J₂.toEndomorphism z = J₁.toEndomorphism z) ∧
        (∀ z ∈ S i, J₂.toEndomorphism z = J₁.toEndomorphism z) ∧ Q i J₂)
    (hJ : p J) (hO : IsOpen O) (hSO : ∀ i, S i ⊆ O) (s : Finset κ) {𝒰 : Set _} (h𝒰 : IsOpen 𝒰)
    (hJ𝒰 : J ∈ 𝒰) :
    ∃ J' ∈ 𝒰, p J' ∧ (∀ z ∉ O, J'.toEndomorphism z = J.toEndomorphism z) ∧
      ∀ i, (i ∈ s → (∀ z ∈ S i, J'.toEndomorphism z = J.toEndomorphism z) ∧ Q i J') ∧
        (i ∉ s → ∀ᶠ z in 𝓝ˢ (S i), J'.toEndomorphism z = J.toEndomorphism z) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨J, hJ𝒰, hJ, by simp, fun i ↦ ⟨by simp, fun _ ↦ .of_forall fun _ ↦ rfl⟩⟩
  | insert i s his ih =>
    obtain ⟨J₁, hJ₁𝒰, hp₁, hO₁, h₁⟩ := ih
    have hJi := (h₁ i).2 his
    -- Separate the `i`-th set from the others, and change `J₁` only near the `i`-th set.
    obtain ⟨Vi, V', hVi, hV', hSVi, hSV', hVd⟩ := SeparatedNhds.of_isCompact_isCompact (hS i)
      ((toFinite {j | j ≠ i}).isCompact_biUnion fun j _ ↦ hS j)
      (disjoint_iUnion₂_right.2 fun j hj ↦ hd (Ne.symm hj))
    obtain ⟨J₂, hJ₂𝒰, hp₂, hO₂, hJ₂i, hQ₂⟩ := hstep i J₁ hp₁ hJi _ (hO.inter hVi)
      (subset_inter (hSO i) hSVi) 𝒰 (h𝒰.mem_nhds hJ₁𝒰)
    refine ⟨J₂, hJ₂𝒰, hp₂, fun z hz ↦ (hO₂ z fun h ↦ hz h.1).trans (hO₁ z hz), fun j ↦ ?_⟩
    rcases eq_or_ne j i with rfl | hj
    · exact ⟨fun _ ↦ ⟨fun z hz ↦ (hJ₂i z hz).trans (hJi.self_of_nhdsSet z hz), hQ₂⟩,
        fun h ↦ absurd (Finset.mem_insert_self _ _) h⟩
    · -- Near the `j`-th set `J₂` is `J₁`.
      have hnear : ∀ᶠ z in 𝓝ˢ (S j), J₂.toEndomorphism z = J₁.toEndomorphism z :=
        Filter.mem_of_superset (hV'.mem_nhdsSet.2 fun z hz ↦ hSV' (mem_biUnion hj hz))
          fun z hz ↦ hO₂ z fun h ↦ hVd.le_bot ⟨h.2, hz⟩
      refine ⟨fun hjs ↦ ?_, fun hjs ↦ ?_⟩
      · obtain ⟨hJj, hQj⟩ := (h₁ j).1 ((Finset.mem_insert.1 hjs).resolve_left hj)
        exact ⟨fun z hz ↦ (hnear.self_of_nhdsSet z hz).trans (hJj z hz), hQ j J₁ J₂ hnear hQj⟩
      · exact (hnear.and ((h₁ j).2 fun h ↦ hjs (Finset.mem_insert_of_mem h))).mono
          fun _ h ↦ h.1.trans h.2

/-- **Changing a structure near finitely many disjoint compact sets, one at a time.** Let `S i` be
finitely many pairwise disjoint compact sets inside an open set `O`, and let `Q i` be a property of
structures that depends only on the structure near `S i`. Suppose that every structure `J₁` with
property `p` that equals `J` near `S i` can be changed, within any neighbourhood of `J₁`, on any
given neighbourhood of `S i` only and not on `S i`, into a structure with properties `p` and
`Q i`. If `J` has property `p`, then in every neighbourhood of `J` there is a structure `J'` with
property `p`, equal to `J` on the `S i` and outside `O`, with all the properties `Q i`. -/
theorem exists_mem_nhds_forall_of_pairwise_disjoint [Finite κ] (hS : ∀ i, IsCompact (S i))
    (hd : Pairwise (Disjoint on S))
    (hQ : ∀ i J₁ J₂, (∀ᶠ z in 𝓝ˢ (S i), J₂.toEndomorphism z = J₁.toEndomorphism z) →
      Q i J₁ → Q i J₂)
    (hstep : ∀ i J₁, p J₁ → (∀ᶠ z in 𝓝ˢ (S i), J₁.toEndomorphism z = J.toEndomorphism z) →
      ∀ V, IsOpen V → S i ⊆ V → ∀ 𝒰 ∈ 𝓝 J₁, ∃ J₂ ∈ 𝒰, p J₂ ∧
        (∀ z ∉ V, J₂.toEndomorphism z = J₁.toEndomorphism z) ∧
        (∀ z ∈ S i, J₂.toEndomorphism z = J₁.toEndomorphism z) ∧ Q i J₂)
    (hJ : p J) (hO : IsOpen O) (hSO : ∀ i, S i ⊆ O) :
    ∀ 𝒰 ∈ 𝓝 J, ∃ J' ∈ 𝒰, p J' ∧ (∀ z ∉ O, J'.toEndomorphism z = J.toEndomorphism z) ∧
      ∀ i, (∀ z ∈ S i, J'.toEndomorphism z = J.toEndomorphism z) ∧ Q i J' := by
  intro 𝒰 h𝒰
  have := Fintype.ofFinite κ
  obtain ⟨𝒰', h𝒰', ho, hJ𝒰'⟩ := mem_nhds_iff.1 h𝒰
  obtain ⟨J', hJ', hp, hJO, h⟩ := exists_mem_forall_mem_of_pairwise_disjoint hS hd hQ hstep hJ hO
    hSO Finset.univ ho hJ𝒰'
  exact ⟨J', h𝒰' hJ', hp, hJO, fun i ↦ (h i).1 (Finset.mem_univ i)⟩

end Disjoint

end SmoothAlmostComplexStructure

namespace SmoothTwoForm

/-- For a covering frame system, the smooth almost complex structures leaving a smooth two-form
invariant form a closed set in the `C^∞` topology. -/
theorem isClosed_setOf_invariant_frameTopology (hcover : ∀ x, ∃ i, x ∈ U i)
    (form : SmoothTwoForm I M) :
    let _ := SmoothAlmostComplexStructure.frameTopology e U hU
    IsClosed {J : SmoothAlmostComplexStructure I M | form.Invariant J} := by
  let _ := ContMDiffSection.frameTopology (I := I) (n := ∞) e U hU
  let _ := SmoothAlmostComplexStructure.frameTopology e U hU
  simp only [invariant_iff]
  exact (isClosed_setOf_forall_eval₂_eq_contMDiffSection_frameTopology (n := ⊤) e U hU hcover
    form).preimage (SmoothAlmostComplexStructure.isEmbedding_toEndomorphism_frameTopology e U
      hU).continuous

/-- For a covering frame system, the compatible structures form a closed subspace of the space of
tame smooth almost complex structures with the `C^∞` topology. -/
theorem isClosed_setOf_invariant_tames_frameTopology (hcover : ∀ x, ∃ i, x ∈ U i)
    (form : SmoothTwoForm I M) :
    let _ := SmoothAlmostComplexStructure.frameTopology e U hU
    IsClosed {J : {J : SmoothAlmostComplexStructure I M // form.Tames J} | form.Invariant J} := by
  let _ := SmoothAlmostComplexStructure.frameTopology e U hU
  exact (isClosed_setOf_invariant_frameTopology e U hU hcover form).preimage continuous_subtypeVal

variable [FiniteDimensional ℝ E]

/-- For a covering frame system and a finite-dimensional model, positivity of `ω(v, J v)` on the
nonzero tangent vectors over a compact set `K` of base points is an open condition on smooth almost
complex structures in the `C^∞` topology. -/
theorem isOpen_setOf_forall_mem_eval₂_pos_frameTopology (hcover : ∀ x, ∃ i, x ∈ U i)
    (form : SmoothTwoForm I M) {K : Set M} (hK : IsCompact K) :
    let _ := SmoothAlmostComplexStructure.frameTopology e U hU
    IsOpen {J : SmoothAlmostComplexStructure I M |
      ∀ x ∈ K, ∀ v : TangentSpace I x, v ≠ 0 → 0 < form.eval₂ x v (J x v)} := by
  let _ := ContMDiffSection.frameTopology (I := I) (n := ∞) e U hU
  let _ := SmoothAlmostComplexStructure.frameTopology e U hU
  exact (isOpen_setOf_forall_mem_eval₂_pos_contMDiffSection_frameTopology (n := ⊤) e U hU hcover
    form hK).preimage (SmoothAlmostComplexStructure.isEmbedding_toEndomorphism_frameTopology e U
      hU).continuous

/-- On a compact manifold with finite-dimensional model, for a covering frame system, tameness by a
smooth two-form is an open condition on smooth almost complex structures in the `C^∞` topology. -/
theorem isOpen_setOf_tames_frameTopology [CompactSpace M] (hcover : ∀ x, ∃ i, x ∈ U i)
    (form : SmoothTwoForm I M) :
    let _ := SmoothAlmostComplexStructure.frameTopology e U hU
    IsOpen {J : SmoothAlmostComplexStructure I M | form.Tames J} := by
  let _ := SmoothAlmostComplexStructure.frameTopology e U hU
  simpa only [mem_univ, true_imp_iff, ← tames_iff] using
    isOpen_setOf_forall_mem_eval₂_pos_frameTopology e U hU hcover form isCompact_univ

/-- On a Lindelöf manifold with finite-dimensional model, for a covering frame system, tameness by
a smooth two-form is a `G_δ` condition on smooth almost complex structures in the `C^∞`
topology. -/
theorem isGδ_setOf_tames_frameTopology [LindelofSpace M] (hcover : ∀ x, ∃ i, x ∈ U i)
    (form : SmoothTwoForm I M) :
    let _ := SmoothAlmostComplexStructure.frameTopology e U hU
    IsGδ {J : SmoothAlmostComplexStructure I M | form.Tames J} := by
  let _ := ContMDiffSection.frameTopology (I := I) (n := ∞) e U hU
  let _ := SmoothAlmostComplexStructure.frameTopology e U hU
  simp only [tames_iff]
  exact (isGδ_setOf_forall_eval₂_pos_contMDiffSection_frameTopology (n := ⊤) e U hU hcover
    form).preimage (SmoothAlmostComplexStructure.isEmbedding_toEndomorphism_frameTopology e U
      hU).continuous

end SmoothTwoForm

end TauCeti
