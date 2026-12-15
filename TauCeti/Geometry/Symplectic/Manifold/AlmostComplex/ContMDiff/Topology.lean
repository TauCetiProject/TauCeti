/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Metrizable.CompletelyMetrizable
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.ContMDiff
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Topology
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.MetricSpace.Polish
import TauCeti.Geometry.Manifold.VectorBundle.Section.CompletelyMetrizable

/-!
# The `Cⁿ` topology on almost complex structures of finite regularity

A `Cⁿ` almost complex structure (`TauCeti.ContMDiffAlmostComplexStructure I n M`) is a `Cⁿ`
section of the tangent endomorphism bundle `End(TM)` squaring to `-1`.
`TauCeti.ContMDiffAlmostComplexStructure.frameTopology` is the subspace topology induced by the
compact derivative topology `ContMDiffSection.frameTopology` on these sections: convergence of the
derivatives of order at most `n` of the frame coefficients, uniformly on compact coordinate sets.
For finite `n` this is the `Cⁿ` topology on the spaces of almost complex structures of finite
regularity that serve as parameter spaces in transversality arguments, where the Sard–Smale
theorem needs a Baire space of parameters of finite differentiability; for `n = ∞` it is the `C^∞`
topology `TauCeti.SmoothAlmostComplexStructure.frameTopology`, through the identification
`TauCeti.ContMDiffAlmostComplexStructure.smoothEquiv`.

As for smooth structures, the topology is supplied explicitly, since the frame domains of `End(TM)`
are parameters. For a covering frame system the endomorphism section is a closed embedding, since
`J² = -1` is a closed condition on sections. Hence the topology is Hausdorff, does not depend on the
covering frames when the model space is locally compact, and, on a Lindelöf manifold with
finite-dimensional model, is completely metrizable, so that the `Cⁿ` almost complex structures form
a Baire space.

Let `σ` be a nondegenerate smooth two-form. For a finite-dimensional model, the `Cⁿ` almost complex
structures tamed by `σ` at every point form an open set on a compact manifold and a `G_δ` set on a
Lindelöf manifold. Those leaving `σ` invariant at every point form a closed set. So, on a Lindelöf
manifold with finite-dimensional model, the `Cⁿ` structures tamed by `σ` and those compatible with
`σ` are completely metrizable Baire spaces. These are the spaces of structures that the Cayley
charts `TauCeti.ContMDiffAlmostComplexStructure.tameCayleyEquiv` and
`TauCeti.ContMDiffAlmostComplexStructure.compatibleCayleyEquiv` parametrize. The sections of
`End(TM)` anticommuting with a structure `J₀` at every point, the model of its Cayley chart, form a
closed set, and so do those that are moreover skew-adjoint for `σ`, the variations of `J₀` among
the structures compatible with `σ`.

## Main declarations

* `TauCeti.ContMDiffAlmostComplexStructure.frameTopology`: the `Cⁿ` topology on `Cⁿ` almost complex
  structures in specified frames of `End(TM)`.
* `TauCeti.ContMDiffAlmostComplexStructure.isClosedEmbedding_toEndomorphism_frameTopology`: for a
  covering frame system, the endomorphism section is a closed embedding.
* `TauCeti.ContMDiffAlmostComplexStructure.continuous_frameTopology_of_contMDiff`: a family of
  `Cⁿ` almost complex structures that is jointly `Cⁿ` in a parameter and the point of `M` is
  continuous for the `Cⁿ` topology.
* `TauCeti.ContMDiffAlmostComplexStructure.isHomeomorph_smoothEquiv_frameTopology`: for `n = ∞`,
  the identification with smooth almost complex structures is a homeomorphism for the `C^∞`
  topology.
* `TauCeti.SmoothAlmostComplexStructure.toContMDiffHomeomorph`,
  `TauCeti.SmoothAlmostComplexStructure.toContMDiffSubtypeHomeomorph`: so viewing smooth almost
  complex structures at regularity `∞` is a homeomorphism, also on the structures satisfying any
  pointwise condition.
* `TauCeti.ContMDiffAlmostComplexStructure.isCompletelyMetrizableSpace_frameTopology`,
  `TauCeti.ContMDiffAlmostComplexStructure.baireSpace_frameTopology`: on a Lindelöf manifold with
  finite-dimensional model, the `Cⁿ` almost complex structures form a completely metrizable space
  and a Baire space.
* `TauCeti.SmoothTwoForm.IsNondegenerate.isOpen_setOf_tames_frameTopology`,
  `TauCeti.SmoothTwoForm.IsNondegenerate.isGδ_setOf_tames_frameTopology`: for a finite-dimensional
  model, tameness is open on a compact manifold and `G_δ` on a Lindelöf manifold.
* `TauCeti.SmoothTwoForm.IsNondegenerate.isClosed_setOf_invariant_frameTopology`: invariance is
  closed.
* In the namespace `TauCeti.ContMDiffAlmostComplexStructure`,
  `isClosed_setOf_forall_mem_tangentSpace_contMDiffSection_frameTopology`, and in the namespace
  `TauCeti.SmoothTwoForm.IsNondegenerate`,
  `isClosed_setOf_forall_mem_compatibleTangentSpace_contMDiffSection_frameTopology`: the
  variations of a structure, and its variations among compatible structures, form closed sets of
  sections.
* `TauCeti.SmoothTwoForm.IsNondegenerate.baireSpace_tames_frameTopology`,
  `TauCeti.SmoothTwoForm.IsNondegenerate.baireSpace_compatible_frameTopology`: on a Lindelöf
  manifold with finite-dimensional model, the tame and the compatible `Cⁿ` structures form Baire
  spaces.

## References

* D. McDuff, D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., Section 3.2 and
  Appendix B (spaces of almost complex structures of finite regularity).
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
variable {n : ℕ∞}

namespace ContMDiffAlmostComplexStructure

/-- The `Cⁿ` topology on `Cⁿ` almost complex structures: the topology induced by the compact
derivative topology `ContMDiffSection.frameTopology` on `Cⁿ` sections of `End(TM)`, in the
specified frames. -/
@[instance_reducible]
def frameTopology : TopologicalSpace (ContMDiffAlmostComplexStructure I n M) :=
  .induced toEndomorphism (ContMDiffSection.frameTopology (I := I) (n := n) e U hU)

/-- The endomorphism section is an embedding for the `Cⁿ` topology. -/
theorem isEmbedding_toEndomorphism_frameTopology :
    let _ := ContMDiffSection.frameTopology (I := I) (n := n) e U hU
    let _ := frameTopology (n := n) e U hU
    IsEmbedding (toEndomorphism : ContMDiffAlmostComplexStructure I n M → _) := by
  let _ := ContMDiffSection.frameTopology (I := I) (n := n) e U hU
  let _ := frameTopology (n := n) e U hU
  exact ⟨.induced _, toEndomorphism_injective⟩

/-- A family of `Cⁿ` almost complex structures is continuous exactly when its family of
endomorphism sections is continuous. -/
theorem continuous_frameTopology_iff {P : Type*} [TopologicalSpace P]
    {J : P → ContMDiffAlmostComplexStructure I n M} :
    let _ := ContMDiffSection.frameTopology (I := I) (n := n) e U hU
    let _ := frameTopology (n := n) e U hU
    Continuous J ↔ Continuous (fun p ↦ (J p).toEndomorphism) := by
  let _ := ContMDiffSection.frameTopology (I := I) (n := n) e U hU
  let _ := frameTopology (n := n) e U hU
  exact (isEmbedding_toEndomorphism_frameTopology e U hU).isInducing.continuous_iff

/-- **Jointly `Cⁿ` families of almost complex structures are continuous.** A family `J p` of `Cⁿ`
almost complex structures on `M`, indexed by a `Cⁿ` manifold `P`, such that `(p, x) ↦ J p x` is
`Cⁿ` from `P × M` to the total space of `End(TM)`, depends continuously on `p` for the `Cⁿ`
topology of any frame system. -/
theorem continuous_frameTopology_of_contMDiff {E' H' P : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace P]
    [ChartedSpace H' P] [IsManifold I' n P] {J : P → ContMDiffAlmostComplexStructure I n M}
    (hJ : ContMDiff (I'.prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) n fun z : P × M ↦
      TotalSpace.mk' (E →L[ℝ] E) (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) z.2
        ((J z.1).toEndomorphism z.2)) :
    let _ := frameTopology (n := n) e U hU
    Continuous J := by
  let _ := ContMDiffSection.frameTopology (I := I) (n := n) e U hU
  let _ := frameTopology (n := n) e U hU
  exact (continuous_frameTopology_iff e U hU).2
    (ContMDiffSection.continuous_frameTopology_of_contMDiff e U hU hJ)

/-- Convergence of `Cⁿ` almost complex structures is convergence of their endomorphism
sections. -/
theorem tendsto_frameTopology_iff {P : Type*} {l : Filter P}
    {J : P → ContMDiffAlmostComplexStructure I n M} {J₀ : ContMDiffAlmostComplexStructure I n M} :
    let _ := ContMDiffSection.frameTopology (I := I) (n := n) e U hU
    let _ := frameTopology (n := n) e U hU
    Tendsto J l (𝓝 J₀) ↔ Tendsto (fun p ↦ (J p).toEndomorphism) l (𝓝 J₀.toEndomorphism) := by
  let _ := ContMDiffSection.frameTopology (I := I) (n := n) e U hU
  let _ := frameTopology (n := n) e U hU
  exact (isEmbedding_toEndomorphism_frameTopology e U hU).isInducing.tendsto_nhds_iff

/-- For a covering frame system, evaluating a `Cⁿ` almost complex structure at a point is
continuous into the endomorphisms of that tangent space. -/
theorem continuous_toEndomorphism_apply_frameTopology (hcover : ∀ x, ∃ i, x ∈ U i) (x : M) :
    let _ := frameTopology (n := n) e U hU
    Continuous (fun J : ContMDiffAlmostComplexStructure I n M ↦ J.toEndomorphism x) := by
  let _ := ContMDiffSection.frameTopology (I := I) (n := n) e U hU
  let _ := frameTopology (n := n) e U hU
  exact (ContMDiffSection.continuous_eval_const (I := I) (n := n) e U hU hcover x).comp
    (isEmbedding_toEndomorphism_frameTopology e U hU).continuous

/-- For a covering frame system and a locally compact model space, applying a `Cⁿ` almost complex
structure to a tangent vector is jointly continuous in the structure, for the `Cⁿ` topology, and
the tangent vector. -/
theorem continuous_apply_frameTopology [LocallyCompactSpace E] (hcover : ∀ x, ∃ i, x ∈ U i) :
    let _ := frameTopology (n := n) e U hU
    Continuous fun p : ContMDiffAlmostComplexStructure I n M × TangentBundle I M ↦
      TotalSpace.mk' E (E := TangentSpace I) p.2.proj (p.1 p.2.proj p.2.snd) := by
  let _ := ContMDiffSection.frameTopology (I := I) (n := n) e U hU
  let _ := frameTopology (n := n) e U hU
  have hϕ : Continuous fun p : ContMDiffAlmostComplexStructure I n M × TangentBundle I M ↦
      TotalSpace.mk' (E →L[ℝ] E) (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
        p.2.proj (p.1.toEndomorphism p.2.proj) :=
    (ContMDiffSection.continuous_totalSpace_eval (I := I) (n := n) e U hU hcover).comp
      (((isEmbedding_toEndomorphism_frameTopology e U hU).continuous.comp continuous_fst).prodMk
        ((FiberBundle.continuous_proj E (TangentSpace I)).comp continuous_snd))
  exact hϕ.clm_bundle_apply (v := fun p ↦ p.2.snd) continuous_snd

/-- For a covering frame system, the `Cⁿ` sections of `End(TM)` squaring to `-1` form a closed set,
so the endomorphism section is a closed embedding for the `Cⁿ` topology. -/
theorem isClosedEmbedding_toEndomorphism_frameTopology (hcover : ∀ x, ∃ i, x ∈ U i) :
    let _ := ContMDiffSection.frameTopology (I := I) (n := n) e U hU
    let _ := frameTopology (n := n) e U hU
    IsClosedEmbedding (toEndomorphism : ContMDiffAlmostComplexStructure I n M → _) := by
  let _ := ContMDiffSection.frameTopology (I := I) (n := n) e U hU
  let _ := frameTopology (n := n) e U hU
  refine ⟨isEmbedding_toEndomorphism_frameTopology e U hU, ?_⟩
  have hrange : range (toEndomorphism : ContMDiffAlmostComplexStructure I n M → _) =
      {s | ∀ x, (s x : E →L[ℝ] E).comp (s x) = -ContinuousLinearMap.id ℝ E} := by
    ext s
    exact ⟨fun ⟨J, hJ⟩ ↦ hJ ▸ J.square_neg, fun h ↦ ⟨⟨s, h⟩, rfl⟩⟩
  rw [hrange]
  exact isClosed_setOf_forall_comp_self_eq_neg_contMDiffSection_frameTopology e U hU hcover

/-- A covering frame system gives a Hausdorff `Cⁿ` topology on `Cⁿ` almost complex structures. -/
theorem t2Space_frameTopology (hcover : ∀ x, ∃ i, x ∈ U i) :
    let _ := frameTopology (n := n) e U hU
    T2Space (ContMDiffAlmostComplexStructure I n M) := by
  let _ := ContMDiffSection.frameTopology (I := I) (n := n) e U hU
  let _ := frameTopology (n := n) e U hU
  let _ := ContMDiffSection.t2Space_frameTopology (I := I) (n := n) e U hU hcover
  exact (isEmbedding_toEndomorphism_frameTopology e U hU).t2Space

/-- For a locally compact model space `E` (in particular a finite-dimensional one), the `Cⁿ`
topology on `Cⁿ` almost complex structures does not depend on the covering frames of
`End(TM)`. -/
theorem frameTopology_eq_of_covers [LocallyCompactSpace E] (hcover : ∀ x, ∃ i, x ∈ U i)
    {κ : Type*}
    (e' : κ → Trivialization (E →L[ℝ] E)
      (π (E →L[ℝ] E) (fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)))
    [∀ j, MemTrivializationAtlas (e' j)]
    (U' : κ → Opens M) (hU' : ∀ j, (U' j : Set M) ⊆ (e' j).baseSet)
    (hcover' : ∀ x, ∃ j, x ∈ U' j) :
    frameTopology (n := n) e U hU = frameTopology (n := n) e' U' hU' := by
  unfold frameTopology
  rw [ContMDiffSection.frameTopology_eq_of_covers e U hU hcover e' U' hU' hcover']

/-- Negation of `Cⁿ` almost complex structures is continuous for the `Cⁿ` topology. -/
theorem continuous_neg_frameTopology :
    let _ := frameTopology (n := n) e U hU
    Continuous (fun J : ContMDiffAlmostComplexStructure I n M ↦ -J) := by
  let _ := ContMDiffSection.frameTopology (I := I) (n := n) e U hU
  let _ := frameTopology (n := n) e U hU
  let _ := ContMDiffSection.isTopologicalAddGroup_frameTopology (I := I) (n := n) e U hU
  refine (continuous_frameTopology_iff e U hU).mpr ?_
  simp only [neg_toEndomorphism]
  exact continuous_neg.comp (isEmbedding_toEndomorphism_frameTopology e U hU).continuous

/-- **The `C^∞` structures are the smooth structures, topologically.** For `n = ∞`, the
identification `TauCeti.ContMDiffAlmostComplexStructure.smoothEquiv` with smooth almost complex
structures is a homeomorphism from the `C^∞` topology `frameTopology` to the `C^∞` topology
`TauCeti.SmoothAlmostComplexStructure.frameTopology`: both are induced by the same sections. -/
theorem isHomeomorph_smoothEquiv_frameTopology :
    let _ := frameTopology (n := ⊤) e U hU
    let _ := SmoothAlmostComplexStructure.frameTopology e U hU
    IsHomeomorph (smoothEquiv : ContMDiffAlmostComplexStructure I ⊤ M → _) := by
  let _ := ContMDiffSection.frameTopology (I := I) (n := ∞) e U hU
  let _ := frameTopology (n := ⊤) e U hU
  let _ := SmoothAlmostComplexStructure.frameTopology e U hU
  refine (Homeomorph.mk smoothEquiv ?_ ?_).isHomeomorph
  · exact (SmoothAlmostComplexStructure.continuous_frameTopology_iff e U hU).mpr
      ((isEmbedding_toEndomorphism_frameTopology (n := ⊤) e U hU).continuous.congr fun J ↦ by
        rw [Equiv.toFun_as_coe, smoothEquiv_apply, toSmooth_toEndomorphism])
  · refine (continuous_frameTopology_iff (n := ⊤) e U hU).mpr
      ((SmoothAlmostComplexStructure.isEmbedding_toEndomorphism_frameTopology e U
        hU).continuous.congr fun J ↦ ContMDiffSection.ext fun x ↦ ?_)
    rw [Equiv.invFun_as_coe, smoothEquiv_symm_apply,
      SmoothAlmostComplexStructure.toContMDiff_toEndomorphism_apply]

/-- For a covering frame system, the `Cᵐ` sections `Y` of `End(TM)` anticommuting with a `Cⁿ`
almost complex structure `J₀` at every point, `Y J₀ + J₀ Y = 0`, form a closed set in the compact
derivative topology. These sections are the variations of `J₀` and the model of its Cayley chart
(`TauCeti.ContMDiffAlmostComplexStructure.cayleyEquiv`). -/
theorem isClosed_setOf_forall_mem_tangentSpace_contMDiffSection_frameTopology {m : ℕ∞}
    (J₀ : ContMDiffAlmostComplexStructure I n M) (hcover : ∀ x, ∃ i, x ∈ U i) :
    let _ := ContMDiffSection.frameTopology (I := I) (n := m) e U hU
    IsClosed {Y : Cₛ^m⟮I; E →L[ℝ] E, fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x⟯ |
      ∀ x, (Y x : Module.End ℝ (TangentSpace I x)) ∈
        (J₀.almostComplexStructureAt x).tangentSpace} := by
  let _ := ContMDiffSection.frameTopology (I := I) (n := m) e U hU
  simp only [AlmostComplexStructure.mem_tangentSpace_iff_apply, almostComplexStructureAt_apply,
    ContinuousLinearMap.coe_coe, ofPred_forall]
  refine isClosed_iInter fun x ↦ isClosed_iInter fun v ↦ ?_
  -- The fibre `TangentSpace I x →L[ℝ] TangentSpace I x` is by definition `E →L[ℝ] E`.
  let ev : Cₛ^m⟮I; E →L[ℝ] E, fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x⟯ →
      (E →L[ℝ] E) := fun Y ↦ Y x
  have hx : Continuous ev :=
    ContMDiffSection.continuous_eval_const (I := I) (n := m) e U hU hcover x
  exact isClosed_eq (f := fun Y ↦ ev Y (J₀ x v : E))
    (g := fun Y ↦ -(J₀.toEndomorphism x : E →L[ℝ] E) (ev Y (v : E)))
    ((continuous_eval_const _).comp hx)
    (((J₀.toEndomorphism x : E →L[ℝ] E).continuous.comp
      ((continuous_eval_const _).comp hx)).neg)

section Lindelof

variable [FiniteDimensional ℝ E] [LindelofSpace M]

/-- On a Lindelöf manifold with finite-dimensional model, the `Cⁿ` almost complex structures with
the `Cⁿ` topology of any covering frame system form a completely metrizable space: a closed
subspace of the `Cⁿ` sections of `End(TM)`. -/
theorem isCompletelyMetrizableSpace_frameTopology (hcover : ∀ x, ∃ i, x ∈ U i) :
    let _ := frameTopology (n := n) e U hU
    IsCompletelyMetrizableSpace (ContMDiffAlmostComplexStructure I n M) := by
  let _ := ContMDiffSection.frameTopology (I := I) (n := n) e U hU
  let _ := frameTopology (n := n) e U hU
  have := ContMDiffSection.isCompletelyMetrizableSpace_frameTopology (I := I) (n := n) e U hU
    hcover
  exact (isClosedEmbedding_toEndomorphism_frameTopology e U hU hcover).IsCompletelyMetrizableSpace

/-- On a Lindelöf manifold with finite-dimensional model, the `Cⁿ` almost complex structures with
the `Cⁿ` topology of any covering frame system form a Baire space. -/
theorem baireSpace_frameTopology (hcover : ∀ x, ∃ i, x ∈ U i) :
    let _ := frameTopology (n := n) e U hU
    BaireSpace (ContMDiffAlmostComplexStructure I n M) := by
  let _ := frameTopology (n := n) e U hU
  have := isCompletelyMetrizableSpace_frameTopology (n := n) e U hU hcover
  infer_instance

end Lindelof

end ContMDiffAlmostComplexStructure

namespace SmoothAlmostComplexStructure

/-- **Smooth structures as structures of regularity `⊤`.** For the `C^∞` topologies of a frame
system of `End(TM)`, viewing a smooth almost complex structure as one of regularity `⊤`
(`TauCeti.SmoothAlmostComplexStructure.toContMDiff`) is a homeomorphism, the inverse of
`TauCeti.ContMDiffAlmostComplexStructure.smoothEquiv`. -/
def toContMDiffHomeomorph :
    let _ := frameTopology e U hU
    let _ := ContMDiffAlmostComplexStructure.frameTopology (n := ⊤) e U hU
    SmoothAlmostComplexStructure I M ≃ₜ ContMDiffAlmostComplexStructure I ⊤ M :=
  let _ := frameTopology e U hU
  let _ := ContMDiffAlmostComplexStructure.frameTopology (n := ⊤) e U hU
  { toEquiv := ContMDiffAlmostComplexStructure.smoothEquiv.symm
    continuous_toFun := ((Equiv.isHomeomorph_symm_iff _).2
      (ContMDiffAlmostComplexStructure.isHomeomorph_smoothEquiv_frameTopology e U hU)).continuous
    continuous_invFun :=
      (ContMDiffAlmostComplexStructure.isHomeomorph_smoothEquiv_frameTopology e U hU).continuous }

/-- The homeomorphism `toContMDiffHomeomorph` views a smooth structure at regularity `⊤`. -/
@[simp]
theorem toContMDiffHomeomorph_apply (J : SmoothAlmostComplexStructure I M) :
    let _ := frameTopology e U hU
    let _ := ContMDiffAlmostComplexStructure.frameTopology (n := ⊤) e U hU
    toContMDiffHomeomorph e U hU J = J.toContMDiff ⊤ :=
  ContMDiffAlmostComplexStructure.smoothEquiv_symm_apply J

/-- The inverse of `toContMDiffHomeomorph` views a structure of regularity `⊤` as a smooth
structure. -/
@[simp]
theorem toContMDiffHomeomorph_symm_apply (J : ContMDiffAlmostComplexStructure I ⊤ M) :
    let _ := frameTopology e U hU
    let _ := ContMDiffAlmostComplexStructure.frameTopology (n := ⊤) e U hU
    (toContMDiffHomeomorph e U hU).symm J = J.toSmooth :=
  ContMDiffAlmostComplexStructure.smoothEquiv_apply J

/-- **Smooth structures as structures of regularity `⊤`, on a subtype.** The homeomorphism
`toContMDiffHomeomorph` restricts to a homeomorphism between the structures satisfying any
pointwise condition `P`. -/
def toContMDiffSubtypeHomeomorph (P : ∀ x, AlmostComplexStructure (TangentSpace I x) → Prop) :
    let _ := frameTopology e U hU
    let _ := ContMDiffAlmostComplexStructure.frameTopology (n := ⊤) e U hU
    {J : SmoothAlmostComplexStructure I M // ∀ x, P x (J.almostComplexStructureAt x)} ≃ₜ
      {J : ContMDiffAlmostComplexStructure I ⊤ M // ∀ x, P x (J.almostComplexStructureAt x)} :=
  let _ := frameTopology e U hU
  let _ := ContMDiffAlmostComplexStructure.frameTopology (n := ⊤) e U hU
  (toContMDiffHomeomorph e U hU).subtype fun J ↦ by
    rw [toContMDiffHomeomorph_apply, toContMDiff_almostComplexStructureAt]

/-- The homeomorphism `toContMDiffSubtypeHomeomorph` views a smooth structure at regularity `⊤`. -/
@[simp]
theorem coe_toContMDiffSubtypeHomeomorph_apply
    (P : ∀ x, AlmostComplexStructure (TangentSpace I x) → Prop)
    (J : {J : SmoothAlmostComplexStructure I M // ∀ x, P x (J.almostComplexStructureAt x)}) :
    let _ := frameTopology e U hU
    let _ := ContMDiffAlmostComplexStructure.frameTopology (n := ⊤) e U hU
    (toContMDiffSubtypeHomeomorph e U hU P J : ContMDiffAlmostComplexStructure I ⊤ M) =
      J.val.toContMDiff ⊤ :=
  toContMDiffHomeomorph_apply e U hU J.val

/-- The inverse of `toContMDiffSubtypeHomeomorph` views a structure of regularity `⊤` as a smooth
structure. -/
@[simp]
theorem coe_toContMDiffSubtypeHomeomorph_symm_apply
    (P : ∀ x, AlmostComplexStructure (TangentSpace I x) → Prop)
    (J : {J : ContMDiffAlmostComplexStructure I ⊤ M // ∀ x, P x (J.almostComplexStructureAt x)}) :
    let _ := frameTopology e U hU
    let _ := ContMDiffAlmostComplexStructure.frameTopology (n := ⊤) e U hU
    ((toContMDiffSubtypeHomeomorph e U hU P).symm J : SmoothAlmostComplexStructure I M) =
      J.val.toSmooth :=
  toContMDiffHomeomorph_symm_apply e U hU J.val

end SmoothAlmostComplexStructure

namespace SmoothTwoForm.IsNondegenerate

variable {σ : SmoothTwoForm I M} (hσ : σ.IsNondegenerate)

/-- The `Cⁿ` almost complex structures leaving a nondegenerate smooth two-form `σ` invariant at
every point are the endomorphism sections preserving `σ`. -/
private theorem setOf_invariant_eq_preimage :
    {J : ContMDiffAlmostComplexStructure I n M |
        ∀ x, (hσ.symplecticFormAt x).Invariant (J.almostComplexStructureAt x)} =
      ContMDiffAlmostComplexStructure.toEndomorphism ⁻¹'
        {s | ∀ (x : M) (v w : TangentSpace I x), σ.eval₂ x (s x v) (s x w) = σ.eval₂ x v w} := by
  ext J
  simp only [mem_ofPred_eq, mem_preimage, SymplecticForm.invariant_iff, symplecticFormAt_apply,
    ContMDiffAlmostComplexStructure.almostComplexStructureAt_apply]

/-- Over a set `K` of base points, the `Cⁿ` almost complex structures tamed by a
nondegenerate smooth two-form `σ` over `K` are the endomorphism sections `s` with `σ(v, s v)`
positive on the nonzero tangent vectors over `K`. -/
private theorem setOf_forall_mem_tames_eq_preimage (K : Set M) :
    {J : ContMDiffAlmostComplexStructure I n M |
        ∀ x ∈ K, (hσ.symplecticFormAt x).Tames (J.almostComplexStructureAt x)} =
      ContMDiffAlmostComplexStructure.toEndomorphism ⁻¹'
        {s | ∀ x ∈ K, ∀ v : TangentSpace I x, v ≠ 0 → 0 < σ.eval₂ x v (s x v)} := by
  ext J
  simp only [mem_ofPred_eq, mem_preimage, SymplecticForm.Tames, symplecticFormAt_apply,
    ContMDiffAlmostComplexStructure.almostComplexStructureAt_apply]

/-- For a covering frame system, the `Cⁿ` almost complex structures leaving a nondegenerate smooth
two-form `σ` invariant at every point form a closed set in the `Cⁿ` topology. -/
theorem isClosed_setOf_invariant_frameTopology (hcover : ∀ x, ∃ i, x ∈ U i) :
    let _ := ContMDiffAlmostComplexStructure.frameTopology (n := n) e U hU
    IsClosed {J : ContMDiffAlmostComplexStructure I n M |
      ∀ x, (hσ.symplecticFormAt x).Invariant (J.almostComplexStructureAt x)} := by
  let _ := ContMDiffSection.frameTopology (I := I) (n := n) e U hU
  let _ := ContMDiffAlmostComplexStructure.frameTopology (n := n) e U hU
  rw [setOf_invariant_eq_preimage]
  exact (SmoothTwoForm.isClosed_setOf_forall_eval₂_eq_contMDiffSection_frameTopology e U hU hcover
    σ).preimage (ContMDiffAlmostComplexStructure.isEmbedding_toEndomorphism_frameTopology e U
      hU).continuous

/-- For a covering frame system, the `Cᵐ` sections `Y` of `End(TM)` lying at every point in the
compatible tangent space of a `Cⁿ` almost complex structure `J₀` for a nondegenerate smooth
two-form `σ`, that is anticommuting with `J₀` and skew-adjoint for `σ`, form a closed set in the
compact derivative topology. These sections are the variations of `J₀` among the structures
compatible with `σ`. -/
theorem isClosed_setOf_forall_mem_compatibleTangentSpace_contMDiffSection_frameTopology {m : ℕ∞}
    (J₀ : ContMDiffAlmostComplexStructure I n M) (hcover : ∀ x, ∃ i, x ∈ U i) :
    let _ := ContMDiffSection.frameTopology (I := I) (n := m) e U hU
    IsClosed {Y : Cₛ^m⟮I; E →L[ℝ] E, fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x⟯ |
      ∀ x, (Y x : Module.End ℝ (TangentSpace I x)) ∈
        (hσ.symplecticFormAt x).compatibleTangentSpace (J₀.almostComplexStructureAt x)} := by
  let _ := ContMDiffSection.frameTopology (I := I) (n := m) e U hU
  have hset : {Y : Cₛ^m⟮I; E →L[ℝ] E, fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x⟯ |
      ∀ x, (Y x : Module.End ℝ (TangentSpace I x)) ∈
        (hσ.symplecticFormAt x).compatibleTangentSpace (J₀.almostComplexStructureAt x)} =
      {Y | ∀ x, (Y x : Module.End ℝ (TangentSpace I x)) ∈
        (J₀.almostComplexStructureAt x).tangentSpace} ∩
      {Y | ∀ (x : M) (v w : TangentSpace I x), σ.eval₂ x (Y x v) w + σ.eval₂ x v (Y x w) = 0} := by
    ext Y
    simp only [mem_ofPred_eq, mem_inter_iff, SymplecticForm.mem_compatibleTangentSpace,
      AlmostComplexStructure.mem_tangentSpace_iff_apply, symplecticFormAt_apply,
      ContinuousLinearMap.coe_coe, forall_and]
  rw [hset]
  refine (J₀.isClosed_setOf_forall_mem_tangentSpace_contMDiffSection_frameTopology e U hU
    hcover).inter ?_
  simp only [ofPred_forall]
  refine isClosed_iInter fun x ↦ isClosed_iInter fun v ↦ isClosed_iInter fun w ↦ ?_
  have hx := ContMDiffSection.continuous_eval_const (I := I) (n := m) e U hU hcover x
  have hv := (continuous_eval_const v).comp hx
  have hw := (continuous_eval_const w).comp hx
  refine isClosed_eq ?_ continuous_const
  simp only [SmoothBundleForm.eval₂_apply]
  exact ((σ.val x).coe_continuous.comp
      (hv.matrixVecCons (continuous_const.matrixVecCons continuous_const))).add
    ((σ.val x).coe_continuous.comp
      (continuous_const.matrixVecCons (hw.matrixVecCons continuous_const)))

variable [FiniteDimensional ℝ E]

/-- For a covering frame system and a finite-dimensional model, tameness by a nondegenerate smooth
two-form `σ` over a compact set `K` of base points is an open condition on `Cⁿ` almost complex
structures in the `Cⁿ` topology. -/
theorem isOpen_setOf_forall_mem_tames_frameTopology (hcover : ∀ x, ∃ i, x ∈ U i) {K : Set M}
    (hK : IsCompact K) :
    let _ := ContMDiffAlmostComplexStructure.frameTopology (n := n) e U hU
    IsOpen {J : ContMDiffAlmostComplexStructure I n M |
      ∀ x ∈ K, (hσ.symplecticFormAt x).Tames (J.almostComplexStructureAt x)} := by
  let _ := ContMDiffSection.frameTopology (I := I) (n := n) e U hU
  let _ := ContMDiffAlmostComplexStructure.frameTopology (n := n) e U hU
  rw [setOf_forall_mem_tames_eq_preimage]
  exact (SmoothTwoForm.isOpen_setOf_forall_mem_eval₂_pos_contMDiffSection_frameTopology e U hU
    hcover σ hK).preimage
      (ContMDiffAlmostComplexStructure.isEmbedding_toEndomorphism_frameTopology e U hU).continuous

/-- On a compact manifold with finite-dimensional model, for a covering frame system, tameness by
a nondegenerate smooth two-form is an open condition on `Cⁿ` almost complex structures in the `Cⁿ`
topology. -/
theorem isOpen_setOf_tames_frameTopology [CompactSpace M] (hcover : ∀ x, ∃ i, x ∈ U i) :
    let _ := ContMDiffAlmostComplexStructure.frameTopology (n := n) e U hU
    IsOpen {J : ContMDiffAlmostComplexStructure I n M |
      ∀ x, (hσ.symplecticFormAt x).Tames (J.almostComplexStructureAt x)} := by
  let _ := ContMDiffAlmostComplexStructure.frameTopology (n := n) e U hU
  simpa only [mem_univ, true_imp_iff] using
    isOpen_setOf_forall_mem_tames_frameTopology (n := n) e U hU hσ hcover isCompact_univ

variable [LindelofSpace M]

/-- On a Lindelöf manifold with finite-dimensional model, for a covering frame system, tameness by
a nondegenerate smooth two-form is a `G_δ` condition on `Cⁿ` almost complex structures in the `Cⁿ`
topology. -/
theorem isGδ_setOf_tames_frameTopology (hcover : ∀ x, ∃ i, x ∈ U i) :
    let _ := ContMDiffAlmostComplexStructure.frameTopology (n := n) e U hU
    IsGδ {J : ContMDiffAlmostComplexStructure I n M |
      ∀ x, (hσ.symplecticFormAt x).Tames (J.almostComplexStructureAt x)} := by
  let _ := ContMDiffSection.frameTopology (I := I) (n := n) e U hU
  let _ := ContMDiffAlmostComplexStructure.frameTopology (n := n) e U hU
  have hset := setOf_forall_mem_tames_eq_preimage (n := n) hσ univ
  simp only [mem_univ, true_imp_iff] at hset
  rw [hset]
  exact (SmoothTwoForm.isGδ_setOf_forall_eval₂_pos_contMDiffSection_frameTopology e U hU hcover
    σ).preimage (ContMDiffAlmostComplexStructure.isEmbedding_toEndomorphism_frameTopology e U
      hU).continuous

/-- On a Lindelöf manifold with finite-dimensional model, for a covering frame system,
compatibility with a nondegenerate smooth two-form is a `G_δ` condition on `Cⁿ` almost complex
structures in the `Cⁿ` topology: tameness is `G_δ` and invariance is closed. -/
theorem isGδ_setOf_compatible_frameTopology (hcover : ∀ x, ∃ i, x ∈ U i) :
    let _ := ContMDiffAlmostComplexStructure.frameTopology (n := n) e U hU
    IsGδ {J : ContMDiffAlmostComplexStructure I n M |
      ∀ x, (hσ.symplecticFormAt x).Compatible (J.almostComplexStructureAt x)} := by
  let _ := ContMDiffAlmostComplexStructure.frameTopology (n := n) e U hU
  -- Metrizability makes the space perfectly normal, which `IsClosed.isGδ` needs below.
  have := ContMDiffAlmostComplexStructure.isCompletelyMetrizableSpace_frameTopology (n := n) e U
    hU hcover
  have hset : {J : ContMDiffAlmostComplexStructure I n M |
      ∀ x, (hσ.symplecticFormAt x).Compatible (J.almostComplexStructureAt x)} =
      {J | ∀ x, (hσ.symplecticFormAt x).Tames (J.almostComplexStructureAt x)} ∩
        {J | ∀ x, (hσ.symplecticFormAt x).Invariant (J.almostComplexStructureAt x)} := by
    ext J
    simp only [mem_ofPred_eq, mem_inter_iff, SymplecticForm.compatible_iff, forall_and]
    exact and_comm
  rw [hset]
  exact (isGδ_setOf_tames_frameTopology e U hU hσ hcover).inter
    (isClosed_setOf_invariant_frameTopology e U hU hσ hcover).isGδ

/-- On a Lindelöf manifold with finite-dimensional model, the `Cⁿ` almost complex structures tamed
by a nondegenerate smooth two-form, with the `Cⁿ` topology of any covering frame system, form a
completely metrizable space. -/
theorem isCompletelyMetrizableSpace_tames_frameTopology (hcover : ∀ x, ∃ i, x ∈ U i) :
    let _ := ContMDiffAlmostComplexStructure.frameTopology (n := n) e U hU
    IsCompletelyMetrizableSpace {J : ContMDiffAlmostComplexStructure I n M //
      ∀ x, (hσ.symplecticFormAt x).Tames (J.almostComplexStructureAt x)} := by
  let _ := ContMDiffAlmostComplexStructure.frameTopology (n := n) e U hU
  have := ContMDiffAlmostComplexStructure.isCompletelyMetrizableSpace_frameTopology (n := n) e U
    hU hcover
  exact (isGδ_setOf_tames_frameTopology e U hU hσ hcover).isCompletelyMetrizableSpace

/-- On a Lindelöf manifold with finite-dimensional model, the `Cⁿ` almost complex structures
compatible with a nondegenerate smooth two-form, with the `Cⁿ` topology of any covering frame
system, form a completely metrizable space. -/
theorem isCompletelyMetrizableSpace_compatible_frameTopology (hcover : ∀ x, ∃ i, x ∈ U i) :
    let _ := ContMDiffAlmostComplexStructure.frameTopology (n := n) e U hU
    IsCompletelyMetrizableSpace {J : ContMDiffAlmostComplexStructure I n M //
      ∀ x, (hσ.symplecticFormAt x).Compatible (J.almostComplexStructureAt x)} := by
  let _ := ContMDiffAlmostComplexStructure.frameTopology (n := n) e U hU
  have := ContMDiffAlmostComplexStructure.isCompletelyMetrizableSpace_frameTopology (n := n) e U
    hU hcover
  exact (isGδ_setOf_compatible_frameTopology e U hU hσ hcover).isCompletelyMetrizableSpace

/-- On a Lindelöf manifold with finite-dimensional model, the `Cⁿ` almost complex structures tamed
by a nondegenerate smooth two-form, with the `Cⁿ` topology of any covering frame system, form a
Baire space. -/
theorem baireSpace_tames_frameTopology (hcover : ∀ x, ∃ i, x ∈ U i) :
    let _ := ContMDiffAlmostComplexStructure.frameTopology (n := n) e U hU
    BaireSpace {J : ContMDiffAlmostComplexStructure I n M //
      ∀ x, (hσ.symplecticFormAt x).Tames (J.almostComplexStructureAt x)} := by
  let _ := ContMDiffAlmostComplexStructure.frameTopology (n := n) e U hU
  have := isCompletelyMetrizableSpace_tames_frameTopology (n := n) e U hU hσ hcover
  infer_instance

/-- On a Lindelöf manifold with finite-dimensional model, the `Cⁿ` almost complex structures
compatible with a nondegenerate smooth two-form, with the `Cⁿ` topology of any covering frame
system, form a Baire space. -/
theorem baireSpace_compatible_frameTopology (hcover : ∀ x, ∃ i, x ∈ U i) :
    let _ := ContMDiffAlmostComplexStructure.frameTopology (n := n) e U hU
    BaireSpace {J : ContMDiffAlmostComplexStructure I n M //
      ∀ x, (hσ.symplecticFormAt x).Compatible (J.almostComplexStructureAt x)} := by
  let _ := ContMDiffAlmostComplexStructure.frameTopology (n := n) e U hU
  have := isCompletelyMetrizableSpace_compatible_frameTopology (n := n) e U hU hσ hcover
  infer_instance

end SmoothTwoForm.IsNondegenerate

end TauCeti
