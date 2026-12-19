/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Complex.Stein.Basic
public import TauCeti.Geometry.Manifold.Complex.StructureSheaf.Basic
public import TauCeti.Geometry.Manifold.Instances.OnePoint.Basic
public import TauCeti.Topology.Algebra.PointTopology.Metric
public import TauCeti.Topology.Algebra.PointTopology.Separation
public import TauCeti.Topology.Algebra.PointTopology.Zariski
import TauCeti.Algebra.Algebra.Pi
import TauCeti.Geometry.Manifold.ContMDiff.Analytic

/-!
# The Gelfand and Zariski topologies on characters of global holomorphic functions

Let `X` be a charted space modelled on a complex model with corners `I : ModelWithCorners ℂ E H`,
and let `𝒪_X(⊤) = (holomorphicStructureSheaf I X).obj.obj (op ⊤)` be its `ℂ`-algebra of global
complex analytic functions. On the character space `𝒪_X(⊤) →ₐ[ℂ] ℂ`, the Gelfand topology is
Tau Ceti's point topology `TauCeti.PointTopology.topology`, and the Zariski topology is
`TauCeti.PointTopology.zariskiTopology`.

Point evaluation `evalTopAlgHom I X : X → (𝒪_X(⊤) →ₐ[ℂ] ℂ)` is always continuous for the Gelfand
topology. Whenever a family of global complex analytic functions induces (or embeds) the topology
of `X` — in particular whenever `X` admits a complex analytic topological embedding into a
finite-dimensional complex normed space — point evaluation is inducing (respectively a topological
embedding). When it is an embedding, it is a homeomorphism as soon as every character is evaluation
at some point.

On any finite charted space `X`, `X` is discrete, `𝒪_X(⊤)` is isomorphic to `X → ℂ`, point
evaluation is unconditionally a homeomorphism `X ≃ₜ (𝒪_X(⊤) →ₐ[ℂ] ℂ)`, every singleton character is
a basic Zariski open set, and both the Gelfand and Zariski topologies coincide with the discrete
topology `⊥`. By contrast, on the Riemann sphere `OnePoint ℂ` the character space is a singleton and
point evaluation is not injective.

Finally, on every nonempty boundaryless Stein manifold of positive complex dimension, the Gelfand
topology is strictly finer than the Zariski topology (`topology < zariskiTopology`): by the
analytic identity theorem on connected components, any basic Zariski open set meeting a connected
component is dense in it, so a small Gelfand-open evaluation ball around a point cannot contain any
basic Zariski neighborhood when separated from another point of the same component. On the complex
line `ℂ`, in particular, the open unit disc of characters is Gelfand-open and not Zariski-open.

## Main definitions

* `TauCeti.holomorphicStructureSheaf.globalSectionsHomeomorphOfFinite`: on a finite charted space,
  point evaluation bundled as a homeomorphism `X ≃ₜ (𝒪_X(⊤) →ₐ[ℂ] ℂ)`.

## Main results

* `TauCeti.holomorphicStructureSheaf.continuous_evalTopAlgHom`: continuity of point evaluation into
  `𝒪_X(⊤) →ₐ[ℂ] ℂ` for the Gelfand topology.
* `TauCeti.holomorphicStructureSheaf.isInducing_evalTopAlgHom_of_isInducing`,
  `TauCeti.holomorphicStructureSheaf.isEmbedding_evalTopAlgHom_of_isEmbedding`,
  `TauCeti.holomorphicStructureSheaf.isEmbedding_evalTopAlgHom_of_isEmbedding_normedSpace`, and
  `TauCeti.holomorphicStructureSheaf.isHomeomorph_evalTopAlgHom_of_isEmbedding_of_surjective`:
  topological reconstruction criteria for `X → (𝒪_X(⊤) →ₐ[ℂ] ℂ)`.
* `TauCeti.holomorphicStructureSheaf.isHomeomorph_evalTopAlgHom_of_finite`,
  `TauCeti.holomorphicStructureSheaf.exists_basicZariskiOpen_eq_singleton_of_finite`,
  `TauCeti.holomorphicStructureSheaf.zariskiTopology_eq_bot_of_finite`, and
  `TauCeti.holomorphicStructureSheaf.topology_eq_zariskiTopology_of_finite`: unconditional
  reconstruction and equality of Gelfand, Zariski, and discrete topologies on finite spaces.
* `TauCeti.holomorphicStructureSheaf.instUniqueGlobalSectionsAlgHomOnePoint` and
  `TauCeti.holomorphicStructureSheaf.not_injective_evalTopAlgHom_onePoint`: singleton character
  space and non-injectivity of point evaluation on `OnePoint ℂ`.
* `TauCeti.holomorphicStructureSheaf.topology_lt_zariskiTopology_of_isSteinManifold`,
  `TauCeti.holomorphicStructureSheaf.topology_lt_zariskiTopology_complex`, and
  `TauCeti.holomorphicStructureSheaf.not_isOpen_zariskiTopology_setOf_norm_apply_lt_one`: strict
  refinement `topology < zariskiTopology` on nonempty positive-dimensional boundaryless Stein
  manifolds and the unit-disc separation on `ℂ`.

## References

* H. Grauert and R. Remmert, *Theory of Stein Spaces*, Grundlehren der mathematischen
  Wissenschaften 236, Springer, 1979, Chapter V, §7.3.
* O. Benoist, *Stein spaces and Stein algebras*, arXiv:2410.05521.
* O. Forster, *Lectures on Riemann Surfaces*, Graduate Texts in Mathematics 81, Springer, 1981, §6.
-/

public noncomputable section

open CategoryTheory Filter Opposite Set TopologicalSpace Topology
open scoped ContDiff Manifold TauCeti.PointTopology

namespace TauCeti.holomorphicStructureSheaf

section GlobalSections

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℂ E H)
  (X : Type) [TopologicalSpace X] [ChartedSpace H X]

/-- Point evaluation from `X` into the character space `𝒪_X(⊤) →ₐ[ℂ] ℂ` is continuous for the
Gelfand topology `TauCeti.PointTopology.topology`. -/
@[continuity, fun_prop]
theorem continuous_evalTopAlgHom : Continuous (evalTopAlgHom I X) :=
  PointTopology.continuous_iff.2 fun s ↦ by
    simpa only [evalTopAlgHom_apply] using (contMDiff_top s).continuous

end GlobalSections

section ReconstructionCriterion

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℂ E H}
  {X : Type} [TopologicalSpace X] [ChartedSpace H X]

/-- Evaluating the point evaluations of `X` at the global sections given by a family `g` of analytic
functions recovers `g`. -/
private theorem eval_comp_evalTopAlgHom {ι : Type*} (g : ι → C^ω⟮I, X; ℂ⟯) :
    (fun (φ : (holomorphicStructureSheaf I X).obj.obj (op ⊤) →ₐ[ℂ] ℂ) i ↦
      φ ((globalSectionsContMDiffMapEquiv I X).symm (g i))) ∘ evalTopAlgHom I X =
      fun x i ↦ g i x := by
  ext x i
  rw [Function.comp_apply, evalTopAlgHom_apply, globalSectionsContMDiffMapEquiv_symm_apply]

/-- If an indexed family of global complex analytic functions induces the topology of `X`, then
point evaluation into `𝒪_X(⊤) →ₐ[ℂ] ℂ` is inducing for the Gelfand topology. -/
theorem isInducing_evalTopAlgHom_of_isInducing {ι : Type*} {f : ι → X → ℂ}
    (hf : ∀ i, ContMDiff I 𝓘(ℂ) ω (f i)) (hind : IsInducing (fun x i ↦ f i x)) :
    IsInducing (evalTopAlgHom I X) :=
  .of_comp (continuous_evalTopAlgHom I X) (continuous_pi fun _ ↦ PointTopology.continuous_eval _)
    ((eval_comp_evalTopAlgHom fun i ↦ ⟨f i, hf i⟩).symm ▸ hind)

/-- If an indexed family of global complex analytic functions embeds `X` into `ι → ℂ`, then point
evaluation into `𝒪_X(⊤) →ₐ[ℂ] ℂ` is a topological embedding for the Gelfand topology. -/
theorem isEmbedding_evalTopAlgHom_of_isEmbedding {ι : Type*} {f : ι → X → ℂ}
    (hf : ∀ i, ContMDiff I 𝓘(ℂ) ω (f i)) (hemb : IsEmbedding (fun x i ↦ f i x)) :
    IsEmbedding (evalTopAlgHom I X) :=
  .of_comp (continuous_evalTopAlgHom I X) (continuous_pi fun _ ↦ PointTopology.continuous_eval _)
    ((eval_comp_evalTopAlgHom fun i ↦ ⟨f i, hf i⟩).symm ▸ hemb)

/-- If `X` admits a complex analytic topological embedding into a finite-dimensional complex normed
space `F`, then point evaluation into `𝒪_X(⊤) →ₐ[ℂ] ℂ` is a topological embedding for the Gelfand
topology. -/
theorem isEmbedding_evalTopAlgHom_of_isEmbedding_normedSpace {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {ι : X → F} (hι : ContMDiff I 𝓘(ℂ, F) ω ι) (hemb : IsEmbedding ι) :
    IsEmbedding (evalTopAlgHom I X) := by
  let b := Module.finBasis ℂ F
  refine isEmbedding_evalTopAlgHom_of_isEmbedding
    (f := fun j x ↦ b.coord j (ι x))
    (fun j ↦ (LinearMap.toContinuousLinearMap (b.coord j)).contDiff.contMDiff.comp hι) ?_
  exact b.equivFunL.toHomeomorph.isEmbedding.comp hemb

/-- If `X` admits a complex analytic topological embedding into a finite-dimensional complex normed
space `F` and point evaluation onto `𝒪_X(⊤) →ₐ[ℂ] ℂ` is surjective, then point evaluation is a
homeomorphism onto `𝒪_X(⊤) →ₐ[ℂ] ℂ` with the Gelfand topology. -/
theorem isHomeomorph_evalTopAlgHom_of_isEmbedding_of_surjective {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {ι : X → F} (hι : ContMDiff I 𝓘(ℂ, F) ω ι) (hemb : IsEmbedding ι)
    (hsurj : Function.Surjective (evalTopAlgHom I X)) :
    IsHomeomorph (evalTopAlgHom I X) :=
  isHomeomorph_iff_isEmbedding_surjective.2
    ⟨isEmbedding_evalTopAlgHom_of_isEmbedding_normedSpace hι hemb, hsurj⟩

end ReconstructionCriterion

section Finite

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℂ E H)
  (X : Type) [TopologicalSpace X] [ChartedSpace H X] [Finite X]

/-- On any finite charted space `X`, point evaluation into `𝒪_X(⊤) →ₐ[ℂ] ℂ` is a homeomorphism for
the Gelfand topology. -/
theorem isHomeomorph_evalTopAlgHom_of_finite : IsHomeomorph (evalTopAlgHom I X) := by
  have := I.t1Space X
  let eqv := (Pi.evalAlgHomEquiv ℂ X).trans (globalSectionsEquivPi I X).pointComapHomeomorph.toEquiv
  have heqv : evalTopAlgHom I X = eqv := by
    ext x s
    simp [eqv]
  have := Finite.of_equiv X eqv
  rw [heqv]
  exact eqv.toHomeomorphOfDiscrete.isHomeomorph

/-- On any finite charted space `X`, point evaluation is a homeomorphism from `X` onto the
character space `𝒪_X(⊤) →ₐ[ℂ] ℂ` equipped with the Gelfand topology. -/
def globalSectionsHomeomorphOfFinite :
    X ≃ₜ ((holomorphicStructureSheaf I X).obj.obj (op ⊤) →ₐ[ℂ] ℂ) :=
  (isHomeomorph_evalTopAlgHom_of_finite I X).homeomorph

/-- The homeomorphism `globalSectionsHomeomorphOfFinite` is point evaluation. -/
@[simp]
theorem globalSectionsHomeomorphOfFinite_apply (x : X) :
    globalSectionsHomeomorphOfFinite I X x = evalTopAlgHom I X x :=
  (rfl)

/-- On a finite charted space `X`, every character `φ : 𝒪_X(⊤) →ₐ[ℂ] ℂ` is isolated by a single
basic Zariski open set `{φ} = basicZariskiOpen s`. -/
theorem exists_basicZariskiOpen_eq_singleton_of_finite
    (φ : (holomorphicStructureSheaf I X).obj.obj (op ⊤) →ₐ[ℂ] ℂ) :
    ∃ s : (holomorphicStructureSheaf I X).obj.obj (op ⊤),
      PointTopology.basicZariskiOpen s = {φ} := by
  have := I.t1Space X
  let e := (globalSectionsEquivPi I X).symm
  obtain ⟨f, hf⟩ := PointTopology.exists_basicZariskiOpen_pi_eq_singleton
    (fun _ _ h _ ↦ mul_eq_zero.1 h) (φ.comp e.toAlgHom)
  refine ⟨e f, ?_⟩
  rw [← AlgEquiv.coe_toAlgHom, ← PointTopology.preimage_comap_basicZariskiOpen, hf]
  have hinj := (e.pointComapHomeomorph (R := ℂ)).injective
  rw [AlgEquiv.coe_pointComapHomeomorph] at hinj
  exact Set.ext fun _ ↦ hinj.eq_iff

/-- On a finite charted space `X`, the Zariski topology on `𝒪_X(⊤) →ₐ[ℂ] ℂ` is the discrete
topology `⊥`. -/
@[simp]
theorem zariskiTopology_eq_bot_of_finite :
    (PointTopology.zariskiTopology :
      TopologicalSpace ((holomorphicStructureSheaf I X).obj.obj (op ⊤) →ₐ[ℂ] ℂ)) = ⊥ := by
  have := I.t1Space X
  let e := (globalSectionsEquivPi I X).symm
  let := PointTopology.zariskiTopology
    (k := ℂ) (A := (holomorphicStructureSheaf I X).obj.obj (op ⊤)) (R := ℂ)
  let := PointTopology.zariskiTopology (k := ℂ) (A := X → ℂ) (R := ℂ)
  have : DiscreteTopology ((X → ℂ) →ₐ[ℂ] ℂ) :=
    ⟨PointTopology.zariskiTopology_pi_eq_bot fun _ _ h _ ↦ mul_eq_zero.1 h⟩
  exact (PointTopology.isHomeomorph_zariskiTopology_comap e).isEmbedding.discreteTopology.eq_bot

/-- On a finite charted space `X`, both the Gelfand topology and the Zariski topology on
`𝒪_X(⊤) →ₐ[ℂ] ℂ` coincide with the discrete topology `⊥`. -/
theorem topology_eq_zariskiTopology_of_finite :
    (PointTopology.topology :
      TopologicalSpace ((holomorphicStructureSheaf I X).obj.obj (op ⊤) →ₐ[ℂ] ℂ)) =
      PointTopology.zariskiTopology := by
  refine le_antisymm (PointTopology.topology_le_zariskiTopology isClosed_singleton) ?_
  rw [zariskiTopology_eq_bot_of_finite I X]
  exact bot_le

end Finite

section OnePoint

/-- The character space `𝒪_{ℙ¹}(⊤) →ₐ[ℂ] ℂ` of the Riemann sphere `OnePoint ℂ` is a singleton. -/
instance instUniqueGlobalSectionsAlgHomOnePoint :
    Unique ((holomorphicStructureSheaf 𝓘(ℂ) (OnePoint ℂ)).obj.obj (op ⊤) →ₐ[ℂ] ℂ) :=
  let : IsManifold 𝓘(ℂ) 1 (OnePoint ℂ) := IsManifold.of_le (n := ω) le_top
  inferInstance

/-- On the Riemann sphere `OnePoint ℂ`, point evaluation into `𝒪_{ℙ¹}(⊤) →ₐ[ℂ] ℂ` is not
injective. -/
theorem not_injective_evalTopAlgHom_onePoint :
    ¬ Function.Injective (evalTopAlgHom 𝓘(ℂ) (OnePoint ℂ)) :=
  let : IsManifold 𝓘(ℂ) 1 (OnePoint ℂ) := IsManifold.of_le (n := ω) le_top
  not_injective_evalTopAlgHom 𝓘(ℂ) (OnePoint ℂ)

end OnePoint

section SteinZariskiComparison

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℂ E H}
  {X : Type} [TopologicalSpace X] [ChartedSpace H X]

/-- If `s : 𝒪_X(⊤)` takes values strictly inside and strictly outside `Metric.ball c r` at `x₀` and
`x₁`, and every global holomorphic section vanishing near `x₁` also vanishes at `x₀`, then
`{φ | dist (φ s) c < r}` is not Zariski-open in `𝒪_X(⊤) →ₐ[ℂ] ℂ`. -/
theorem not_isOpen_zariskiTopology_setOf_dist_lt_of_forall
    {s : (holomorphicStructureSheaf I X).obj.obj (op ⊤)} {c : ℂ} {r : ℝ} {x₀ x₁ : X}
    (h₀ : dist (s ⟨x₀, trivial⟩) c < r) (h₁ : r < dist (s ⟨x₁, trivial⟩) c)
    (hident : ∀ g : (holomorphicStructureSheaf I X).obj.obj (op ⊤),
      (∀ᶠ y in 𝓝 x₁, g ⟨y, trivial⟩ = 0) → g ⟨x₀, trivial⟩ = 0) :
    ¬ IsOpen[PointTopology.zariskiTopology]
      {φ : (holomorphicStructureSheaf I X).obj.obj (op ⊤) →ₐ[ℂ] ℂ | dist (φ s) c < r} := by
  intro hZ
  have hx₀_mem : evalTopAlgHom I X x₀ ∈
      {φ : (holomorphicStructureSheaf I X).obj.obj (op ⊤) →ₐ[ℂ] ℂ | dist (φ s) c < r} := by
    simpa only [mem_ofPred_eq, evalTopAlgHom_apply] using h₀
  obtain ⟨g, hg₀, hgsub⟩ := PointTopology.isOpen_zariskiTopology_iff.1 hZ _ hx₀_mem
  have hcont : ContinuousAt (fun y : X ↦ dist (s ⟨y, trivial⟩) c) x₁ :=
    ((contMDiff_top s).continuous.dist continuous_const).continuousAt
  have hzero : ∀ᶠ y in 𝓝 x₁, g ⟨y, trivial⟩ = 0 := by
    filter_upwards [hcont.eventually (lt_mem_nhds h₁)] with y hy
    by_contra hgy
    have hmem : evalTopAlgHom I X y ∈ PointTopology.basicZariskiOpen g := by
      simpa only [PointTopology.mem_basicZariskiOpen_iff, evalTopAlgHom_apply] using hgy
    have hlt : dist (s ⟨y, trivial⟩) c < r := by
      simpa only [mem_ofPred_eq, evalTopAlgHom_apply] using hgsub hmem
    exact hy.not_gt hlt
  exact hg₀ ((evalTopAlgHom_apply I X x₀ g).trans (hident g hzero))

variable (I X) in
/-- On every nonempty boundaryless Stein manifold of positive complex dimension, the Gelfand
topology on `𝒪_X(⊤) →ₐ[ℂ] ℂ` is strictly finer than the Zariski topology. -/
theorem topology_lt_zariskiTopology_of_isSteinManifold
    [I.Boundaryless] [IsManifold I 1 X] [IsSteinManifold I X] [Nonempty X]
    (hE : 0 < Module.finrank ℂ E) :
    (PointTopology.topology :
      TopologicalSpace ((holomorphicStructureSheaf I X).obj.obj (op ⊤) →ₐ[ℂ] ℂ)) <
      PointTopology.zariskiTopology := by
  have : FiniteDimensional ℂ E := Module.finite_of_finrank_pos hE
  have : Nontrivial E := Module.nontrivial_of_finrank_pos hE
  let : IsManifold I ω X := IsManifold.of_ne_zero ω one_ne_zero inferInstance
  let : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ ℂ E
  refine lt_of_le_not_ge
    (PointTopology.topology_le_zariskiTopology isClosed_singleton) fun hle ↦ ?_
  obtain ⟨x₀⟩ := ‹Nonempty X›
  let e := extChartAt I x₀
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 (isOpen_extChartAt_target x₀) (e x₀)
    (mem_extChartAt_target x₀)
  obtain ⟨w, hw_ne, hw_ball⟩ := Filter.nonempty_of_mem
    (inter_mem_nhdsWithin {e x₀}ᶜ (Metric.ball_mem_nhds (e x₀) hδ))
  let x₁ : X := e.symm w
  have hx₁_conn : x₁ ∈ connectedComponent x₀ := by
    have hpre : IsPreconnected (e.symm '' Metric.ball (e x₀) δ) :=
      (convex_ball (e x₀) δ).isPreconnected.image _
        ((continuousOn_extChartAt_symm x₀).mono hball)
    have hx₀_mem : x₀ ∈ e.symm '' Metric.ball (e x₀) δ :=
      ⟨e x₀, Metric.mem_ball_self hδ, extChartAt_to_inv x₀⟩
    exact hpre.subset_connectedComponent hx₀_mem ⟨w, hw_ball, rfl⟩
  have hx₁_ne : x₁ ≠ x₀ := fun h ↦
    hw_ne ((e.right_inv (hball hw_ball)).symm.trans (congrArg e h))
  obtain ⟨f, hf, hfx⟩ := IsSteinManifold.exists_mdifferentiable_apply_ne (I := I) hx₁_ne
  let s : (holomorphicStructureSheaf I X).obj.obj (op ⊤) :=
    ofContMDiff (fun x : (⊤ : Opens X) ↦ f x.val) (hf.contMDiff.comp contMDiff_subtypeVal)
  have hs (x : X) : s ⟨x, trivial⟩ = f x := ofContMDiff_apply _ _ ⟨x, trivial⟩
  have hd : 0 < dist (s ⟨x₁, trivial⟩) (s ⟨x₀, trivial⟩) :=
    dist_pos.2 (by rwa [hs, hs])
  refine not_isOpen_zariskiTopology_setOf_dist_lt_of_forall (s := s)
    (c := s ⟨x₀, trivial⟩) (r := dist (s ⟨x₁, trivial⟩) (s ⟨x₀, trivial⟩) / 2)
    (x₀ := x₀) (x₁ := x₁)
    (by simpa only [dist_self] using half_pos hd) (half_lt_self hd) (fun g hg ↦ ?_)
    (hle _ (PointTopology.isOpen_setOf_dist_lt s (s ⟨x₀, trivial⟩) _))
  exact TauCeti.eqOn_of_preconnected_of_eventuallyEq_of_contMDiffAt
    (f := fun y ↦ g ⟨y, trivial⟩) (g := 0)
    (fun y _ ↦ contMDiff_top g y)
    (fun y _ ↦ contMDiffAt_const) isPreconnected_connectedComponent hx₁_conn hg
    mem_connectedComponent

/-- On the complex line `ℂ`, the Gelfand topology on `𝒪_ℂ(⊤) →ₐ[ℂ] ℂ` is strictly finer than the
Zariski topology. -/
theorem topology_lt_zariskiTopology_complex :
    (PointTopology.topology :
      TopologicalSpace ((holomorphicStructureSheaf 𝓘(ℂ) ℂ).obj.obj (op ⊤) →ₐ[ℂ] ℂ)) <
      PointTopology.zariskiTopology :=
  topology_lt_zariskiTopology_of_isSteinManifold 𝓘(ℂ) ℂ (by simp)

/-- On `𝒪_ℂ(⊤) →ₐ[ℂ] ℂ`, the open unit disc `{φ | ‖φ z‖ < 1}` cut out by the global coordinate
section `z` is open in the Gelfand topology. -/
theorem isOpen_setOf_norm_apply_lt_one :
    IsOpen {φ : (holomorphicStructureSheaf 𝓘(ℂ) ℂ).obj.obj (op ⊤) →ₐ[ℂ] ℂ |
      ‖φ (ofContMDiff (fun z : (⊤ : Opens ℂ) ↦ z.val) contMDiff_subtypeVal)‖ < 1} := by
  simpa only [dist_zero_right] using
    PointTopology.isOpen_setOf_dist_lt
      (ofContMDiff (fun z : (⊤ : Opens ℂ) ↦ z.val) contMDiff_subtypeVal) (0 : ℂ) 1

/-- On `𝒪_ℂ(⊤) →ₐ[ℂ] ℂ`, the open unit disc `{φ | ‖φ z‖ < 1}` cut out by the global coordinate
section `z` is not open in the Zariski topology: it is not a union of complements of zero sets of
entire functions. -/
theorem not_isOpen_zariskiTopology_setOf_norm_apply_lt_one :
    ¬ IsOpen[PointTopology.zariskiTopology]
      {φ : (holomorphicStructureSheaf 𝓘(ℂ) ℂ).obj.obj (op ⊤) →ₐ[ℂ] ℂ |
        ‖φ (ofContMDiff (fun z : (⊤ : Opens ℂ) ↦ z.val) contMDiff_subtypeVal)‖ < 1} := by
  simpa only [dist_zero_right] using
    not_isOpen_zariskiTopology_setOf_dist_lt_of_forall
      (I := 𝓘(ℂ)) (X := ℂ)
      (s := ofContMDiff (fun z : (⊤ : Opens ℂ) ↦ z.val) contMDiff_subtypeVal)
      (c := 0) (r := 1) (x₀ := 0) (x₁ := 2)
      (by simp) (by norm_num) fun g hg ↦
        congrFun ((contMDiff_top g).eq_of_eventuallyEq contMDiff_const hg) 0

end SteinZariskiComparison

end TauCeti.holomorphicStructureSheaf
