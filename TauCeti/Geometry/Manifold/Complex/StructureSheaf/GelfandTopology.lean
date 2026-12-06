/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Algebra.SmoothFunctions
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
complex analytic functions, identified as a `ℂ`-algebra with `C^ω⟮I, X; ℂ⟯` via
`globalSectionsContMDiffMapEquiv`. On the character space `𝒪_X(⊤) →ₐ[ℂ] ℂ`, the Gelfand topology is
Tau Ceti's point topology `TauCeti.PointTopology.topology`, and the Zariski topology is
`TauCeti.PointTopology.zariskiTopology`.

The evaluation `x ↦ (ContMDiffMap.evalAlgHom x).comp (globalSectionsContMDiffMapEquiv I X).toAlgHom`
is always continuous for the Gelfand topology. Whenever a family of global complex analytic
functions induces (or embeds) the topology of `X` — in particular whenever `X` admits a complex
analytic topological embedding into a finite-dimensional complex normed space — point evaluation is
inducing (respectively a topological embedding), and hence a homeomorphism as soon as every
character is evaluation at some point.

On any finite charted space `X`, `X` is discrete, `𝒪_X(⊤)` is isomorphic to `X → ℂ`, point
evaluation is unconditionally a homeomorphism `X ≃ₜ (𝒪_X(⊤) →ₐ[ℂ] ℂ)`, every singleton character is
a basic Zariski open set, and both the Gelfand and Zariski topologies coincide with the discrete
topology `⊥`. By contrast, on a nonempty compact connected boundaryless complex manifold — such as
the Riemann sphere `OnePoint ℂ` — the character space is a singleton and point evaluation fails to
be injective whenever `X` has at least two points.

Finally, on every nonempty boundaryless Stein manifold of positive complex dimension, the Gelfand
topology is strictly finer than the Zariski topology (`topology < zariskiTopology`): by the
analytic identity theorem on connected components, any basic Zariski open set meeting a connected
component is dense in it, so a small Gelfand-open evaluation ball around a point cannot contain any
basic Zariski neighborhood when separated from another point of the same component. On the complex
line `ℂ`, in particular, the open unit disc of characters is Gelfand-open and not Zariski-open.

## Main definitions

* `TauCeti.holomorphicStructureSheaf.globalSectionsContMDiffMapEquiv`: the `ℂ`-algebra isomorphism
  `𝒪_X(⊤) ≃ₐ[ℂ] C^ω⟮I, X; ℂ⟯`.
* `TauCeti.holomorphicStructureSheaf.globalSectionsEquivPi`: on a discrete charted space, the
  `ℂ`-algebra isomorphism `𝒪_X(⊤) ≃ₐ[ℂ] (X → ℂ)`.
* `TauCeti.holomorphicStructureSheaf.globalSectionsHomeomorphOfFinite`: on a finite charted space,
  point evaluation bundled as a homeomorphism `X ≃ₜ (𝒪_X(⊤) →ₐ[ℂ] ℂ)`.

## Main results

* `TauCeti.holomorphicStructureSheaf.continuous_evalAlgHom_comp_globalSectionsContMDiffMapEquiv`:
  continuity of point evaluation into `𝒪_X(⊤) →ₐ[ℂ] ℂ` for the Gelfand topology.
* `TauCeti.holomorphicStructureSheaf.isInducing_of_isInducing_contMDiff`,
  `TauCeti.holomorphicStructureSheaf.isEmbedding_of_isEmbedding_contMDiff`,
  `TauCeti.holomorphicStructureSheaf.isEmbedding_of_isEmbedding_contMDiff_normedSpace`, and
  `TauCeti.holomorphicStructureSheaf.isHomeomorph_of_isEmbedding_contMDiff_normedSpace`:
  topological reconstruction criteria for `X → (𝒪_X(⊤) →ₐ[ℂ] ℂ)`.
* `TauCeti.holomorphicStructureSheaf.isHomeomorph_evalAlgHom_of_finite`,
  `TauCeti.holomorphicStructureSheaf.exists_basicZariskiOpen_eq_singleton_of_finite`,
  `TauCeti.holomorphicStructureSheaf.zariskiTopology_eq_bot_of_finite`, and
  `TauCeti.holomorphicStructureSheaf.topology_eq_zariskiTopology_of_finite`: unconditional
  reconstruction and equality of Gelfand, Zariski, and discrete topologies on finite spaces.
* `TauCeti.holomorphicStructureSheaf.instUniqueGlobalSectionsAlgHom`,
  `TauCeti.holomorphicStructureSheaf.instUniqueGlobalSectionsAlgHomOnePoint`, and
  `TauCeti.holomorphicStructureSheaf.not_injective_evalAlgHom_onePoint`: singleton character space
  on compact connected complex manifolds and non-injectivity on `OnePoint ℂ`.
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

/-- Global sections of the holomorphic structure sheaf are isomorphic as a `ℂ`-algebra to the
bundled global complex analytic functions `C^ω⟮I, X; ℂ⟯`. -/
def globalSectionsContMDiffMapEquiv :
    (holomorphicStructureSheaf I X).obj.obj (op ⊤) ≃ₐ[ℂ] C^ω⟮I, X; ℂ⟯ where
  toFun f := ⟨fun x ↦ f ⟨x, trivial⟩, (contMDiff f).comp
    ((TauCeti.ContMDiff.subtypeVal_comp_iff (I := I) (I' := I) ⊤ _).mp contMDiff_id)⟩
  invFun g := ofContMDiff (fun x : (⊤ : Opens X) ↦ g x.val)
    (g.contMDiff.comp contMDiff_subtypeVal)
  left_inv _ := ext fun x ↦ ofContMDiff_apply _ _ x
  right_inv _ := ContMDiffMap.ext fun x ↦ ofContMDiff_apply _ _ ⟨x, trivial⟩
  map_mul' f g := ContMDiffMap.ext fun x ↦ mul_apply f g ⟨x, trivial⟩
  map_add' f g := ContMDiffMap.ext fun x ↦ add_apply f g ⟨x, trivial⟩
  map_smul' c f := ContMDiffMap.ext fun x ↦ smul_apply c f ⟨x, trivial⟩

@[simp]
theorem globalSectionsContMDiffMapEquiv_apply
    (f : (holomorphicStructureSheaf I X).obj.obj (op ⊤)) (x : X) :
    (DFunLike.coe (F := no_index _) (α := no_index _) (β := no_index _)
      (globalSectionsContMDiffMapEquiv I X) f : C^ω⟮I, X; ℂ⟯) x = f ⟨x, trivial⟩ :=
  (rfl)

@[simp]
theorem globalSectionsContMDiffMapEquiv_symm_apply
    (g : C^ω⟮I, X; ℂ⟯) (x : (⊤ : Opens X)) :
    (globalSectionsContMDiffMapEquiv I X).symm g x = g x.val :=
  ofContMDiff_apply _ _ x

/-- Point evaluation from `X` into the character space `𝒪_X(⊤) →ₐ[ℂ] ℂ` is continuous for the
Gelfand topology `TauCeti.PointTopology.topology`. -/
@[continuity, fun_prop]
theorem continuous_evalAlgHom_comp_globalSectionsContMDiffMapEquiv :
    Continuous (fun x : X ↦
      (ContMDiffMap.evalAlgHom x).comp (globalSectionsContMDiffMapEquiv I X).toAlgHom) :=
  PointTopology.continuous_iff.2 fun s ↦ by
    simpa only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, ContMDiffMap.evalAlgHom_apply] using
      map_continuous (globalSectionsContMDiffMapEquiv I X s)

end GlobalSections

section ReconstructionCriterion

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℂ E H}
  {X : Type} [TopologicalSpace X] [ChartedSpace H X]

/-- If an indexed family of global complex analytic functions induces the topology of `X`, then
point evaluation into `𝒪_X(⊤) →ₐ[ℂ] ℂ` is inducing for the Gelfand topology. -/
theorem isInducing_of_isInducing_contMDiff {ι : Type*} {f : ι → X → ℂ}
    (hf : ∀ i, ContMDiff I 𝓘(ℂ) ω (f i)) (hind : IsInducing (fun x i ↦ f i x)) :
    IsInducing (fun x : X ↦
      (ContMDiffMap.evalAlgHom x).comp (globalSectionsContMDiffMapEquiv I X).toAlgHom) := by
  let s (i : ι) : (holomorphicStructureSheaf I X).obj.obj (op ⊤) :=
    (globalSectionsContMDiffMapEquiv I X).symm (⟨f i, hf i⟩ : C^ω⟮I, X; ℂ⟯)
  refine .of_comp (continuous_evalAlgHom_comp_globalSectionsContMDiffMapEquiv I X)
    (continuous_pi fun i ↦ PointTopology.continuous_eval (s i)) ?_
  have hcomp : ((fun (φ : (holomorphicStructureSheaf I X).obj.obj (op ⊤) →ₐ[ℂ] ℂ) i ↦ φ (s i)) ∘
      fun x : X ↦
        (ContMDiffMap.evalAlgHom x).comp (globalSectionsContMDiffMapEquiv I X).toAlgHom) =
      fun x i ↦ f i x := by
    ext x i
    simp only [Function.comp_apply, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
      ContMDiffMap.evalAlgHom_apply, s]
    exact congrArg (fun g : C^ω⟮I, X; ℂ⟯ ↦ g x)
      ((globalSectionsContMDiffMapEquiv I X).apply_symm_apply ⟨f i, hf i⟩)
  rwa [hcomp]

/-- If an indexed family of global complex analytic functions embeds `X` into `ι → ℂ`, then point
evaluation into `𝒪_X(⊤) →ₐ[ℂ] ℂ` is a topological embedding for the Gelfand topology. -/
theorem isEmbedding_of_isEmbedding_contMDiff {ι : Type*} {f : ι → X → ℂ}
    (hf : ∀ i, ContMDiff I 𝓘(ℂ) ω (f i)) (hemb : IsEmbedding (fun x i ↦ f i x)) :
    IsEmbedding (fun x : X ↦
      (ContMDiffMap.evalAlgHom x).comp (globalSectionsContMDiffMapEquiv I X).toAlgHom) := by
  refine ⟨isInducing_of_isInducing_contMDiff hf hemb.isInducing, fun x y hxy ↦ hemb.injective ?_⟩
  ext i
  have hi := congrArg
    (fun φ ↦ φ ((globalSectionsContMDiffMapEquiv I X).symm (⟨f i, hf i⟩ : C^ω⟮I, X; ℂ⟯))) hxy
  simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, ContMDiffMap.evalAlgHom_apply] at hi
  have hx := congrArg (fun g : C^ω⟮I, X; ℂ⟯ ↦ g x)
    ((globalSectionsContMDiffMapEquiv I X).apply_symm_apply ⟨f i, hf i⟩)
  have hy := congrArg (fun g : C^ω⟮I, X; ℂ⟯ ↦ g y)
    ((globalSectionsContMDiffMapEquiv I X).apply_symm_apply ⟨f i, hf i⟩)
  exact hx.symm.trans (hi.trans hy)

/-- If `X` admits a complex analytic topological embedding into a finite-dimensional complex normed
space `F`, then point evaluation into `𝒪_X(⊤) →ₐ[ℂ] ℂ` is a topological embedding for the Gelfand
topology. -/
theorem isEmbedding_of_isEmbedding_contMDiff_normedSpace {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {ι : X → F} (hι : ContMDiff I 𝓘(ℂ, F) ω ι) (hemb : IsEmbedding ι) :
    IsEmbedding (fun x : X ↦
      (ContMDiffMap.evalAlgHom x).comp (globalSectionsContMDiffMapEquiv I X).toAlgHom) := by
  let b := Module.finBasis ℂ F
  refine isEmbedding_of_isEmbedding_contMDiff
    (f := fun j x ↦ b.coord j (ι x))
    (fun j ↦ (LinearMap.toContinuousLinearMap (b.coord j)).contDiff.contMDiff.comp hι) ?_
  exact b.equivFunL.toHomeomorph.isEmbedding.comp hemb

/-- If `X` admits a complex analytic topological embedding into a finite-dimensional complex normed
space `F` and point evaluation onto `𝒪_X(⊤) →ₐ[ℂ] ℂ` is surjective, then point evaluation is a
homeomorphism onto `𝒪_X(⊤) →ₐ[ℂ] ℂ` with the Gelfand topology. -/
theorem isHomeomorph_of_isEmbedding_contMDiff_normedSpace {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {ι : X → F} (hι : ContMDiff I 𝓘(ℂ, F) ω ι) (hemb : IsEmbedding ι)
    (hsurj : Function.Surjective (fun x : X ↦
      (ContMDiffMap.evalAlgHom x).comp (globalSectionsContMDiffMapEquiv I X).toAlgHom)) :
    IsHomeomorph (fun x : X ↦
      (ContMDiffMap.evalAlgHom x).comp (globalSectionsContMDiffMapEquiv I X).toAlgHom) :=
  isHomeomorph_iff_isEmbedding_surjective.2
    ⟨isEmbedding_of_isEmbedding_contMDiff_normedSpace hι hemb, hsurj⟩

end ReconstructionCriterion

section DiscreteAndFinite

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℂ E H)
  (X : Type) [TopologicalSpace X] [ChartedSpace H X]

/-- On a discrete charted space, every function `X → ℂ` is complex analytic, identifying global
sections of the holomorphic structure sheaf with `X → ℂ` as a `ℂ`-algebra. -/
def globalSectionsEquivPi [DiscreteTopology X] :
    (holomorphicStructureSheaf I X).obj.obj (op ⊤) ≃ₐ[ℂ] (X → ℂ) where
  toFun f x := f ⟨x, trivial⟩
  invFun g := ofContMDiff (fun x : (⊤ : Opens X) ↦ g x.val) contMDiff_of_discreteTopology
  left_inv _ := ext fun x ↦ ofContMDiff_apply _ _ x
  right_inv _ := funext fun x ↦ ofContMDiff_apply _ _ ⟨x, trivial⟩
  map_mul' f g := funext fun x ↦ mul_apply f g ⟨x, trivial⟩
  map_add' f g := funext fun x ↦ add_apply f g ⟨x, trivial⟩
  map_smul' c f := funext fun x ↦ smul_apply c f ⟨x, trivial⟩

@[simp]
theorem globalSectionsEquivPi_apply [DiscreteTopology X]
    (f : (holomorphicStructureSheaf I X).obj.obj (op ⊤)) (x : X) :
    (DFunLike.coe (F := no_index _) (α := no_index _) (β := no_index _)
      (globalSectionsEquivPi I X) f : X → ℂ) x = f ⟨x, trivial⟩ :=
  (rfl)

@[simp]
theorem globalSectionsEquivPi_symm_apply [DiscreteTopology X]
    (g : X → ℂ) (x : (⊤ : Opens X)) :
    (globalSectionsEquivPi I X).symm g x = g x.val :=
  ofContMDiff_apply _ _ x

/-- On any finite charted space `X`, point evaluation is a homeomorphism from `X` onto the
character space `𝒪_X(⊤) →ₐ[ℂ] ℂ` equipped with the Gelfand topology. -/
def globalSectionsHomeomorphOfFinite [Finite X] :
    X ≃ₜ ((holomorphicStructureSheaf I X).obj.obj (op ⊤) →ₐ[ℂ] ℂ) :=
  let : T1Space H := I.isClosedEmbedding.isEmbedding.t1Space
  let : T1Space X := ChartedSpace.t1Space H X
  let : DiscreteTopology X :=
    DiscreteTopology.of_finite_of_isClosed_singleton fun _ ↦ isClosed_singleton
  let eqv : X ≃ ((holomorphicStructureSheaf I X).obj.obj (op ⊤) →ₐ[ℂ] ℂ) :=
    (Pi.evalAlgHomEquiv ℂ X).trans (globalSectionsEquivPi I X).pointComapHomeomorph.toEquiv
  { toEquiv := eqv
    continuous_toFun := continuous_of_discreteTopology
    continuous_invFun := by
      have : Finite ((holomorphicStructureSheaf I X).obj.obj (op ⊤) →ₐ[ℂ] ℂ) :=
        Finite.of_equiv X eqv
      have : DiscreteTopology ((holomorphicStructureSheaf I X).obj.obj (op ⊤) →ₐ[ℂ] ℂ) :=
        DiscreteTopology.of_finite_of_isClosed_singleton fun _ ↦ isClosed_singleton
      exact continuous_of_discreteTopology }

@[simp]
theorem globalSectionsHomeomorphOfFinite_apply [Finite X] (x : X)
    (s : (holomorphicStructureSheaf I X).obj.obj (op ⊤)) :
    globalSectionsHomeomorphOfFinite I X x s = s ⟨x, trivial⟩ := by
  simp only [globalSectionsHomeomorphOfFinite, Homeomorph.homeomorph_mk_coe, Equiv.trans_apply,
    Pi.evalAlgHomEquiv_apply, Homeomorph.coe_toEquiv, AlgEquiv.coe_pointComapHomeomorph,
    AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, Pi.evalAlgHom_apply]
  rfl

/-- On any finite charted space `X`, point evaluation into `𝒪_X(⊤) →ₐ[ℂ] ℂ` is a homeomorphism for
the Gelfand topology. -/
theorem isHomeomorph_evalAlgHom_of_finite [Finite X] :
    IsHomeomorph (fun x : X ↦
      (ContMDiffMap.evalAlgHom x).comp (globalSectionsContMDiffMapEquiv I X).toAlgHom) := by
  have heq : (fun x : X ↦
      (ContMDiffMap.evalAlgHom x).comp (globalSectionsContMDiffMapEquiv I X).toAlgHom) =
      globalSectionsHomeomorphOfFinite I X := by
    ext x s
    rw [globalSectionsHomeomorphOfFinite_apply]
    simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, ContMDiffMap.evalAlgHom_apply]
    rfl
  rw [heq]
  exact (globalSectionsHomeomorphOfFinite I X).isHomeomorph

/-- On a finite charted space `X`, every character `φ : 𝒪_X(⊤) →ₐ[ℂ] ℂ` is isolated by a single
basic Zariski open set `{φ} = basicZariskiOpen s`. -/
theorem exists_basicZariskiOpen_eq_singleton_of_finite [Finite X]
    (φ : (holomorphicStructureSheaf I X).obj.obj (op ⊤) →ₐ[ℂ] ℂ) :
    ∃ s : (holomorphicStructureSheaf I X).obj.obj (op ⊤),
      PointTopology.basicZariskiOpen s = {φ} := by
  have : Finite ((holomorphicStructureSheaf I X).obj.obj (op ⊤) →ₐ[ℂ] ℂ) :=
    Finite.of_equiv X (globalSectionsHomeomorphOfFinite I X).toEquiv
  have : DiscreteTopology ((holomorphicStructureSheaf I X).obj.obj (op ⊤) →ₐ[ℂ] ℂ) :=
    DiscreteTopology.of_finite_of_isClosed_singleton fun _ ↦ isClosed_singleton
  have : DiscreteTopology X := (globalSectionsHomeomorphOfFinite I X).isEmbedding.discreteTopology
  let e := globalSectionsEquivPi I X
  obtain ⟨f, hf⟩ := PointTopology.exists_basicZariskiOpen_pi_eq_singleton (φ.comp e.symm.toAlgHom)
  refine ⟨e.symm f, Set.ext fun ψ ↦ ?_⟩
  have hmem := Set.ext_iff.1 hf (ψ.comp e.symm.toAlgHom)
  simp only [PointTopology.mem_basicZariskiOpen_iff, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
    mem_singleton_iff] at hmem ⊢
  refine hmem.trans ⟨fun h ↦ AlgHom.ext fun g ↦ ?_, fun h ↦ h ▸ rfl⟩
  simpa only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, e.symm_apply_apply] using
    congrArg (fun χ ↦ χ (e g)) h

/-- On a finite charted space `X`, the Zariski topology on `𝒪_X(⊤) →ₐ[ℂ] ℂ` is the discrete
topology `⊥`. -/
@[simp]
theorem zariskiTopology_eq_bot_of_finite [Finite X] :
    (PointTopology.zariskiTopology :
      TopologicalSpace ((holomorphicStructureSheaf I X).obj.obj (op ⊤) →ₐ[ℂ] ℂ)) = ⊥ := by
  let := PointTopology.zariskiTopology
    (k := ℂ) (A := (holomorphicStructureSheaf I X).obj.obj (op ⊤)) (R := ℂ)
  have : DiscreteTopology ((holomorphicStructureSheaf I X).obj.obj (op ⊤) →ₐ[ℂ] ℂ) :=
    discreteTopology_iff_isOpen_singleton.2 fun φ ↦ by
      obtain ⟨s, hs⟩ := exists_basicZariskiOpen_eq_singleton_of_finite I X φ
      rw [← hs]
      exact PointTopology.isOpen_zariskiTopology_basicZariskiOpen s
  exact DiscreteTopology.eq_bot

/-- On a finite charted space `X`, both the Gelfand topology and the Zariski topology on
`𝒪_X(⊤) →ₐ[ℂ] ℂ` coincide with the discrete topology `⊥`. -/
theorem topology_eq_zariskiTopology_of_finite [Finite X] :
    (PointTopology.topology :
      TopologicalSpace ((holomorphicStructureSheaf I X).obj.obj (op ⊤) →ₐ[ℂ] ℂ)) =
      PointTopology.zariskiTopology := by
  refine le_antisymm PointTopology.topology_le_zariskiTopology ?_
  rw [zariskiTopology_eq_bot_of_finite I X]
  exact bot_le

end DiscreteAndFinite

section CompactConnected

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℂ E H) [I.Boundaryless]
  (X : Type) [TopologicalSpace X] [ChartedSpace H X] [IsManifold I 1 X]
  [CompactSpace X] [PreconnectedSpace X] [Nonempty X]

/-- On a nonempty compact connected boundaryless complex manifold, the character space
`𝒪_X(⊤) →ₐ[ℂ] ℂ` consists of a single point. -/
instance instUniqueGlobalSectionsAlgHom :
    Unique ((holomorphicStructureSheaf I X).obj.obj (op ⊤) →ₐ[ℂ] ℂ) where
  default := (ContMDiffMap.evalAlgHom (Classical.arbitrary X)).comp
    (globalSectionsContMDiffMapEquiv I X).toAlgHom
  uniq φ := AlgHom.ext fun f ↦ by
    obtain ⟨c, rfl⟩ := (globalSectionsEquiv I X).surjective f
    simp

end CompactConnected

section OnePoint

/-- The character space `𝒪_{ℙ¹}(⊤) →ₐ[ℂ] ℂ` of the Riemann sphere `OnePoint ℂ` is a singleton. -/
instance instUniqueGlobalSectionsAlgHomOnePoint :
    Unique ((holomorphicStructureSheaf 𝓘(ℂ) (OnePoint ℂ)).obj.obj (op ⊤) →ₐ[ℂ] ℂ) :=
  let : IsManifold 𝓘(ℂ) 1 (OnePoint ℂ) := IsManifold.of_le (n := ω) le_top
  inferInstance

/-- On the Riemann sphere `OnePoint ℂ`, point evaluation into `𝒪_{ℙ¹}(⊤) →ₐ[ℂ] ℂ` is not
injective. -/
theorem not_injective_evalAlgHom_onePoint :
    ¬ Function.Injective (fun x : OnePoint ℂ ↦
      (ContMDiffMap.evalAlgHom x).comp
        (globalSectionsContMDiffMapEquiv 𝓘(ℂ) (OnePoint ℂ)).toAlgHom) :=
  fun hinj ↦ OnePoint.coe_ne_infty (0 : ℂ) (hinj (Subsingleton.elim _ _))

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
  let ev (x : X) : (holomorphicStructureSheaf I X).obj.obj (op ⊤) →ₐ[ℂ] ℂ :=
    (ContMDiffMap.evalAlgHom x).comp (globalSectionsContMDiffMapEquiv I X).toAlgHom
  have hev (x : X) (t : (holomorphicStructureSheaf I X).obj.obj (op ⊤)) :
      ev x t = t ⟨x, trivial⟩ := by
    simp only [ev, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, ContMDiffMap.evalAlgHom_apply]
    rfl
  have hx₀_mem : ev x₀ ∈
      {φ : (holomorphicStructureSheaf I X).obj.obj (op ⊤) →ₐ[ℂ] ℂ | dist (φ s) c < r} := by
    simpa only [mem_ofPred_eq, hev] using h₀
  obtain ⟨g, hg₀, hgsub⟩ := PointTopology.isOpen_zariskiTopology_iff.1 hZ (ev x₀) hx₀_mem
  have hcont : ContinuousAt (fun y : X ↦ dist (s ⟨y, trivial⟩) c) x₁ :=
    ((map_continuous (globalSectionsContMDiffMapEquiv I X s)).dist continuous_const).continuousAt
  have hzero : ∀ᶠ y in 𝓝 x₁, g ⟨y, trivial⟩ = 0 := by
    filter_upwards [hcont.eventually (lt_mem_nhds h₁)] with y hy
    by_contra hgy
    have hmem : ev y ∈ PointTopology.basicZariskiOpen g := by
      simpa only [PointTopology.mem_basicZariskiOpen_iff, hev] using hgy
    have hlt : dist (s ⟨y, trivial⟩) c < r := by
      simpa only [mem_ofPred_eq, hev] using hgsub hmem
    exact hy.not_gt hlt
  exact hg₀ ((hev x₀ g).trans (hident g hzero))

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
  refine lt_of_le_not_ge PointTopology.topology_le_zariskiTopology fun hle ↦ ?_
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
    (fun y _ ↦ (globalSectionsContMDiffMapEquiv I X g).contMDiff y)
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
        congrFun ((globalSectionsContMDiffMapEquiv 𝓘(ℂ) ℂ g).contMDiff.eq_of_eventuallyEq
          contMDiff_const hg) 0

end SteinZariskiComparison

end TauCeti.holomorphicStructureSheaf
