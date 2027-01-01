/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.SmoothEmbedding.Comp
public import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Evaluation
public import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.ManifoldFamily
import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Comp
import TauCeti.Geometry.Manifold.Immersion.Differential
import TauCeti.Geometry.Manifold.MFDeriv.Basic
import Mathlib.Tactic.ScopedNS

/-!
# The weak Whitney topology on smooth embeddings

The weak Whitney topology on `TauCeti.SmoothEmbedding I J n N M` is the subspace topology
induced along `SmoothEmbedding.toContMDiffMap` from
`ContMDiffMap.manifoldWeakWhitneyTopology`. Its chart derivative tests compare the values and
coordinate derivatives of embeddings on compact subsets of source charts. Neither the source nor the
target is required to be compact.

Use `open scoped TauCeti.SmoothEmbeddingWeakWhitney` to select this topology. This also selects the
manifold weak Whitney topology on the underlying maps. In particular, the `n = ∞` instance is the
weak `C^∞` topology on the embedding space used by restriction maps.

## Main declarations

* `TauCeti.SmoothEmbedding.weakWhitneyTopology`: the induced weak Whitney topology.
* `TauCeti.SmoothEmbedding.isEmbedding_toContMDiffMap`: the forgetful map is a topological
  embedding.
* `TauCeti.SmoothEmbedding.continuous_weakWhitney_iff` and
  `TauCeti.SmoothEmbedding.tendsto_weakWhitney_iff`: continuity and convergence are tested after
  applying `toContMDiffMap`.
* `ContMDiff.continuous_smoothEmbeddingWeakWhitney`: a jointly `C^n` family of smooth embeddings
  is continuous in this topology.
* `TauCeti.SmoothEmbedding.evalAt`: evaluation at a fixed source point, as a continuous map.
* `TauCeti.SmoothEmbedding.continuousEval_weakWhitney`: evaluation is continuous jointly in the
  embedding and the source point, if the model of the source is locally compact.
* `TauCeti.SmoothEmbedding.continuous_comp_weakWhitney`: composition is continuous jointly in both
  embeddings. No manifold is required to be compact, and no model locally compact: the composite is
  defined for a finite-dimensional final target, and then the models of the other two manifolds are
  finite-dimensional, unless there is nothing to prove.

The weak topology convention follows M. Hirsch, *Differential Topology*, GTM 33, Chapter 2, §1.
-/

public section

open Set Filter Topology
open scoped Manifold ContDiff TauCeti.ManifoldWeakWhitney

namespace TauCeti.SmoothEmbedding

section Topology

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners 𝕜 F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
  {M : Type*} [TopologicalSpace M] [ChartedSpace G M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners 𝕜 E' H'}
  {P : Type*} [TopologicalSpace P] [ChartedSpace H' P]
  {n : ℕ∞ω}

variable [IsManifold I n N] [IsManifold J n M]

/-- The weak Whitney topology on smooth embeddings: the topology induced along the forgetful map
to bundled smooth maps with their manifold weak Whitney topology. -/
@[instance_reducible]
noncomputable def weakWhitneyTopology : TopologicalSpace (SmoothEmbedding I J n N M) :=
  .induced toContMDiffMap ContMDiffMap.manifoldWeakWhitneyTopology

-- Select the weak Whitney topology on smooth embeddings and their underlying smooth maps.
scoped[TauCeti.SmoothEmbeddingWeakWhitney] attribute [instance 1100]
  TauCeti.SmoothEmbedding.weakWhitneyTopology ContMDiffMap.manifoldWeakWhitneyTopology

open scoped TauCeti.SmoothEmbeddingWeakWhitney

/-- The forgetful map realizes smooth embeddings as a subspace of the weak Whitney map space. -/
theorem isEmbedding_toContMDiffMap :
    Topology.IsEmbedding (toContMDiffMap : SmoothEmbedding I J n N M → C^n⟮I, N; J, M⟯) :=
  toContMDiffMap_injective.isEmbedding_induced

/-- The forgetful map from smooth embeddings to smooth maps is continuous. -/
theorem continuous_toContMDiffMap :
    Continuous (toContMDiffMap : SmoothEmbedding I J n N M → C^n⟮I, N; J, M⟯) :=
  isEmbedding_toContMDiffMap.continuous

/-- A family of smooth embeddings is continuous exactly when its underlying family of smooth maps
is continuous for the manifold weak Whitney topology. -/
theorem continuous_weakWhitney_iff {P : Type*} [TopologicalSpace P]
    {f : P → SmoothEmbedding I J n N M} :
    Continuous f ↔ Continuous fun p ↦ (f p).toContMDiffMap :=
  isEmbedding_toContMDiffMap.continuous_iff

/-- Convergence of smooth embeddings is convergence of their underlying smooth maps. -/
theorem tendsto_weakWhitney_iff {P : Type*} {l : Filter P}
    {f : P → SmoothEmbedding I J n N M} {e : SmoothEmbedding I J n N M} :
    Tendsto f l (𝓝 e) ↔ Tendsto (fun p ↦ (f p).toContMDiffMap) l (𝓝 e.toContMDiffMap) :=
  isEmbedding_toContMDiffMap.isInducing.tendsto_nhds_iff

/-- Evaluation at a fixed source point is continuous on the embedding space. -/
theorem continuous_eval_const (x : N) : Continuous fun e : SmoothEmbedding I J n N M ↦ e x :=
  (ContMDiffMap.continuous_eval_const_manifoldWeakWhitney x).comp continuous_toContMDiffMap

/-- Evaluation at a fixed source point, bundled as a continuous map on smooth embeddings. -/
noncomputable def evalAt (x : N) : C(SmoothEmbedding I J n N M, M) :=
  ⟨fun e ↦ e x, continuous_eval_const x⟩

/-- The bundled evaluation map evaluates a smooth embedding at the chosen point. -/
@[simp]
theorem evalAt_apply (x : N) (e : SmoothEmbedding I J n N M) : evalAt x e = e x := by
  rw [evalAt]
  exact congrFun (ContinuousMap.coe_mk (fun e : SmoothEmbedding I J n N M ↦ e x) _) e

/-- A Hausdorff target gives a Hausdorff space of smooth embeddings. -/
theorem t2Space_weakWhitney [T2Space M] : T2Space (SmoothEmbedding I J n N M) :=
  isEmbedding_toContMDiffMap.t2Space

scoped[TauCeti.SmoothEmbeddingWeakWhitney] attribute [instance]
  TauCeti.SmoothEmbedding.t2Space_weakWhitney ContMDiffMap.t2Space_manifoldWeakWhitney

/-- Evaluation of smooth embeddings is continuous jointly in the embedding and the source point, if
the model of the source manifold is locally compact. -/
theorem continuousEval_weakWhitney [LocallyCompactSpace E] :
    ContinuousEval (SmoothEmbedding I J n N M) N M :=
  .of_continuous_forget continuous_toContMDiffMap

scoped[TauCeti.SmoothEmbeddingWeakWhitney] attribute [instance]
  TauCeti.SmoothEmbedding.continuousEval_weakWhitney

variable [IsManifold I' n P]

/-- Joint `C^n` regularity of a family of smooth embeddings gives continuity for the weak Whitney
topology. The converse fails for a general parameter space, so only this direction is available. -/
theorem _root_.ContMDiff.continuous_smoothEmbeddingWeakWhitney
    {f : P → SmoothEmbedding I J n N M}
    (hf : ContMDiff (I'.prod I) J n fun z : P × N ↦ f z.1 z.2) :
    Continuous f :=
  continuous_weakWhitney_iff.mpr
    (ContMDiff.continuous_manifoldWeakWhitney (f := fun p ↦ (f p).toContMDiffMap) hf)

end Topology

section Comp

variable {𝕜 : Type*} [RCLike 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {EP : Type*} [NormedAddCommGroup EP] [NormedSpace 𝕜 EP] [FiniteDimensional 𝕜 EP]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners 𝕜 F G}
  {HP : Type*} [TopologicalSpace HP] {IP : ModelWithCorners 𝕜 EP HP}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N]
  {P : Type*} [TopologicalSpace P] [ChartedSpace HP P]
  {n : ℕ∞ω}

/-- The model of a nonempty manifold that embeds into a finite-dimensional one is
finite-dimensional. -/
private theorem finiteDimensional_model (f : SmoothEmbedding J IP n N P) (hn : 1 ≤ n) (x : N) :
    FiniteDimensional 𝕜 F :=
  finiteDimensional_of_injective_mfderiv (𝕜 := 𝕜) (I := J) (J := IP) (x := x)
    (f.isImmersion.mfderiv_injective (zero_lt_one.trans_le hn).ne' x)

variable [I.Boundaryless] [IP.Boundaryless] [IsManifold I n M] [IsManifold J n N]
  [IsManifold IP n P]

open scoped TauCeti.SmoothEmbeddingWeakWhitney

/-- **Composition of smooth embeddings is jointly continuous** for the weak Whitney topology. -/
theorem continuous_comp_weakWhitney (hn : 1 ≤ n) :
    Continuous fun p : SmoothEmbedding J IP n N P × SmoothEmbedding I J n M N ↦
      p.1.comp p.2 hn := by
  rcases isEmpty_or_nonempty M with hM | ⟨⟨x⟩⟩
  · exact continuous_of_const fun _ _ ↦ SmoothEmbedding.ext fun x ↦ hM.elim x
  rcases isEmpty_or_nonempty (SmoothEmbedding J IP n N P × SmoothEmbedding I J n M N) with
    h | ⟨⟨g, f⟩⟩
  · exact continuous_of_const fun p ↦ h.elim p
  -- The models of `N` and `M` are finite-dimensional, hence locally compact.
  have : FiniteDimensional 𝕜 F := g.finiteDimensional_model hn (f x)
  have : FiniteDimensional 𝕜 E := f.finiteDimensional_model hn x
  have : ProperSpace F := FiniteDimensional.proper_rclike 𝕜 F
  have : ProperSpace E := FiniteDimensional.proper_rclike 𝕜 E
  refine continuous_weakWhitney_iff.mpr ((ContMDiffMap.continuous_comp_manifoldWeakWhitney.comp
    (continuous_toContMDiffMap.prodMap continuous_toContMDiffMap)).congr fun p ↦ ?_)
  exact (toContMDiffMap_comp p.1 p.2 hn).symm

/-- Postcomposition with a fixed smooth embedding is continuous for the weak Whitney topology. -/
theorem continuous_postcomp_weakWhitney (g : SmoothEmbedding J IP n N P) (hn : 1 ≤ n) :
    Continuous fun f : SmoothEmbedding I J n M N ↦ g.comp f hn :=
  (continuous_comp_weakWhitney hn).comp (continuous_const.prodMk continuous_id)

/-- Precomposition with a fixed smooth embedding is continuous for the weak Whitney topology. -/
theorem continuous_precomp_weakWhitney (f : SmoothEmbedding I J n M N) (hn : 1 ≤ n) :
    Continuous fun g : SmoothEmbedding J IP n N P ↦ g.comp f hn :=
  (continuous_comp_weakWhitney hn).comp (continuous_id.prodMk continuous_const)

end Comp

end TauCeti.SmoothEmbedding
