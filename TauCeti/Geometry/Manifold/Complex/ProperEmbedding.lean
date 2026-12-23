/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.AnalyticSubmanifold.Transport
public import TauCeti.Geometry.Manifold.Complex.Immersion
import TauCeti.Geometry.Manifold.MFDeriv.Basic
import TauCeti.Geometry.Manifold.SmoothEmbedding.Graph

/-!
# Proper holomorphic embeddings and closed complex submanifolds

Let `f : X → Y` be an injective proper map between boundaryless `C¹` complex manifolds with
finite-dimensional target model whose complex differential `mfderiv I J f x` is injective at every
point `x : X`. By `mdifferentiableAt_of_mfderiv_injective`, `f` is automatically holomorphic;
Cauchy's integral formula promotes `X`, `Y`, and `f` to every smoothness order `n : ℕ∞ω` (including
`n = ∞` and complex-analytic order `n = ω`), while properness and injectivity make `f` a closed
topological embedding. Consequently:

* `f` is a `C^n` smooth embedding for every `n : ℕ∞ω`
  (`TauCeti.isSmoothEmbedding_of_isProperMap_of_injective_mfderiv`);
* when `X` is nonempty, `Set.range f` is a `(Module.finrank ℂ E)`-dimensional complex
  analytic submanifold of `Y`
  (`TauCeti.isMAnalyticSubmanifold_range_of_isEmbedding_of_injective_mfderiv`,
  `TauCeti.isMAnalyticSubmanifold_range_of_isProperMap_of_injective_mfderiv`);
* the image is closed in the proper case, by `IsProperMap.isClosed_range`.

The universal smooth and holomorphic factoring properties of these embeddings are the general
results of `TauCeti.Geometry.Manifold.SmoothEmbedding.Basic`:
`Manifold.IsSmoothEmbedding.contMDiff_iff_comp`,
`Manifold.IsSmoothEmbedding.mdifferentiable_iff_comp`,
`Manifold.IsSmoothEmbedding.existsUnique_contMDiff_comp_eq`, and
`Manifold.IsSmoothEmbedding.existsUnique_mdifferentiable_comp_eq`.

We also record holomorphic graphs:

* **Holomorphic graphs** (`MDifferentiable.isSmoothEmbedding_graph`,
  `MDifferentiable.isMAnalyticSubmanifold_range_graph`): for a holomorphic map `g : X → Y`, the
  graph map `x ↦ (x, g x)` is a `C^n` smooth embedding for complete target models whose atlases
  are `C^n`, with finite-dimensional source model. Finite-dimensional target models support
  every order. The graph is proper and closed when `Y` is Hausdorff; with both models finite
  dimensional and `X` nonempty, its range is a complex analytic submanifold of
  `X × Y` of dimension `Module.finrank ℂ E`.

## References

* R. Narasimhan, *Imbedding of holomorphically complete complex spaces*, American Journal of
  Mathematics **82** (1960), 917–934, §1.
* H. Grauert and R. Remmert, *Theory of Stein Spaces*, Grundlehren der mathematischen
  Wissenschaften **236**, Springer, 1979.
* L. Hörmander, *An Introduction to Complex Analysis in Several Variables*, 3rd ed., North-Holland,
  1990, §2.1 and §5.3.
* D. Huybrechts, *Complex Geometry: An Introduction*, Springer, 2005, §2.1.
-/

public noncomputable section

open Function Set Topology Manifold
open scoped ContDiff Manifold

namespace TauCeti

section ProperImmersion

variable {E F H H' X Y : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  [TopologicalSpace H] {I : ModelWithCorners ℂ E H} [I.Boundaryless]
  [TopologicalSpace H'] {J : ModelWithCorners ℂ F H'} [J.Boundaryless]
  [TopologicalSpace X] [ChartedSpace H X] [IsManifold I 1 X]
  [TopologicalSpace Y] [ChartedSpace H' Y] [IsManifold J 1 Y]

/-- **Proper injective holomorphic immersions are smooth embeddings.** Let `f : X → Y` be an
injective proper map between boundaryless `C¹` complex manifolds with finite-dimensional target
model whose complex differential is injective at every point. Then `f` is a `C^n` smooth embedding
for every `n : ℕ∞ω`, including `n = ∞` and `n = ω`. Holomorphy of `f` and finite-dimensionality of
`E` (when `X` is nonempty) are derived from injectivity of `mfderiv`. -/
theorem isSmoothEmbedding_of_isProperMap_of_injective_mfderiv {f : X → Y}
    (hinj : Injective f) (hprop : IsProperMap f)
    (hdf : ∀ x, Injective (mfderiv I J f x)) (n : ℕ∞ω) :
    IsSmoothEmbedding I J n f := by
  rcases isEmpty_or_nonempty X with hX | ⟨⟨x₀⟩⟩
  · exact (isImmersion_iff_forall_isImmersionAt.2 fun x ↦ isEmptyElim x)
      |>.isSmoothEmbedding_of_isProperMap hinj hprop
  · have : FiniteDimensional ℂ E := finiteDimensional_of_injective_mfderiv (hdf x₀)
    have hf : MDifferentiable I J f := fun x ↦ mdifferentiableAt_of_mfderiv_injective (hdf x)
    exact (hf.isImmersion_of_injective_mfderiv hdf n).isSmoothEmbedding_of_isProperMap hinj hprop

omit [FiniteDimensional ℂ F] in
/-- Let `f : X → Y` be a topological embedding between boundaryless `C¹` complex manifolds, with
`X` nonempty and finite-dimensional target model (as witnessed by the coordinates `e_F`), whose
complex differential is injective at every point. Then `Set.range f` is a
`(Module.finrank ℂ E)`-dimensional complex analytic submanifold of `Y`. -/
theorem isMAnalyticSubmanifold_range_of_isEmbedding_of_injective_mfderiv [Nonempty X]
    {N : ℕ} (e_F : F ≃L[ℂ] Fin N → ℂ) {f : X → Y}
    (hemb : IsEmbedding f) (hdf : ∀ x, Injective (mfderiv I J f x)) :
    IsMAnalyticSubmanifold J e_F (Module.finrank ℂ E) (Set.range f) := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  have : FiniteDimensional ℂ F := e_F.symm.toLinearEquiv.finiteDimensional
  have : FiniteDimensional ℂ E := finiteDimensional_of_injective_mfderiv (hdf x₀)
  have : IsManifold I ω X := IsManifold.of_ne_zero ω one_ne_zero inferInstance
  have : IsManifold J ω Y := IsManifold.of_ne_zero ω one_ne_zero inferInstance
  have hf : MDifferentiable I J f := fun x ↦ mdifferentiableAt_of_mfderiv_injective (hdf x)
  let e_E : E ≃L[ℂ] Fin (Module.finrank ℂ E) → ℂ :=
    ContinuousLinearEquiv.ofFinrankEq (by simp)
  exact (hf.isSmoothEmbedding_of_isEmbedding_of_injective_mfderiv hemb hdf ω)
    |>.isMAnalyticSubmanifold_range e_E e_F

omit [FiniteDimensional ℂ F] in
/-- **The image of a proper injective holomorphic immersion is a complex analytic submanifold.**
The target model is finite-dimensional, as witnessed by the coordinates `e_F`. Combined with
`IsProperMap.isClosed_range`, the image `Set.range f` of a nonempty `X` is a closed
`(Module.finrank ℂ E)`-dimensional complex analytic submanifold of `Y`. -/
theorem isMAnalyticSubmanifold_range_of_isProperMap_of_injective_mfderiv [Nonempty X]
    {N : ℕ} (e_F : F ≃L[ℂ] Fin N → ℂ) {f : X → Y}
    (hinj : Injective f) (hprop : IsProperMap f)
    (hdf : ∀ x, Injective (mfderiv I J f x)) :
    IsMAnalyticSubmanifold J e_F (Module.finrank ℂ E) (Set.range f) :=
  isMAnalyticSubmanifold_range_of_isEmbedding_of_injective_mfderiv e_F
    (IsClosedEmbedding.of_continuous_injective_isClosedMap
      hprop.continuous hinj hprop.isClosedMap).isEmbedding hdf

end ProperImmersion

/-! ### Holomorphic graphs -/

section Graph

variable {E F H H' X Y : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  [TopologicalSpace H] {I : ModelWithCorners ℂ E H} [I.Boundaryless]
  [TopologicalSpace H'] {J : ModelWithCorners ℂ F H'} [J.Boundaryless]
  [TopologicalSpace X] [ChartedSpace H X] [IsManifold I 1 X]
  [TopologicalSpace Y] [ChartedSpace H' Y] [IsManifold J 1 Y]

/-- The graph map `x ↦ (x, g x)` of a holomorphic map `g : X → Y` between boundaryless `C¹`
complex manifolds is a `C^n` smooth embedding when the source model is finite-dimensional,
the target model is complete, and the target atlas is `C^n`. When `Y` is Hausdorff, its range
`g.graph` is also closed by
`Continuous.isClosed_graph`, making `x ↦ (x, g x)` a closed proper embedding. -/
theorem _root_.MDifferentiable.isSmoothEmbedding_graph [FiniteDimensional ℂ E]
    [CompleteSpace F] {g : X → Y} (hg : MDifferentiable I J g) (n : ℕ∞ω) [IsManifold J n Y] :
    IsSmoothEmbedding I (I.prod J) n (fun x ↦ (x, g x)) := by
  have : IsManifold I n X := IsManifold.of_ne_zero n one_ne_zero inferInstance
  exact (hg.contMDiff (n := n)).isSmoothEmbedding_graph

/-- The graph `Set.range (fun x ↦ (x, g x))` of a holomorphic map `g : X → Y` on a nonempty
boundaryless `C¹` complex manifold `X` into a boundaryless `C¹` complex manifold `Y`, both with
finite-dimensional models (as witnessed by the coordinates `e_prod` on `E × F`), is a
`(Module.finrank ℂ E)`-dimensional complex analytic submanifold of `X × Y`. -/
theorem _root_.MDifferentiable.isMAnalyticSubmanifold_range_graph [Nonempty X]
    {N : ℕ} (e_prod : (E × F) ≃L[ℂ] Fin N → ℂ) {g : X → Y} (hg : MDifferentiable I J g) :
    IsMAnalyticSubmanifold (I.prod J) e_prod (Module.finrank ℂ E)
      (Set.range fun x ↦ (x, g x)) := by
  have : FiniteDimensional ℂ (E × F) := e_prod.symm.toLinearEquiv.finiteDimensional
  have : FiniteDimensional ℂ E :=
    Module.Finite.of_surjective (LinearMap.fst ℂ E F) LinearMap.fst_surjective
  have : FiniteDimensional ℂ F :=
    Module.Finite.of_surjective (LinearMap.snd ℂ E F) LinearMap.snd_surjective
  have : CompleteSpace F := FiniteDimensional.completeSpace ℂ F
  have : IsManifold I ω X := IsManifold.of_ne_zero ω one_ne_zero inferInstance
  have : IsManifold J ω Y := IsManifold.of_ne_zero ω one_ne_zero inferInstance
  let e_E : E ≃L[ℂ] Fin (Module.finrank ℂ E) → ℂ :=
    ContinuousLinearEquiv.ofFinrankEq (by simp)
  exact (hg.isSmoothEmbedding_graph ω).isMAnalyticSubmanifold_range e_E e_prod

end Graph

end TauCeti
