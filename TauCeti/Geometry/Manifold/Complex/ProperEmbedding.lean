/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.AnalyticSubmanifold.Transport
public import TauCeti.Geometry.Manifold.Complex.Immersion
import Mathlib.Topology.Separation.Hausdorff
import TauCeti.Geometry.Manifold.MFDeriv.Basic
import TauCeti.Geometry.Manifold.SmoothEmbedding.Graph
import TauCeti.Topology.Maps.Proper.Basic

/-!
# Proper holomorphic embeddings, closed complex submanifolds, and universal factoring

Let `f : X → Y` be an injective proper map between boundaryless `C¹` complex manifolds with
finite-dimensional target model whose complex differential `mfderiv I J f x` is injective at every
point `x : X`. By `mdifferentiableAt_of_mfderiv_injective`, `f` is automatically holomorphic;
Cauchy's integral formula promotes `X`, `Y`, and `f` to every smoothness order `n : ℕ∞ω` (including
`n = ∞` and complex-analytic order `n = ω`), while properness and injectivity make `f` a closed
topological embedding. Consequently:

* `f` is a `C^n` smooth embedding for every `n : ℕ∞ω`
  (`TauCeti.isSmoothEmbedding_of_isProperMap_of_injective_mfderiv`,
  `TauCeti.SmoothEmbedding.ofIsProperMap`);
* when `X` is nonempty, `Set.range f` is a closed `(Module.finrank ℂ E)`-dimensional complex
  analytic submanifold of `Y`
  (`TauCeti.isMAnalyticSubmanifold_range_of_isEmbedding_of_injective_mfderiv`,
  `TauCeti.isMAnalyticSubmanifold_range_of_isProperMap_of_injective_mfderiv`);
* `f` satisfies the universal factoring property of a biholomorphism onto its image: for any
  complex charted space `Z`, a map `g : Z → X` is `C^n` or `MDifferentiable` if and only if
  `f ∘ g : Z → Y` is (`TauCeti.contMDiff_comp_iff_of_isProperMap_of_injective_mfderiv`,
  `TauCeti.mdifferentiable_comp_iff_of_isProperMap_of_injective_mfderiv`), and every `C^n` or
  `MDifferentiable` map `h : Z → Y` with `Set.range h ⊆ Set.range f` factors uniquely through a
  `C^n` or `MDifferentiable` map `Z → X`
  (`TauCeti.existsUnique_contMDiff_comp_eq_of_isProperMap_of_injective_mfderiv`,
  `TauCeti.existsUnique_mdifferentiable_comp_eq_of_isProperMap_of_injective_mfderiv`).

We also record two standard geometric instances:

* **Holomorphic graphs** (`MDifferentiable.isSmoothEmbedding_graph`,
  `MDifferentiable.isMAnalyticSubmanifold_range_graph`): for a holomorphic map `g : X → Y`, the
  graph map `x ↦ (x, g x)` is a `C^n` smooth embedding for every `n : ℕ∞ω` (proper and closed when
  `Y` is Hausdorff), and when `X` is nonempty its range is a complex analytic submanifold of
  `X × Y` of dimension `Module.finrank ℂ E`.
* **The punctured complex line and the affine hyperbola** (`TauCeti.complexHyperbolaEmbedding`):
  the map `z ↦ ![z, z⁻¹]` embeds `(⟨{0}ᶜ, isOpen_compl_singleton⟩ : Opens ℂ)` properly and
  holomorphically onto the closed complex analytic curve `{w : Fin 2 → ℂ | w 0 * w 1 = 1}`,
  whereas the open inclusion `(⟨{0}ᶜ, isOpen_compl_singleton⟩ : Opens ℂ) → ℂ` is not proper
  (`TauCeti.not_isProperMap_subtypeVal_compl_zero`).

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

variable {E F G H H' H'' X Y Z : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  [NormedAddCommGroup G] [NormedSpace ℂ G]
  [TopologicalSpace H] {I : ModelWithCorners ℂ E H} [I.Boundaryless]
  [TopologicalSpace H'] {J : ModelWithCorners ℂ F H'} [J.Boundaryless]
  [TopologicalSpace H''] {K : ModelWithCorners ℂ G H''}
  [TopologicalSpace X] [ChartedSpace H X] [IsManifold I 1 X]
  [TopologicalSpace Y] [ChartedSpace H' Y] [IsManifold J 1 Y]
  [TopologicalSpace Z] [ChartedSpace H'' Z]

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

namespace SmoothEmbedding

/-- Bundle an injective proper map between boundaryless `C¹` complex manifolds with everywhere
injective complex differential as a `SmoothEmbedding I J n X Y` of arbitrary order `n : ℕ∞ω`. -/
def ofIsProperMap (f : X → Y) (hinj : Injective f) (hprop : IsProperMap f)
    (hdf : ∀ x, Injective (mfderiv I J f x)) (n : ℕ∞ω) :
    SmoothEmbedding I J n X Y :=
  ofIsSmoothEmbedding f (isSmoothEmbedding_of_isProperMap_of_injective_mfderiv hinj hprop hdf n)

@[simp]
theorem coe_ofIsProperMap (f : X → Y) (hinj : Injective f) (hprop : IsProperMap f)
    (hdf : ∀ x, Injective (mfderiv I J f x)) (n : ℕ∞ω) :
    ⇑(ofIsProperMap (I := I) (J := J) f hinj hprop hdf n) = f := by
  rw [ofIsProperMap.eq_def, coe_ofIsSmoothEmbedding]

@[simp]
theorem ofIsProperMap_apply (f : X → Y) (hinj : Injective f) (hprop : IsProperMap f)
    (hdf : ∀ x, Injective (mfderiv I J f x)) (n : ℕ∞ω) (x : X) :
    ofIsProperMap (I := I) (J := J) f hinj hprop hdf n x = f x := by
  rw [ofIsProperMap.eq_def, ofIsSmoothEmbedding_apply]

end SmoothEmbedding

omit [FiniteDimensional ℂ F] in
/-- Let `f : X → Y` be a topological embedding between boundaryless `C¹` complex manifolds, with
`X` nonempty, whose complex differential is injective at every point. Then `Set.range f` is a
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
Combined with `IsProperMap.isClosed_range`, the image `Set.range f` of a nonempty `X` is a closed
`(Module.finrank ℂ E)`-dimensional complex analytic submanifold of `Y`. -/
theorem isMAnalyticSubmanifold_range_of_isProperMap_of_injective_mfderiv [Nonempty X]
    {N : ℕ} (e_F : F ≃L[ℂ] Fin N → ℂ) {f : X → Y}
    (hinj : Injective f) (hprop : IsProperMap f)
    (hdf : ∀ x, Injective (mfderiv I J f x)) :
    IsMAnalyticSubmanifold J e_F (Module.finrank ℂ E) (Set.range f) :=
  isMAnalyticSubmanifold_range_of_isEmbedding_of_injective_mfderiv e_F
    (IsClosedEmbedding.of_continuous_injective_isClosedMap
      hprop.continuous hinj hprop.isClosedMap).isEmbedding hdf

/-- **Universal `C^n` factoring property of proper injective holomorphic immersions.** For any
charted space `Z` and any `n : ℕ∞ω` (including `n = ω`), a map `g : Z → X` is `C^n` if and only if
its composite `f ∘ g : Z → Y` is `C^n`. -/
theorem contMDiff_comp_iff_of_isProperMap_of_injective_mfderiv {f : X → Y} {g : Z → X}
    (hinj : Injective f) (hprop : IsProperMap f)
    (hdf : ∀ x, Injective (mfderiv I J f x)) (n : ℕ∞ω) :
    ContMDiff K I n g ↔ ContMDiff K J n (f ∘ g) :=
  (isSmoothEmbedding_of_isProperMap_of_injective_mfderiv hinj hprop hdf n).contMDiff_iff_comp

/-- **Universal holomorphic factoring property of proper injective holomorphic immersions.** For
any charted space `Z`, a map `g : Z → X` is `MDifferentiable` if and only if its composite
`f ∘ g : Z → Y` is `MDifferentiable`. -/
theorem mdifferentiable_comp_iff_of_isProperMap_of_injective_mfderiv {f : X → Y} {g : Z → X}
    (hinj : Injective f) (hprop : IsProperMap f)
    (hdf : ∀ x, Injective (mfderiv I J f x)) :
    MDifferentiable K I g ↔ MDifferentiable K J (f ∘ g) := by
  have hemb := isSmoothEmbedding_of_isProperMap_of_injective_mfderiv hinj hprop hdf 1
  refine ⟨fun hg ↦ (hemb.contMDiff.mdifferentiable one_ne_zero).comp hg, fun hfg ↦ ?_⟩
  have hg_cont : Continuous g := hemb.isEmbedding.continuous_iff.2 hfg.continuous
  exact fun z ↦ (hemb.isImmersion.isDiffImmersionAt one_ne_zero (g z))
    |>.mdifferentiableAt_iff_comp.2 ⟨hg_cont.continuousAt, hfg z⟩

/-- Every `C^n` map `h : Z → Y` (in particular for `n = ω`) whose image lies in `Set.range f`
factors uniquely through a `C^n` map `g : Z → X`. -/
theorem existsUnique_contMDiff_comp_eq_of_isProperMap_of_injective_mfderiv
    {f : X → Y} {h : Z → Y} {n : ℕ∞ω}
    (hinj : Injective f) (hprop : IsProperMap f)
    (hdf : ∀ x, Injective (mfderiv I J f x))
    (hh : ContMDiff K J n h) (hrange : Set.range h ⊆ Set.range f) :
    ∃! g : Z → X, ContMDiff K I n g ∧ f ∘ g = h := by
  choose g hg using fun z ↦ hrange (mem_range_self z)
  have hfg : f ∘ g = h := funext hg
  refine ⟨g, ⟨?_, hfg⟩, fun g' ⟨_, hfg'⟩ ↦ funext fun z ↦ hinj (congrFun (hfg'.trans hfg.symm) z)⟩
  rwa [contMDiff_comp_iff_of_isProperMap_of_injective_mfderiv hinj hprop hdf n, hfg]

/-- Every holomorphic (`MDifferentiable`) map `h : Z → Y` whose image lies in `Set.range f` factors
uniquely through an `MDifferentiable` map `g : Z → X`. -/
theorem existsUnique_mdifferentiable_comp_eq_of_isProperMap_of_injective_mfderiv
    {f : X → Y} {h : Z → Y}
    (hinj : Injective f) (hprop : IsProperMap f)
    (hdf : ∀ x, Injective (mfderiv I J f x))
    (hh : MDifferentiable K J h) (hrange : Set.range h ⊆ Set.range f) :
    ∃! g : Z → X, MDifferentiable K I g ∧ f ∘ g = h := by
  choose g hg using fun z ↦ hrange (mem_range_self z)
  have hfg : f ∘ g = h := funext hg
  refine ⟨g, ⟨?_, hfg⟩, fun g' ⟨_, hfg'⟩ ↦ funext fun z ↦ hinj (congrFun (hfg'.trans hfg.symm) z)⟩
  rwa [mdifferentiable_comp_iff_of_isProperMap_of_injective_mfderiv hinj hprop hdf, hfg]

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
complex manifolds with finite-dimensional models is a `C^n` smooth embedding for every `n : ℕ∞ω`
(including `n = ∞` and `n = ω`). When `Y` is Hausdorff, its range `g.graph` is also closed by
`Continuous.isClosed_graph`, making `x ↦ (x, g x)` a closed proper embedding. -/
theorem _root_.MDifferentiable.isSmoothEmbedding_graph [FiniteDimensional ℂ E]
    [FiniteDimensional ℂ F] {g : X → Y} (hg : MDifferentiable I J g) (n : ℕ∞ω) :
    IsSmoothEmbedding I (I.prod J) n (fun x ↦ (x, g x)) := by
  have : CompleteSpace F := FiniteDimensional.completeSpace ℂ F
  have : IsManifold I n X := IsManifold.of_ne_zero n one_ne_zero inferInstance
  have : IsManifold J n Y := IsManifold.of_ne_zero n one_ne_zero inferInstance
  exact (hg.contMDiff (n := n)).isSmoothEmbedding_graph

/-- The graph `Set.range (fun x ↦ (x, g x))` of a holomorphic map `g : X → Y` on a nonempty
boundaryless `C¹` complex manifold `X` into a boundaryless `C¹` complex manifold `Y` is a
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
  have : IsManifold I ω X := IsManifold.of_ne_zero ω one_ne_zero inferInstance
  have : IsManifold J ω Y := IsManifold.of_ne_zero ω one_ne_zero inferInstance
  let e_E : E ≃L[ℂ] Fin (Module.finrank ℂ E) → ℂ :=
    ContinuousLinearEquiv.ofFinrankEq (by simp)
  exact (hg.isSmoothEmbedding_graph ω).isMAnalyticSubmanifold_range e_E e_prod

end Graph

/-! ### The punctured complex line and the affine hyperbola -/

section Hyperbola

open TopologicalSpace

/-- The affine hyperbola map sending `z ∈ (⟨{0}ᶜ, isOpen_compl_singleton⟩ : Opens ℂ)` to
`![z, z⁻¹] ∈ Fin 2 → ℂ`. -/
def complexHyperbolaEmbedding (z : (⟨{0}ᶜ, isOpen_compl_singleton⟩ : Opens ℂ)) : Fin 2 → ℂ :=
  ![z.val, z.val⁻¹]

/-- Defining formula for `TauCeti.complexHyperbolaEmbedding`. -/
theorem complexHyperbolaEmbedding_def (z : (⟨{0}ᶜ, isOpen_compl_singleton⟩ : Opens ℂ)) :
    complexHyperbolaEmbedding z = ![z.val, z.val⁻¹] :=
  (rfl)

@[simp]
theorem complexHyperbolaEmbedding_zero (z : (⟨{0}ᶜ, isOpen_compl_singleton⟩ : Opens ℂ)) :
    complexHyperbolaEmbedding z 0 = z.val :=
  (rfl)

@[simp]
theorem complexHyperbolaEmbedding_one (z : (⟨{0}ᶜ, isOpen_compl_singleton⟩ : Opens ℂ)) :
    complexHyperbolaEmbedding z 1 = z.val⁻¹ :=
  (rfl)

/-- The image of `TauCeti.complexHyperbolaEmbedding` is the smooth affine hyperbola
`{w : Fin 2 → ℂ | w 0 * w 1 = 1}`. -/
@[simp]
theorem range_complexHyperbolaEmbedding :
    Set.range complexHyperbolaEmbedding = {w : Fin 2 → ℂ | w 0 * w 1 = 1} := by
  ext w
  constructor
  · rintro ⟨z, rfl⟩
    exact mul_inv_cancel₀ (mem_compl_singleton_iff.1 z.property)
  · intro hw
    have hw0 : w 0 ≠ 0 := left_ne_zero_of_mul_eq_one hw
    refine ⟨⟨w 0, mem_compl_singleton_iff.2 hw0⟩, ?_⟩
    ext i
    fin_cases i
    · exact complexHyperbolaEmbedding_zero _
    · exact (complexHyperbolaEmbedding_one _).trans (eq_inv_of_mul_eq_one_right hw).symm

/-- `TauCeti.complexHyperbolaEmbedding` is injective. -/
theorem injective_complexHyperbolaEmbedding : Injective complexHyperbolaEmbedding :=
  fun _ _ h ↦ Subtype.ext (congrFun h 0)

/-- `TauCeti.complexHyperbolaEmbedding` is a closed topological embedding into `Fin 2 → ℂ`. -/
theorem isClosedEmbedding_complexHyperbolaEmbedding :
    IsClosedEmbedding complexHyperbolaEmbedding := by
  have hcont : Continuous complexHyperbolaEmbedding := by
    refine continuous_pi fun i ↦ ?_
    fin_cases i
    · exact continuous_subtypeVal
    · exact Continuous.inv₀ continuous_subtypeVal fun z ↦ mem_compl_singleton_iff.1 z.property
  have hemb : IsEmbedding complexHyperbolaEmbedding :=
    .of_comp hcont (continuous_apply 0) IsEmbedding.subtypeVal
  refine ⟨hemb, ?_⟩
  rw [range_complexHyperbolaEmbedding]
  exact isClosed_eq ((continuous_apply 0).mul (continuous_apply 1)) continuous_const

/-- `TauCeti.complexHyperbolaEmbedding` is a proper map into `Fin 2 → ℂ`. -/
theorem isProperMap_complexHyperbolaEmbedding : IsProperMap complexHyperbolaEmbedding :=
  isClosedEmbedding_complexHyperbolaEmbedding.isProperMap

/-- `TauCeti.complexHyperbolaEmbedding` is holomorphic on
`(⟨{0}ᶜ, isOpen_compl_singleton⟩ : Opens ℂ)`. -/
theorem mdifferentiable_complexHyperbolaEmbedding :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin 2 → ℂ) complexHyperbolaEmbedding := by
  intro z
  have hz : z.val ≠ 0 := mem_compl_singleton_iff.1 z.property
  have hF : DifferentiableAt ℂ (fun w : ℂ ↦ ![w, w⁻¹]) z.val := by
    refine differentiableAt_pi.2 fun i ↦ ?_
    fin_cases i
    · exact differentiableAt_id
    · exact differentiableAt_inv hz
  have hsub : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ)
      (Subtype.val : (⟨{0}ᶜ, isOpen_compl_singleton⟩ : Opens ℂ) → ℂ) z :=
    (Manifold.IsSmoothEmbedding.of_opens (⟨{0}ᶜ, isOpen_compl_singleton⟩ : Opens ℂ))
      |>.contMDiff.mdifferentiableAt one_ne_zero
  exact hF.mdifferentiableAt.comp z hsub

/-- `TauCeti.complexHyperbolaEmbedding` has injective differential at every point of
`(⟨{0}ᶜ, isOpen_compl_singleton⟩ : Opens ℂ)`. -/
theorem injective_mfderiv_complexHyperbolaEmbedding
    (z : (⟨{0}ᶜ, isOpen_compl_singleton⟩ : Opens ℂ)) :
    Injective (mfderiv 𝓘(ℂ) 𝓘(ℂ, Fin 2 → ℂ) complexHyperbolaEmbedding z) := by
  let π₀ : (Fin 2 → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj 0
  have hcomp : π₀ ∘ complexHyperbolaEmbedding =
      (Subtype.val : (⟨{0}ᶜ, isOpen_compl_singleton⟩ : Opens ℂ) → ℂ) :=
    funext fun w ↦ complexHyperbolaEmbedding_zero w
  have hinj : Injective (mfderiv 𝓘(ℂ) 𝓘(ℂ)
      (Subtype.val : (⟨{0}ᶜ, isOpen_compl_singleton⟩ : Opens ℂ) → ℂ) z) :=
    (Manifold.IsImmersion.of_opens (⟨{0}ᶜ, isOpen_compl_singleton⟩ : Opens ℂ))
      |>.mfderiv_injective one_ne_zero z
  exact injective_mfderiv_of_injective_mfderiv_comp π₀.mdifferentiableAt
    (mdifferentiable_complexHyperbolaEmbedding z) (hcomp.symm ▸ hinj)

/-- `TauCeti.complexHyperbolaEmbedding` is a `C^n` smooth embedding for every `n : ℕ∞ω`. -/
theorem isSmoothEmbedding_complexHyperbolaEmbedding (n : ℕ∞ω) :
    IsSmoothEmbedding 𝓘(ℂ) 𝓘(ℂ, Fin 2 → ℂ) n complexHyperbolaEmbedding :=
  isSmoothEmbedding_of_isProperMap_of_injective_mfderiv injective_complexHyperbolaEmbedding
    isProperMap_complexHyperbolaEmbedding injective_mfderiv_complexHyperbolaEmbedding n

/-- The smooth affine hyperbola `{w : Fin 2 → ℂ | w 0 * w 1 = 1}` is a `1`-dimensional complex
analytic submanifold of `Fin 2 → ℂ`. -/
theorem isAnalyticSubmanifold_complexHyperbola :
    IsAnalyticSubmanifold 1 {w : Fin 2 → ℂ | w 0 * w 1 = 1} := by
  have hne : Nonempty (⟨{0}ᶜ, isOpen_compl_singleton⟩ : Opens ℂ) :=
    ⟨⟨1, mem_compl_singleton_iff.2 one_ne_zero⟩⟩
  have hsub := isMAnalyticSubmanifold_range_of_isProperMap_of_injective_mfderiv
    (I := 𝓘(ℂ)) (J := 𝓘(ℂ, Fin 2 → ℂ)) (ContinuousLinearEquiv.refl ℂ (Fin 2 → ℂ))
    injective_complexHyperbolaEmbedding isProperMap_complexHyperbolaEmbedding
    injective_mfderiv_complexHyperbolaEmbedding
  rw [Module.finrank_self, range_complexHyperbolaEmbedding, isMAnalyticSubmanifold_model_refl_iff]
    at hsub
  exact hsub

/-- In contrast with `TauCeti.isProperMap_complexHyperbolaEmbedding`, the open inclusion
`(⟨{0}ᶜ, isOpen_compl_singleton⟩ : Opens ℂ) → ℂ` is not a proper map, since `{0}ᶜ` is not closed
in `ℂ`. -/
theorem not_isProperMap_subtypeVal_compl_zero :
    ¬ IsProperMap (Subtype.val : (⟨{0}ᶜ, isOpen_compl_singleton⟩ : Opens ℂ) → ℂ) := by
  rw [IsInducing.subtypeVal.isProperMap_iff_isClosed_range, Subtype.range_coe]
  exact fun h ↦ not_isOpen_singleton (0 : ℂ) (isClosed_compl_iff.1 h)

end Hyperbola

end TauCeti
