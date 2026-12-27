/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Sobolev.Diffeomorph
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.L2
public import TauCeti.MeasureTheory.Function.LpSection.Action
public import TauCeti.RepresentationTheory.Continuous.LinHom
public import TauCeti.RepresentationTheory.Continuous.RangeClosure
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Completion.SmoothFamily

/-!
# Group representations on the Sobolev spaces of a vector bundle

Let `M` be a compact manifold modelled on `ℝⁿ` and `E → M` a smooth complex vector bundle of finite
rank, with the Sobolev spaces `H^s(M; E)` of chart and frame data
(`TauCeti.sectionChartSobolevSpace`). Let a group `G` act linearly on the smooth sections of `E` by
a representation `σ` *covering* diffeomorphisms `a g` of `M`:

`σ g (f u) = (f ∘ a g) σ g u` for every smooth function `f` on `M`.

For instance `G` acts on `M` and on `E` by bundle maps, `(σ g u)(x) = g · u(g⁻¹ x)` and
`a g x = g⁻¹ x`. Each `σ g` is bounded for the norm of `H^s(M; E)`, for every real `s`, so it
extends to a bounded operator there, and these extensions are a representation of `G` on `H^s(M; E)`
(`TauCeti.sectionChartSobolevRepresentation`). It commutes with the inclusions `H^s ⊆ H^r`
(`TauCeti.sectionChartSobolevInclusion_comp_sectionChartSobolevRepresentation`), and the extensions
of a classical pseudodifferential operator commuting with the actions on smooth sections are
intertwiners (`TauCeti.sectionChartSobolevExtension_comp_sectionChartSobolevRepresentation`,
`TauCeti.sectionChartSobolevIntertwiningMap`). No invariant metric on `E` or measure on `M` is
needed.

**Comparisons.** Other chart and frame data give an equivalent representation
(`TauCeti.sectionChartSobolevRepresentationCongr`). For `s ≥ 0` and an action by fibrewise
isometries preserving a measure `μ`, the embedding `H^s(M; E) ⊆ L²(E, μ)` is equivariant for the
unitary representation on `L²(E, μ)`
(`TauCeti.sectionChartSobolevToLpSection_sectionChartSobolevRepresentation`).

**Strong continuity.** Let `G` be a locally compact group with a manifold structure, for instance a
Lie group, and let `(g, x) ↦ σ g u x` be smooth for every smooth section `u`. The representation on
`H^s(M; E)` is then strongly continuous
(`TauCeti.continuous_sectionChartSobolevRepresentation_apply`). The orbit of a smooth section is a
smooth family of sections, hence continuous in `H^s(M; E)`
(`TauCeti.continuous_toSectionChartSobolevSpace_of_contMDiff`), and by Baire's theorem the
continuity of the orbits of a dense set of vectors bounds the operators uniformly on compact subsets
of `G` (`TauCeti.exists_forall_norm_sectionChartReading_apply_le_of_isCompact`). In particular, for
a compact group they are uniformly bounded
(`TauCeti.exists_norm_sectionChartSobolevRepresentation_le`). This does not follow from the bounds
on the single operators `σ g`, whose constants have no evident dependence on `g`. The norm of
`H^s(M; E)` depends on charts and need not be invariant, so the representation need not be
unitary.

## Main definitions

* `TauCeti.sectionChartSobolevRepresentation`: the representation of `G` on `H^s(M; E)`.
* `TauCeti.sectionChartSobolevRepresentationCongr`: the equivalence between the representations for
  two choices of chart and frame data.
* `TauCeti.sectionChartSobolevIntertwiningMap`: an equivariant classical pseudodifferential operator
  as an intertwining map `H^s(M; E) → H^q(M; F)`.

## Main results

* `TauCeti.sectionChartSobolevRepresentation_toSectionChartSobolevSpace`: on smooth sections it is
  the given action.
* `TauCeti.continuous_sectionChartSobolevRepresentation_apply`: it is strongly continuous.
* `TauCeti.exists_norm_sectionChartSobolevRepresentation_le`: for a compact group its operators are
  uniformly bounded.
* `TauCeti.exists_forall_norm_sectionChartReading_apply_le_of_isCompact`: the operators `σ g` are
  bounded in the norm of `H^s(M; E)` uniformly for `g` in a compact set.
* `TauCeti.sectionChartSobolevExtension_comp_sectionChartSobolevRepresentation`: equivariant
  classical operators extend to intertwiners.
* `TauCeti.linHom_sectionChartSobolevExtension`: the conjugate `τ g ∘ P ∘ σ g⁻¹` of the extension
  of a classical operator `P` is the extension of the conjugate.
* `TauCeti.sectionChartSobolevToLpSection_sectionChartSobolevRepresentation`: for isometric actions
  preserving a measure, `H^s(M; E) ⊆ L²(E, μ)` is equivariant for `s ≥ 0`.

## References

* M. F. Atiyah, I. M. Singer, *The index of elliptic operators: I*, Ann. of Math. 87 (1968),
  484–530, §5, pp. 516–517 (the action of a compact group on the Sobolev spaces of an equivariant
  bundle).
-/

public section

noncomputable section

open Bundle MeasureTheory
open scoped ContDiff Manifold Distributions ContRepresentation

namespace TauCeti

section Defs

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [T2Space M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℝ (E x)] [∀ x, Module ℂ (E x)] [∀ x, TopologicalSpace (E x)] [FiberBundle V E]
  [VectorBundle ℝ V E] [VectorBundle ℂ V E] [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  {ι κ : Type*} [Fintype ι] [Fintype κ]
  {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
  (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
  (ψ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ))
  (t : ι → Trivialization V (π V E)) [∀ i, MemTrivializationAtlas (t i)]
  (ρ : ι → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (hρ : ∀ i, tsupport (ρ i) ⊆ (t i).baseSet)
  (b : Module.Basis κ ℂ V)
  (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
  (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1)
  {G : Type*} [Monoid G] (σ : Representation ℂ G Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯)
  {a : G → (M ≃ₘ^∞⟮𝓘(ℝ, CoordinateSpace n), 𝓘(ℝ, CoordinateSpace n)⟯ M)}
  (hσ : ∀ g (f : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) u,
    σ g (f • u) = (a g).compRightComplexAlgEquiv f • σ g u)

/-- **The representation on the Sobolev spaces of a vector bundle.** Let a group or monoid
`G` act on the smooth sections of `E` by a representation `σ` covering diffeomorphisms `a g` of `M`:
`σ g (f u) = (f ∘ a g) σ g u` for smooth functions `f`. For chart and frame data of `E` whose
cutoffs add up to `1` (so that `M` is compact), and every real `s`, the operators `σ g` extend by
continuity to a representation of `G` on `H^s(M; E)`. -/
def sectionChartSobolevRepresentation (s : ℝ) :
    ContRepresentation ℂ G (sectionChartSobolevSpace he ψ t ρ hρ b s) :=
  σ.rangeClosureRepresentation (sectionChartReading he ψ t ρ hρ b s) fun g ↦
    exists_norm_sectionChartReading_apply_le_of_map_smul (hσ g) hψ hρψ le_rfl

/-- The operators of the representation on `H^s(M; E)` are the continuous extensions of the
operators `σ g`. -/
theorem sectionChartSobolevRepresentation_apply (s : ℝ) (g : G) :
    sectionChartSobolevRepresentation he ψ t ρ hρ b hψ hρψ σ hσ s g =
      sectionChartSobolevExtension he ψ t ρ hρ b he ψ t ρ hρ b (σ g) s s :=
  σ.rangeClosureRepresentation_apply _ _ g

/-- On smooth sections the representation on `H^s(M; E)` is the given action `σ`. -/
@[simp]
theorem sectionChartSobolevRepresentation_toSectionChartSobolevSpace (s : ℝ) (g : G)
    (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) :
    sectionChartSobolevRepresentation he ψ t ρ hρ b hψ hρψ σ hσ s g
        (toSectionChartSobolevSpace he ψ t ρ hρ b s u) =
      toSectionChartSobolevSpace he ψ t ρ hρ b s (σ g u) :=
  σ.rangeClosureRepresentation_toRangeClosure _ _ g u

/-- The operators of the representation on `H^s(M; E)` are the isomorphisms
`LinearEquiv.sectionChartSobolevEquiv` by which linear equivalences of the smooth sections covering
a diffeomorphism act: if `A u = σ g u` for all `u`, then `g` acts as `A`. -/
theorem sectionChartSobolevRepresentation_eq_sectionChartSobolevEquiv (s : ℝ) {g : G}
    {A : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ ≃ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}
    {θ : M ≃ₘ^∞⟮𝓘(ℝ, CoordinateSpace n), 𝓘(ℝ, CoordinateSpace n)⟯ M}
    (hA : ∀ (f : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) u,
      A (f • u) = θ.compRightComplexAlgEquiv f • A u) (hAg : ∀ u, A u = σ g u) :
    sectionChartSobolevRepresentation he ψ t ρ hρ b hψ hρψ σ hσ s g =
      (A.sectionChartSobolevEquiv he ψ t ρ hρ b he ψ t ρ hρ b hA hψ hρψ hψ hρψ s : _ →L[ℂ] _) :=
  LinearMap.rangeClosure_ext _ fun u ↦ by simp [hAg]

/-- **The representations on the Sobolev spaces commute with the inclusions** `H^s ⊆ H^r` for
`r ≤ s`. -/
theorem sectionChartSobolevInclusion_comp_sectionChartSobolevRepresentation {r s : ℝ} (h : r ≤ s)
    (g : G) :
    sectionChartSobolevInclusion he ψ t ρ hρ b h ∘L
        sectionChartSobolevRepresentation he ψ t ρ hρ b hψ hρψ σ hσ s g =
      sectionChartSobolevRepresentation he ψ t ρ hρ b hψ hρψ σ hσ r g ∘L
        sectionChartSobolevInclusion he ψ t ρ hρ b h :=
  LinearMap.rangeClosure_ext _ fun u ↦ by simp

/-- **The inclusions `H^s ⊆ H^r` are equivariant**, for `r ≤ s`: the applied form of
`TauCeti.sectionChartSobolevInclusion_comp_sectionChartSobolevRepresentation`. -/
theorem sectionChartSobolevInclusion_sectionChartSobolevRepresentation {r s : ℝ} (h : r ≤ s)
    (g : G) (x : sectionChartSobolevSpace he ψ t ρ hρ b s) :
    sectionChartSobolevInclusion he ψ t ρ hρ b h
        (sectionChartSobolevRepresentation he ψ t ρ hρ b hψ hρψ σ hσ s g x) =
      sectionChartSobolevRepresentation he ψ t ρ hρ b hψ hρψ σ hσ r g
        (sectionChartSobolevInclusion he ψ t ρ hρ b h x) :=
  DFunLike.congr_fun (sectionChartSobolevInclusion_comp_sectionChartSobolevRepresentation he ψ t ρ
    hρ b hψ hρψ σ hσ h g) x

/-- **The representation does not depend on the chart and frame data.** The isomorphism
`TauCeti.sectionChartSobolevSpaceCongr` between the Sobolev spaces `H^s(M; E)` of two choices of
chart and frame data for `E`, which is the identity on smooth sections, is an equivalence between
the representations of `G`. -/
def sectionChartSobolevRepresentationCongr {ι₂ κ₂ : Type*} [Fintype ι₂] [Fintype κ₂]
    {e₂ : ι₂ → OpenPartialHomeomorph M (CoordinateSpace n)}
    (he₂ : ∀ i, e₂ i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (ψ₂ : ∀ i, 𝓓(⟨(e₂ i).target, (e₂ i).open_target⟩, ℝ))
    (t₂ : ι₂ → Trivialization V (π V E)) [∀ i, MemTrivializationAtlas (t₂ i)]
    (ρ₂ : ι₂ → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (hρ₂ : ∀ i, tsupport (ρ₂ i) ⊆ (t₂ i).baseSet)
    (b₂ : Module.Basis κ₂ ℂ V) (hψ₂ : ∀ x, ∑ i, (e₂ i).cutoffPullback (he₂ i) (ψ₂ i) 1 x = 1)
    (hρψ₂ : ∀ i, ∀ y ∈ tsupport (ψ₂ i), ρ₂ i ((e₂ i).symm y) = 1) (s : ℝ) :
    (sectionChartSobolevRepresentation he ψ t ρ hρ b hψ hρψ σ hσ s).Equiv
      (sectionChartSobolevRepresentation he₂ ψ₂ t₂ ρ₂ hρ₂ b₂ hψ₂ hρψ₂ σ hσ s) :=
  .mk (sectionChartSobolevSpaceCongr he ψ t ρ hρ b he₂ ψ₂ t₂ ρ₂ hρ₂ b₂ hψ hρψ hψ₂ hρψ₂ s)
    fun g ↦ LinearMap.rangeClosure_ext _ fun u ↦ by simp

/-- The equivalence `TauCeti.sectionChartSobolevRepresentationCongr` is the change of chart
and frame data `TauCeti.sectionChartSobolevSpaceCongr`. -/
@[simp]
theorem toContinuousLinearEquiv_sectionChartSobolevRepresentationCongr {ι₂ κ₂ : Type*}
    [Fintype ι₂] [Fintype κ₂] {e₂ : ι₂ → OpenPartialHomeomorph M (CoordinateSpace n)}
    (he₂ : ∀ i, e₂ i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (ψ₂ : ∀ i, 𝓓(⟨(e₂ i).target, (e₂ i).open_target⟩, ℝ))
    (t₂ : ι₂ → Trivialization V (π V E)) [∀ i, MemTrivializationAtlas (t₂ i)]
    (ρ₂ : ι₂ → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (hρ₂ : ∀ i, tsupport (ρ₂ i) ⊆ (t₂ i).baseSet)
    (b₂ : Module.Basis κ₂ ℂ V) (hψ₂ : ∀ x, ∑ i, (e₂ i).cutoffPullback (he₂ i) (ψ₂ i) 1 x = 1)
    (hρψ₂ : ∀ i, ∀ y ∈ tsupport (ψ₂ i), ρ₂ i ((e₂ i).symm y) = 1) (s : ℝ) :
    (sectionChartSobolevRepresentationCongr he ψ t ρ hρ b hψ hρψ σ hσ he₂ ψ₂ t₂ ρ₂ hρ₂ b₂ hψ₂ hρψ₂
        s).toContinuousLinearEquiv =
      sectionChartSobolevSpaceCongr he ψ t ρ hρ b he₂ ψ₂ t₂ ρ₂ hρ₂ b₂ hψ hρψ hψ₂ hρψ₂ s :=
  (rfl)

/-- On smooth sections the equivalence `TauCeti.sectionChartSobolevRepresentationCongr` is
the identity. -/
@[simp]
theorem sectionChartSobolevRepresentationCongr_toSectionChartSobolevSpace {ι₂ κ₂ : Type*}
    [Fintype ι₂] [Fintype κ₂] {e₂ : ι₂ → OpenPartialHomeomorph M (CoordinateSpace n)}
    (he₂ : ∀ i, e₂ i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (ψ₂ : ∀ i, 𝓓(⟨(e₂ i).target, (e₂ i).open_target⟩, ℝ))
    (t₂ : ι₂ → Trivialization V (π V E)) [∀ i, MemTrivializationAtlas (t₂ i)]
    (ρ₂ : ι₂ → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (hρ₂ : ∀ i, tsupport (ρ₂ i) ⊆ (t₂ i).baseSet)
    (b₂ : Module.Basis κ₂ ℂ V) (hψ₂ : ∀ x, ∑ i, (e₂ i).cutoffPullback (he₂ i) (ψ₂ i) 1 x = 1)
    (hρψ₂ : ∀ i, ∀ y ∈ tsupport (ψ₂ i), ρ₂ i ((e₂ i).symm y) = 1) (s : ℝ)
    (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) :
    sectionChartSobolevRepresentationCongr he ψ t ρ hρ b hψ hρψ σ hσ he₂ ψ₂ t₂ ρ₂ hρ₂ b₂ hψ₂ hρψ₂ s
        (toSectionChartSobolevSpace he ψ t ρ hρ b s u) =
      toSectionChartSobolevSpace he₂ ψ₂ t₂ ρ₂ hρ₂ b₂ s u :=
  LinearMap.rangeClosureCongr_toRangeClosure _ _ u

/-- On smooth sections the inverse of the equivalence
`TauCeti.sectionChartSobolevRepresentationCongr` is the identity. -/
@[simp]
theorem sectionChartSobolevRepresentationCongr_symm_toSectionChartSobolevSpace {ι₂ κ₂ : Type*}
    [Fintype ι₂] [Fintype κ₂] {e₂ : ι₂ → OpenPartialHomeomorph M (CoordinateSpace n)}
    (he₂ : ∀ i, e₂ i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (ψ₂ : ∀ i, 𝓓(⟨(e₂ i).target, (e₂ i).open_target⟩, ℝ))
    (t₂ : ι₂ → Trivialization V (π V E)) [∀ i, MemTrivializationAtlas (t₂ i)]
    (ρ₂ : ι₂ → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (hρ₂ : ∀ i, tsupport (ρ₂ i) ⊆ (t₂ i).baseSet)
    (b₂ : Module.Basis κ₂ ℂ V) (hψ₂ : ∀ x, ∑ i, (e₂ i).cutoffPullback (he₂ i) (ψ₂ i) 1 x = 1)
    (hρψ₂ : ∀ i, ∀ y ∈ tsupport (ψ₂ i), ρ₂ i ((e₂ i).symm y) = 1) (s : ℝ)
    (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) :
    (sectionChartSobolevRepresentationCongr he ψ t ρ hρ b hψ hρψ σ hσ he₂ ψ₂ t₂ ρ₂ hρ₂ b₂ hψ₂ hρψ₂
        s).symm (toSectionChartSobolevSpace he₂ ψ₂ t₂ ρ₂ hρ₂ b₂ s u) =
      toSectionChartSobolevSpace he ψ t ρ hρ b s u :=
  LinearMap.rangeClosureCongr_symm_toRangeClosure _ _ u

/-! ### Equivariant operators -/

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, AddCommGroup (F x)]
  [∀ x, Module ℝ (F x)] [∀ x, Module ℂ (F x)] [∀ x, TopologicalSpace (F x)] [FiberBundle W F]
  [VectorBundle ℝ W F] [VectorBundle ℂ W F] [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)]
  {ι' κ' : Type*} [Fintype ι'] [Fintype κ']
  {e' : ι' → OpenPartialHomeomorph M (CoordinateSpace n)}
  (he' : ∀ j, e' j ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
  (φ : ∀ j, 𝓓(⟨(e' j).target, (e' j).open_target⟩, ℝ))
  (t' : ι' → Trivialization W (π W F)) [∀ j, MemTrivializationAtlas (t' j)]
  (χ : ι' → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (hχ : ∀ j, tsupport (χ j) ⊆ (t' j).baseSet)
  (b' : Module.Basis κ' ℂ W)
  (hφ : ∀ x, ∑ j, (e' j).cutoffPullback (he' j) (φ j) 1 x = 1)
  (hχφ : ∀ j, ∀ y ∈ tsupport (φ j), χ j ((e' j).symm y) = 1)
  (τ : Representation ℂ G Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯)
  {a' : G → (M ≃ₘ^∞⟮𝓘(ℝ, CoordinateSpace n), 𝓘(ℝ, CoordinateSpace n)⟯ M)}
  (hτ : ∀ g (f : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) v,
    τ g (f • v) = (a' g).compRightComplexAlgEquiv f • τ g v)

/-- **Equivariant operators extend to intertwiners.** If a classical pseudodifferential operator
`P : Γ(E) → Γ(F)` of order `m` satisfies `P (σ g u) = τ g (P u)` for every smooth section `u`, then
for `q ≤ s - m` its extension `H^s(M; E) → H^q(M; F)` intertwines the operators of `g`. -/
theorem sectionChartSobolevExtension_comp_sectionChartSobolevRepresentation {m : ℝ}
    {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) {g : G}
    (hPg : ∀ u, P (σ g u) = τ g (P u)) {s q : ℝ} (hq : q ≤ s - m) :
    sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' P s q ∘L
        sectionChartSobolevRepresentation he ψ t ρ hρ b hψ hρψ σ hσ s g =
      sectionChartSobolevRepresentation he' φ t' χ hχ b' hφ hχφ τ hτ q g ∘L
        sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' P s q :=
  LinearMap.rangeClosure_ext _ fun u ↦ by
    simp only [ContinuousLinearMap.comp_apply,
      sectionChartSobolevRepresentation_toSectionChartSobolevSpace,
      sectionChartSobolevExtension_toSectionChartSobolevSpace_of_mem hP hψ hρψ hq, hPg]

/-- **Equivariant pseudodifferential operators as intertwining maps.** Let
`P : Γ(E) → Γ(F)` be a classical pseudodifferential operator of order `m` which commutes with the
actions `σ` and `τ` of `G` on the smooth sections. For real `q ≤ s - m`, its extension
`H^s(M; E) → H^q(M; F)` intertwines the representations of `G` on the Sobolev spaces. -/
def sectionChartSobolevIntertwiningMap {m : ℝ}
    {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hPG : ∀ g u, P (σ g u) = τ g (P u)) {s q : ℝ} (hq : q ≤ s - m) :
    sectionChartSobolevRepresentation he ψ t ρ hρ b hψ hρψ σ hσ s →ⁱL
      sectionChartSobolevRepresentation he' φ t' χ hχ b' hφ hχφ τ hτ q :=
  Representation.rangeClosureIntertwiningMap _ _ P
    (exists_norm_sectionChartReading_apply_le hP hψ hρψ hq) hPG

/-- The operator underlying `TauCeti.sectionChartSobolevIntertwiningMap` is the extension
`TauCeti.sectionChartSobolevExtension` of `P`. -/
@[simp]
theorem toContinuousLinearMap_sectionChartSobolevIntertwiningMap {m : ℝ}
    {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hPG : ∀ g u, P (σ g u) = τ g (P u)) {s q : ℝ} (hq : q ≤ s - m) :
    (sectionChartSobolevIntertwiningMap he ψ t ρ hρ b hψ hρψ σ hσ he' φ t' χ hχ b' hφ hχφ τ hτ hP
        hPG hq).toContinuousLinearMap =
      sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' P s q :=
  Representation.toContinuousLinearMap_rangeClosureIntertwiningMap _ _ _ _ _

/-- The intertwining map `TauCeti.sectionChartSobolevIntertwiningMap` acts as the extension
`TauCeti.sectionChartSobolevExtension` of `P`. -/
@[simp]
theorem sectionChartSobolevIntertwiningMap_apply {m : ℝ}
    {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hPG : ∀ g u, P (σ g u) = τ g (P u)) {s q : ℝ} (hq : q ≤ s - m)
    (x : sectionChartSobolevSpace he ψ t ρ hρ b s) :
    sectionChartSobolevIntertwiningMap he ψ t ρ hρ b hψ hρψ σ hσ he' φ t' χ hχ b' hφ hχφ τ hτ hP hPG
        hq x =
      sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' P s q x :=
  DFunLike.congr_fun (toContinuousLinearMap_sectionChartSobolevIntertwiningMap he ψ t ρ hρ b hψ
    hρψ σ hσ he' φ t' χ hχ b' hφ hχφ τ hτ hP hPG hq) x

end Defs

/-! ### Conjugation of extensions -/

section Conjugation

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [T2Space M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℝ (E x)] [∀ x, Module ℂ (E x)] [∀ x, TopologicalSpace (E x)] [FiberBundle V E]
  [VectorBundle ℝ V E] [VectorBundle ℂ V E] [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, AddCommGroup (F x)]
  [∀ x, Module ℝ (F x)] [∀ x, Module ℂ (F x)] [∀ x, TopologicalSpace (F x)] [FiberBundle W F]
  [VectorBundle ℝ W F] [VectorBundle ℂ W F] [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)]
  {ι κ ι' κ' : Type*} [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ']
  {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
  {he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
  {ψ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)}
  {t : ι → Trivialization V (π V E)} [∀ i, MemTrivializationAtlas (t i)]
  {ρ : ι → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯} {hρ : ∀ i, tsupport (ρ i) ⊆ (t i).baseSet}
  {b : Module.Basis κ ℂ V}
  {e' : ι' → OpenPartialHomeomorph M (CoordinateSpace n)}
  {he' : ∀ j, e' j ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
  {φ : ∀ j, 𝓓(⟨(e' j).target, (e' j).open_target⟩, ℝ)}
  {t' : ι' → Trivialization W (π W F)} [∀ j, MemTrivializationAtlas (t' j)]
  {χ : ι' → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯} {hχ : ∀ j, tsupport (χ j) ⊆ (t' j).baseSet}
  {b' : Module.Basis κ' ℂ W}
  (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
  (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1)
  (hφ : ∀ x, ∑ j, (e' j).cutoffPullback (he' j) (φ j) 1 x = 1)
  (hχφ : ∀ j, ∀ y ∈ tsupport (φ j), χ j ((e' j).symm y) = 1)
  {G : Type*} [Group G]
  {σ : Representation ℂ G Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}
  {τ : Representation ℂ G Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
  {a a' : G → (M ≃ₘ^∞⟮𝓘(ℝ, CoordinateSpace n), 𝓘(ℝ, CoordinateSpace n)⟯ M)}
  (hσ : ∀ g (f : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) u,
    σ g (f • u) = (a g).compRightComplexAlgEquiv f • σ g u)
  (hτ : ∀ g (f : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) v,
    τ g (f • v) = (a' g).compRightComplexAlgEquiv f • τ g v)
  {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
  {m s q : ℝ}

/-- **The conjugate of an extension is the extension of the conjugate.** Let a group `G` act on the
smooth sections of `E` and `F` by representations `σ` and `τ` covering diffeomorphisms of `M`, and
let `P : Γ(E) → Γ(F)` be a classical pseudodifferential operator of order `m`. For `q ≤ s - m`, the
conjugate by `g` of the extension `H^s(M; E) → H^q(M; F)` of `P` is the extension of
`τ g ∘ P ∘ σ g⁻¹`. -/
theorem linHom_sectionChartSobolevExtension
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hq : q ≤ s - m) (g : G) :
    ContRepresentation.linHom (sectionChartSobolevRepresentation he ψ t ρ hρ b hψ hρψ σ hσ s)
        (sectionChartSobolevRepresentation he' φ t' χ hχ b' hφ hχφ τ hτ q) g
        (sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' P s q) =
      sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' (τ g ∘ₗ P ∘ₗ σ g⁻¹) s q :=
  (LinearMap.rangeClosureExtension_eq _ fun u ↦ by
    rw [ContRepresentation.linHom_apply_apply]
    simp only [sectionChartSobolevRepresentation_toSectionChartSobolevSpace,
      sectionChartSobolevExtension_toSectionChartSobolevSpace_of_mem hP hψ hρψ hq,
      LinearMap.comp_apply]).symm

end Conjugation

/-! ### Strong continuity and uniform boundedness -/

section StrongContinuity

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [T2Space M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℝ (E x)] [∀ x, Module ℂ (E x)] [∀ x, TopologicalSpace (E x)] [FiberBundle V E]
  [VectorBundle ℝ V E] [VectorBundle ℂ V E] [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  {ι κ : Type*} [Fintype ι] [Fintype κ]
  {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
  (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
  (ψ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ))
  (t : ι → Trivialization V (π V E)) [∀ i, MemTrivializationAtlas (t i)]
  (ρ : ι → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (hρ : ∀ i, tsupport (ρ i) ⊆ (t i).baseSet)
  (b : Module.Basis κ ℂ V)
  (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
  (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1)
  {G : Type*} [Group G] (σ : Representation ℂ G Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯)
  {a : G → (M ≃ₘ^∞⟮𝓘(ℝ, CoordinateSpace n), 𝓘(ℝ, CoordinateSpace n)⟯ M)}
  (hσ : ∀ g (f : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) u,
    σ g (f • u) = (a g).compRightComplexAlgEquiv f • σ g u)
  [TopologicalSpace G] [IsTopologicalGroup G]
  {EG HG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [TopologicalSpace HG]
  {IG : ModelWithCorners ℝ EG HG} [ChartedSpace HG G] [IsManifold IG ∞ G]
  (hσG : ∀ u, ContMDiff (IG.prod 𝓘(ℝ, CoordinateSpace n))
    (𝓘(ℝ, CoordinateSpace n).prod 𝓘(ℝ, V)) ∞ fun z : G × M ↦ TotalSpace.mk' V z.2 (σ z.1 u z.2))

include hσG

/-- **The representation on the Sobolev spaces is strongly continuous.** Let `G` be a locally
compact group with a manifold structure, for instance a Lie group. If the orbit
`(g, x) ↦ σ g u x` of every smooth section `u` is smooth jointly in `g` and `x`, then for every
real `s` and every `z` in `H^s(M; E)` the orbit `g ↦ σ g z` is continuous in `H^s(M; E)`. -/
theorem continuous_sectionChartSobolevRepresentation_apply [WeaklyLocallyCompactSpace G] (s : ℝ)
    (z : sectionChartSobolevSpace he ψ t ρ hρ b s) :
    Continuous fun g ↦ sectionChartSobolevRepresentation he ψ t ρ hρ b hψ hρψ σ hσ s g z :=
  Representation.continuous_rangeClosureRepresentation_apply _
    (fun u ↦ continuous_sectionChartReading_of_contMDiff (hσG u) s) z

include hψ hρψ hσ in
/-- **Uniform Sobolev bounds on compact sets of group elements.** Under the hypotheses of
`TauCeti.continuous_sectionChartSobolevRepresentation_apply`, for every compact `K ⊆ G` and real `s`
there is a constant `C` such that `‖σ g u‖_{H^s} ≤ C ‖u‖_{H^s}` for all `g ∈ K` and all smooth
sections `u` of `E`, in the Hilbert norm of chart readings. -/
theorem exists_forall_norm_sectionChartReading_apply_le_of_isCompact [WeaklyLocallyCompactSpace G]
    (s : ℝ) {K : Set G} (hK : IsCompact K) :
    ∃ C, ∀ g ∈ K, ∀ u, ‖sectionChartReading he ψ t ρ hρ b s (σ g u)‖ ≤
      C * ‖sectionChartReading he ψ t ρ hρ b s u‖ :=
  Representation.exists_forall_norm_apply_le_of_isCompact
    (fun g ↦ exists_norm_sectionChartReading_apply_le_of_map_smul (hσ g) hψ hρψ le_rfl)
    (fun u ↦ continuous_sectionChartReading_of_contMDiff (hσG u) s) hK

/-- **A compact group acts uniformly boundedly on the Sobolev spaces.** Let `G` be a compact
group with a manifold structure, for instance a compact Lie group, whose action on the smooth
sections of `E` is smooth jointly in `g` and the point. Then for every real `s` the operators by
which `G` acts on `H^s(M; E)` are bounded by one constant. -/
theorem exists_norm_sectionChartSobolevRepresentation_le [CompactSpace G] (s : ℝ) :
    ∃ C, ∀ g, ‖sectionChartSobolevRepresentation he ψ t ρ hρ b hψ hρψ σ hσ s g‖ ≤ C := by
  obtain ⟨C, hC⟩ := ContRepresentation.exists_norm_le_of_isCompact
    (continuous_sectionChartSobolevRepresentation_apply he ψ t ρ hρ b hψ hρψ σ hσ hσG s)
    isCompact_univ
  exact ⟨C, fun g ↦ hC g (Set.mem_univ g)⟩

end StrongContinuity

/-! ### Comparison with the unitary representation on `L²` -/

section L2

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [CompactSpace M]
  [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M] {μ : Measure M}
  [IsFiniteMeasure μ] (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℂ (E x)] [FiberBundle V E] [VectorBundle ℝ V E] [VectorBundle ℂ V E]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)] [ContinuousFiberNorm V E]
  {ι κ : Type*} [Fintype ι] [Fintype κ] {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
  (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
  (ψ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ))
  (t : ι → Trivialization V (π V E)) [∀ i, MemTrivializationAtlas (t i)]
  (ρ : ι → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (hρ : ∀ i, tsupport (ρ i) ⊆ (t i).baseSet)
  (b : Module.Basis κ ℂ V)
  (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
  (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1)
  {G : Type*} [Group G] [MulAction G M]
  (σ : Representation ℂ G Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯)
  {a : G → (M ≃ₘ^∞⟮𝓘(ℝ, CoordinateSpace n), 𝓘(ℝ, CoordinateSpace n)⟯ M)}
  (hσ : ∀ g (f : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) u,
    σ g (f • u) = (a g).compRightComplexAlgEquiv f • σ g u)
  (Φ : IsometricBundleAction ℂ V E G) (hμG : ∀ g : G, MeasurePreserving (g • ·) μ μ)

/-- **The embedding into `L²` is equivariant.** Let `G` act on `M`, preserving a finite measure `μ`
with a smooth positive density, and on `E` by fibrewise linear isometries `Φ`, and let
`(σ g u)(y) = Φ g y (u (g⁻¹ • y))` for smooth sections `u`. For `s ≥ 0`, the embedding
`H^s(M; E) ⊆ L²(E, μ)` intertwines the representation on `H^s(M; E)` with the unitary
representation on `L²(E, μ)`. -/
theorem sectionChartSobolevToLpSection_sectionChartSobolevRepresentation
    (hσΦ : ∀ g u y, σ g u y = Φ g y (u (g⁻¹ • y))) {s : ℝ} (hs : 0 ≤ s) (g : G)
    (x : sectionChartSobolevSpace he ψ t ρ hρ b s) :
    sectionChartSobolevToLpSection μ he ψ t ρ hρ b hμ hψ hρψ hs
        (sectionChartSobolevRepresentation he ψ t ρ hρ b hψ hρψ σ hσ s g x) =
      Φ.lpSectionRepresentation hμG 2 g
        (sectionChartSobolevToLpSection μ he ψ t ρ hρ b hμ hψ hρψ hs x) :=
  DFunLike.congr_fun (LinearMap.rangeClosure_ext _
    (f := sectionChartSobolevToLpSection μ he ψ t ρ hρ b hμ hψ hρψ hs ∘L
      sectionChartSobolevRepresentation he ψ t ρ hρ b hψ hρψ σ hσ s g)
    (g := Φ.lpSectionRepresentation hμG 2 g ∘L
      sectionChartSobolevToLpSection μ he ψ t ρ hρ b hμ hψ hρψ hs) fun u ↦ by
    simp [Φ.lpSectionRepresentation_apply_toLp hμG (hσΦ g u)]) x

end L2

end TauCeti
