/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Sobolev.Diffeomorph
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.L2
public import TauCeti.MeasureTheory.Function.LpSection.Action
public import TauCeti.RepresentationTheory.Continuous.RangeClosure
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Completion.Family

/-!
# The representation of a group on the Sobolev spaces of an equivariant bundle

Let `E` be a smooth complex vector bundle over a compact manifold `M` modelled on `ℝⁿ`, and let a
group `G` act linearly on the smooth sections of `E` by maps covering diffeomorphisms of `M`: for
every `g` there is a diffeomorphism `Φ` of `M` with `σ g (f u) = (f ∘ Φ) σ g u` for the smooth
functions `f` on `M`. This is the situation of an action of `G` on `M` which lifts to `E` by
fibrewise linear maps, where `(σ g u)(y) = g • u (g⁻¹ • y)`. No invariant metric on `E` or measure
on `M` is assumed.

For every real `s` the action extends to a representation of `G` by bounded operators on the
Sobolev space `H^s(M; E)` (`Representation.sectionChartSobolevRepresentation`).

* **Strong continuity.** If the group is a manifold and `(g, y) ↦ (σ g u)(y)` is smooth for every
  smooth section `u`, as for a smooth action of a Lie group, the representation on `H^s(M; E)` is
  strongly continuous for every real `s`
  (`Representation.continuous_sectionChartSobolevRepresentation_apply`), and the operators `σ g`
  are bounded in the norm of `H^s(M; E)` uniformly for `g` in a compact set
  (`Representation.exists_forall_norm_sectionChartReading_apply_le_of_isCompact`).
* **Intertwining maps.** The inclusions `H^s ⊆ H^r` are equivariant
  (`Representation.sectionChartSobolevInclusion_sectionChartSobolevRepresentation`), and an
  equivariant classical pseudodifferential operator of order `m` extends to intertwining maps
  `H^s(M; E) → H^q(M; F)` for `q ≤ s - m`
  (`Representation.sectionChartSobolevIntertwiningMap`).
* **Comparisons.** Other chart and frame data give an equivalent representation
  (`Representation.sectionChartSobolevRepresentationCongr`). For `s ≥ 0` and an action by fibrewise
  isometries preserving a measure `μ`, the embedding `H^s(M; E) ⊆ L²(E, μ)` is equivariant for the
  unitary representation on `L²(E, μ)`
  (`Representation.sectionChartSobolevToLpSection_sectionChartSobolevRepresentation`). In
  particular, if moreover the action is smooth, the unitary representation on `L²(E, μ)` is
  strongly continuous (`Representation.continuous_lpSectionRepresentation_apply_of_contMDiff`).

## Main definitions

* `Representation.sectionChartSobolevRepresentation`: the representation of `G` on `H^s(M; E)`.
* `Representation.sectionChartSobolevIntertwiningMap`: an equivariant classical pseudodifferential
  operator as an intertwining map `H^s(M; E) → H^q(M; F)`.
* `Representation.sectionChartSobolevRepresentationCongr`: the equivalence between the
  representations for two choices of chart and frame data.

## References

* M. F. Atiyah, I. M. Singer, *The index of elliptic operators: I*, Ann. of Math. **87** (1968),
  §§5 and 6 (the action of a compact group on the Sobolev spaces of an equivariant bundle).
-/

public section

noncomputable section

open Bundle TauCeti OpenPartialHomeomorph MeasureTheory
open scoped ContDiff Manifold Distributions ContRepresentation

namespace Representation

section Defs

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] {G : Type*} [Monoid G]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℝ (E x)] [∀ x, Module ℂ (E x)] [∀ x, TopologicalSpace (E x)] [FiberBundle V E]
  [VectorBundle ℝ V E] [VectorBundle ℂ V E] [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  {ι κ : Type*} [Fintype ι] [Fintype κ] {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
  (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
  (ψ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ))
  (t : ι → Trivialization V (π V E)) [∀ i, MemTrivializationAtlas (t i)]
  (ρ : ι → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (hρ : ∀ i, tsupport (ρ i) ⊆ (t i).baseSet)
  (b : Module.Basis κ ℂ V)
  (σ : Representation ℂ G Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯)
  (hσ : ∀ g, ∃ Φ : M ≃ₘ^∞⟮𝓘(ℝ, CoordinateSpace n), 𝓘(ℝ, CoordinateSpace n)⟯ M,
    ∀ (f : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) u,
      σ g (f • u) = Φ.compRightComplexAlgEquiv f • σ g u)
  (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
  (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1)

include hσ hψ hρψ in
/-- **The operators of the action are bounded on the Sobolev scale.** For every `g` there is a
constant `C` with `‖σ g u‖_{H^s} ≤ C ‖u‖_{H^s}` for the smooth sections `u` of `E`, in the Hilbert
norm of chart readings. -/
theorem exists_norm_sectionChartReading_apply_le (s : ℝ) (g : G) :
    ∃ C, ∀ u, ‖sectionChartReading he ψ t ρ hρ b s (σ g u)‖ ≤
      C * ‖sectionChartReading he ψ t ρ hρ b s u‖ :=
  have ⟨_, hΦ⟩ := hσ g
  exists_norm_sectionChartReading_apply_le_of_map_smul (A := σ g) hΦ hψ hρψ le_rfl

/-- **The representation of a group on the Sobolev spaces of an equivariant bundle.** Let `G` act
on the smooth sections of `E` by linear maps `σ g` covering diffeomorphisms of the compact manifold
`M`. For every real `s`, the continuous extensions of the `σ g` form a representation of `G` on
`H^s(M; E)`. -/
def sectionChartSobolevRepresentation (s : ℝ) :
    ContRepresentation ℂ G (sectionChartSobolevSpace he ψ t ρ hρ b s) :=
  σ.rangeClosureRepresentation (sectionChartReading he ψ t ρ hρ b s)
    (σ.exists_norm_sectionChartReading_apply_le he ψ t ρ hρ b hσ hψ hρψ s)

/-- On smooth sections the representation on `H^s(M; E)` is the given action. -/
@[simp]
theorem sectionChartSobolevRepresentation_toSectionChartSobolevSpace (s : ℝ) (g : G)
    (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) :
    σ.sectionChartSobolevRepresentation he ψ t ρ hρ b hσ hψ hρψ s g
        (toSectionChartSobolevSpace he ψ t ρ hρ b s u) =
      toSectionChartSobolevSpace he ψ t ρ hρ b s (σ g u) :=
  σ.rangeClosureRepresentation_toRangeClosure _ _ g u

/-- An element `g` acting on the smooth sections by a linear equivalence `A` acts on `H^s(M; E)` by
the isomorphism `LinearEquiv.sectionChartSobolevEquiv` extending `A`. -/
theorem sectionChartSobolevRepresentation_eq_sectionChartSobolevEquiv {g : G}
    {A : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ ≃ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}
    {Φ : M ≃ₘ^∞⟮𝓘(ℝ, CoordinateSpace n), 𝓘(ℝ, CoordinateSpace n)⟯ M}
    (hA : ∀ (f : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) u,
      A (f • u) = Φ.compRightComplexAlgEquiv f • A u) (hAg : ∀ u, A u = σ g u) (s : ℝ) :
    σ.sectionChartSobolevRepresentation he ψ t ρ hρ b hσ hψ hρψ s g =
      A.sectionChartSobolevEquiv he ψ t ρ hρ b he ψ t ρ hρ b hA hψ hρψ hψ hρψ s :=
  LinearMap.rangeClosure_ext _ fun u ↦ by simp [hAg]

/-- **The inclusions `H^s ⊆ H^r` are equivariant**, for `r ≤ s`. -/
theorem sectionChartSobolevInclusion_sectionChartSobolevRepresentation {r s : ℝ} (h : r ≤ s)
    (g : G) (x : sectionChartSobolevSpace he ψ t ρ hρ b s) :
    sectionChartSobolevInclusion he ψ t ρ hρ b h
        (σ.sectionChartSobolevRepresentation he ψ t ρ hρ b hσ hψ hρψ s g x) =
      σ.sectionChartSobolevRepresentation he ψ t ρ hρ b hσ hψ hρψ r g
        (sectionChartSobolevInclusion he ψ t ρ hρ b h x) :=
  DFunLike.congr_fun (LinearMap.rangeClosure_ext _
    (f := sectionChartSobolevInclusion he ψ t ρ hρ b h ∘L
      σ.sectionChartSobolevRepresentation he ψ t ρ hρ b hσ hψ hρψ s g)
    (g := σ.sectionChartSobolevRepresentation he ψ t ρ hρ b hσ hψ hρψ r g ∘L
      sectionChartSobolevInclusion he ψ t ρ hρ b h) fun u ↦ by simp) x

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
    (σ.sectionChartSobolevRepresentation he ψ t ρ hρ b hσ hψ hρψ s).Equiv
      (σ.sectionChartSobolevRepresentation he₂ ψ₂ t₂ ρ₂ hρ₂ b₂ hσ hψ₂ hρψ₂ s) :=
  .mk (sectionChartSobolevSpaceCongr he ψ t ρ hρ b he₂ ψ₂ t₂ ρ₂ hρ₂ b₂ hψ hρψ hψ₂ hρψ₂ s)
    fun g ↦ LinearMap.rangeClosure_ext _ fun u ↦ by simp

/-- The equivalence `Representation.sectionChartSobolevRepresentationCongr` is the change of chart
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
    (σ.sectionChartSobolevRepresentationCongr he ψ t ρ hρ b hσ hψ hρψ he₂ ψ₂ t₂ ρ₂ hρ₂ b₂ hψ₂ hρψ₂
        s).toContinuousLinearEquiv =
      sectionChartSobolevSpaceCongr he ψ t ρ hρ b he₂ ψ₂ t₂ ρ₂ hρ₂ b₂ hψ hρψ hψ₂ hρψ₂ s :=
  (rfl)

/-- On smooth sections the equivalence `Representation.sectionChartSobolevRepresentationCongr` is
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
    σ.sectionChartSobolevRepresentationCongr he ψ t ρ hρ b hσ hψ hρψ he₂ ψ₂ t₂ ρ₂ hρ₂ b₂ hψ₂ hρψ₂ s
        (toSectionChartSobolevSpace he ψ t ρ hρ b s u) =
      toSectionChartSobolevSpace he₂ ψ₂ t₂ ρ₂ hρ₂ b₂ s u :=
  LinearMap.rangeClosureCongr_toRangeClosure _ _ u

/-- On smooth sections the inverse of the equivalence
`Representation.sectionChartSobolevRepresentationCongr` is the identity. -/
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
    (σ.sectionChartSobolevRepresentationCongr he ψ t ρ hρ b hσ hψ hρψ he₂ ψ₂ t₂ ρ₂ hρ₂ b₂ hψ₂ hρψ₂
        s).symm (toSectionChartSobolevSpace he₂ ψ₂ t₂ ρ₂ hρ₂ b₂ s u) =
      toSectionChartSobolevSpace he ψ t ρ hρ b s u :=
  LinearMap.rangeClosureCongr_symm_toRangeClosure _ _ u

/-! ### Equivariant pseudodifferential operators -/

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, AddCommGroup (F x)]
  [∀ x, Module ℝ (F x)] [∀ x, Module ℂ (F x)] [∀ x, TopologicalSpace (F x)] [FiberBundle W F]
  [VectorBundle ℝ W F] [VectorBundle ℂ W F] [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)]
  {ι' κ' : Type*} [Fintype ι'] [Fintype κ'] {e' : ι' → OpenPartialHomeomorph M (CoordinateSpace n)}
  (he' : ∀ j, e' j ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
  (φ : ∀ j, 𝓓(⟨(e' j).target, (e' j).open_target⟩, ℝ))
  (t' : ι' → Trivialization W (π W F)) [∀ j, MemTrivializationAtlas (t' j)]
  (χ : ι' → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (hχ : ∀ j, tsupport (χ j) ⊆ (t' j).baseSet)
  (b' : Module.Basis κ' ℂ W)
  {σ} {τ : Representation ℂ G Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
  (hτ : ∀ g, ∃ Φ : M ≃ₘ^∞⟮𝓘(ℝ, CoordinateSpace n), 𝓘(ℝ, CoordinateSpace n)⟯ M,
    ∀ (f : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) u,
      τ g (f • u) = Φ.compRightComplexAlgEquiv f • τ g u)
  (hφ : ∀ x, ∑ j, (e' j).cutoffPullback (he' j) (φ j) 1 x = 1)
  (hχφ : ∀ j, ∀ y ∈ tsupport (φ j), χ j ((e' j).symm y) = 1)
  {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯} {m : ℝ}

/-- **Equivariant pseudodifferential operators as intertwining maps.** Let
`P : Γ(E) → Γ(F)` be a classical pseudodifferential operator of order `m` which commutes with the
actions `σ` and `τ` of `G` on the smooth sections. For real `q ≤ s - m`, its extension
`H^s(M; E) → H^q(M; F)` intertwines the representations of `G` on the Sobolev spaces. -/
def sectionChartSobolevIntertwiningMap (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hPG : ∀ g u, P (σ g u) = τ g (P u)) {s q : ℝ} (hq : q ≤ s - m) :
    σ.sectionChartSobolevRepresentation he ψ t ρ hρ b hσ hψ hρψ s →ⁱL
      τ.sectionChartSobolevRepresentation he' φ t' χ hχ b' hτ hφ hχφ q :=
  rangeClosureIntertwiningMap _ _ P
    (TauCeti.exists_norm_sectionChartReading_apply_le hP hψ hρψ hq) hPG

/-- The operator underlying `Representation.sectionChartSobolevIntertwiningMap` is the extension
`TauCeti.sectionChartSobolevExtension` of `P`. -/
@[simp]
theorem toContinuousLinearMap_sectionChartSobolevIntertwiningMap
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hPG : ∀ g u, P (σ g u) = τ g (P u)) {s q : ℝ} (hq : q ≤ s - m) :
    (sectionChartSobolevIntertwiningMap he ψ t ρ hρ b hσ hψ hρψ he' φ t' χ hχ b' hτ hφ hχφ hP hPG
        hq).toContinuousLinearMap =
      sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' P s q :=
  toContinuousLinearMap_rangeClosureIntertwiningMap _ _ _ _ _

/-- The intertwining map `Representation.sectionChartSobolevIntertwiningMap` acts as the extension
`TauCeti.sectionChartSobolevExtension` of `P`. -/
@[simp]
theorem sectionChartSobolevIntertwiningMap_apply
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hPG : ∀ g u, P (σ g u) = τ g (P u)) {s q : ℝ} (hq : q ≤ s - m)
    (x : sectionChartSobolevSpace he ψ t ρ hρ b s) :
    sectionChartSobolevIntertwiningMap he ψ t ρ hρ b hσ hψ hρψ he' φ t' χ hχ b' hτ hφ hχφ hP hPG hq
        x =
      sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' P s q x :=
  DFunLike.congr_fun (toContinuousLinearMap_sectionChartSobolevIntertwiningMap he ψ t ρ hρ b hσ hψ
    hρψ he' φ t' χ hχ b' hτ hφ hχφ hP hPG hq) x

end Defs

/-! ### Strong continuity -/

section StrongContinuity

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  {EG HG G : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [TopologicalSpace HG]
  {J : ModelWithCorners ℝ EG HG} [TopologicalSpace G] [ChartedSpace HG G] [IsManifold J ∞ G]
  [Group G] [IsTopologicalGroup G] [WeaklyLocallyCompactSpace G] [BaireSpace G]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℝ (E x)] [∀ x, Module ℂ (E x)] [∀ x, TopologicalSpace (E x)] [FiberBundle V E]
  [VectorBundle ℝ V E] [VectorBundle ℂ V E] [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  {ι κ : Type*} [Fintype ι] [Fintype κ] {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
  (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
  (ψ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ))
  (t : ι → Trivialization V (π V E)) [∀ i, MemTrivializationAtlas (t i)]
  (ρ : ι → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (hρ : ∀ i, tsupport (ρ i) ⊆ (t i).baseSet)
  (b : Module.Basis κ ℂ V)
  {σ : Representation ℂ G Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}
  (hσ : ∀ g, ∃ Φ : M ≃ₘ^∞⟮𝓘(ℝ, CoordinateSpace n), 𝓘(ℝ, CoordinateSpace n)⟯ M,
    ∀ (f : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) u,
      σ g (f • u) = Φ.compRightComplexAlgEquiv f • σ g u)
  (hσs : ∀ u, ContMDiff (J.prod 𝓘(ℝ, CoordinateSpace n)) (𝓘(ℝ, CoordinateSpace n).prod 𝓘(ℝ, V)) ∞
    fun z : G × M ↦ TotalSpace.mk' V z.2 (σ z.1 u z.2))
  (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
  (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1)

include hσs in
/-- **Strong continuity on the Sobolev spaces.** Let a locally compact group `G`, which is also a
manifold, act on the smooth sections of `E` by linear maps covering diffeomorphisms, such that
`(g, y) ↦ (σ g u)(y)` is smooth for every smooth section `u`; for instance `G` can be a Lie group
acting smoothly on `E`. For every real `s`, the representation of `G` on `H^s(M; E)` is strongly
continuous. -/
theorem continuous_sectionChartSobolevRepresentation_apply (s : ℝ)
    (x : sectionChartSobolevSpace he ψ t ρ hρ b s) :
    Continuous fun g ↦ σ.sectionChartSobolevRepresentation he ψ t ρ hρ b hσ hψ hρψ s g x :=
  continuous_rangeClosureRepresentation_apply _
    (fun u ↦ continuous_sectionChartReading_of_contMDiff (hσs u) s) x

include hσ hσs hψ hρψ in
/-- **Uniform Sobolev bounds on compact sets of group elements.** Under the hypotheses of
`Representation.continuous_sectionChartSobolevRepresentation_apply`, for every compact `K ⊆ G` and
real `s` there is a constant `C` such that `‖σ g u‖_{H^s} ≤ C ‖u‖_{H^s}` for all `g ∈ K` and all
smooth sections `u` of `E`. -/
theorem exists_forall_norm_sectionChartReading_apply_le_of_isCompact (s : ℝ) {K : Set G}
    (hK : IsCompact K) :
    ∃ C, ∀ g ∈ K, ∀ u, ‖sectionChartReading he ψ t ρ hρ b s (σ g u)‖ ≤
      C * ‖sectionChartReading he ψ t ρ hρ b s u‖ :=
  exists_forall_norm_apply_le_of_isCompact
    (σ.exists_norm_sectionChartReading_apply_le he ψ t ρ hρ b hσ hψ hρψ s)
    (fun u ↦ continuous_sectionChartReading_of_contMDiff (hσs u) s) hK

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
  (b : Module.Basis κ ℂ V) {G : Type*} [Group G] [MulAction G M]
  {σ : Representation ℂ G Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}
  (hσ : ∀ g, ∃ Φ : M ≃ₘ^∞⟮𝓘(ℝ, CoordinateSpace n), 𝓘(ℝ, CoordinateSpace n)⟯ M,
    ∀ (f : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) u,
      σ g (f • u) = Φ.compRightComplexAlgEquiv f • σ g u)
  (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
  (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1)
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
        (σ.sectionChartSobolevRepresentation he ψ t ρ hρ b hσ hψ hρψ s g x) =
      Φ.lpSectionRepresentation hμG 2 g
        (sectionChartSobolevToLpSection μ he ψ t ρ hρ b hμ hψ hρψ hs x) :=
  DFunLike.congr_fun (LinearMap.rangeClosure_ext _
    (f := sectionChartSobolevToLpSection μ he ψ t ρ hρ b hμ hψ hρψ hs ∘L
      σ.sectionChartSobolevRepresentation he ψ t ρ hρ b hσ hψ hρψ s g)
    (g := Φ.lpSectionRepresentation hμG 2 g ∘L
      sectionChartSobolevToLpSection μ he ψ t ρ hρ b hμ hψ hρψ hs) fun u ↦ by
    simp [Φ.lpSectionRepresentation_apply_toLp hμG (hσΦ g u)]) x

include hμ hσ in
/-- **Strong continuity on `L²`.** Let a locally compact group `G`, which is also a manifold, act
on `M`, preserving a finite measure `μ` with a smooth positive density, and on `E` by fibrewise
linear isometries `Φ`, and let `(σ g u)(y) = Φ g y (u (g⁻¹ • y))` for smooth sections `u`, where
`(g, y) ↦ (σ g u)(y)` is smooth. Then the unitary representation of `G` on `L²(E, μ)` is strongly
continuous. -/
theorem continuous_lpSectionRepresentation_apply_of_contMDiff {EG HG : Type*}
    [NormedAddCommGroup EG] [NormedSpace ℝ EG] [TopologicalSpace HG]
    {J : ModelWithCorners ℝ EG HG} [TopologicalSpace G] [ChartedSpace HG G] [IsManifold J ∞ G]
    [IsTopologicalGroup G] [WeaklyLocallyCompactSpace G] [BaireSpace G]
    (hσs : ∀ u, ContMDiff (J.prod 𝓘(ℝ, CoordinateSpace n))
      (𝓘(ℝ, CoordinateSpace n).prod 𝓘(ℝ, V)) ∞ fun z : G × M ↦ TotalSpace.mk' V z.2 (σ z.1 u z.2))
    (hσΦ : ∀ g u y, σ g u y = Φ g y (u (g⁻¹ • y))) (f : LpSection ℂ V E 2 μ) :
    Continuous fun g ↦ Φ.lpSectionRepresentation hμG 2 g f := by
  -- Go through `H⁰(M; E) ≃ L²(E, μ)`, for any chart and frame data.
  obtain ⟨N, c, ψ, ρ, hψ, hρ, hρψ⟩ :=
    exists_sum_cutoffPullback_eq_one_and_baseSet_cutoff (EM := CoordinateSpace n) (M := M)
      (F := V) (V := E)
  have he (i : Fin N) := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, CoordinateSpace n))
    (n := ∞) (c i)
  let t (i : Fin N) := trivializationAt V E (c i)
  let b := Module.finBasis ℂ V
  set Z := sectionChartSobolevSpaceZeroEquivLpSection μ he ψ t ρ hρ b hμ hψ hρψ
  obtain ⟨x, rfl⟩ := Z.surjective f
  have h (g : G) : Φ.lpSectionRepresentation hμG 2 g (Z x) =
      Z (σ.sectionChartSobolevRepresentation he ψ t ρ hρ b hσ hψ hρψ 0 g x) := by
    simpa [Z] using (sectionChartSobolevToLpSection_sectionChartSobolevRepresentation hμ he ψ t ρ
      hρ b hσ hψ hρψ Φ hμG hσΦ le_rfl g x).symm
  simp only [h]
  exact Z.continuous.comp
    (continuous_sectionChartSobolevRepresentation_apply he ψ t ρ hρ b hσ hσs hψ hρψ 0 x)

end L2

end Representation
