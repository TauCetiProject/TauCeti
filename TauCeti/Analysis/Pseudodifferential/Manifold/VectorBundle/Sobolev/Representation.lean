/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Sobolev.Diffeomorph
public import TauCeti.RepresentationTheory.Continuous.StronglyContinuous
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
intertwiners (`TauCeti.sectionChartSobolevExtension_comp_sectionChartSobolevRepresentation`).

**Strong continuity.** Let `G` be a locally compact group with a manifold structure, for instance a
Lie group, and let `(g, x) ↦ σ g u x` be smooth for every smooth section `u`. The representation on
`H^s(M; E)` is then strongly continuous
(`TauCeti.continuous_sectionChartSobolevRepresentation_apply`). The orbit of a smooth section is a
smooth family of sections, hence continuous in `H^s(M; E)`
(`TauCeti.continuous_toSectionChartSobolevSpace_of_contMDiff`), and by Baire's theorem the
continuity of the orbits of a dense set of vectors bounds the operators uniformly on compact subsets
of `G` (`ContRepresentation.exists_norm_apply_le_of_isCompact_of_dense`). In particular, for a
compact group they are uniformly bounded
(`TauCeti.exists_norm_sectionChartSobolevRepresentation_le`). This does not follow from the bounds
on the single operators `σ g`, whose constants have no evident dependence on `g`. The norm of
`H^s(M; E)` depends on charts and need not be invariant, so the representation need not be
unitary.

## Main definitions

* `TauCeti.sectionChartSobolevRepresentation`: the representation of `G` on `H^s(M; E)`.

## Main results

* `TauCeti.sectionChartSobolevRepresentation_toSectionChartSobolevSpace`: on smooth sections it is
  the given action.
* `TauCeti.continuous_sectionChartSobolevRepresentation_apply`: it is strongly continuous.
* `TauCeti.exists_norm_sectionChartSobolevRepresentation_le`: for a compact group its operators are
  uniformly bounded.
* `TauCeti.sectionChartSobolevExtension_comp_sectionChartSobolevRepresentation`: equivariant
  classical operators extend to intertwiners.

## References

* M. F. Atiyah, I. M. Singer, *The index of elliptic operators: I*, Ann. of Math. 87 (1968),
  484–530, §5, pp. 516–517 (the action of a compact group on the Sobolev spaces of an equivariant
  bundle).
-/

public section

noncomputable section

open Bundle
open scoped ContDiff Manifold Distributions

namespace TauCeti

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

include hψ hρψ hσ in
/-- The extension of `σ g` to `H^s(M; E)` agrees with `σ g` on smooth sections. -/
private theorem sectionChartSobolevExtension_apply_toSectionChartSobolevSpace (s : ℝ) (g : G)
    (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) :
    sectionChartSobolevExtension he ψ t ρ hρ b he ψ t ρ hρ b (σ g) s s
        (toSectionChartSobolevSpace he ψ t ρ hρ b s u) =
      toSectionChartSobolevSpace he ψ t ρ hρ b s (σ g u) :=
  LinearMap.rangeClosureExtension_toRangeClosure
    (exists_norm_sectionChartReading_apply_le_of_map_smul (hσ g) hψ hρψ le_rfl) u

/-- **The representation on the Sobolev spaces of a vector bundle.** Let a group `G` act on the
smooth sections of `E` by a representation `σ` covering diffeomorphisms `a g` of `M`:
`σ g (f u) = (f ∘ a g) σ g u` for smooth functions `f`. For chart and frame data of `E` whose
cutoffs add up to `1` (so that `M` is compact), and every real `s`, the operators `σ g` extend by
continuity to a representation of `G` on `H^s(M; E)`. -/
def sectionChartSobolevRepresentation (s : ℝ) :
    ContRepresentation ℂ G (sectionChartSobolevSpace he ψ t ρ hρ b s) :=
  .ofMonoidHom
    { toFun g := sectionChartSobolevExtension he ψ t ρ hρ b he ψ t ρ hρ b (σ g) s s
      map_one' := LinearMap.rangeClosure_ext _ fun u ↦ by
        rw [sectionChartSobolevExtension_apply_toSectionChartSobolevSpace he ψ t ρ hρ b hψ hρψ σ
          hσ, map_one, one_apply_eq_self, one_apply_eq_self]
      map_mul' g h := LinearMap.rangeClosure_ext _ fun u ↦ by
        have h' := sectionChartSobolevExtension_apply_toSectionChartSobolevSpace he ψ t ρ hρ b
          hψ hρψ σ hσ s
        rw [mul_apply_eq_comp, h', h', h', map_mul, mul_apply_eq_comp] }

/-- The operators of the representation on `H^s(M; E)` are the continuous extensions of the
operators `σ g`. -/
theorem sectionChartSobolevRepresentation_apply (s : ℝ) (g : G) :
    sectionChartSobolevRepresentation he ψ t ρ hρ b hψ hρψ σ hσ s g =
      sectionChartSobolevExtension he ψ t ρ hρ b he ψ t ρ hρ b (σ g) s s :=
  (rfl)

/-- On smooth sections the representation on `H^s(M; E)` is the given action `σ`. -/
@[simp]
theorem sectionChartSobolevRepresentation_toSectionChartSobolevSpace (s : ℝ) (g : G)
    (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) :
    sectionChartSobolevRepresentation he ψ t ρ hρ b hψ hρψ σ hσ s g
        (toSectionChartSobolevSpace he ψ t ρ hρ b s u) =
      toSectionChartSobolevSpace he ψ t ρ hρ b s (σ g u) :=
  sectionChartSobolevExtension_apply_toSectionChartSobolevSpace he ψ t ρ hρ b hψ hρψ σ hσ s g u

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

/-! ### Strong continuity and uniform boundedness -/

section StrongContinuity

variable [TopologicalSpace G] [IsTopologicalGroup G]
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
    Continuous fun g ↦ sectionChartSobolevRepresentation he ψ t ρ hρ b hψ hρψ σ hσ s g z := by
  refine ContRepresentation.continuous_apply_of_dense
    (denseRange_toSectionChartSobolevSpace he ψ t ρ hρ b s) ?_ z
  rintro _ ⟨u, rfl⟩
  simpa using continuous_toSectionChartSobolevSpace_of_contMDiff he ψ t ρ hρ b (hσG u) s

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

end TauCeti
