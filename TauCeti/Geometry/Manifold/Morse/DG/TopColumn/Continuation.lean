/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.DG.Continuation
public import TauCeti.Geometry.Manifold.Morse.DG.TopColumn
public import TauCeti.Geometry.Manifold.Morse.Stable.Continuation.Rigid
import TauCeti.Algebra.MonoidAlgebra.Units

/-!
# The component at the maximum under continuation maps along a map

Let `f₀` and `f₁` be Morse functions on compact boundaryless manifolds `M` and `M'`, with
Morse–Smale adapted pseudo-gradients, let `φ : M → M'` be continuous, and let
`T` be a continuation chain system on the spaces `N(p, r)` of broken continuation trajectories
along `φ`. Its continuation map of DG Morse complexes
`TauCeti.IsAdaptedPseudoGradient.dgMorseComplexContinuationHom` compares the DG Morse complex of
`f₀`, whose trajectories are evaluated into `Y` through `θ ∘ φ`, with that of `f₁`, evaluated
through `θ`. For `M' = M` and `φ` the identity it is the comparison of two choices of Morse data on
`M`. When `T` is given by fundamental chains of the continuation spaces (not constructed here),
with `φ` smooth and transverse to the stable manifolds of `X₁` for a general `φ`, it models the
direct map `φ_*` of Barraud, Damian, Humilière and Oancea. This file computes how it acts on the
component at the maximum (`TauCeti.IsAdaptedPseudoGradient.dgMorseMaxComponent`), the Morse-side
counterpart of the shriek map `i_!` of the inclusion of a point. The two are related in
`TauCeti.Geometry.Manifold.Morse.DG.TopColumn.Umkehr`: when every other critical point of top index
has zero entry of the continuation cocycle into the point and the class of the entry from the
maximum is a unit, `i_! α` vanishes exactly when the component of `α` at the maximum does
(`TauCeti.IsAdaptedPseudoGradient.shiftMap_dgMorseComplexUmkehrHom_eq_zero_iff_of_forall_eq`).

Suppose that `M` and `M'` have the same dimension `n`, let `x₀` and `x₁` be critical points of
index `n` of `f₀` and of `f₁`, and suppose that no other
critical point of `f₀` of index `n` has a chain of `T` into `x₁`, as when `x₀` is the only one. The
continuation map multiplies the component at the maximum by an element of the group ring
`R[π₁(Y, y₀)]`, acting on the cohomology of the coefficients through `H₀(Ω_{y₀} Y; R)`
(`coe_dgMorseMaxComponent_homologyMap_dgMorseComplexContinuationHom`, in the namespace
`TauCeti.IsAdaptedPseudoGradient`). Writing `Φ` for the continuation map and `m₀`, `m₁` for the
components at the maximum of `f₀` and of `f₁`,

`m₁(Φ α) = (∑_u r_u [θ ∘ γ_u]) · m₀(α)`,

where `∑_u r_u [u]` is the `0`-chain of `T` on `N(x₀, x₁)` and `γ_u` is the Moore path of the
configuration `u`, from `φ x₀` to `x₁`. Only this entry contributes: there are no entries raising
the index, and the entries from the other critical points of index `n` vanish by hypothesis
(`TauCeti.IsAdaptedPseudoGradient.coe_dgMorseMaxComponent_homologyMap_continuationHom`, for any
continuation cocycle between Barraud–Cornea cocycles).

So whenever that element is a unit, the continuation map preserves the classes with nonzero
component at the maximum, and only those
(`dgMorseMaxComponent_homologyMap_dgMorseComplexContinuationHom_eq_zero_iff`). This is the case
the `0`-chain of `T` on `N(x₀, x₁)` is supported at a single configuration `u`, with a unit
coefficient, as for a fundamental chain of a point: the element is then a unit times the class of
a loop (`dgMorseMaxComponent_homologyMap_dgMorseComplexContinuationHom_eq_zero_iff_of_eq_single`).
If `φ` is Morse–Smale, `x₀` is the only critical point of `f₀` of index `n`, and `x₁` has exactly
one preimage under `φ`, as for the identity, then `N(x₀, x₁)` is a single point
(`IsMorseSmaleMap.exists_homeomorph_morseContinuationSpace_preimage_singleton`),
so a `0`-chain on it with unit coefficients is a unit multiple of that point
(`dgMorseMaxComponent_homologyMap_dgMorseComplexContinuationHom_eq_zero_iff_of_existsUnique`).
For a general `φ` the element need not be a unit: for fundamental chains its augmentation counts,
with signs, the configurations from `x₀` to `x₁`, which for a transverse `φ` is the degree of `φ`.
Modulo two this is `TauCeti.Geometry.Manifold.Morse.DG.TopColumn.Degree`.

If `M` has smaller dimension than `M'`, every critical point of `f₀` has index less than the index
`n'` of the maximum of `f₁`, and the continuation map kills the component at the maximum
(`dgMorseMaxComponent_homologyMap_dgMorseComplexContinuationHom_eq_zero_of_finrank_lt`). This is
the Morse-side counterpart of the fact that a class pushed forward from a manifold of smaller
dimension does not live over the fundamental class.

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `coe_dgMorseMaxComponent_homologyMap_dgMorseComplexContinuationHom`: the continuation map along
  `φ` multiplies the component at the maximum by the element of the group ring counting the
  configurations from `x₀` to `x₁` with the classes of their loops.
* `dgMorseMaxComponent_homologyMap_dgMorseComplexContinuationHom_eq_zero_iff`: when that element is
  a unit, the component at the maximum of the image vanishes exactly when that of the class does.
* `dgMorseMaxComponent_homologyMap_dgMorseComplexContinuationHom_eq_zero_iff_of_eq_single`: in
  particular when the `0`-chain from `x₀` to `x₁` is supported at a single configuration, with a
  unit coefficient.
* `dgMorseMaxComponent_homologyMap_dgMorseComplexContinuationHom_eq_zero_iff_of_existsUnique`: in
  particular along a Morse–Smale map, such as the identity, under which the maximum `x₁` has a
  single preimage, from a Morse function whose only critical point of top index is `x₀`, when the
  `0`-chain on `N(x₀, x₁)` has unit coefficients.
* `dgMorseMaxComponent_homologyMap_dgMorseComplexContinuationHom_eq_zero_of_finrank_lt`: from a
  manifold of smaller dimension the continuation map kills the component at the maximum.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §2.4 (Propositions 2.5 and 2.12).
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapter 6 (continuation and
  direct maps).
-/

public section

noncomputable section

open CategoryTheory Set HomologicalComplex Module
open scoped ContDiff Manifold

namespace TauCeti

namespace IsAdaptedPseudoGradient

universe u v

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {M' : Type u} [TopologicalSpace M'] [ChartedSpace E' M'] [IsManifold 𝓘(ℝ, E') ∞ M']
  [CompactSpace M'] [T2Space M']
  {f₀ : M → ℝ} {f₁ : M' → ℝ} {X₀ : (x : M) → TangentSpace 𝓘(ℝ, E) x}
  {X₁ : (x : M') → TangentSpace 𝓘(ℝ, E') x} {ι : Type*} [Countable ι]

variable (hX₀ : IsAdaptedPseudoGradient f₀ X₀) (φ : C(M, M')) (hX₁ : IsAdaptedPseudoGradient f₁ X₁)
  (h₀ : hX₀.IsMorseSmale) (h₁ : hX₁.IsMorseSmale) (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
  (hf₁ : IsMorse 𝓘(ℝ, E') f₁) {c₀ c₁ : ι → ℝ}
  (hc₀ : ∀ i (x : criticalPoints 𝓘(ℝ, E) f₀), c₀ i ≠ f₀ x)
  (hc₁ : ∀ i (x : criticalPoints 𝓘(ℝ, E') f₁), c₁ i ≠ f₁ x)
  (hdense₀ : ∀ x y : criticalPoints 𝓘(ℝ, E) f₀, Ioo (f₀ y) (f₀ x) ⊆ closure (range c₀))
  (hdense₁ : ∀ x y : criticalPoints 𝓘(ℝ, E') f₁, Ioo (f₁ y) (f₁ x) ⊆ closure (range c₁))

variable {Y : Type v} [TopologicalSpace Y] {θ : C(M', Y)} {y₀ : Y}
  (hθ₀ : ∀ x : criticalPoints 𝓘(ℝ, E) f₀, θ (φ x) = y₀)
  (hθ₁ : ∀ x : criticalPoints 𝓘(ℝ, E') f₁, θ x = y₀)

variable {R : Type v} [CommRing R] [Fintype (criticalPoints 𝓘(ℝ, E) f₀)]
  [Fintype (criticalPoints 𝓘(ℝ, E') f₁)]
  {S₀ : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ, E) f₀ ↦
    (manifoldMorseIndex 𝓘(ℝ, E) f₀ x : ℤ)) (hX₀.morseBrokenTrajectorySpaceComp hc₀) R}
  {S₁ : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ, E') f₁ ↦
    (manifoldMorseIndex 𝓘(ℝ, E') f₁ x : ℤ)) (hX₁.morseBrokenTrajectorySpaceComp hc₁) R}
  (T : ContinuationChainSystem
    (fun (x y : criticalPoints 𝓘(ℝ, E) f₀) (z : criticalPoints 𝓘(ℝ, E') f₁) ↦
      hX₀.morseContinuationSpaceSourceComp φ hX₁ hf₁ hc₀ x y z)
    (fun (x : criticalPoints 𝓘(ℝ, E) f₀) (y z : criticalPoints 𝓘(ℝ, E') f₁) ↦
      hX₀.morseContinuationSpaceTargetComp φ hX₁ hf₁ hc₁ x y z) S₀ S₁)
  (𝓕 : DGLocalSystem Y y₀ R) {x₀ : criticalPoints 𝓘(ℝ, E) f₀}
  {x₁ : criticalPoints 𝓘(ℝ, E') f₁} (hmax₀ : manifoldMorseIndex 𝓘(ℝ, E) f₀ x₀ = finrank ℝ E)
  (hmax₁ : manifoldMorseIndex 𝓘(ℝ, E') f₁ x₁ = finrank ℝ E')

/-- **The component at the maximum under the continuation map along `φ`.** If `M` and `M'` have
the same dimension `n` and no critical point of `f₀` of index `n` other than `x₀` has a chain of
`T` into the critical point `x₁` of `f₁` of index `n`, the continuation map along `φ` multiplies the
component at the maximum by `∑_u r_u [θ ∘ γ_u]`, read in `H₀(Ω_{y₀} Y; R) = R[π₁(Y, y₀)]`: the sum
over the points `u` of the `0`-chain `∑_u r_u [u]` of `T` on the continuation space `N(x₀, x₁)` of
the classes of their loops, weighted by the coefficients. -/
theorem coe_dgMorseMaxComponent_homologyMap_dgMorseComplexContinuationHom
    (hdim : finrank ℝ E = finrank ℝ E')
    (hT : ∀ x : criticalPoints 𝓘(ℝ, E) f₀, manifoldMorseIndex 𝓘(ℝ, E) f₀ x = finrank ℝ E →
      x ≠ x₀ → T.chain x x₁ = 0)
    {k : ℤ} (α : (hX₀.dgMorseComplex (θ := θ.comp φ) hf₀ hdense₀ hθ₀ hc₀ S₀ 𝓕).homology k) :
    (hX₁.dgMorseMaxComponent hf₁ hdense₁ hθ₁ hc₁ S₁ 𝓕 hmax₁ k
        ((homologyMap (hX₀.dgMorseComplexContinuationHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀
          hdense₁ hθ₀ hθ₁ T 𝓕) k).hom α) : 𝓕.isDGRightModule.Cohomology) =
      (𝓕.isDGRightModule.cohomologyAction (groupAlgebraToLoopChainCohomology Y y₀ R
        ((NormalizedCubicalChain.zeroEquiv _ R (T.chain x₀ x₁ 0)).sum fun u r ↦
          MonoidAlgebra.single (MooreLoopSpace.fundamentalGroupHom y₀
            (hX₀.morseContinuationEvaluation φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθ₁
              x₀ x₁ u)) r))).unop
        (hX₀.dgMorseMaxComponent (θ := θ.comp φ) hf₀ hdense₀ hθ₀ hc₀ S₀ 𝓕 hmax₀ k α) := by
  -- The other critical points of index `n` have no entry into `x₁`.
  refine (coe_dgMorseMaxComponent_homologyMap_continuationHom hX₀ (θ := θ.comp φ) hf₀ hdense₀ hθ₀
    hc₀ S₀ 𝓕 hmax₀ hmax₁ hdim
    (hX₀.morseContinuationCocycle φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθ₁ (θ.comp φ)
      (fun _ ↦ rfl) T)
    (fun x hx hne ↦ by rw [morseContinuationCocycle_ν, hT x hx hne, map_zero])
    (dgMorseComplexContinuationHom_def ..) α).trans ?_
  -- The entry from `x₀` is the push-forward of a `0`-chain, whose class counts loops.
  rw [ContinuationCocycle.indexClassicalClass_def, quotientMk_eq_groupAlgebraToLoopChainCohomology
      ((hX₀.morseContinuationCocycle φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθ₁
        (θ.comp φ) (fun _ ↦ rfl) T).ν_mem_zero_of_eq (x := x₀) (y := x₁)
          (by rw [hmax₀, hmax₁, hdim])),
    morseContinuationCocycle_ν, loopChainToGroupAlgebra_cubicalChainSumMap]

/-- **Classes with nonzero component at the maximum under the continuation map along `φ`.** Under
the hypotheses of
`TauCeti.IsAdaptedPseudoGradient.coe_dgMorseMaxComponent_homologyMap_dgMorseComplexContinuationHom`,
if the element `∑_u r_u [θ ∘ γ_u]` of the group ring counting the configurations from `x₀` to `x₁`
is a unit, the continuation map along `φ` sends a class to one with zero component at the maximum
exactly when the class has zero component at the maximum. -/
theorem dgMorseMaxComponent_homologyMap_dgMorseComplexContinuationHom_eq_zero_iff
    (hdim : finrank ℝ E = finrank ℝ E')
    (hT : ∀ x : criticalPoints 𝓘(ℝ, E) f₀, manifoldMorseIndex 𝓘(ℝ, E) f₀ x = finrank ℝ E →
      x ≠ x₀ → T.chain x x₁ = 0)
    (hu : IsUnit ((NormalizedCubicalChain.zeroEquiv _ R (T.chain x₀ x₁ 0)).sum fun u r ↦
      MonoidAlgebra.single (MooreLoopSpace.fundamentalGroupHom y₀
        (hX₀.morseContinuationEvaluation φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθ₁
          x₀ x₁ u)) r))
    {k : ℤ} (α : (hX₀.dgMorseComplex (θ := θ.comp φ) hf₀ hdense₀ hθ₀ hc₀ S₀ 𝓕).homology k) :
    hX₁.dgMorseMaxComponent hf₁ hdense₁ hθ₁ hc₁ S₁ 𝓕 hmax₁ k
        ((homologyMap (hX₀.dgMorseComplexContinuationHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀
          hdense₁ hθ₀ hθ₁ T 𝓕) k).hom α) = 0 ↔
      hX₀.dgMorseMaxComponent (θ := θ.comp φ) hf₀ hdense₀ hθ₀ hc₀ S₀ 𝓕 hmax₀ k α = 0 := by
  -- A unit of the group ring acts injectively on the cohomology of `𝓕`.
  rw [← Submodule.coe_eq_zero,
    coe_dgMorseMaxComponent_homologyMap_dgMorseComplexContinuationHom hX₀ φ hX₁ h₀ h₁ hf₀ hf₁ hc₀
      hc₁ hdense₀ hdense₁ hθ₀ hθ₁ T 𝓕 hmax₀ hmax₁ hdim hT,
    map_eq_zero_iff _ (𝓕.isDGRightModule.injective_cohomologyAction_of_isUnit (hu.map _)),
    Submodule.coe_eq_zero]

/-- **A single configuration between the maxima.** Under the hypotheses of
`TauCeti.IsAdaptedPseudoGradient.coe_dgMorseMaxComponent_homologyMap_dgMorseComplexContinuationHom`,
suppose that the `0`-chain of `T` on the continuation space `N(x₀, x₁)` is `r [u]`, supported at a
single point `u` with a unit coefficient `r`, as for a fundamental chain of a point (for instance
when `N(x₀, x₁)` is the single point `u`). Then the continuation map along
`φ` sends a class to one with zero component at the maximum exactly when the class has zero
component at the maximum: it multiplies the component by that coefficient times the class of the
loop of `u`. -/
theorem dgMorseMaxComponent_homologyMap_dgMorseComplexContinuationHom_eq_zero_iff_of_eq_single
    (hdim : finrank ℝ E = finrank ℝ E')
    (hT : ∀ x : criticalPoints 𝓘(ℝ, E) f₀, manifoldMorseIndex 𝓘(ℝ, E) f₀ x = finrank ℝ E →
      x ≠ x₀ → T.chain x x₁ = 0)
    {u : hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ x₀ x₁} {r : R}
    (hu : NormalizedCubicalChain.zeroEquiv _ R (T.chain x₀ x₁ 0) = Finsupp.single u r)
    (hr : IsUnit r)
    {k : ℤ} (α : (hX₀.dgMorseComplex (θ := θ.comp φ) hf₀ hdense₀ hθ₀ hc₀ S₀ 𝓕).homology k) :
    hX₁.dgMorseMaxComponent hf₁ hdense₁ hθ₁ hc₁ S₁ 𝓕 hmax₁ k
        ((homologyMap (hX₀.dgMorseComplexContinuationHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀
          hdense₁ hθ₀ hθ₁ T 𝓕) k).hom α) = 0 ↔
      hX₀.dgMorseMaxComponent (θ := θ.comp φ) hf₀ hdense₀ hθ₀ hc₀ S₀ 𝓕 hmax₀ k α = 0 := by
  refine hX₀.dgMorseMaxComponent_homologyMap_dgMorseComplexContinuationHom_eq_zero_iff φ hX₁ h₀ h₁
    hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθ₁ T 𝓕 hmax₀ hmax₁ hdim hT ?_ α
  -- The `0`-chain is supported at `u`, so the sum is the monomial of the loop of `u`.
  rw [hu, Finsupp.sum_single_index (by exact MonoidAlgebra.single_zero _)]
  have h := (MonoidAlgebra.unitsSingle (hr.unit, toUnits (MooreLoopSpace.fundamentalGroupHom y₀
    (hX₀.morseContinuationEvaluation φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθ₁ x₀ x₁
      u)))).isUnit
  rwa [MonoidAlgebra.coe_unitsSingle, val_toUnits_apply, IsUnit.unit_spec] at h

/-- **A single preimage of the maximum.** Under the hypotheses of
`TauCeti.IsAdaptedPseudoGradient.coe_dgMorseMaxComponent_homologyMap_dgMorseComplexContinuationHom`,
suppose that `φ` is Morse–Smale for `(X₀, X₁)`, that `x₀` is the only critical point of `f₀` of
index `n`, and that exactly one point of `M` is sent to `x₁` by `φ`, as for the identity of `M`.
Then the continuation space `N(x₀, x₁)` is a single point
(`IsMorseSmaleMap.exists_homeomorph_morseContinuationSpace_preimage_singleton`).
If the `0`-chain of `T` on `N(x₀, x₁)` has a unit coefficient at each point, as a fundamental chain
of a finite set of points does, the continuation map along `φ` sends a class to one with zero
component at the maximum exactly when the class has zero component at the maximum. -/
theorem dgMorseMaxComponent_homologyMap_dgMorseComplexContinuationHom_eq_zero_iff_of_existsUnique
    (h : IsMorseSmaleMap hX₀ hX₁ φ) (hdim : finrank ℝ E = finrank ℝ E')
    (hx₀ : ∀ x : criticalPoints 𝓘(ℝ, E) f₀, manifoldMorseIndex 𝓘(ℝ, E) f₀ x = finrank ℝ E →
      x = x₀)
    (hφ : ∃! y, φ y = x₁)
    (hT : ∀ u, IsUnit (NormalizedCubicalChain.zeroEquiv _ R (T.chain x₀ x₁ 0) u))
    {k : ℤ} (α : (hX₀.dgMorseComplex (θ := θ.comp φ) hf₀ hdense₀ hθ₀ hc₀ S₀ 𝓕).homology k) :
    hX₁.dgMorseMaxComponent hf₁ hdense₁ hθ₁ hc₁ S₁ 𝓕 hmax₁ k
        ((homologyMap (hX₀.dgMorseComplexContinuationHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀
          hdense₁ hθ₀ hθ₁ T 𝓕) k).hom α) = 0 ↔
      hX₀.dgMorseMaxComponent (θ := θ.comp φ) hf₀ hdense₀ hθ₀ hc₀ S₀ 𝓕 hmax₀ k α = 0 := by
  -- The continuation space between the maxima is a copy of the single point of the fibre.
  obtain ⟨Φ, -⟩ := h.exists_homeomorph_morseContinuationSpace_preimage_singleton (c₀ := c₀)
    (c₁ := c₁) h₀ h₁ hf₀ hdim (fun a ha hind ↦ congrArg Subtype.val (hx₀ ⟨a, ha⟩ hind)) hmax₁
  obtain ⟨y, hy, hyu⟩ := hφ
  have hsub : Subsingleton (hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ x₀ x₁) :=
    ⟨fun v w ↦ Φ.injective (Subtype.ext ((hyu _ (Φ v).property).trans
      (hyu _ (Φ w).property).symm))⟩
  set u := Φ.symm ⟨y, hy⟩
  refine hX₀.dgMorseMaxComponent_homologyMap_dgMorseComplexContinuationHom_eq_zero_iff_of_eq_single
    φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθ₁ T 𝓕 hmax₀ hmax₁ hdim
    (fun x hx hne ↦ absurd (hx₀ x hx) hne) (u := u) ?_ (hT u) α
  -- A `0`-chain on a single point is the multiple of that point by its coefficient.
  ext v
  rw [Subsingleton.elim v u, Finsupp.single_eq_same]

/-- **From a manifold of smaller dimension the component at the maximum vanishes.** If `M` has
smaller dimension than `M'`, every critical point of `f₀` has index less than that of the critical
point `x₁` of `f₁` of maximal index, and the continuation map along `φ` sends every class to one
with zero component at `x₁`. -/
theorem dgMorseMaxComponent_homologyMap_dgMorseComplexContinuationHom_eq_zero_of_finrank_lt
    (hdim : finrank ℝ E < finrank ℝ E') {k : ℤ}
    (α : (hX₀.dgMorseComplex (θ := θ.comp φ) hf₀ hdense₀ hθ₀ hc₀ S₀ 𝓕).homology k) :
    hX₁.dgMorseMaxComponent hf₁ hdense₁ hθ₁ hc₁ S₁ 𝓕 hmax₁ k
        ((homologyMap (hX₀.dgMorseComplexContinuationHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀
          hdense₁ hθ₀ hθ₁ T 𝓕) k).hom α) = 0 := by
  -- Read both cocycles with the top index `(n' - 1) + 1` of `M'`; `f₀` has no generator there.
  have hq₀ (x : criticalPoints 𝓘(ℝ, E) f₀) :
      (manifoldMorseIndex 𝓘(ℝ, E) f₀ x : ℤ) ≤ (finrank ℝ E' : ℤ) - 1 + 1 :=
    (natCast_manifoldMorseIndex_le_finrank_sub_one_add_one (f := f₀) (x : M)).trans
      (by simp only [sub_add_cancel, Nat.cast_le, hdim.le])
  have hempty : IsEmpty {x : criticalPoints 𝓘(ℝ, E) f₀ //
      (manifoldMorseIndex 𝓘(ℝ, E) f₀ x : ℤ) = (finrank ℝ E' : ℤ) - 1 + 1} := by
    refine ⟨fun x ↦ ?_⟩
    have h := natCast_manifoldMorseIndex_le_finrank_sub_one_add_one (E := E) (f := f₀)
      (x.val : M)
    rw [x.property, sub_add_cancel, sub_add_cancel, Nat.cast_le] at h
    exact hdim.not_ge h
  apply Subtype.ext
  rw [coe_dgMorseMaxComponent, dgMorseComplexContinuationHom_def]
  refine (congrArg Subtype.val
    (TwistingCocycle.topComponentCohomology_homologyMap_continuationHom 𝓕.differential _
      𝓕.isDGRightModule hq₀ _
      (fun _ _ hxy ↦ ContinuationCocycle.ν_eq_zero_of_lt_of_nonpos _
        (fun _ ↦ cubicalChainGrading_eq_bot _ R) hxy) _ α)).trans ?_
  rw [ContinuationCocycle.indexCohomologyHom_apply, Finset.univ_eq_empty, Finset.sum_empty,
    ZeroMemClass.coe_zero, ZeroMemClass.coe_zero]

end IsAdaptedPseudoGradient

end TauCeti
