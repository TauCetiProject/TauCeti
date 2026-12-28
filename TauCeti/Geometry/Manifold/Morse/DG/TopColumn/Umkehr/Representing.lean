/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.DG.Continuation.Augmentation
public import TauCeti.Geometry.Manifold.Morse.DG.TopColumn.Umkehr
import TauCeti.Algebra.HopfAlgebra.Antipode
import TauCeti.Geometry.Manifold.Morse.DG.Cochain.Augmentation

/-!
# The Umkehr map of a Morse–Smale map on the component at the maximum

Let `φ : M → M'` be a continuous map between compact boundaryless manifolds of dimensions `n` and
`n'`, carrying Morse functions `f₀` and `f₁` with Morse–Smale adapted pseudo-gradients, and let `T`
be a continuation chain system on the continuation spaces `N(p, r)` along `φ`. The declarations
named below without a namespace are in `TauCeti.IsAdaptedPseudoGradient`. The DG Morse Umkehr map
`φ_! : H_*(M'; 𝓕) → H_{* + n - n'}(M; g^* 𝓕)` (`dgMorseComplexUmkehrHom`) multiplies the
component at the maximum by the class in `H₀(Ω_{y₀} Y; R)` of an entry `νᵀ z_max x_max` of the
cochain continuation cocycle, as soon as the other minima of `f₁` have no entry into the minimum
`x_max` of `f₀` (`coe_dgMorseMaxComponent_shiftMap_dgMorseComplexUmkehrHom`). This file computes
that entry from `T`, and so removes both hypotheses when `T` represents fundamental classes of the
continuation spaces.

The entry `νᵀ r p` is, up to a sign, the reversal of the entry `ν p r` of the continuation cocycle
of the direct map (`morseDirectCocycle`), the composite of the continuation cocycle of a homotopy
of collapse maps with the continuation cocycle along `φ`. From a critical point `p` of index `0` of
`f₀`, no trajectory of `f₀` leaves, so only the diagonal entry of the first factor contributes, the
point chain of a loop:

`ν p r = [track of the homotopy at p] · T(p, r)`, with `T(p, r)` read in the Moore loops

(`morseDirectCocycle_ν_of_manifoldMorseIndex_eq_zero`). So the entry vanishes with the chain
`T(p, r)`, and it is a unit of the group ring `R[π₁(Y, y₀)]` when `T(p, r)` is a unit multiple
`c [u]` of a single configuration `u`
(`isUnit_loopChainToGroupAlgebra_morseDirectCocycle_ν_of_eq_single`). Reversal acts on the group
ring as the antipode, which keeps units, so the class of `νᵀ r p` is then a unit, and the Umkehr
map preserves exactly the classes with nonzero component at the maximum
(`dgMorseMaxComponent_shiftMap_dgMorseComplexUmkehrHom_eq_zero_iff_of_eq_single`).

Both conditions hold for a Morse–Smale map `φ` and a continuation chain system representing
fundamental classes of the continuation spaces, over any commutative ring. The continuation space
from the minimum `p` of `f₀` to `r` is a single point when `φ p` lies in the stable manifold of `r`,
which happens for exactly one critical point `r`, a minimum of `f₁`, and is empty otherwise; a
fundamental chain of a point is a unit multiple of it. So, for this minimum `r` of `f₁`, the
component at `p` of `φ_! α` vanishes exactly when the component of `α` at `r` does
(`IsMorseSmaleMap.dgMorseMaxComponent_shiftMap_dgMorseComplexUmkehrHom_eq_zero_iff`).

When the loops act on the coefficients through their augmentation, or on the target of a morphism
from the coefficients, the class of the entry acts there by its augmentation, so over any ring the
Umkehr map multiplies the component at the maximum, read through the morphism, by the sign of the
two Poincaré dualities times that augmentation
(`cohomologyMap_coe_dgMorseMaxComponent_shiftMap_dgMorseComplexUmkehrHom`). Along a single
configuration with a unit coefficient the augmentation is a unit of `R`
(`isUnit_loopChainAugmentation_morseDirectCochainCocycle_ν_of_eq_single`). Over a ring whose only
unit is `1`, such as `ZMod 2`, both this unit and the sign of the two Poincaré dualities are `1`,
and the Umkehr map keeps the component at the maximum, read through the morphism (in the
namespace `IsMorseSmaleMap`,
`cohomologyMap_coe_dgMorseMaxComponent_shiftMap_dgMorseComplexUmkehrHom_eq_of_subsingleton_units`).

When `p` is the only critical point of `f₀`, as for the inclusion `i : {b} → M'` of a point,
`φ_!` is the shriek map `i_!`, and the component at `p` detects every class. Then `i_! α` vanishes
exactly when the component of `α` at the minimum of `f₁` whose basin of attraction contains `b`
vanishes (`IsMorseSmaleMap.shiftMap_dgMorseComplexUmkehrHom_eq_zero_iff`). This is the
characterization by Barraud, Damian, Humilière and Oancea of the classes living over the
fundamental class of `M'` (Proposition 2.5), on the DG Morse complex. Over rings whose only unit
is `1`, such as `ZMod 2`, continuation chain systems representing fundamental classes along the
inclusion of a point exist
(`IsMorseSmaleMap.exists_continuationChainSystem_isRepresenting_of_subsingleton`), and the
constant map at almost every point is Morse–Smale (`isNullSet_setOf_not_isMorseSmaleMap_const`).

When the loops act on `𝓕` through their augmentation, as on the chains on the fibre of a trivial
fibration, the class of the entry `νᵀ z_max x_max` acts on the cohomology of `𝓕` through its
augmentation. The augmentation of an entry `νᵀ z x` is that of the `0`-chain of `T` from `x` to
`z` (`loopChainAugmentation_morseDirectCochainCocycle_ν`), so the class of the entry between the
minima multiplies the cohomology of `𝓕` by the augmentation `c` of the chain of `T`
(`cohomologyAction_indexClassicalClass_morseDirectCochainCocycle_ν_quotientMk_of_op_smul_eq`).

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `isUnit_indexClassicalClass_morseDirectCochainCocycle_ν_of_eq_single`: the class of the entry
  of the cochain continuation cocycle between the minima is a unit when the chain of `T` is a unit
  multiple of a single configuration.
* `isUnit_loopChainAugmentation_morseDirectCochainCocycle_ν_of_eq_single`: so is the augmentation of
  that entry.
* `cohomologyAction_indexClassicalClass_morseDirectCochainCocycle_ν_quotientMk_of_op_smul_eq`: on
  coefficients acted on through the augmentation, the class of the entry between the minima acts
  as multiplication by the augmentation of the chain of `T`.
* `dgMorseMaxComponent_shiftMap_dgMorseComplexUmkehrHom_eq_zero_iff_of_eq_single`: the Umkehr map
  then preserves exactly the classes with nonzero component at the maximum.
* `cohomologyMap_coe_dgMorseMaxComponent_shiftMap_dgMorseComplexUmkehrHom`: for coefficients mapped
  to a system on which the loops act through their augmentation, and when the other minima of `f₁`
  have no entry into `x_max`, the Umkehr map multiplies the component at the maximum, read through
  the morphism, by the sign of the two Poincaré dualities times the augmentation of the entry.
* `IsMorseSmaleMap.dgMorseMaxComponent_shiftMap_dgMorseComplexUmkehrHom_eq_zero_iff`: the same for a
  Morse–Smale map and a continuation chain system representing fundamental classes.
* `IsMorseSmaleMap.exists_chain_eq_single_and_chain_eq_zero`: from a minimum of `f₀`, a chain system
  representing fundamental classes is a unit multiple of a single configuration to one minimum of
  `f₁` and vanishes to every other critical point.
* `IsMorseSmaleMap.shiftMap_dgMorseComplexUmkehrHom_eq_zero_iff`: for the inclusion of a point, the
  shriek map vanishes on a class exactly when its component at the maximum does.
* `IsMorseSmaleMap.bijective_shiftMap_dgMorseComplexUmkehrHom_iff`: it is bijective in a degree
  exactly when the component at the maximum is.
* `cohomologyMap_coe_dgMorseMaxComponent_shiftMap_dgMorseComplexUmkehrHom_eq_of_subsingleton_units`
  (in the namespace `IsMorseSmaleMap`): over a ring whose only unit is `1` and for coefficients
  mapped to a system on which the loops act through their augmentation, the Umkehr map keeps the
  component at the maximum, read through the morphism.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §2.4 (Definition 2.3 and
  Proposition 2.5).
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapters 6, 9 and 10.
-/

public section

noncomputable section

open CategoryTheory Limits Set HomologicalComplex Module
open scoped ContDiff Manifold

namespace TauCeti

namespace IsAdaptedPseudoGradient

universe u v

/-! ### The entry between the minima along a single configuration -/

section Entry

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

variable {Y₀ : Type*} [TopologicalSpace Y₀] {θ₀ : C(M, Y₀)} {x₀ : Y₀}
  (hθ₀ : ∀ x : criticalPoints 𝓘(ℝ, E) f₀, θ₀ x = x₀)
  {Y : Type v} [TopologicalSpace Y] {θ : C(M', Y)} {y₀ : Y}
  (hθφ : ∀ x : criticalPoints 𝓘(ℝ, E) f₀, θ (φ x) = y₀)
  (hθ : ∀ x : criticalPoints 𝓘(ℝ, E') f₁, θ x = y₀)
  (g : C(Y₀, Y)) (hg : g x₀ = y₀) (H : (g.comp θ₀).Homotopy (θ.comp φ))

variable {R : Type v} [CommRing R] [Fintype (criticalPoints 𝓘(ℝ, E) f₀)]
  [Fintype (criticalPoints 𝓘(ℝ, E') f₁)] [DecidableEq (criticalPoints 𝓘(ℝ, E) f₀)]
  {S₀ : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ, E) f₀ ↦
    (manifoldMorseIndex 𝓘(ℝ, E) f₀ x : ℤ)) (hX₀.morseBrokenTrajectorySpaceComp hc₀) R}
  {S₁ : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ, E') f₁ ↦
    (manifoldMorseIndex 𝓘(ℝ, E') f₁ x : ℤ)) (hX₁.morseBrokenTrajectorySpaceComp hc₁) R}
  (Tm : S₀.MarkedHomotopy
    (hX₀.length_morseLevelPath_comp_inclusion_morseBrokenTrajectorySpaceComp hf₀ hdense₀ hc₀))
  (T : ContinuationChainSystem
    (fun (x y : criticalPoints 𝓘(ℝ, E) f₀) (z : criticalPoints 𝓘(ℝ, E') f₁) ↦
      hX₀.morseContinuationSpaceSourceComp φ hX₁ hf₁ hc₀ x y z)
    (fun (x : criticalPoints 𝓘(ℝ, E) f₀) (y z : criticalPoints 𝓘(ℝ, E') f₁) ↦
      hX₀.morseContinuationSpaceTargetComp φ hX₁ hf₁ hc₁ x y z) S₀ S₁)

variable [Fintype (criticalPoints 𝓘(ℝ, E) (-f₀))] [Fintype (criticalPoints 𝓘(ℝ, E') (-f₁))]
  (𝓕 : DGLocalSystem Y y₀ R)
  {xmax : criticalPoints 𝓘(ℝ, E) (-f₀)}
  (hxmax : manifoldMorseIndex 𝓘(ℝ, E) (-f₀) xmax = finrank ℝ E)
  {zmax : criticalPoints 𝓘(ℝ, E') (-f₁)}
  (hzmax : manifoldMorseIndex 𝓘(ℝ, E') (-f₁) zmax = finrank ℝ E')

omit [Fintype (criticalPoints 𝓘(ℝ, E) (-f₀))] [Fintype (criticalPoints 𝓘(ℝ, E') (-f₁))] in
include hxmax in
/-- The image in the group ring `R[π₁(Y, y₀)]` of the entry `νᵀ z_max x_max` of the cochain
continuation cocycle between the minima is a unit along a single configuration with a unit
coefficient. -/
private theorem isUnit_loopChainToGroupAlgebra_morseDirectCochainCocycle_ν_of_eq_single
    {u : hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ (Set.equivOfEq criticalPoints_neg xmax)
      (Set.equivOfEq criticalPoints_neg zmax)} {c : R}
    (hu : NormalizedCubicalChain.zeroEquiv _ R (T.chain (Set.equivOfEq criticalPoints_neg xmax)
      (Set.equivOfEq criticalPoints_neg zmax) 0) = Finsupp.single u c)
    (hc : IsUnit c) :
    IsUnit (loopChainToGroupAlgebra Y y₀ R ((hX₀.morseDirectCochainCocycle φ hX₁ h₀ h₁ hf₀ hf₁
      hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm T).ν (Set.equivOfEq criticalPoints_neg zmax)
        (Set.equivOfEq criticalPoints_neg xmax))) := by
  -- Reversal acts on the group ring as the antipode, which keeps units.
  rw [morseDirectCochainCocycle_ν, map_zsmul_unit, loopChainToGroupAlgebra_unop_loopChainReversal,
    Units.smul_def, zsmul_eq_mul]
  exact ((Units.isUnit _).map (Int.castRingHom _)).mul
    (HopfAlgebra.isUnit_antipode_iff_of_isCocomm.2
      (isUnit_loopChainToGroupAlgebra_morseDirectCocycle_ν_of_eq_single hX₀ φ hX₁ h₀ h₁ hf₀ hf₁ hc₀
        hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm T
        (hf₀.manifoldMorseIndex_equivOfEq_eq_zero_of_neg_eq_finrank hxmax) hu hc))

omit [Fintype (criticalPoints 𝓘(ℝ, E) (-f₀))] [Fintype (criticalPoints 𝓘(ℝ, E') (-f₁))] in
include hxmax hzmax in
/-- **The entry of the cochain continuation cocycle between the minima is a unit along a single
configuration.** Let `x_max` be a critical point of `-f₀` of top index, a minimum of `f₀`, and
`z_max` one of `-f₁`, a minimum of `f₁`. If the `0`-chain of `T` on the continuation space from
`x_max` to `z_max` is `c [u]`, supported at a single configuration `u` with a unit coefficient `c`,
then the class in `H₀(Ω_{y₀} Y; R)` of the entry `νᵀ z_max x_max` of the cochain continuation
cocycle (`morseDirectCochainCocycle`) is a unit. This is the hypothesis on that class in
`dgMorseMaxComponent_shiftMap_dgMorseComplexUmkehrHom_eq_zero_iff`. -/
theorem isUnit_indexClassicalClass_morseDirectCochainCocycle_ν_of_eq_single
    {u : hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ (Set.equivOfEq criticalPoints_neg xmax)
      (Set.equivOfEq criticalPoints_neg zmax)} {c : R}
    (hu : NormalizedCubicalChain.zeroEquiv _ R (T.chain (Set.equivOfEq criticalPoints_neg xmax)
      (Set.equivOfEq criticalPoints_neg zmax) 0) = Finsupp.single u c)
    (hc : IsUnit c) :
    IsUnit (ContinuationCocycle.indexClassicalClass
          (loopChain_isDGAlgebra Y y₀ R)
          (fun _ _ hxy ↦ (hX₀.morseDirectCochainCocycle φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀
            hdense₁ hθ₀ hθφ hθ g hg H Tm T).ν_eq_zero_of_lt_of_nonpos
              (fun _ ↦ cubicalChainGrading_eq_bot _ R) hxy)
          (x := Set.equivOfEq criticalPoints_neg zmax) (y := Set.equivOfEq criticalPoints_neg xmax)
          (congrArg (fun n : ℕ ↦ -(n : ℤ))
            ((hf₁.manifoldMorseIndex_equivOfEq_eq_zero_of_neg_eq_finrank hzmax).trans
              (hf₀.manifoldMorseIndex_equivOfEq_eq_zero_of_neg_eq_finrank hxmax).symm))) := by
  -- The class of an entry of degree zero is the class of its image in the group ring.
  rw [ContinuationCocycle.indexClassicalClass_def, quotientMk_eq_groupAlgebraToLoopChainCohomology
    ((hX₀.morseDirectCochainCocycle φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm
      T).ν_mem_zero_of_eq (congrArg (fun n : ℕ ↦ -(n : ℤ))
        ((hf₁.manifoldMorseIndex_equivOfEq_eq_zero_of_neg_eq_finrank hzmax).trans
          (hf₀.manifoldMorseIndex_equivOfEq_eq_zero_of_neg_eq_finrank hxmax).symm)))]
  exact (isUnit_loopChainToGroupAlgebra_morseDirectCochainCocycle_ν_of_eq_single hX₀ φ hX₁ h₀ h₁
    hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm T hxmax hu hc).map _

omit [Fintype (criticalPoints 𝓘(ℝ, E) (-f₀))] [Fintype (criticalPoints 𝓘(ℝ, E') (-f₁))] in
include hxmax in
/-- **The augmentation of the entry between the minima is a unit along a single configuration.**
Under the hypotheses of `isUnit_indexClassicalClass_morseDirectCochainCocycle_ν_of_eq_single`, the
augmentation of the entry `νᵀ z_max x_max` of the cochain continuation cocycle is a unit of `R`. It
is the factor by which the Umkehr map multiplies the component at the maximum when the loops act
on the coefficients through their augmentation. -/
theorem isUnit_loopChainAugmentation_morseDirectCochainCocycle_ν_of_eq_single
    {u : hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ (Set.equivOfEq criticalPoints_neg xmax)
      (Set.equivOfEq criticalPoints_neg zmax)} {c : R}
    (hu : NormalizedCubicalChain.zeroEquiv _ R (T.chain (Set.equivOfEq criticalPoints_neg xmax)
      (Set.equivOfEq criticalPoints_neg zmax) 0) = Finsupp.single u c)
    (hc : IsUnit c) :
    IsUnit (loopChainAugmentation Y y₀ R ((hX₀.morseDirectCochainCocycle φ hX₁ h₀ h₁ hf₀ hf₁ hc₀
      hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm T).ν (Set.equivOfEq criticalPoints_neg zmax)
        (Set.equivOfEq criticalPoints_neg xmax))) := by
  rw [← augmentation_loopChainToGroupAlgebra]
  exact (isUnit_loopChainToGroupAlgebra_morseDirectCochainCocycle_ν_of_eq_single hX₀ φ hX₁ h₀ h₁
    hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm T hxmax hu hc).map _

include hxmax hzmax in
/-- **The Umkehr map on the component at the maximum, along a single configuration.** Let `x_max`
be a critical point of `-f₀` of top index, a minimum of `f₀`, and `z_max` one of `-f₁`, a minimum of
`f₁`. Suppose that the chain of `T` from `x_max` to every other minimum of `f₁` vanishes, and that
its `0`-chain from `x_max` to `z_max` is `c [u]`, supported at a single configuration `u` with a
unit coefficient `c`, as for a fundamental chain of a point. Then the Umkehr map `φ_!`
(`dgMorseComplexUmkehrHom`) sends a class to one with zero component at the maximum `x_max` exactly
when the class has zero component at the maximum `z_max`. -/
theorem dgMorseMaxComponent_shiftMap_dgMorseComplexUmkehrHom_eq_zero_iff_of_eq_single
    (hT : ∀ z : criticalPoints 𝓘(ℝ, E') (-f₁),
      manifoldMorseIndex 𝓘(ℝ, E') (-f₁) z = finrank ℝ E' → z ≠ zmax →
      T.chain (Set.equivOfEq criticalPoints_neg xmax) (Set.equivOfEq criticalPoints_neg z) = 0)
    {u : hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ (Set.equivOfEq criticalPoints_neg xmax)
      (Set.equivOfEq criticalPoints_neg zmax)} {c : R}
    (hu : NormalizedCubicalChain.zeroEquiv _ R (T.chain (Set.equivOfEq criticalPoints_neg xmax)
      (Set.equivOfEq criticalPoints_neg zmax) 0) = Finsupp.single u c)
    (hc : IsUnit c) {k : ℤ}
    (α : ((hX₁.neg hf₁).dgMorseComplex hf₁.neg
        (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₁
          (Set.equivOfEq criticalPoints_neg x) y :
          Ioo ((-f₁) y) ((-f₁) x) ⊆ closure (range (-c₁))))
        (fun x ↦ (hθ (Set.equivOfEq criticalPoints_neg x) : θ x = y₀))
        (neg_apply_ne_of_forall_criticalPoints_ne hc₁) (hX₁.negMorseTwistingChainSystem hf₁ hc₁ S₁)
        𝓕).homology k) :
    (hX₀.neg hf₀).dgMorseMaxComponent hf₀.neg
          (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₀
            (Set.equivOfEq criticalPoints_neg x) y :
            Ioo ((-f₀) y) ((-f₀) x) ⊆ closure (range (-c₀))))
          (fun x ↦ (hθ₀ (Set.equivOfEq criticalPoints_neg x) : θ₀ x = x₀))
          (neg_apply_ne_of_forall_criticalPoints_ne hc₀)
          (hX₀.negMorseTwistingChainSystem hf₀ hc₀ S₀) ((DGLocalSystem.pullback R g hg).obj 𝓕)
          hxmax (k + ((finrank ℝ E' : ℤ) - finrank ℝ E))
          (((HomologicalComplex.homologyFunctor _ _ 0).shiftMap
            (hX₀.dgMorseComplexUmkehrHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g
              hg H Tm T 𝓕) k (k + ((finrank ℝ E' : ℤ) - finrank ℝ E)) (add_comm _ _)).hom α) = 0 ↔
      (hX₁.neg hf₁).dgMorseMaxComponent hf₁.neg
          (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₁
            (Set.equivOfEq criticalPoints_neg x) y :
            Ioo ((-f₁) y) ((-f₁) x) ⊆ closure (range (-c₁))))
          (fun x ↦ (hθ (Set.equivOfEq criticalPoints_neg x) : θ x = y₀))
          (neg_apply_ne_of_forall_criticalPoints_ne hc₁)
          (hX₁.negMorseTwistingChainSystem hf₁ hc₁ S₁) 𝓕 hzmax k α = 0 :=
  dgMorseMaxComponent_shiftMap_dgMorseComplexUmkehrHom_eq_zero_iff hX₀ φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁
    hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm T 𝓕 hxmax hzmax
    (fun z hz hne ↦ morseDirectCochainCocycle_ν_eq_zero_of_chain_eq_zero hX₀ φ hX₁ h₀ h₁ hf₀ hf₁
      hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm T
      (hf₀.manifoldMorseIndex_equivOfEq_eq_zero_of_neg_eq_finrank hxmax) (hT z hz hne))
    (isUnit_indexClassicalClass_morseDirectCochainCocycle_ν_of_eq_single hX₀ φ hX₁ h₀ h₁ hf₀ hf₁ hc₀
      hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm T hxmax hzmax hu hc)
    α

include hxmax hzmax in
/-- **Through a morphism to a system on which the loops act through their augmentation, the
Umkehr map multiplies the component at the maximum by a scalar.** Under the hypotheses of
`coe_dgMorseMaxComponent_shiftMap_dgMorseComplexUmkehrHom`, over any ring, let the coefficients `𝓖`
map, by a morphism `ψ : 𝓖 → 𝓕`, to a DG local system `𝓕` on which the loops act through their
augmentation `ε`, as `C_*(F')` maps to `C_*(F)` for the trivial fibration `Y × F → Y`. Then the
class of the entry `νᵀ z_max x_max` acts on the cohomology of `𝓕` by `ε(νᵀ z_max x_max)`, so
`ψ` sends the component at the maximum `x_max` of `φ_! α` (`dgMorseComplexUmkehrHom`), read in the
cohomology of `𝓖`, to

`ψ(m₀(φ_! α)) = (-1)^(n' k) (-1)^(n (k + n' - n)) ε(νᵀ z_max x_max) ψ(m₁(α))`,

where `m₁` is the component at the maximum `z_max`. Along a single configuration with a unit
coefficient, `ε(νᵀ z_max x_max)` is a unit
(`isUnit_loopChainAugmentation_morseDirectCochainCocycle_ν_of_eq_single`). -/
theorem cohomologyMap_coe_dgMorseMaxComponent_shiftMap_dgMorseComplexUmkehrHom
    {𝓖 : DGLocalSystem Y y₀ R} (ψ : 𝓖 ⟶ 𝓕)
    (h𝓕 : ∀ (a : loopChainAlgebra Y y₀ R) (β : 𝓕),
      MulOpposite.op a • β = loopChainAugmentation Y y₀ R a • β)
    (hν : ∀ z : criticalPoints 𝓘(ℝ, E') (-f₁),
      manifoldMorseIndex 𝓘(ℝ, E') (-f₁) z = finrank ℝ E' → z ≠ zmax →
      (hX₀.morseDirectCochainCocycle φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H
        Tm T).ν (Set.equivOfEq criticalPoints_neg z) (Set.equivOfEq criticalPoints_neg xmax) = 0)
    {k : ℤ}
    (α : ((hX₁.neg hf₁).dgMorseComplex hf₁.neg
        (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₁
          (Set.equivOfEq criticalPoints_neg x) y :
          Ioo ((-f₁) y) ((-f₁) x) ⊆ closure (range (-c₁))))
        (fun x ↦ (hθ (Set.equivOfEq criticalPoints_neg x) : θ x = y₀))
        (neg_apply_ne_of_forall_criticalPoints_ne hc₁) (hX₁.negMorseTwistingChainSystem hf₁ hc₁ S₁)
        𝓖).homology k) (w : 𝓕.isDGRightModule.cycles)
    (hw : (Submodule.Quotient.mk w : 𝓕.isDGRightModule.Cohomology) =
      DGRightModuleHom.cohomologyMap ψ ((hX₁.neg hf₁).dgMorseMaxComponent hf₁.neg
        (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₁
          (Set.equivOfEq criticalPoints_neg x) y :
          Ioo ((-f₁) y) ((-f₁) x) ⊆ closure (range (-c₁))))
        (fun x ↦ (hθ (Set.equivOfEq criticalPoints_neg x) : θ x = y₀))
        (neg_apply_ne_of_forall_criticalPoints_ne hc₁)
        (hX₁.negMorseTwistingChainSystem hf₁ hc₁ S₁) 𝓖 hzmax k α :
          𝓖.isDGRightModule.Cohomology)) :
    DGRightModuleHom.cohomologyMap ψ (DGRightModuleCat.restrictScalarsCohomologyEquiv
        (loopChainMap R g hg) 𝓖
        ((hX₀.neg hf₀).dgMorseMaxComponent hf₀.neg
          (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₀
            (Set.equivOfEq criticalPoints_neg x) y :
            Ioo ((-f₀) y) ((-f₀) x) ⊆ closure (range (-c₀))))
          (fun x ↦ (hθ₀ (Set.equivOfEq criticalPoints_neg x) : θ₀ x = x₀))
          (neg_apply_ne_of_forall_criticalPoints_ne hc₀)
          (hX₀.negMorseTwistingChainSystem hf₀ hc₀ S₀) ((DGLocalSystem.pullback R g hg).obj 𝓖)
          hxmax (k + ((finrank ℝ E' : ℤ) - finrank ℝ E))
          (((HomologicalComplex.homologyFunctor _ _ 0).shiftMap
            (hX₀.dgMorseComplexUmkehrHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g
              hg H Tm T 𝓖) k (k + ((finrank ℝ E' : ℤ) - finrank ℝ E)) (add_comm _ _)).hom α))) =
      (((finrank ℝ E' : ℤ) * k).negOnePow *
          ((finrank ℝ E : ℤ) * (k + ((finrank ℝ E' : ℤ) - finrank ℝ E))).negOnePow) •
        (Submodule.Quotient.mk ⟨loopChainAugmentation Y y₀ R
          ((hX₀.morseDirectCochainCocycle φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g
            hg H Tm T).ν (Set.equivOfEq criticalPoints_neg zmax)
              (Set.equivOfEq criticalPoints_neg xmax)) • (w : 𝓕),
          𝓕.isDGRightModule.mem_cycles.mpr (by
            rw [map_smul, 𝓕.isDGRightModule.mem_cycles.mp w.property, smul_zero])⟩ :
          𝓕.isDGRightModule.Cohomology) := by
  rw [coe_dgMorseMaxComponent_shiftMap_dgMorseComplexUmkehrHom hX₀ φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁
    hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm T 𝓖 hxmax hzmax hν, map_zsmul_unit,
    DGRightModuleHom.cohomologyMap_cohomologyAction, ← hw,
    ContinuationCocycle.indexClassicalClass_def, IsDGRightModule.cohomologyAction_mk_quotientMk]
  -- Through `ψ`, the entry acts on `𝓕` by its augmentation.
  refine congrArg (_ • ·) (congrArg Submodule.Quotient.mk (Subtype.ext ?_))
  rw [Submodule.coe_smul, IsDGAlgebra.cycles_op_smul_def, h𝓕]

end Entry

/-! ### Morse–Smale maps and representing continuation chain systems -/

section MorseSmale

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {M' : Type u} [TopologicalSpace M'] [ChartedSpace E' M'] [IsManifold 𝓘(ℝ, E') ∞ M']
  [CompactSpace M'] [T2Space M']
  {f₀ : M → ℝ} {f₁ : M' → ℝ} {X₀ : (x : M) → TangentSpace 𝓘(ℝ, E) x}
  {X₁ : (x : M') → TangentSpace 𝓘(ℝ, E') x} {ι : Type u} [Countable ι]

variable (hX₀ : IsAdaptedPseudoGradient f₀ X₀) (φ : C(M, M')) (hX₁ : IsAdaptedPseudoGradient f₁ X₁)
  (h₀ : hX₀.IsMorseSmale) (h₁ : hX₁.IsMorseSmale) (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
  (hf₁ : IsMorse 𝓘(ℝ, E') f₁) {c₀ c₁ : ι → ℝ}
  (hc₀ : ∀ i (x : criticalPoints 𝓘(ℝ, E) f₀), c₀ i ≠ f₀ x)
  (hc₁ : ∀ i (x : criticalPoints 𝓘(ℝ, E') f₁), c₁ i ≠ f₁ x)
  (hdense₀ : ∀ x y : criticalPoints 𝓘(ℝ, E) f₀, Ioo (f₀ y) (f₀ x) ⊆ closure (range c₀))
  (hdense₁ : ∀ x y : criticalPoints 𝓘(ℝ, E') f₁, Ioo (f₁ y) (f₁ x) ⊆ closure (range c₁))

variable {Y₀ : Type*} [TopologicalSpace Y₀] {θ₀ : C(M, Y₀)} {x₀ : Y₀}
  (hθ₀ : ∀ x : criticalPoints 𝓘(ℝ, E) f₀, θ₀ x = x₀)
  {Y : Type u} [TopologicalSpace Y] {θ : C(M', Y)} {y₀ : Y}
  (hθφ : ∀ x : criticalPoints 𝓘(ℝ, E) f₀, θ (φ x) = y₀)
  (hθ : ∀ x : criticalPoints 𝓘(ℝ, E') f₁, θ x = y₀)
  (g : C(Y₀, Y)) (hg : g x₀ = y₀) (H : (g.comp θ₀).Homotopy (θ.comp φ))

variable {R : Type u} [CommRing R] [Fintype (criticalPoints 𝓘(ℝ, E) f₀)]
  [Fintype (criticalPoints 𝓘(ℝ, E') f₁)] [Fintype (criticalPoints 𝓘(ℝ, E) (-f₀))]
  [Fintype (criticalPoints 𝓘(ℝ, E') (-f₁))] [DecidableEq (criticalPoints 𝓘(ℝ, E) f₀)]
  {S₀ : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ, E) f₀ ↦
    (manifoldMorseIndex 𝓘(ℝ, E) f₀ x : ℤ)) (hX₀.morseBrokenTrajectorySpaceComp hc₀) R}
  {S₁ : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ, E') f₁ ↦
    (manifoldMorseIndex 𝓘(ℝ, E') f₁ x : ℤ)) (hX₁.morseBrokenTrajectorySpaceComp hc₁) R}
  (Tm : S₀.MarkedHomotopy
    (hX₀.length_morseLevelPath_comp_inclusion_morseBrokenTrajectorySpaceComp hf₀ hdense₀ hc₀))
  (T : ContinuationChainSystem
    (fun (x y : criticalPoints 𝓘(ℝ, E) f₀) (z : criticalPoints 𝓘(ℝ, E') f₁) ↦
      hX₀.morseContinuationSpaceSourceComp φ hX₁ hf₁ hc₀ x y z)
    (fun (x : criticalPoints 𝓘(ℝ, E) f₀) (y z : criticalPoints 𝓘(ℝ, E') f₁) ↦
      hX₀.morseContinuationSpaceTargetComp φ hX₁ hf₁ hc₁ x y z) S₀ S₁)
  (𝓕 : DGLocalSystem Y y₀ R)
  {xmax : criticalPoints 𝓘(ℝ, E) (-f₀)}
  (hxmax : manifoldMorseIndex 𝓘(ℝ, E) (-f₀) xmax = finrank ℝ E)
  {zmax : criticalPoints 𝓘(ℝ, E') (-f₁)}
  (hzmax : manifoldMorseIndex 𝓘(ℝ, E') (-f₁) zmax = finrank ℝ E')
  {μ : ∀ (x : criticalPoints 𝓘(ℝ, E) f₀) (y : criticalPoints 𝓘(ℝ, E') f₁),
    ((TopPair.ofSubset (X := TopCat.of (hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ x y))
      (hX₀.morseContinuationSpaceBoundary φ hX₁ hf₁ c₀ c₁ x y)).cubicalChainComplex R).homology
      ((manifoldMorseIndex 𝓘(ℝ, E) f₀ x : ℤ) - manifoldMorseIndex 𝓘(ℝ, E') f₁ y).toNat}

/-! ### Coefficients acted on through the augmentation -/

omit [Fintype (criticalPoints 𝓘(ℝ, E) (-f₀))] [Fintype (criticalPoints 𝓘(ℝ, E') (-f₁))] in
include hxmax hzmax in
/-- **The entry between the minima acts through the augmentation of `T`.** Let `x_max` be a
critical point of `-f₀` of top index, a minimum of `f₀`, and `z_max` one of `-f₁`, a minimum of
`f₁`. If the loops act on `𝓕` through their augmentation, the class in `H₀(Ω_{y₀} Y; R)` of the
entry `νᵀ z_max x_max` of the cochain continuation cocycle acts on the cohomology of `𝓕` as
multiplication by the augmentation `c` of the `0`-chain of `T` on the continuation space from
`x_max` to `z_max`: it sends the class of a cycle `w` to the class of `c w`. -/
theorem cohomologyAction_indexClassicalClass_morseDirectCochainCocycle_ν_quotientMk_of_op_smul_eq
    (h𝓕 : ∀ (a : loopChainAlgebra Y y₀ R) (β : 𝓕),
      MulOpposite.op a • β = loopChainAugmentation Y y₀ R a • β)
    (w : 𝓕.isDGRightModule.cycles) :
    (𝓕.isDGRightModule.cohomologyAction (ContinuationCocycle.indexClassicalClass
          (loopChain_isDGAlgebra Y y₀ R)
          (fun _ _ hxy ↦ (hX₀.morseDirectCochainCocycle φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀
            hdense₁ hθ₀ hθφ hθ g hg H Tm T).ν_eq_zero_of_lt_of_nonpos
              (fun _ ↦ cubicalChainGrading_eq_bot _ R) hxy)
          (x := Set.equivOfEq criticalPoints_neg zmax) (y := Set.equivOfEq criticalPoints_neg xmax)
          (congrArg (fun n : ℕ ↦ -(n : ℤ))
            ((hf₁.manifoldMorseIndex_equivOfEq_eq_zero_of_neg_eq_finrank hzmax).trans
              (hf₀.manifoldMorseIndex_equivOfEq_eq_zero_of_neg_eq_finrank hxmax).symm)))).unop
        (Submodule.Quotient.mk w) =
      Submodule.Quotient.mk ⟨NormalizedCubicalChain.augment _ R
          (T.chain (Set.equivOfEq criticalPoints_neg xmax) (Set.equivOfEq criticalPoints_neg zmax)
            0) • (w : 𝓕),
        𝓕.isDGRightModule.mem_cycles.mpr (by
          rw [map_smul, 𝓕.isDGRightModule.mem_cycles.1 w.property, smul_zero])⟩ := by
  rw [ContinuationCocycle.indexClassicalClass_def, IsDGRightModule.cohomologyAction_mk_quotientMk]
  refine congrArg Submodule.Quotient.mk (Subtype.ext ?_)
  -- The loops act through the augmentation of the entry, which is that of the chain of `T`.
  refine ((IsDGAlgebra.cycles_op_smul_def _ _).trans (h𝓕 _ _)).trans
    (congrArg (· • (w : 𝓕)) ?_)
  exact loopChainAugmentation_morseDirectCochainCocycle_ν ..

namespace IsMorseSmaleMap

variable {hX₀ φ hX₁} (h : IsMorseSmaleMap hX₀ hX₁ φ)

omit [Countable ι] [Fintype (criticalPoints 𝓘(ℝ, E) (-f₀))]
  [Fintype (criticalPoints 𝓘(ℝ, E') (-f₁))] [DecidableEq (criticalPoints 𝓘(ℝ, E) f₀)] in
include h h₀ h₁ hf₀ hc₀ hc₁ hxmax in
/-- **The chains of a representing system from a minimum.** From the minimum `x_max` of `f₀`, a
continuation chain system representing classes of the continuation spaces, fundamental from `x_max`
to the minimum `z_max` of `f₁` whose stable manifold contains `φ x_max`, has as `0`-chain to `z_max`
a unit multiple of the single configuration, and the zero chain to every other critical point of
`f₁`. -/
theorem exists_chain_eq_single_and_chain_eq_zero
    (hT : T.IsRepresenting
      (N := fun (x : criticalPoints 𝓘(ℝ, E) f₀) (y : criticalPoints 𝓘(ℝ, E') f₁) ↦
        TopCat.of (hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ x y))
      (fun x y ↦ hX₀.morseContinuationSpaceBoundary φ hX₁ hf₁ c₀ c₁ x y) μ)
    (hμ : IsFundamentalClassRel
      (μ (Set.equivOfEq criticalPoints_neg xmax) (Set.equivOfEq criticalPoints_neg zmax)))
    (hφ : φ xmax ∈ hX₁.flow.stableSet zmax) :
    (∃ (u : hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ (Set.equivOfEq criticalPoints_neg xmax)
        (Set.equivOfEq criticalPoints_neg zmax)) (c : R),
      NormalizedCubicalChain.zeroEquiv _ R (T.chain (Set.equivOfEq criticalPoints_neg xmax)
        (Set.equivOfEq criticalPoints_neg zmax) 0) = Finsupp.single u c ∧ IsUnit c) ∧
    ∀ z : criticalPoints 𝓘(ℝ, E') (-f₁), z ≠ zmax →
      T.chain (Set.equivOfEq criticalPoints_neg xmax) (Set.equivOfEq criticalPoints_neg z) = 0 := by
  set p := Set.equivOfEq criticalPoints_neg xmax
  set r := Set.equivOfEq criticalPoints_neg zmax
  have hp : manifoldMorseIndex 𝓘(ℝ, E) f₀ p = 0 :=
    hf₀.manifoldMorseIndex_equivOfEq_eq_zero_of_neg_eq_finrank hxmax
  -- `Set.equivOfEq` does not move points.
  have hpr : φ p ∈ hX₁.flow.stableSet r := hφ
  -- The continuation space from the minimum `p` to `r` is a single configuration `u`.
  have := h.subsingleton_morseContinuationSpace_of_manifoldMorseIndex_eq_zero h₀ h₁ hf₀
    (hf₁ := hf₁) (c₀ := c₀) (c₁ := c₁) (r := r) hp
  obtain ⟨u⟩ := (h.nonempty_morseContinuationSpace_iff_of_manifoldMorseIndex_eq_zero h₀ h₁ hf₀
    (hf₁ := hf₁) (c₀ := c₀) (c₁ := c₁) (r := r) hp).2 hpr
  have hu : NormalizedCubicalChain.zeroEquiv _ R (T.chain p r 0) =
      Finsupp.single u (NormalizedCubicalChain.zeroEquiv _ R (T.chain p r 0) u) := by
    ext v
    rw [Subsingleton.elim v u, Finsupp.single_eq_same]
  -- A fundamental chain of that point has unit augmentation, its coefficient at `u`.
  have hc := h.isUnit_augment_chain_of_isRepresenting h₀ h₁ hf₀ hc₀ hc₁ T hT hp hpr hμ
  rw [h.augment_chain_eq_zeroEquiv_apply h₀ h₁ hf₀ hc₀ hc₁ (T := T) hp u] at hc
  -- From `p`, the only nonempty continuation space is the one to `r`, so the others carry the
  -- zero chain.
  exact ⟨⟨u, _, hu, hc⟩, fun z hz ↦ h.chain_eq_zero_of_mem_stableSet_of_ne h₀ h₁ hf₀ hc₀ hc₁ T hp
    hpr ((Set.equivOfEq criticalPoints_neg).injective.ne hz)⟩

include h hxmax hzmax in
/-- **The Umkehr map of a Morse–Smale map on the component at the maximum.** Let `φ` be a
Morse–Smale map for `(X₀, X₁)` and `T` a continuation chain system representing classes `μ` of the
continuation spaces relative to their boundaries. Let `x_max` be a critical point of `-f₀` of top
index, a minimum of `f₀`, and `z_max` the critical point of `-f₁` of top index, a minimum of `f₁`,
whose stable manifold for `X₁` contains `φ x_max`. If `μ` is a fundamental class of the continuation
space from `x_max` to `z_max`, a single point, then the Umkehr map `φ_!` (`dgMorseComplexUmkehrHom`)
sends a class to one with zero component at the maximum `x_max` exactly when the class has zero
component at the maximum `z_max`. -/
theorem dgMorseMaxComponent_shiftMap_dgMorseComplexUmkehrHom_eq_zero_iff
    (hT : T.IsRepresenting
      (N := fun (x : criticalPoints 𝓘(ℝ, E) f₀) (y : criticalPoints 𝓘(ℝ, E') f₁) ↦
        TopCat.of (hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ x y))
      (fun x y ↦ hX₀.morseContinuationSpaceBoundary φ hX₁ hf₁ c₀ c₁ x y) μ)
    (hμ : IsFundamentalClassRel
      (μ (Set.equivOfEq criticalPoints_neg xmax) (Set.equivOfEq criticalPoints_neg zmax)))
    (hφ : φ xmax ∈ hX₁.flow.stableSet zmax) {k : ℤ}
    (α : ((hX₁.neg hf₁).dgMorseComplex hf₁.neg
        (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₁
          (Set.equivOfEq criticalPoints_neg x) y :
          Ioo ((-f₁) y) ((-f₁) x) ⊆ closure (range (-c₁))))
        (fun x ↦ (hθ (Set.equivOfEq criticalPoints_neg x) : θ x = y₀))
        (neg_apply_ne_of_forall_criticalPoints_ne hc₁) (hX₁.negMorseTwistingChainSystem hf₁ hc₁ S₁)
        𝓕).homology k) :
    (hX₀.neg hf₀).dgMorseMaxComponent hf₀.neg
          (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₀
            (Set.equivOfEq criticalPoints_neg x) y :
            Ioo ((-f₀) y) ((-f₀) x) ⊆ closure (range (-c₀))))
          (fun x ↦ (hθ₀ (Set.equivOfEq criticalPoints_neg x) : θ₀ x = x₀))
          (neg_apply_ne_of_forall_criticalPoints_ne hc₀)
          (hX₀.negMorseTwistingChainSystem hf₀ hc₀ S₀) ((DGLocalSystem.pullback R g hg).obj 𝓕)
          hxmax (k + ((finrank ℝ E' : ℤ) - finrank ℝ E))
          (((HomologicalComplex.homologyFunctor _ _ 0).shiftMap
            (hX₀.dgMorseComplexUmkehrHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g
              hg H Tm T 𝓕) k (k + ((finrank ℝ E' : ℤ) - finrank ℝ E)) (add_comm _ _)).hom α) = 0 ↔
      (hX₁.neg hf₁).dgMorseMaxComponent hf₁.neg
          (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₁
            (Set.equivOfEq criticalPoints_neg x) y :
            Ioo ((-f₁) y) ((-f₁) x) ⊆ closure (range (-c₁))))
          (fun x ↦ (hθ (Set.equivOfEq criticalPoints_neg x) : θ x = y₀))
          (neg_apply_ne_of_forall_criticalPoints_ne hc₁)
          (hX₁.negMorseTwistingChainSystem hf₁ hc₁ S₁) 𝓕 hzmax k α = 0 := by
  obtain ⟨⟨u, c, hu, hc⟩, hz⟩ := h.exists_chain_eq_single_and_chain_eq_zero h₀ h₁ hf₀ hf₁ hc₀
    hc₁ T hxmax hT hμ hφ
  exact dgMorseMaxComponent_shiftMap_dgMorseComplexUmkehrHom_eq_zero_iff_of_eq_single hX₀ φ hX₁ h₀
    h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm T 𝓕 hxmax hzmax
    (fun z _ hne ↦ hz z hne) hu hc α

include h hxmax hzmax in
/-- **Over a ring whose only unit is `1`, the Umkehr map keeps the component at the maximum, read
through `ψ`.** Let
`φ` be a Morse–Smale map for `(X₀, X₁)`, `T` a continuation chain system representing classes `μ`
of the continuation spaces, `x_max` a critical point of `-f₀` of top index, a minimum of `f₀`, and
`z_max` the critical point of `-f₁` of top index whose stable manifold for `X₁` contains `φ x_max`,
with `μ` a fundamental class of the continuation space from `x_max` to `z_max`. Let the
coefficients `𝓖` map, by a morphism `ψ : 𝓖 → 𝓕`, to a DG local system `𝓕` on which the loops act
through their augmentation, as `C_*(F')` maps to `C_*(F)` for the trivial fibration `Y × F → Y`.
If `1` is the only unit of `R`, as for `ZMod 2`, then the component at the maximum `x_max` of
`φ_! α` (`dgMorseComplexUmkehrHom`), read in the cohomology of `𝓖`, and the component of `α` at
the maximum `z_max` have the same image under `ψ` in the cohomology of `𝓕`; when `ψ` is injective
on cohomology, as transport is, they are equal. Over a general ring the two differ by a unit, the
sign of the two Poincaré dualities times the augmentation of the entry `νᵀ z_max x_max`
(`cohomologyMap_coe_dgMorseMaxComponent_shiftMap_dgMorseComplexUmkehrHom`,
`isUnit_loopChainAugmentation_morseDirectCochainCocycle_ν_of_eq_single`), and this theorem is
the case where both are `1`. -/
theorem
    cohomologyMap_coe_dgMorseMaxComponent_shiftMap_dgMorseComplexUmkehrHom_eq_of_subsingleton_units
    [Subsingleton Rˣ] {𝓖 : DGLocalSystem Y y₀ R} (ψ : 𝓖 ⟶ 𝓕)
    (h𝓕 : ∀ (a : loopChainAlgebra Y y₀ R) (β : 𝓕),
      MulOpposite.op a • β = loopChainAugmentation Y y₀ R a • β)
    (hT : T.IsRepresenting
      (N := fun (x : criticalPoints 𝓘(ℝ, E) f₀) (y : criticalPoints 𝓘(ℝ, E') f₁) ↦
        TopCat.of (hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ x y))
      (fun x y ↦ hX₀.morseContinuationSpaceBoundary φ hX₁ hf₁ c₀ c₁ x y) μ)
    (hμ : IsFundamentalClassRel
      (μ (Set.equivOfEq criticalPoints_neg xmax) (Set.equivOfEq criticalPoints_neg zmax)))
    (hφ : φ xmax ∈ hX₁.flow.stableSet zmax) {k : ℤ}
    (α : ((hX₁.neg hf₁).dgMorseComplex hf₁.neg
        (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₁
          (Set.equivOfEq criticalPoints_neg x) y :
          Ioo ((-f₁) y) ((-f₁) x) ⊆ closure (range (-c₁))))
        (fun x ↦ (hθ (Set.equivOfEq criticalPoints_neg x) : θ x = y₀))
        (neg_apply_ne_of_forall_criticalPoints_ne hc₁) (hX₁.negMorseTwistingChainSystem hf₁ hc₁ S₁)
        𝓖).homology k) :
    DGRightModuleHom.cohomologyMap ψ (DGRightModuleCat.restrictScalarsCohomologyEquiv
        (loopChainMap R g hg) 𝓖
        ((hX₀.neg hf₀).dgMorseMaxComponent hf₀.neg
          (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₀
            (Set.equivOfEq criticalPoints_neg x) y :
            Ioo ((-f₀) y) ((-f₀) x) ⊆ closure (range (-c₀))))
          (fun x ↦ (hθ₀ (Set.equivOfEq criticalPoints_neg x) : θ₀ x = x₀))
          (neg_apply_ne_of_forall_criticalPoints_ne hc₀)
          (hX₀.negMorseTwistingChainSystem hf₀ hc₀ S₀) ((DGLocalSystem.pullback R g hg).obj 𝓖)
          hxmax (k + ((finrank ℝ E' : ℤ) - finrank ℝ E))
          (((HomologicalComplex.homologyFunctor _ _ 0).shiftMap
            (hX₀.dgMorseComplexUmkehrHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g
              hg H Tm T 𝓖) k (k + ((finrank ℝ E' : ℤ) - finrank ℝ E)) (add_comm _ _)).hom α))) =
      DGRightModuleHom.cohomologyMap ψ ((hX₁.neg hf₁).dgMorseMaxComponent hf₁.neg
          (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₁
            (Set.equivOfEq criticalPoints_neg x) y :
            Ioo ((-f₁) y) ((-f₁) x) ⊆ closure (range (-c₁))))
          (fun x ↦ (hθ (Set.equivOfEq criticalPoints_neg x) : θ x = y₀))
          (neg_apply_ne_of_forall_criticalPoints_ne hc₁)
          (hX₁.negMorseTwistingChainSystem hf₁ hc₁ S₁) 𝓖 hzmax k α :
        𝓖.isDGRightModule.Cohomology) := by
  obtain ⟨⟨u, c, hu, hc⟩, hz⟩ := h.exists_chain_eq_single_and_chain_eq_zero h₀ h₁ hf₀ hf₁ hc₀
    hc₁ T hxmax hT hμ hφ
  obtain ⟨w, hw⟩ := Submodule.Quotient.mk_surjective _
    (DGRightModuleHom.cohomologyMap ψ (((hX₁.neg hf₁).dgMorseMaxComponent hf₁.neg
      (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₁
        (Set.equivOfEq criticalPoints_neg x) y :
        Ioo ((-f₁) y) ((-f₁) x) ⊆ closure (range (-c₁))))
      (fun x ↦ (hθ (Set.equivOfEq criticalPoints_neg x) : θ x = y₀))
      (neg_apply_ne_of_forall_criticalPoints_ne hc₁)
      (hX₁.negMorseTwistingChainSystem hf₁ hc₁ S₁) 𝓖 hzmax k α :
        𝓖.isDGRightModule.Cohomology)))
  -- The entries from the other minima of `f₁` vanish, so only the entry `νᵀ z_max x_max` acts,
  -- by its augmentation.
  rw [cohomologyMap_coe_dgMorseMaxComponent_shiftMap_dgMorseComplexUmkehrHom hX₀ φ hX₁ h₀ h₁ hf₀
    hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm T 𝓕 hxmax hzmax ψ h𝓕 (fun z _ hne ↦
      morseDirectCochainCocycle_ν_eq_zero_of_chain_eq_zero hX₀ φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀
        hdense₁ hθ₀ hθφ hθ g hg H Tm T
        (hf₀.manifoldMorseIndex_equivOfEq_eq_zero_of_neg_eq_finrank hxmax) (hz z hne)) α w hw, ← hw,
    IsDGRightModule.units_smul_quotientMk]
  -- Compare representatives; `dsimp only` reduces the values of the anonymous cycles.
  refine congrArg Submodule.Quotient.mk (Subtype.ext ?_)
  dsimp only
  -- In `R`, the augmentation of the entry is a unit and so `1`, and so is the image of the sign.
  have hs : ∀ s : ℤˣ, ((s : ℤ) : R) = 1 := fun s ↦ ((Units.isUnit s).map (Int.castRingHom R)).eq_one
  rw [Units.smul_def, ← Int.cast_smul_eq_zsmul R, hs, one_smul,
    (isUnit_loopChainAugmentation_morseDirectCochainCocycle_ν_of_eq_single hX₀ φ hX₁ h₀ h₁ hf₀ hf₁
      hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm T hxmax hu hc).eq_one, one_smul]

include h hxmax hzmax in
/-- **The shriek map of the inclusion of a point is detected by the component at the maximum.** Let
`x_max` be the only critical point of `-f₀`, of top index, as for the point `M = ℝ⁰`, so that the
Umkehr map along the Morse–Smale map `φ : M → M'` is the shriek map
`i_! : H_*(M'; 𝓕) → H_{* - n'}(i^* 𝓕)` of the inclusion of a point. Let `T` be a continuation chain
system representing classes `μ` of the continuation spaces, and `z_max` the critical point of `-f₁`
of top index, the minimum of `f₁`, whose stable manifold for `X₁` contains `φ x_max`. If `μ` is a
fundamental class of the continuation space from `x_max` to `z_max`, then `i_! α` vanishes exactly
when the component of `α` at the maximum `z_max` of `-f₁` vanishes: a class lives over the
fundamental class of `M'` exactly when its component at the maximum is nonzero (Proposition 2.5 of
Barraud–Damian–Humilière–Oancea). -/
theorem shiftMap_dgMorseComplexUmkehrHom_eq_zero_iff
    (hall : ∀ x : criticalPoints 𝓘(ℝ, E) (-f₀), x = xmax)
    (hT : T.IsRepresenting
      (N := fun (x : criticalPoints 𝓘(ℝ, E) f₀) (y : criticalPoints 𝓘(ℝ, E') f₁) ↦
        TopCat.of (hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ x y))
      (fun x y ↦ hX₀.morseContinuationSpaceBoundary φ hX₁ hf₁ c₀ c₁ x y) μ)
    (hμ : IsFundamentalClassRel
      (μ (Set.equivOfEq criticalPoints_neg xmax) (Set.equivOfEq criticalPoints_neg zmax)))
    (hφ : φ xmax ∈ hX₁.flow.stableSet zmax) {k : ℤ}
    (α : ((hX₁.neg hf₁).dgMorseComplex hf₁.neg
        (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₁
          (Set.equivOfEq criticalPoints_neg x) y :
          Ioo ((-f₁) y) ((-f₁) x) ⊆ closure (range (-c₁))))
        (fun x ↦ (hθ (Set.equivOfEq criticalPoints_neg x) : θ x = y₀))
        (neg_apply_ne_of_forall_criticalPoints_ne hc₁) (hX₁.negMorseTwistingChainSystem hf₁ hc₁ S₁)
        𝓕).homology k) :
    ((HomologicalComplex.homologyFunctor _ _ 0).shiftMap
            (hX₀.dgMorseComplexUmkehrHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g
              hg H Tm T 𝓕) k (k + ((finrank ℝ E' : ℤ) - finrank ℝ E)) (add_comm _ _)).hom α = 0 ↔
      (hX₁.neg hf₁).dgMorseMaxComponent hf₁.neg
          (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₁
            (Set.equivOfEq criticalPoints_neg x) y :
            Ioo ((-f₁) y) ((-f₁) x) ⊆ closure (range (-c₁))))
          (fun x ↦ (hθ (Set.equivOfEq criticalPoints_neg x) : θ x = y₀))
          (neg_apply_ne_of_forall_criticalPoints_ne hc₁)
          (hX₁.negMorseTwistingChainSystem hf₁ hc₁ S₁) 𝓕 hzmax k α = 0 :=
  (dgMorseMaxComponent_eq_zero_iff_of_forall_eq (hX₀.neg hf₀) hf₀.neg _ _
      (neg_apply_ne_of_forall_criticalPoints_ne hc₀) _ _ hxmax hall _).symm.trans
    (h.dgMorseMaxComponent_shiftMap_dgMorseComplexUmkehrHom_eq_zero_iff h₀ h₁ hf₀ hf₁ hc₀ hc₁
      hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm T 𝓕 hxmax hzmax hT hμ hφ α)

include h hxmax hzmax in
/-- **The shriek map of the inclusion of a point is bijective exactly when the component at the
maximum is.** Under the hypotheses of `shiftMap_dgMorseComplexUmkehrHom_eq_zero_iff`, the shriek map
`i_!` is bijective on DG Morse homology in degree `k` exactly when the component at the maximum
`z_max` of `-f₁` is bijective there. -/
theorem bijective_shiftMap_dgMorseComplexUmkehrHom_iff
    (hall : ∀ x : criticalPoints 𝓘(ℝ, E) (-f₀), x = xmax)
    (hT : T.IsRepresenting
      (N := fun (x : criticalPoints 𝓘(ℝ, E) f₀) (y : criticalPoints 𝓘(ℝ, E') f₁) ↦
        TopCat.of (hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ x y))
      (fun x y ↦ hX₀.morseContinuationSpaceBoundary φ hX₁ hf₁ c₀ c₁ x y) μ)
    (hμ : IsFundamentalClassRel
      (μ (Set.equivOfEq criticalPoints_neg xmax) (Set.equivOfEq criticalPoints_neg zmax)))
    (hφ : φ xmax ∈ hX₁.flow.stableSet zmax) (k : ℤ) :
    Function.Bijective ((HomologicalComplex.homologyFunctor _ _ 0).shiftMap
        (hX₀.dgMorseComplexUmkehrHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g
          hg H Tm T 𝓕) k (k + ((finrank ℝ E' : ℤ) - finrank ℝ E)) (add_comm _ _)).hom ↔
      Function.Bijective ((hX₁.neg hf₁).dgMorseMaxComponent hf₁.neg
          (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₁
            (Set.equivOfEq criticalPoints_neg x) y :
            Ioo ((-f₁) y) ((-f₁) x) ⊆ closure (range (-c₁))))
          (fun x ↦ (hθ (Set.equivOfEq criticalPoints_neg x) : θ x = y₀))
          (neg_apply_ne_of_forall_criticalPoints_ne hc₁)
          (hX₁.negMorseTwistingChainSystem hf₁ hc₁ S₁) 𝓕 hzmax k) := by
  obtain ⟨⟨u, c, hu, hc⟩, hz⟩ := h.exists_chain_eq_single_and_chain_eq_zero h₀ h₁ hf₀ hf₁ hc₀
    hc₁ T hxmax hT hμ hφ
  exact hX₀.bijective_shiftMap_dgMorseComplexUmkehrHom_iff_of_forall_eq φ hX₁ h₀ h₁ hf₀ hf₁ hc₀
    hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm T 𝓕 hxmax hzmax hall
    (fun z _ hne ↦ morseDirectCochainCocycle_ν_eq_zero_of_chain_eq_zero hX₀ φ hX₁ h₀ h₁ hf₀ hf₁
      hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm T
      (hf₀.manifoldMorseIndex_equivOfEq_eq_zero_of_neg_eq_finrank hxmax) (hz z hne))
    (isUnit_indexClassicalClass_morseDirectCochainCocycle_ν_of_eq_single hX₀ φ hX₁ h₀ h₁ hf₀ hf₁ hc₀
      hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm T hxmax hzmax hu hc) k

end IsMorseSmaleMap

end MorseSmale

end IsAdaptedPseudoGradient

end TauCeti
