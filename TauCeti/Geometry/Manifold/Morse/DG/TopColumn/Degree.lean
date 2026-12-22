/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.DGLocalSystem.Homology
public import TauCeti.Geometry.Manifold.Degree.ModTwo
public import TauCeti.Geometry.Manifold.Morse.DG.TopColumn.Continuation
public import TauCeti.Geometry.Manifold.Morse.Stable.Continuation.Representing

/-!
# The component at the maximum under a direct map is multiplied by the mod 2 degree

Let `f₀` and `f₁` be Morse functions on closed manifolds `M` and `M'` of the same dimension `n`,
with Morse–Smale adapted pseudo-gradients `X₀` and `X₁`, let `φ : M → M'` be a map of class `C¹`
which is Morse–Smale for `(X₀, X₁)`, and let `T` be a continuation chain system along `φ`. Let `x₀`
be the only critical point of `f₀` of index `n` and `x₁` a critical point of `f₁` of index `n`.
The continuation map of DG Morse complexes along `φ` multiplies the component at the maximum by
the element `c = ∑_u r_u [θ ∘ γ_u]` of the group ring `R[π₁(Y, y₀)]` that counts the
configurations `u` from `x₀` to `x₁`, weighted by the coefficients `r_u` of the `0`-chain of `T`
(`IsAdaptedPseudoGradient.coe_dgMorseMaxComponent_homologyMap_dgMorseComplexContinuationHom`).
This file identifies the augmentation of `c` with the degree of `φ`, modulo two.

* When every coefficient `r_u` is `1`, the augmentation of `c` is the number of configurations,
  whatever their loops `γ_u`.
* The configurations from `x₀` to `x₁` are the points of the fibre `φ⁻¹ {x₁}`
  (`IsMorseSmaleMap.natCard_morseContinuationSpace_eq_natCard_preimage_singleton`), and `x₁` is a
  regular value of `φ`
  (`IsMorseSmaleMap.isRegularValue_of_manifoldMorseIndex_eq_finrank`). With coefficients in a
  commutative ring `K` whose only unit is `1`, such as `ZMod 2`, a continuation chain system
  representing fundamental classes of the continuation spaces gives every configuration the
  coefficient `1` (`IsMorseSmaleMap.zeroEquiv_chain_apply_eq_one_of_isRepresenting`), so the
  augmentation of the `0`-chain `T(x₀, x₁)`, and with it that of `c`, is the number of points of
  `φ⁻¹ {x₁}` (`IsMorseSmaleMap.augment_chain_eq_ncard_preimage_singleton`,
  `IsMorseSmaleMap.augmentation_sum_eq_ncard_preimage_singleton`), and the number of preimages
  of a regular value is the mod `2` degree
  (`TauCeti.IsRegularValue.singularHomologyMap_eq_ncard_smul`). So, for fundamental classes `μ`
  of `M` and `ν` of the connected `M'` with coefficients in `K`,
  `φ_* μ = ε(c) • ν`
  (`IsMorseSmaleMap.singularHomologyMap_eq_augmentation_smul`), where `ε` is the augmentation,
  and `φ_* μ = d • ν` forces `ε(T(x₀, x₁)) = d`
  (`IsMorseSmaleMap.augment_chain_eq_of_singularHomologyMap_eq_smul`).
* When the fundamental group acts trivially on the homology of the DG local system `𝓕`, as it does
  over a simply connected `Y`, the group ring acts on it through the augmentation. Then the
  continuation map along `φ` multiplies the component at the maximum by the mod `2` degree: if
  `φ_* μ = d • ν`, it sends a class with component `m` at the maximum to one with component `d • m`
  (`IsMorseSmaleMap.coe_dgMorseMaxComponent_homologyMap_dgMorseComplexContinuationHom_eq_smul`).

The component at the maximum is the Morse-side counterpart of the shriek map `i_!` of the inclusion
of a point, and the continuation map along `φ` models the direct map `φ_*` of Barraud, Damian,
Humilière and Oancea. In that reading the last statement is the Morse form of the identity
`i_! φ_* = deg₂(φ) · i_!` for a map of closed manifolds of the same dimension, the mod `2` form of
the naturality of shriek maps under maps of the base (their Proposition 2.12).

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `IsMorseSmaleMap.augment_chain_eq_ncard_preimage_singleton`: for a representing continuation
  chain system with coefficients in a ring whose only unit is `1`, the `0`-chain `T(x₀, x₁)` has
  augmentation `#φ⁻¹ {x₁}`.
* `IsMorseSmaleMap.augment_chain_eq_of_singularHomologyMap_eq_smul`: under the same hypotheses,
  if `φ_* μ = d • ν` then the `0`-chain `T(x₀, x₁)` has augmentation `d`.
* `IsMorseSmaleMap.augmentation_sum_eq_ncard_preimage_singleton`: for a representing continuation
  chain system with coefficients in a ring whose only unit is `1`, `ε(c) = #φ⁻¹ {x₁}`.
* `IsMorseSmaleMap.singularHomologyMap_eq_augmentation_smul`: for a representing continuation chain
  system with coefficients in a ring whose only unit is `1`, `φ_* μ = ε(c) • ν`.
* `IsMorseSmaleMap.coe_dgMorseMaxComponent_homologyMap_dgMorseComplexContinuationHom_eq_smul`: for
  a DG local system with trivial monodromy on homology, the continuation map along `φ` multiplies
  the component at the maximum by the mod `2` degree of `φ`.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §2.4 (Proposition 2.12).
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapter 6 (continuation and
  direct maps).
* J. W. Milnor, *Topology from the Differentiable Viewpoint*, University Press of Virginia, 1965,
  §4 (the degree mod 2).
-/

public section

noncomputable section

open CategoryTheory Set HomologicalComplex Module
open scoped ContDiff Manifold

namespace TauCeti

namespace IsAdaptedPseudoGradient

namespace IsMorseSmaleMap

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {M' : Type} [TopologicalSpace M'] [ChartedSpace E' M'] [IsManifold 𝓘(ℝ, E') ∞ M']
  [CompactSpace M'] [T2Space M'] [ConnectedSpace M']
  {f₀ : M → ℝ} {f₁ : M' → ℝ} {X₀ : (x : M) → TangentSpace 𝓘(ℝ, E) x}
  {X₁ : (x : M') → TangentSpace 𝓘(ℝ, E') x} {ι : Type} [Countable ι]
  {hX₀ : IsAdaptedPseudoGradient f₀ X₀} {φ : C(M, M')} {hX₁ : IsAdaptedPseudoGradient f₁ X₁}
  (h : IsMorseSmaleMap hX₀ hX₁ φ) (hφ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') 1 φ)
  (h₀ : hX₀.IsMorseSmale) (h₁ : hX₁.IsMorseSmale) (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
  (hf₁ : IsMorse 𝓘(ℝ, E') f₁) {c₀ c₁ : ι → ℝ}
  (hc₀ : ∀ i (x : criticalPoints 𝓘(ℝ, E) f₀), c₀ i ≠ f₀ x)
  (hc₁ : ∀ i (x : criticalPoints 𝓘(ℝ, E') f₁), c₁ i ≠ f₁ x)
  (hdense₀ : ∀ x y : criticalPoints 𝓘(ℝ, E) f₀, Ioo (f₀ y) (f₀ x) ⊆ closure (range c₀))
  (hdense₁ : ∀ x y : criticalPoints 𝓘(ℝ, E') f₁, Ioo (f₁ y) (f₁ x) ⊆ closure (range c₁))
  {Y : Type} [TopologicalSpace Y] {θ : C(M', Y)} {y₀ : Y}
  (hθ₀ : ∀ x : criticalPoints 𝓘(ℝ, E) f₀, θ (φ x) = y₀)
  (hθ₁ : ∀ x : criticalPoints 𝓘(ℝ, E') f₁, θ x = y₀)
  {K : Type} [CommRing K] [Subsingleton Kˣ] [Fintype (criticalPoints 𝓘(ℝ, E) f₀)]
  [Fintype (criticalPoints 𝓘(ℝ, E') f₁)]
  {S₀ : TwistingChainSystem
    (M := fun x y : criticalPoints 𝓘(ℝ, E) f₀ ↦ TopCat.of (hX₀.morseBrokenTrajectorySpace c₀ x y))
    (fun x : criticalPoints 𝓘(ℝ, E) f₀ ↦ (manifoldMorseIndex 𝓘(ℝ, E) f₀ x : ℤ))
    (hX₀.morseBrokenTrajectorySpaceComp hc₀) K}
  {S₁ : TwistingChainSystem
    (M := fun x y : criticalPoints 𝓘(ℝ, E') f₁ ↦ TopCat.of (hX₁.morseBrokenTrajectorySpace c₁ x y))
    (fun x : criticalPoints 𝓘(ℝ, E') f₁ ↦ (manifoldMorseIndex 𝓘(ℝ, E') f₁ x : ℤ))
    (hX₁.morseBrokenTrajectorySpaceComp hc₁) K}
  {νT : ∀ (x : criticalPoints 𝓘(ℝ, E) f₀) (y : criticalPoints 𝓘(ℝ, E') f₁),
    ((TopPair.ofSubset
      (X := TopCat.of (hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ x y))
      (hX₀.morseContinuationSpaceBoundary φ hX₁ hf₁ c₀ c₁ x y)).cubicalChainComplex K).homology
      ((manifoldMorseIndex 𝓘(ℝ, E) f₀ x : ℤ) - manifoldMorseIndex 𝓘(ℝ, E') f₁ y).toNat}
  {T : ContinuationChainSystem
    (N := fun (x : criticalPoints 𝓘(ℝ, E) f₀) (y : criticalPoints 𝓘(ℝ, E') f₁) ↦
      TopCat.of (hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ x y))
    (fun (x y : criticalPoints 𝓘(ℝ, E) f₀) (z : criticalPoints 𝓘(ℝ, E') f₁) ↦
      hX₀.morseContinuationSpaceSourceComp φ hX₁ hf₁ hc₀ x y z)
    (fun (x : criticalPoints 𝓘(ℝ, E) f₀) (y z : criticalPoints 𝓘(ℝ, E') f₁) ↦
      hX₀.morseContinuationSpaceTargetComp φ hX₁ hf₁ hc₁ x y z) S₀ S₁}
  (hT : T.IsRepresenting
    (N := fun (x : criticalPoints 𝓘(ℝ, E) f₀) (y : criticalPoints 𝓘(ℝ, E') f₁) ↦
      TopCat.of (hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ x y))
    (fun x y ↦ hX₀.morseContinuationSpaceBoundary φ hX₁ hf₁ c₀ c₁ x y) νT)
  {x₀ : criticalPoints 𝓘(ℝ, E) f₀} {x₁ : criticalPoints 𝓘(ℝ, E') f₁}
  (hmax₁ : manifoldMorseIndex 𝓘(ℝ, E') f₁ x₁ = finrank ℝ E')
  (hdim : finrank ℝ E = finrank ℝ E')
  (hx₀ : ∀ x : criticalPoints 𝓘(ℝ, E) f₀, manifoldMorseIndex 𝓘(ℝ, E) f₀ x = finrank ℝ E →
    x = x₀)
  (hmax₀ : manifoldMorseIndex 𝓘(ℝ, E) f₀ x₀ = finrank ℝ E)
  (hνT : IsFundamentalClassRel (νT x₀ x₁))
  {μ : ((TopCat.toSSet.obj (TopCat.of M)).homology (ModuleCat.of K K) (finrank ℝ E) :
    ModuleCat K)} (hμ : IsFundamentalClass μ)
  {ν : ((TopCat.toSSet.obj (TopCat.of M')).homology (ModuleCat.of K K) (finrank ℝ E) :
    ModuleCat K)} (hν : IsFundamentalClass ν)

omit [ConnectedSpace M'] [Countable ι] in
include h hφ h₀ h₁ hf₀ hT hmax₁ hdim hx₀ hmax₀ hνT in
/-- **The chain between the maxima counts the fibre over the maximum.** Let `φ : M → M'` be a
Morse–Smale map of class `C¹` between closed manifolds of the same dimension `n`, let `x₀` be the
only critical point of `f₀` of index `n` and `x₁` a critical point of `f₁` of index `n`, and let `T`
be a continuation chain system along `φ` representing fundamental classes of the continuation
spaces, with coefficients in a commutative ring `K` whose only unit is `1`, such as `ZMod 2`. Then
the `0`-dimensional part of the chain `T(x₀, x₁)` has as augmentation the number of points of the
fibre `φ⁻¹ {x₁}`. -/
theorem augment_chain_eq_ncard_preimage_singleton :
    NormalizedCubicalChain.augment _ K (T.chain x₀ x₁ 0) = ((φ ⁻¹' {(x₁ : M')}).ncard : K) := by
  rw [NormalizedCubicalChain.augment_eq_sum_zeroEquiv]
  -- The configurations from `x₀` to `x₁` are the points of `φ⁻¹ {x₁}`.
  rw [← Nat.card_coe_set_eq, ← h.natCard_morseContinuationSpace_eq_natCard_preimage_singleton h₀
    h₁ hf₀ hdim (fun a ha hind ↦ congrArg Subtype.val (hx₀ ⟨a, ha⟩ hind)) hmax₁ (hf₁ := hf₁)
    (c₀ := c₀) (c₁ := c₁)]
  rcases subsingleton_or_nontrivial K with hK | hK
  · exact Subsingleton.elim _ _
  -- Every configuration has the nonzero coefficient `1`, so the support is everything.
  have ha := h.zeroEquiv_chain_apply_eq_one_of_isRepresenting h₀ h₁ hf₀ hφ K hT
    (by rw [hmax₀, hmax₁, hdim]) hνT
  have hsupp : ((NormalizedCubicalChain.zeroEquiv _ K (T.chain x₀ x₁ 0)).support :
      Set (hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ x₀ x₁)) = univ :=
    eq_univ_of_forall fun u ↦ by simp [ha u]
  rw [← ncard_univ, ← hsupp]
  simp [Finsupp.sum, ha]

omit [ConnectedSpace M'] in
include h hφ h₀ h₁ hf₀ hT hmax₁ hdim hx₀ hmax₀ hνT in
/-- **The augmentation counts the fibre over the maximum.** Let `φ : M → M'` be a Morse–Smale map
of class `C¹` between closed manifolds of the same dimension `n`, let `x₀` be the only critical
point of `f₀` of index `n` and `x₁` a critical point of `f₁` of index `n`, and let `T` be a
continuation chain system along `φ` representing fundamental classes of the continuation spaces,
with coefficients in a commutative ring `K` whose only unit is `1`, such as `ZMod 2`. Then the
element `c = ∑_u r_u [θ ∘ γ_u]` of the group ring by which the continuation map multiplies the
component at the maximum has as augmentation the number of points of the fibre `φ⁻¹ {x₁}`. -/
theorem augmentation_sum_eq_ncard_preimage_singleton :
    MonoidAlgebra.augmentation K (FundamentalGroup Y y₀)
        ((NormalizedCubicalChain.zeroEquiv _ K (T.chain x₀ x₁ 0)).sum fun u r ↦
          MonoidAlgebra.single (MooreLoopSpace.fundamentalGroupHom y₀
            (hX₀.morseContinuationEvaluation φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθ₁
              x₀ x₁ u)) r) =
      ((φ ⁻¹' {(x₁ : M')}).ncard : K) := by
  rw [map_finsuppSum]
  simp only [MonoidAlgebra.augmentation_single]
  rw [← NormalizedCubicalChain.augment_eq_sum_zeroEquiv]
  exact h.augment_chain_eq_ncard_preimage_singleton hφ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hT hmax₁ hdim hx₀ hmax₀
    hνT

omit [Countable ι] in
include h hφ h₀ h₁ hf₀ hT hmax₁ hdim hx₀ hmax₀ hνT hμ hν in
/-- **The chain between the maxima counts the mod 2 degree.** Under the hypotheses of
`IsMorseSmaleMap.augment_chain_eq_ncard_preimage_singleton`, with `M'` connected, let `d` be the
degree of `φ` with coefficients in `K`, `φ_* μ = d • ν` for the fundamental classes `μ` of `M` and
`ν` of `M'`. Then the `0`-dimensional part of the chain `T(x₀, x₁)` has augmentation `d`. -/
theorem augment_chain_eq_of_singularHomologyMap_eq_smul {d : K}
    (hd : (((AlgebraicTopology.singularHomologyFunctor (ModuleCat K) (finrank ℝ E)).obj
        (ModuleCat.of K K)).map (TopCat.ofHom φ)).hom μ = d • ν) :
    NormalizedCubicalChain.augment _ K (T.chain x₀ x₁ 0) = d := by
  rw [h.augment_chain_eq_ncard_preimage_singleton hφ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hT hmax₁ hdim hx₀ hmax₀
    hνT]
  -- The maximum `x₁` is a regular value of `φ`, so the number of its preimages is the degree,
  -- which is unique since `ν` is a fundamental class.
  exact (IsFundamentalClass.existsUnique_eq_smul hdim.symm hν _).unique
    (IsRegularValue.singularHomologyMap_eq_ncard_smul rfl hdim.symm K hφ
      (h.isRegularValue_of_manifoldMorseIndex_eq_finrank x₁.property hmax₁) hμ hν) hd

include h hφ h₀ h₁ hf₀ hT hmax₁ hdim hx₀ hmax₀ hνT hμ hν in
/-- **The configurations between the maxima count the mod 2 degree.** Let `φ : M → M'` be a
Morse–Smale map of class `C¹` between closed manifolds of the same dimension `n`, with `M'`
connected, let `x₀` be the only critical point of `f₀` of index `n` and `x₁` a critical point of
`f₁` of index `n`, and let `T` be a continuation chain system along `φ` representing fundamental
classes of the continuation spaces, with coefficients in a commutative ring `K` whose only unit is
`1`, such as `ZMod 2`. Then the element `c = ∑_u r_u [θ ∘ γ_u]` of the group ring by which the
continuation map multiplies the component at the maximum has as augmentation the degree of `φ`
with coefficients in `K`: `φ_* μ = ε(c) • ν` for the fundamental classes `μ` of `M` and `ν` of
`M'`. -/
theorem singularHomologyMap_eq_augmentation_smul :
    (((AlgebraicTopology.singularHomologyFunctor (ModuleCat K) (finrank ℝ E)).obj
        (ModuleCat.of K K)).map (TopCat.ofHom φ)).hom μ =
      MonoidAlgebra.augmentation K (FundamentalGroup Y y₀)
        ((NormalizedCubicalChain.zeroEquiv _ K (T.chain x₀ x₁ 0)).sum fun u r ↦
          MonoidAlgebra.single (MooreLoopSpace.fundamentalGroupHom y₀
            (hX₀.morseContinuationEvaluation φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθ₁
              x₀ x₁ u)) r) • ν := by
  rw [h.augmentation_sum_eq_ncard_preimage_singleton hφ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀
    hθ₁ hT hmax₁ hdim hx₀ hmax₀ hνT]
  -- The maximum `x₁` is a regular value of `φ`, so the number of its preimages is the degree.
  exact IsRegularValue.singularHomologyMap_eq_ncard_smul rfl hdim.symm K hφ
    (h.isRegularValue_of_manifoldMorseIndex_eq_finrank x₁.property hmax₁) hμ hν

include h hφ h₀ h₁ hf₀ hT hmax₁ hdim hx₀ hmax₀ hνT hμ hν in
/-- **The continuation map along `φ` multiplies the component at the maximum by the mod 2
degree.** Under the hypotheses of `IsMorseSmaleMap.singularHomologyMap_eq_augmentation_smul`, let
`𝓕` be a DG local system on whose homology the fundamental group acts trivially, as it does when
`Y` is simply connected, and let `d` be the degree of `φ` with coefficients in `K`,
`φ_* μ = d • ν`. Then the continuation map along `φ` sends a class `α` whose component at the
maximum is `m` to one whose component at the maximum is `d • m`, the component of `d • α`.
Reading the component at the maximum as the shriek map `i_!` of the inclusion of a point (an
identification not formalized here), over `ZMod 2` this is the Morse form of the identity
`i_! φ_* = deg₂(φ) · i_!`. -/
theorem coe_dgMorseMaxComponent_homologyMap_dgMorseComplexContinuationHom_eq_smul
    (𝓕 : DGLocalSystem Y y₀ K) [𝓕.isDGRightModule.cohomologyRepresentation.IsTrivial] {d : K}
    (hd : (((AlgebraicTopology.singularHomologyFunctor (ModuleCat K) (finrank ℝ E)).obj
        (ModuleCat.of K K)).map (TopCat.ofHom φ)).hom μ = d • ν)
    {k : ℤ} (α : (hX₀.dgMorseComplex (θ := θ.comp φ) hf₀ hdense₀ hθ₀ hc₀ S₀ 𝓕).homology k) :
    (hX₁.dgMorseMaxComponent hf₁ hdense₁ hθ₁ hc₁ S₁ 𝓕 hmax₁ k
        ((homologyMap (hX₀.dgMorseComplexContinuationHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀
          hdense₁ hθ₀ hθ₁ T 𝓕) k).hom α) : 𝓕.isDGRightModule.Cohomology) =
      (hX₀.dgMorseMaxComponent (θ := θ.comp φ) hf₀ hdense₀ hθ₀ hc₀ S₀ 𝓕 hmax₀ k (d • α) :
        𝓕.isDGRightModule.Cohomology) := by
  -- Only `x₀` has an entry into `x₁`, and the group ring acts through the augmentation.
  rw [coe_dgMorseMaxComponent_homologyMap_dgMorseComplexContinuationHom hX₀ φ hX₁ h₀ h₁ hf₀ hf₁ hc₀
      hc₁ hdense₀ hdense₁ hθ₀ hθ₁ T 𝓕 hmax₀ hmax₁ hdim (fun x hx hne ↦ absurd (hx₀ x hx) hne) α]
  refine (𝓕.isDGRightModule.cohomologyAction_groupAlgebraToLoopChainCohomology_of_isTrivial _
    _).trans ?_
  -- The augmentation is the degree, which is unique since `ν` is a fundamental class.
  rw [(IsFundamentalClass.existsUnique_eq_smul hdim.symm hν _).unique
    (h.singularHomologyMap_eq_augmentation_smul hφ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθ₁
      hT hmax₁ hdim hx₀ hmax₀ hνT hμ hν) hd]
  -- `d • ↑m = ↑(d • m)` is the definition of the scalar action on a submodule
  -- (`Submodule.coe_smul`); rewriting with that lemma would synthesize the scalar action of `K` on
  -- `H(𝓕)`, which exceeds the instance budget, so the step is closed by `exact`.
  exact congrArg Subtype.val
    ((hX₀.dgMorseMaxComponent (θ := θ.comp φ) hf₀ hdense₀ hθ₀ hc₀ S₀ 𝓕 hmax₀ k).map_smul d α).symm

end IsMorseSmaleMap

end IsAdaptedPseudoGradient

end TauCeti
