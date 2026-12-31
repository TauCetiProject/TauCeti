/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.DG.TopColumn.Umkehr.Representing
public import TauCeti.Geometry.Manifold.Morse.DG.TrivialFibration.TopColumn

/-!
# The shriek map of a point on cross products

Let `φ : M → M'` be a Morse–Smale map between compact boundaryless manifolds carrying Morse
functions `f₀` and `f₁`, where `-f₀` has a single critical point `x_max`, as for the inclusion
`i : {m} → M'` of a point, so that the DG Morse Umkehr map along `φ`
(`TauCeti.IsAdaptedPseudoGradient.dgMorseComplexUmkehrHom`) is the shriek map
`i_! : H_*(M'; 𝓕) → H_{* - n'}(i^* 𝓕)`. Barraud, Damian, Humilière and Oancea say that a class
`v` lives over the fundamental class of `M'` when `i_! v ≠ 0` (Definition 2.3). Let `z_max` be the
critical point of `-f₁` of top index whose basin contains `φ x_max`, and `T` a continuation chain
system representing classes of the continuation spaces, fundamental from `x_max` to `z_max`.

Let `𝓕` be a DG local system on which the chains on the loops act through their augmentation, such
as the chains `C_*(F)` on the fibre of the trivial fibration `Y × F → Y`. Then the DG Morse complex
of `-f₁` with coefficients in `𝓕` contains the cross products `α × b` of cycles `α` of `𝓕` and
cycles `b` of the free complex `𝒦 = R ⊗ ⟨Crit (-f₁)⟩` of the augmented Barraud–Cornea cocycle
(`TauCeti.TwistingCocycle.crossChain`). When the coefficient `b(z_max)` is a unit, as for a
chain `b` representing the fundamental class of `M'`, the shriek map kills a class sent to
`[α × b]` by a morphism of coefficients injective on cohomology exactly when `α` is a boundary
(`shiftMap_dgMorseComplexUmkehrHom_eq_zero_iff_of_homologyMap_eq_homologyπ_crossChain`): the
component at the maximum detects `i_!`
(`IsMorseSmaleMap.shiftMap_dgMorseComplexUmkehrHom_eq_zero_iff`), and the component at the
maximum of such a class is the class of `b(z_max) α`
(`cohomologyMap_dgMorseMaxComponent_of_homologyMap_eq_homologyπ_crossChain`, in the namespace
`TauCeti.IsAdaptedPseudoGradient`). If the morphism is a quasi-isomorphism and `α` is not a
boundary, such a class exists
(`exists_homologyMap_eq_homologyπ_crossChain_and_shiftMap_dgMorseComplexUmkehrHom_ne_zero`).

Over a ring whose only unit is `1`, such as `ZMod 2`, the Umkehr map keeps the component at the
maximum, read through a morphism to a system on which the loops act through their augmentation
(`cohomologyMap_coe_dgMorseMaxComponent_shiftMap_dgMorseComplexUmkehrHom_eq_of_subsingleton_units`,
in the namespace `TauCeti.IsAdaptedPseudoGradient.IsMorseSmaleMap`). So, for any Morse–Smale map
`φ`, without assuming that `x_max` is the only critical point of `-f₀`, the component at `x_max`
of the Umkehr map `φ_! v`, sent by the morphism to the cohomology of `𝓕`, is the class of `α`
(`cohomologyMap_dgMorseMaxComponent_shiftMap_dgMorseComplexUmkehrHom_of_eq_homologyπ_crossChain`).
For the inclusion of a point, where `x_max` is the only critical point of `-f₀`, `φ_!` is the
shriek map `i_!` and this component determines `i_! v`; for the trivial fibration below, with
transport as the morphism, it reads `i_!([B] × α) = α`.

Over any ring, the shriek map is also computed on these classes, not only detected. The entry of
the cochain continuation cocycle from `z_max` to `x_max` acts on `𝓕` through its augmentation,
which is the augmentation `c` of the `0`-chain of `T` on the continuation space from `x_max` to
`z_max`, a single point. So, for a class `v` of degree `k` sent by `ψ` to `[α × b]`, the component
at `x_max` of `φ_! v`, carried to the cohomology of `𝓕` by `ψ`, is
`(-1)^(n' k) (-1)^(n (k + n' - n)) [c b(z_max) α]`, where `n` and `n'` are the dimensions of `M`
and `M'`
(`cohomologyMap_dgMorseMaxComponent_shiftMap_dgMorseComplexUmkehrHom_of_homologyMap_eq_crossChain`).
For the inclusion of a point the component at its single critical point is a bijection
(`TauCeti.IsAdaptedPseudoGradient.bijective_dgMorseMaxComponent_of_forall_eq`), so when `ψ` is
injective in cohomology this pins down `i_! v` through `ψ`: `ψ(m₀(i_! v))` is the class above.

For the trivial fibration, the DG local system of the fibration theorem is not `C_*(F)` but the
chains `C_*(F')` on the fibre of its Moore-path replacement, which transport to `C_*(F)` by a
quasi-isomorphism (`TauCeti.isQuasiIso_transportLocalSystemHom`). The classes `[B] × α` of the
trivial fibration are the classes with coefficients in `C_*(F')` that transport sends to
`[α × b]`, for a cycle `α` of `C_*(F)`. Such a class lives over the fundamental class exactly when
`α` is not a boundary
(`shiftMap_dgMorseComplexUmkehrHom_eq_zero_iff_of_transportLocalSystemHom_fst_eq_crossChain`),
and for every cycle `α` that is not a boundary such a class exists
(`exists_transportLocalSystemHom_fst_eq_crossChain_and_shiftMap_dgMorseComplexUmkehrHom_ne_zero`).

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient.IsMorseSmaleMap`:

* `shiftMap_dgMorseComplexUmkehrHom_eq_zero_iff_of_homologyMap_eq_homologyπ_crossChain`: the
  shriek map of a point kills a class sent to `[α × b]`, with `b(z_max)` a unit, exactly when `α`
  is a boundary.
* `exists_homologyMap_eq_homologyπ_crossChain_and_shiftMap_dgMorseComplexUmkehrHom_ne_zero`: for a
  quasi-isomorphism of coefficients and a cycle `α` that is not a boundary, a class sent to
  `[α × b]` exists and lives over the fundamental class.
* `cohomologyMap_dgMorseMaxComponent_shiftMap_dgMorseComplexUmkehrHom_of_eq_homologyπ_crossChain`:
  over a ring whose only unit is `1`, the component at `x_max` of the Umkehr map of a class sent to
  `[α × b]` is sent to the class of `α`; when the morphism is transport (a quasi-isomorphism,
  `TauCeti.isQuasiIso_transportLocalSystemHom`) and `x_max` is the only critical point of `-f₀`,
  this reads `i_!([B] × α) = α`.
* `cohomologyMap_dgMorseMaxComponent_shiftMap_dgMorseComplexUmkehrHom_of_homologyMap_eq_crossChain`:
  the component at the maximum of the image under `φ_!` of a class sent to `[α × b]` is
  `± [c b(z_max) α]`.
* `shiftMap_dgMorseComplexUmkehrHom_eq_zero_iff_of_transportLocalSystemHom_fst_eq_crossChain`: the
  iff for the trivial fibration, through transport `C_*(F') → C_*(F)`.
* `exists_transportLocalSystemHom_fst_eq_crossChain_and_shiftMap_dgMorseComplexUmkehrHom_ne_zero`:
  for the trivial fibration, the class `[B] × α` of a cycle `α` of the fibre that is not a boundary
  exists and lives over the fundamental class.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §2.4 (Definition 2.3, Example 2.4 and
  Proposition 2.5).
-/

public section

noncomputable section

open CategoryTheory MulOpposite Set Module HomologicalComplex
open scoped ContDiff Manifold

namespace TauCeti

namespace IsAdaptedPseudoGradient

universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {M' : Type u} [TopologicalSpace M'] [ChartedSpace E' M'] [IsManifold 𝓘(ℝ, E') ∞ M']
  [CompactSpace M'] [T2Space M']
  {f₀ : M → ℝ} {f₁ : M' → ℝ} {X₀ : (x : M) → TangentSpace 𝓘(ℝ, E) x}
  {X₁ : (x : M') → TangentSpace 𝓘(ℝ, E') x} {ι : Type u} [Countable ι]

variable {hX₀ : IsAdaptedPseudoGradient f₀ X₀} {φ : C(M, M')}
  {hX₁ : IsAdaptedPseudoGradient f₁ X₁}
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
  {xmax : criticalPoints 𝓘(ℝ, E) (-f₀)}
  (hxmax : manifoldMorseIndex 𝓘(ℝ, E) (-f₀) xmax = finrank ℝ E)
  {zmax : criticalPoints 𝓘(ℝ, E') (-f₁)}
  (hzmax : manifoldMorseIndex 𝓘(ℝ, E') (-f₁) zmax = finrank ℝ E')
  {μ : ∀ (x : criticalPoints 𝓘(ℝ, E) f₀) (y : criticalPoints 𝓘(ℝ, E') f₁),
    ((TopPair.ofSubset (X := TopCat.of (hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ x y))
      (hX₀.morseContinuationSpaceBoundary φ hX₁ hf₁ c₀ c₁ x y)).cubicalChainComplex R).homology
      ((manifoldMorseIndex 𝓘(ℝ, E) f₀ x : ℤ) - manifoldMorseIndex 𝓘(ℝ, E') f₁ y).toNat}

/-- The levels of `-f₁`, dense between its critical values. -/
local notation "𝔡" => fun x y ↦ Ioo_neg_apply_subset_closure_range_neg hdense₁
  (Set.equivOfEq criticalPoints_neg x) y

/-- The map `θ` sends the critical points of `-f₁` to `y₀`. -/
local notation "𝔱" => fun x ↦ hθ (Set.equivOfEq criticalPoints_neg x)

/-- The Barraud–Cornea cocycle of `-f₁` and the backward reading of `S₁`. -/
local notation "𝔪" => IsAdaptedPseudoGradient.barraudCorneaCocycle
  (IsAdaptedPseudoGradient.neg hX₁ hf₁) (IsMorse.neg hf₁) 𝔡 𝔱
  (neg_apply_ne_of_forall_criticalPoints_ne hc₁)
  (IsAdaptedPseudoGradient.negMorseTwistingChainSystem hX₁ hf₁ hc₁ S₁)

/-- The free complex `R ⊗ ⟨Crit (-f₁)⟩` of the augmented Barraud–Cornea cocycle of `-f₁`. -/
local notation "𝒞" => TwistingCocycle.twistedCochainComplex
  (TwistingCocycle.map (loopChainAugmentation Y y₀ R) 𝔪) (0 : R →ₗ[R] R)
  (IsDGAlgebra.isDGRightModule (isDGAlgebra_trivialGrading R))

/-- Chains of the free complex of the augmented cocycle of `-f₁` as functions on its critical
points. -/
local notation "ℰ" => twistedCochainComplexXEquiv
  (TwistingCocycle.mem_graded (TwistingCocycle.map (loopChainAugmentation Y y₀ R) 𝔪))
  (TwistingCocycle.twisting (TwistingCocycle.map (loopChainAugmentation Y y₀ R) 𝔪))
  (IsDGAlgebra.isDGRightModule (isDGAlgebra_trivialGrading R))

/-- The DG Morse complex of `-f₁` with coefficients in a DG local system. -/
local notation "𝔇" => IsAdaptedPseudoGradient.dgMorseComplex
  (IsAdaptedPseudoGradient.neg hX₁ hf₁) (IsMorse.neg hf₁) 𝔡 𝔱
  (neg_apply_ne_of_forall_criticalPoints_ne hc₁)
  (IsAdaptedPseudoGradient.negMorseTwistingChainSystem hX₁ hf₁ hc₁ S₁)

namespace IsMorseSmaleMap

variable (h : IsMorseSmaleMap hX₀ hX₁ φ)

section TrivialAction

variable {𝓕 𝓖 : DGLocalSystem.{u} Y y₀ R}
  (h𝓕 : ∀ (a : loopChainAlgebra Y y₀ R) (β : 𝓕), op a • β = loopChainAugmentation Y y₀ R a • β)
  (ψ : 𝓖 ⟶ 𝓕)

include h h₀ h₁ hf₀ hxmax hzmax in
/-- **The shriek map of a point on cross products.** Let `-f₀` have a single critical point
`x_max`, so that the Umkehr map along the Morse–Smale map `φ` is the shriek map `i_!` of the
inclusion of a point, and let `T` represent classes `μ` of the continuation spaces, fundamental
from `x_max` to the critical point `z_max` of `-f₁` of top index whose basin contains `φ x_max`.
Let the loops act on `𝓕` through their augmentation, let `α` be a cycle of `𝓕` and `b` a cycle of
the free complex of the augmented Barraud–Cornea cocycle of `-f₁` whose coefficient `b(z_max)` is a
unit. If a morphism `ψ : 𝓖 → 𝓕` injective on cohomology sends a class `v` to the class of the
cross product `α × b`, then `i_! v = 0` exactly when `α` is a boundary of `𝓕`. -/
theorem shiftMap_dgMorseComplexUmkehrHom_eq_zero_iff_of_homologyMap_eq_homologyπ_crossChain
    (hψ : Function.Injective (DGRightModuleHom.cohomologyMap ψ))
    (hall : ∀ x : criticalPoints 𝓘(ℝ, E) (-f₀), x = xmax)
    (hT : T.IsRepresenting
      (N := fun (x : criticalPoints 𝓘(ℝ, E) f₀) (y : criticalPoints 𝓘(ℝ, E') f₁) ↦
        TopCat.of (hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ x y))
      (fun x y ↦ hX₀.morseContinuationSpaceBoundary φ hX₁ hf₁ c₀ c₁ x y) μ)
    (hμ : IsFundamentalClassRel
      (μ (Set.equivOfEq criticalPoints_neg xmax) (Set.equivOfEq criticalPoints_neg zmax)))
    (hφ : φ xmax ∈ hX₁.flow.stableSet zmax) {p q k : ℤ} (hpq : p + q = k)
    {α : 𝓕.toCochainComplex.X p} {b : (𝒞).X q}
    (hα : (𝓕.toCochainComplex.d p (p + 1)).hom α = 0) (hb : ((𝒞).d q (q + 1)).hom b = 0)
    (hu : IsUnit ((ℰ q b : criticalPoints 𝓘(ℝ, E') (-f₁) → R) zmax))
    (v : (𝔇 𝓖).homology k)
    (hv : (homologyMap ((𝔪).twistedCochainComplexMap
        𝓖.isDGRightModule 𝓕.isDGRightModule ψ) k).hom v =
      ((𝔇 𝓕).homologyπ k).hom ((𝔇 𝓕).moduleCatCyclesMk
        ((𝔪).crossChain 𝓕.isDGRightModule (loopChainAugmentation Y y₀ R) hpq α b) (k + 1)
          (by simp)
        ((𝔪).d_crossChain_eq_zero 𝓕.isDGRightModule (loopChainAugmentation Y y₀ R) h𝓕 hpq hα
          hb))) :
    ((HomologicalComplex.homologyFunctor _ _ 0).shiftMap
          (hX₀.dgMorseComplexUmkehrHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g
            hg H Tm T 𝓖) k (k + ((finrank ℝ E' : ℤ) - finrank ℝ E)) (add_comm _ _)).hom v = 0 ↔
      (gradedCochainComplexXEquiv p α : 𝓕) ∈ LinearMap.range 𝓕.differential :=
  (h.shiftMap_dgMorseComplexUmkehrHom_eq_zero_iff h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ
      hθ g hg H Tm T 𝓖 hxmax hzmax hall hT hμ hφ v).trans
    ((hX₁.neg hf₁).dgMorseMaxComponent_eq_zero_iff_of_homologyMap_eq_homologyπ_crossChain hf₁.neg
      𝔡 𝔱 (neg_apply_ne_of_forall_criticalPoints_ne hc₁)
      (hX₁.negMorseTwistingChainSystem hf₁ hc₁ S₁) 𝓕 h𝓕 hzmax ψ hψ hpq hα hb hu v hv)

include h h₀ h₁ hf₀ hxmax hzmax in
/-- **Cross products that live over the fundamental class.** Under the hypotheses of
`shiftMap_dgMorseComplexUmkehrHom_eq_zero_iff_of_homologyMap_eq_homologyπ_crossChain`,
let `ψ : 𝓖 → 𝓕` be a quasi-isomorphism and `α` a cycle of `𝓕` that is not a boundary. Then the
DG Morse homology of `-f₁` with coefficients in `𝓖` has a class `v`, sent by `ψ` to the class of
the cross product `α × b`, which lives over the fundamental class: the shriek map `i_!` of the
inclusion of a point does not kill it. -/
theorem exists_homologyMap_eq_homologyπ_crossChain_and_shiftMap_dgMorseComplexUmkehrHom_ne_zero
    (hψ : DGRightModuleCat.IsQuasiIso ψ)
    (hall : ∀ x : criticalPoints 𝓘(ℝ, E) (-f₀), x = xmax)
    (hT : T.IsRepresenting
      (N := fun (x : criticalPoints 𝓘(ℝ, E) f₀) (y : criticalPoints 𝓘(ℝ, E') f₁) ↦
        TopCat.of (hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ x y))
      (fun x y ↦ hX₀.morseContinuationSpaceBoundary φ hX₁ hf₁ c₀ c₁ x y) μ)
    (hμ : IsFundamentalClassRel
      (μ (Set.equivOfEq criticalPoints_neg xmax) (Set.equivOfEq criticalPoints_neg zmax)))
    (hφ : φ xmax ∈ hX₁.flow.stableSet zmax) {p q k : ℤ} (hpq : p + q = k)
    {α : 𝓕.toCochainComplex.X p} {b : (𝒞).X q}
    (hα : (𝓕.toCochainComplex.d p (p + 1)).hom α = 0) (hb : ((𝒞).d q (q + 1)).hom b = 0)
    (hu : IsUnit ((ℰ q b : criticalPoints 𝓘(ℝ, E') (-f₁) → R) zmax))
    (hαd : (gradedCochainComplexXEquiv p α : 𝓕) ∉ LinearMap.range 𝓕.differential) :
    ∃ v : (𝔇 𝓖).homology k,
      (homologyMap ((𝔪).twistedCochainComplexMap
          𝓖.isDGRightModule 𝓕.isDGRightModule ψ) k).hom v =
        ((𝔇 𝓕).homologyπ k).hom ((𝔇 𝓕).moduleCatCyclesMk
          ((𝔪).crossChain 𝓕.isDGRightModule (loopChainAugmentation Y y₀ R) hpq α b) (k + 1)
            (by simp)
          ((𝔪).d_crossChain_eq_zero 𝓕.isDGRightModule (loopChainAugmentation Y y₀ R) h𝓕 hpq hα
            hb)) ∧
      ((HomologicalComplex.homologyFunctor _ _ 0).shiftMap
          (hX₀.dgMorseComplexUmkehrHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g
            hg H Tm T 𝓖) k (k + ((finrank ℝ E' : ℤ) - finrank ℝ E)) (add_comm _ _)).hom v ≠ 0 := by
  obtain ⟨v, hv⟩ :=
    exists_homologyMap_eq_homologyπ_crossChain_and_dgMorseMaxComponent_ne_zero
      (IsAdaptedPseudoGradient.neg hX₁ hf₁) (IsMorse.neg hf₁) 𝔡 𝔱
      (neg_apply_ne_of_forall_criticalPoints_ne hc₁)
      (IsAdaptedPseudoGradient.negMorseTwistingChainSystem hX₁ hf₁ hc₁ S₁) 𝓕 h𝓕 hzmax ψ hψ hpq
      hα hb hu hαd
  -- The shriek map of a point is detected by the component at the maximum, which is nonzero.
  exact ⟨v, hv.1, fun h0 ↦ hv.2 ((h.shiftMap_dgMorseComplexUmkehrHom_eq_zero_iff h₀ h₁ hf₀ hf₁ hc₀
    hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm T 𝓖 hxmax hzmax hall hT hμ hφ v).1 h0)⟩

include h h₀ h₁ hf₀ hxmax hzmax in
/-- **The component at the maximum of the Umkehr map on cross products.** Under the hypotheses of
`shiftMap_dgMorseComplexUmkehrHom_eq_zero_iff_of_homologyMap_eq_homologyπ_crossChain`, but without
`hall` (`x_max` need not be the only critical point of `-f₀`) and with `ψ` not required to be
injective on cohomology, let `1` be the only unit of `R`, as for `ZMod 2`. If a morphism
`ψ : 𝓖 → 𝓕` sends a class `v` to the class of the cross product `α × b`, then the component at
`x_max` of the Umkehr map `φ_! v`, read in the cohomology of `𝓖` and sent by `ψ` to that of `𝓕`,
is the class of `α`. When `x_max` is the only critical point of `-f₀`, as for the inclusion `i`
of a point, `φ_!` is the shriek map `i_!` and this component determines `i_! v`. When moreover
`ψ` is a quasi-isomorphism, as transport is (`TauCeti.isQuasiIso_transportLocalSystemHom`), so
that it identifies the cohomology of `𝓖` with that of `𝓕`, this reads `i_!([B] × α) = α`.

For the trivial fibration `Y × F → Y`, `𝓖` is the DG local system `C_*(F')` of the fibration
theorem, `𝓕` the chains `C_*(F)` on the fibre, and `ψ` transport, a quasi-isomorphism
(`TauCeti.isQuasiIso_transportLocalSystemHom`); the classes `[B] × α` are the classes `v` that
transport sends to `[α × b]`, with `b` a chain representing the fundamental class of `M'`. -/
theorem
    cohomologyMap_dgMorseMaxComponent_shiftMap_dgMorseComplexUmkehrHom_of_eq_homologyπ_crossChain
    [Subsingleton Rˣ]
    (hT : T.IsRepresenting
      (N := fun (x : criticalPoints 𝓘(ℝ, E) f₀) (y : criticalPoints 𝓘(ℝ, E') f₁) ↦
        TopCat.of (hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ x y))
      (fun x y ↦ hX₀.morseContinuationSpaceBoundary φ hX₁ hf₁ c₀ c₁ x y) μ)
    (hμ : IsFundamentalClassRel
      (μ (Set.equivOfEq criticalPoints_neg xmax) (Set.equivOfEq criticalPoints_neg zmax)))
    (hφ : φ xmax ∈ hX₁.flow.stableSet zmax) {p q k : ℤ} (hpq : p + q = k)
    {α : 𝓕.toCochainComplex.X p} {b : (𝒞).X q}
    (hα : (𝓕.toCochainComplex.d p (p + 1)).hom α = 0) (hb : ((𝒞).d q (q + 1)).hom b = 0)
    (hu : IsUnit ((ℰ q b : criticalPoints 𝓘(ℝ, E') (-f₁) → R) zmax))
    (v : (𝔇 𝓖).homology k)
    (hv : (homologyMap ((𝔪).twistedCochainComplexMap
        𝓖.isDGRightModule 𝓕.isDGRightModule ψ) k).hom v =
      ((𝔇 𝓕).homologyπ k).hom ((𝔇 𝓕).moduleCatCyclesMk
        ((𝔪).crossChain 𝓕.isDGRightModule (loopChainAugmentation Y y₀ R) hpq α b) (k + 1)
          (by simp)
        ((𝔪).d_crossChain_eq_zero 𝓕.isDGRightModule (loopChainAugmentation Y y₀ R) h𝓕 hpq hα
          hb))) :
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
              hg H Tm T 𝓖) k (k + ((finrank ℝ E' : ℤ) - finrank ℝ E)) (add_comm _ _)).hom v))) =
      (Submodule.Quotient.mk ⟨(gradedCochainComplexXEquiv p α : 𝓕),
        by simpa using 𝓕.isDGRightModule.smul_gradedCochainComplexXEquiv_mem_cycles hα 1⟩ :
        𝓕.isDGRightModule.Cohomology) := by
  rw [
    cohomologyMap_coe_dgMorseMaxComponent_shiftMap_dgMorseComplexUmkehrHom_eq_of_subsingleton_units
      (h := h) h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm T 𝓕 hxmax hzmax ψ h𝓕 hT
      hμ hφ v,
    (hX₁.neg hf₁).cohomologyMap_dgMorseMaxComponent_of_homologyMap_eq_homologyπ_crossChain hf₁.neg
      𝔡 𝔱 (neg_apply_ne_of_forall_criticalPoints_ne hc₁)
      (hX₁.negMorseTwistingChainSystem hf₁ hc₁ S₁) 𝓕 h𝓕 hzmax ψ hpq hα hb v hv]
  -- The unit coefficient `b(z_max)` is `1`.
  simp_rw [hu.eq_one, one_smul]

include h h₀ h₁ hf₀ hxmax hzmax in
/-- **The value of the shriek map of a point on a cross product.** Let `x_max` be a critical point
of `-f₀` of top index `n`, a minimum of `f₀`, and `z_max` the critical point of `-f₁` of top index
`n'` whose basin contains `φ x_max`, and let `c` be the augmentation of the `0`-chain of `T` on the
continuation space from `x_max` to `z_max`, a single point. Let the loops act on `𝓕` through their
augmentation, `α` be a cycle of `𝓕` and `b` a cycle of the free complex of the augmented
Barraud–Cornea cocycle of `-f₁`. If a morphism `ψ : 𝓖 → 𝓕` sends a class `v` of degree `k` to the
class of the cross product `α × b`, the Umkehr map `φ_!` sends `v` to a class whose component at
`x_max`, carried to the cohomology of `𝓕` by `ψ`, is

`ψ (m₀ (φ_! v)) = (-1)^(n' k) (-1)^(n (k + n' - n)) [c b(z_max) α]`.

For the inclusion of a point, `x_max` is the only critical point of `-f₀`, and the component at it
is a bijection onto the cohomology of the coefficients
(`TauCeti.IsAdaptedPseudoGradient.bijective_dgMorseMaxComponent_of_forall_eq`). Combined with that
bijection and injectivity of `ψ` in cohomology, this determines `i_! v`. For the trivial fibration
`Y × F → Y`, `𝓕` would be the chains `C_*(F)` on the fibre, on which the loops act through their
augmentation (`TauCeti.op_smul_liftingLocalSystem_fst`), `𝓖` the DG local system `C_*(F')` of the
fibration theorem, and `ψ` transport, a quasi-isomorphism
(`TauCeti.isQuasiIso_transportLocalSystemHom`). Over a ring whose only unit is `1`, the unit
`c b(z_max)` and the sign are `1`, as in
`cohomologyMap_dgMorseMaxComponent_shiftMap_dgMorseComplexUmkehrHom_of_eq_homologyπ_crossChain`. -/
theorem
    cohomologyMap_dgMorseMaxComponent_shiftMap_dgMorseComplexUmkehrHom_of_homologyMap_eq_crossChain
    (hφ : φ xmax ∈ hX₁.flow.stableSet zmax) {p q k : ℤ} (hpq : p + q = k)
    {α : 𝓕.toCochainComplex.X p} {b : (𝒞).X q}
    (hα : (𝓕.toCochainComplex.d p (p + 1)).hom α = 0) (hb : ((𝒞).d q (q + 1)).hom b = 0)
    (v : (𝔇 𝓖).homology k)
    (hv : (homologyMap ((𝔪).twistedCochainComplexMap
        𝓖.isDGRightModule 𝓕.isDGRightModule ψ) k).hom v =
      ((𝔇 𝓕).homologyπ k).hom ((𝔇 𝓕).moduleCatCyclesMk
        ((𝔪).crossChain 𝓕.isDGRightModule (loopChainAugmentation Y y₀ R) hpq α b) (k + 1)
          (by simp)
        ((𝔪).d_crossChain_eq_zero 𝓕.isDGRightModule (loopChainAugmentation Y y₀ R) h𝓕 hpq hα
          hb))) :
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
              hg H Tm T 𝓖) k (k + ((finrank ℝ E' : ℤ) - finrank ℝ E)) (add_comm _ _)).hom v))) =
      (((finrank ℝ E' : ℤ) * k).negOnePow *
          ((finrank ℝ E : ℤ) * (k + ((finrank ℝ E' : ℤ) - finrank ℝ E))).negOnePow) •
        (Submodule.Quotient.mk ⟨(NormalizedCubicalChain.augment _ R
            (T.chain (Set.equivOfEq criticalPoints_neg xmax)
              (Set.equivOfEq criticalPoints_neg zmax) 0) *
            (ℰ q b : criticalPoints 𝓘(ℝ, E') (-f₁) → R) zmax) •
              (gradedCochainComplexXEquiv p α : 𝓕),
          𝓕.isDGRightModule.smul_gradedCochainComplexXEquiv_mem_cycles hα _⟩ :
          𝓕.isDGRightModule.Cohomology) := by
  -- Only `z_max` has an entry into `x_max`: from `x_max` the chain of `T` lives over `z_max`.
  have hν (z : criticalPoints 𝓘(ℝ, E') (-f₁))
      (_ : manifoldMorseIndex 𝓘(ℝ, E') (-f₁) z = finrank ℝ E') (hz : z ≠ zmax) :
      (hX₀.morseDirectCochainCocycle φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H
        Tm T).ν (Set.equivOfEq criticalPoints_neg z) (Set.equivOfEq criticalPoints_neg xmax) =
        0 :=
    morseDirectCochainCocycle_ν_eq_zero_of_chain_eq_zero hX₀ φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀
      hdense₁ hθ₀ hθφ hθ g hg H Tm T
      (hf₀.manifoldMorseIndex_equivOfEq_eq_zero_of_neg_eq_finrank hxmax)
      (h.chain_eq_zero_of_mem_stableSet_of_ne h₀ h₁ hf₀ hc₀ hc₁ T
        (hf₀.manifoldMorseIndex_equivOfEq_eq_zero_of_neg_eq_finrank hxmax) hφ
        ((Set.equivOfEq criticalPoints_neg).injective.ne hz))
  -- The Umkehr map multiplies the component at the maximum by the class of that entry, which
  -- `ψ` carries to its action on `𝓕`, through the augmentation.
  rw [coe_dgMorseMaxComponent_shiftMap_dgMorseComplexUmkehrHom hX₀ φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁
      hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm T 𝓖 hxmax hzmax hν v, map_zsmul_unit,
    DGRightModuleHom.cohomologyMap_cohomologyAction,
    cohomologyMap_dgMorseMaxComponent_of_homologyMap_eq_homologyπ_crossChain _ _ _ _ _ _ 𝓕 h𝓕
      hzmax ψ hpq hα hb v hv,
    cohomologyAction_indexClassicalClass_morseDirectCochainCocycle_ν_quotientMk_of_op_smul_eq hX₀ φ
      hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm T 𝓕 hxmax hzmax h𝓕]
  refine congrArg _ (congrArg Submodule.Quotient.mk (Subtype.ext ?_))
  exact (mul_smul _ _ _).symm

end TrivialAction

section TrivialFibration

variable (F : Type u) [TopologicalSpace F]

/-- The chains `C_*(F)` on the fibre of the trivial fibration `Y × F → Y`, on which the loops act
through their augmentation. -/
local notation "𝓛" =>
  liftingLocalSystem (R := R) (MooreLiftingFunction.isTransitive_fst (F := F)) y₀

/-- The DG local system `C_*(F')` of the trivial fibration `Y × F → Y`, the chains on the fibre of
its Moore-path replacement. -/
local notation "𝓕ₜ" => fibrationLocalSystem R (ContinuousMap.fst : C(Y × F, Y)) y₀

include h h₀ h₁ hf₀ hxmax hzmax in
/-- **The trivial fibration: the shriek map of a point on the classes of cross products.** Under
the hypotheses of
`shiftMap_dgMorseComplexUmkehrHom_eq_zero_iff_of_homologyMap_eq_homologyπ_crossChain`,
let `v` be a class of the DG Morse homology of `-f₁` with coefficients in the DG local system
`C_*(F')` of the trivial fibration `Y × F → Y`, sent by transport `C_*(F') → C_*(F)` to the class
of the cross product `α × b` of a cycle `α` of `C_*(F)` and a cycle `b` of the free complex of the
augmented Barraud–Cornea cocycle with `b(z_max)` a unit. Then the shriek map `i_!` of the inclusion
of a point kills `v` exactly when `α` is a boundary. -/
theorem shiftMap_dgMorseComplexUmkehrHom_eq_zero_iff_of_transportLocalSystemHom_fst_eq_crossChain
    (hall : ∀ x : criticalPoints 𝓘(ℝ, E) (-f₀), x = xmax)
    (hT : T.IsRepresenting
      (N := fun (x : criticalPoints 𝓘(ℝ, E) f₀) (y : criticalPoints 𝓘(ℝ, E') f₁) ↦
        TopCat.of (hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ x y))
      (fun x y ↦ hX₀.morseContinuationSpaceBoundary φ hX₁ hf₁ c₀ c₁ x y) μ)
    (hμ : IsFundamentalClassRel
      (μ (Set.equivOfEq criticalPoints_neg xmax) (Set.equivOfEq criticalPoints_neg zmax)))
    (hφ : φ xmax ∈ hX₁.flow.stableSet zmax) {p q k : ℤ} (hpq : p + q = k)
    {α : (𝓛).toCochainComplex.X p} {b : (𝒞).X q}
    (hα : ((𝓛).toCochainComplex.d p (p + 1)).hom α = 0) (hb : ((𝒞).d q (q + 1)).hom b = 0)
    (hu : IsUnit ((ℰ q b : criticalPoints 𝓘(ℝ, E') (-f₁) → R) zmax))
    (v : (𝔇 𝓕ₜ).homology k) :
    -- the right action of the loops on the fibre `{y₀} × F`, needed to elaborate the cross product
    letI := (MooreLiftingFunction.isTransitive_fst (F := F) (B := Y)).mulAction y₀
    letI := (MooreLiftingFunction.isTransitive_fst (F := F) (B := Y)).continuousSMul y₀
    (homologyMap ((𝔪).twistedCochainComplexMap (𝓕ₜ).isDGRightModule (𝓛).isDGRightModule
          (transportLocalSystemHom (MooreLiftingFunction.isTransitive_fst (F := F)) y₀)) k).hom v =
      ((𝔇 𝓛).homologyπ k).hom ((𝔇 𝓛).moduleCatCyclesMk
        ((𝔪).crossChain (𝓛).isDGRightModule (loopChainAugmentation Y y₀ R) hpq α b) (k + 1)
          (by simp)
        ((𝔪).d_crossChain_eq_zero (𝓛).isDGRightModule (loopChainAugmentation Y y₀ R)
          (fun a β ↦ op_smul_liftingLocalSystem_fst y₀ a β) hpq hα hb)) →
    (((HomologicalComplex.homologyFunctor _ _ 0).shiftMap
          (hX₀.dgMorseComplexUmkehrHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g
            hg H Tm T 𝓕ₜ) k (k + ((finrank ℝ E' : ℤ) - finrank ℝ E)) (add_comm _ _)).hom v = 0 ↔
      (gradedCochainComplexXEquiv p α).val ∈
        LinearMap.range (DGRightModuleCat.differential 𝓛)) := by
  let := (MooreLiftingFunction.isTransitive_fst (F := F) (B := Y)).mulAction y₀
  let := (MooreLiftingFunction.isTransitive_fst (F := F) (B := Y)).continuousSMul y₀
  exact fun hv ↦
    h.shiftMap_dgMorseComplexUmkehrHom_eq_zero_iff_of_homologyMap_eq_homologyπ_crossChain h₀ h₁ hf₀
      hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm T hxmax hzmax (𝓕 := 𝓛) (𝓖 := 𝓕ₜ)
      (fun a β ↦ op_smul_liftingLocalSystem_fst y₀ a β)
      (transportLocalSystemHom (MooreLiftingFunction.isTransitive_fst (F := F)) y₀)
      ((DGRightModuleHom.isQuasiIso_iff _).1 (isQuasiIso_transportLocalSystemHom _ y₀)).injective
      hall hT hμ hφ hpq hα hb hu v hv

include h h₀ h₁ hf₀ hxmax hzmax in
/-- **The trivial fibration: `[B] × α` lives over the fundamental class.** Under the hypotheses of
`shiftMap_dgMorseComplexUmkehrHom_eq_zero_iff_of_transportLocalSystemHom_fst_eq_crossChain`, let
`α` be a cycle of the chains `C_*(F)` on the fibre of the trivial fibration `Y × F → Y` that is
not a boundary, and `b` a cycle of the free complex of the augmented Barraud–Cornea cocycle of
`-f₁` with `b(z_max)` a unit, such as a chain representing the fundamental class of `M'`. Then the
DG Morse homology of `-f₁` with coefficients in the DG local system `C_*(F')` of the trivial
fibration has a class `v`, sent by transport `C_*(F') → C_*(F)` to the class of the cross product
`α × b`, which lives over the fundamental class: the shriek map `i_!` of the inclusion of a point
does not kill it. -/
theorem
    exists_transportLocalSystemHom_fst_eq_crossChain_and_shiftMap_dgMorseComplexUmkehrHom_ne_zero
    (hall : ∀ x : criticalPoints 𝓘(ℝ, E) (-f₀), x = xmax)
    (hT : T.IsRepresenting
      (N := fun (x : criticalPoints 𝓘(ℝ, E) f₀) (y : criticalPoints 𝓘(ℝ, E') f₁) ↦
        TopCat.of (hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ x y))
      (fun x y ↦ hX₀.morseContinuationSpaceBoundary φ hX₁ hf₁ c₀ c₁ x y) μ)
    (hμ : IsFundamentalClassRel
      (μ (Set.equivOfEq criticalPoints_neg xmax) (Set.equivOfEq criticalPoints_neg zmax)))
    (hφ : φ xmax ∈ hX₁.flow.stableSet zmax) {p q k : ℤ} (hpq : p + q = k)
    {α : (𝓛).toCochainComplex.X p} {b : (𝒞).X q}
    (hα : ((𝓛).toCochainComplex.d p (p + 1)).hom α = 0) (hb : ((𝒞).d q (q + 1)).hom b = 0)
    (hu : IsUnit ((ℰ q b : criticalPoints 𝓘(ℝ, E') (-f₁) → R) zmax))
    (hαd : (gradedCochainComplexXEquiv p α).val ∉
      LinearMap.range (DGRightModuleCat.differential 𝓛)) :
    -- the right action of the loops on the fibre `{y₀} × F`, needed to elaborate the cross product
    letI := (MooreLiftingFunction.isTransitive_fst (F := F) (B := Y)).mulAction y₀
    letI := (MooreLiftingFunction.isTransitive_fst (F := F) (B := Y)).continuousSMul y₀
    ∃ v : (𝔇 𝓕ₜ).homology k,
      (homologyMap ((𝔪).twistedCochainComplexMap (𝓕ₜ).isDGRightModule (𝓛).isDGRightModule
          (transportLocalSystemHom (MooreLiftingFunction.isTransitive_fst (F := F)) y₀)) k).hom v =
        ((𝔇 𝓛).homologyπ k).hom ((𝔇 𝓛).moduleCatCyclesMk
          ((𝔪).crossChain (𝓛).isDGRightModule (loopChainAugmentation Y y₀ R) hpq α b) (k + 1)
            (by simp)
          ((𝔪).d_crossChain_eq_zero (𝓛).isDGRightModule (loopChainAugmentation Y y₀ R)
            (fun a β ↦ op_smul_liftingLocalSystem_fst y₀ a β) hpq hα hb)) ∧
      ((HomologicalComplex.homologyFunctor _ _ 0).shiftMap
          (hX₀.dgMorseComplexUmkehrHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g
            hg H Tm T 𝓕ₜ) k (k + ((finrank ℝ E' : ℤ) - finrank ℝ E)) (add_comm _ _)).hom v ≠ 0 := by
  let := (MooreLiftingFunction.isTransitive_fst (F := F) (B := Y)).mulAction y₀
  let := (MooreLiftingFunction.isTransitive_fst (F := F) (B := Y)).continuousSMul y₀
  exact h.exists_homologyMap_eq_homologyπ_crossChain_and_shiftMap_dgMorseComplexUmkehrHom_ne_zero
    h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm T hxmax hzmax (𝓕 := 𝓛) (𝓖 := 𝓕ₜ)
    (fun a β ↦ op_smul_liftingLocalSystem_fst y₀ a β)
    (transportLocalSystemHom (MooreLiftingFunction.isTransitive_fst (F := F)) y₀)
    (isQuasiIso_transportLocalSystemHom _ y₀) hall hT hμ hφ hpq hα hb hu hαd

end TrivialFibration

end IsMorseSmaleMap

end IsAdaptedPseudoGradient

end TauCeti
