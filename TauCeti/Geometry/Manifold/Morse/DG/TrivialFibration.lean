/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DG.Twisted.Kunneth
public import TauCeti.Algebra.Homology.DG.Twisted.TrivialAction
public import TauCeti.Geometry.Manifold.Morse.DG.Coefficients
public import TauCeti.Geometry.Manifold.Morse.DG.DegreeZero

/-!
# The DG Morse complex of a trivial fibration

Let `f` be a Morse function on a compact boundaryless manifold `M`, with an adapted
pseudo-gradient, `S` a twisting chain system on its trajectory spaces, and `θ : M → Y` a map
sending every critical point to `y₀`. For the trivial fibration `Y × F → Y`, the DG Morse complex
with coefficients in its DG local system only sees the classical counts of trajectories.

* **The local system.** The lifting function of the projection pairs a path with a constant path,
  so the Moore loops act trivially on the fibre and their chains act on `C_*(F)` through the
  augmentation `ε` (`TauCeti.op_smul_liftingLocalSystem_fst`). Transport from the fibre `F'` of
  the Moore-path replacement is a quasi-isomorphism of DG local systems
  (`TauCeti.isQuasiIso_transportLocalSystemHom`).
* **The twisted complex.** With coefficients `𝓕` on which the chains on the loops act through `ε`,
  the DG Morse complex is the twisted complex of the augmented Barraud–Cornea cocycle `ε ∘ m`
  (`dgMorseComplexTrivialActionIso`). So the DG Morse complex with coefficients in `C_*(F')` is
  quasi-isomorphic to the twisted complex of `ε ∘ m` with coefficients in `C_*(F)`
  (`quasiIso_map_transportLocalSystemHom_fst_comp_dgMorseComplexTrivialActionIso_hom`).
* **The augmented cocycle.** Its entries vanish outside index difference one
  (`TauCeti.TwistingCocycle.map_trivialAction_m_eq_zero`). Between critical points of consecutive
  index, for a chain system giving every trajectory the coefficient `1`, the entry is the number
  of trajectories (`IsMorseSmale.map_trivialAction_barraudCorneaCocycle_m`), and with coefficients
  in `ZMod 2` it is the coefficient of the Morse boundary
  (`IsMorseSmale.map_trivialAction_barraudCorneaCocycle_m_eq_morseBoundaryCoeff`).

The declarations cited without the `TauCeti.` prefix are in the namespace
`TauCeti.IsAdaptedPseudoGradient`. So the DG Morse complex of the trivial fibration is
quasi-isomorphic to the twisted complex of `ε ∘ m` with coefficients in `C_*(F)`. That twisted
complex is the tensor product `C_*(F) ⊗ 𝒦` of the chains on the fibre with the complex `𝒦` of the
augmented counts (`TauCeti.TwistingCocycle.mapTrivialActionTensorIso`), whose differential has the
matrix `ε(m x y)`. With coefficients in `ZMod 2` and a chain system giving every trajectory the
coefficient `1`, the entries `ε(m x y)` between consecutive indices are the coefficients of the
mod-two Morse boundary of `f`.

* **The Künneth theorem.** Over a semisimple ring, for instance a field, the homology of the DG
  Morse complex with coefficients acted on trivially is `⨁_{p + q = n} Hᵖ(𝓕) ⊗ H^q(𝒦)`
  (`dgMorseHomologyTrivialActionKunnethIso`), and so is that of the DG Morse complex of the trivial
  fibration, with `C_*(F)` for `𝓕` (`dgMorseHomologyFstKunnethIso`). Identifying the homology of
  `𝒦` with that of `M` would give `H_*(M) ⊗ H_*(F)`.

The twisting of the Barraud–Cornea cocycle is invisible for this local system, unlike for the
path-loop fibration, where the loops act on their own chains.

## Main definitions

* `TauCeti.IsAdaptedPseudoGradient.dgMorseComplexTrivialActionIso`: with coefficients acted on
  trivially, the DG Morse complex is the twisted complex of the augmented Barraud–Cornea cocycle.
  Its `hom` and `inv` are the identity of the functions on the critical points.
* `TauCeti.IsAdaptedPseudoGradient.dgMorseHomologyTrivialActionKunnethIso`,
  `TauCeti.IsAdaptedPseudoGradient.dgMorseHomologyFstKunnethIso`: the Künneth isomorphisms over a
  semisimple ring, for coefficients acted on trivially and for the trivial fibration.

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `quasiIso_map_transportLocalSystemHom_fst_comp_dgMorseComplexTrivialActionIso_hom`: the DG Morse
  complex of the trivial fibration is quasi-isomorphic to the twisted complex of the augmented
  Barraud–Cornea cocycle with coefficients in the chains on the fibre.
* `IsMorseSmale.map_trivialAction_barraudCorneaCocycle_m`: between consecutive indices the augmented
  entry counts trajectories.
* `IsMorseSmale.map_trivialAction_barraudCorneaCocycle_m_eq_morseBoundaryCoeff`: modulo two it is
  the coefficient of the Morse boundary.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapter 7.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §2.1.
-/

public section

noncomputable section

open CategoryTheory MulOpposite Set
open scoped ContDiff Manifold

namespace TauCeti

universe u uM

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {ι : Type*}

namespace IsAdaptedPseudoGradient

variable (hX : IsAdaptedPseudoGradient f X) {c : ι → ℝ} (hf : IsMorse 𝓘(ℝ, E) f)
  (hdense : ∀ x y : criticalPoints 𝓘(ℝ, E) f, Ioo (f y) (f x) ⊆ closure (range c))
  [Fintype (criticalPoints 𝓘(ℝ, E) f)]

/-! ### Coefficients acted on trivially -/

section TrivialAction

variable {Y : Type*} [TopologicalSpace Y] {θ : C(M, Y)} {y₀ : Y}
  (hθ : ∀ x : criticalPoints 𝓘(ℝ, E) f, θ x = y₀)
  (hc : ∀ i (x : criticalPoints 𝓘(ℝ, E) f), c i ≠ f x) {R : Type*} [CommRing R]
  (S : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ, E) f ↦
    (manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ)) (hX.morseBrokenTrajectorySpaceComp hc) R)

/-- **The DG Morse complex with coefficients acted on trivially**: if the chains on the loops act
on a DG local system `𝓕` through their augmentation, the identity of the coefficients is an
isomorphism from the DG Morse complex `𝓕 ⊗ ⟨Crit f⟩` to the twisted complex of the augmented
Barraud–Cornea cocycle `ε ∘ m`. -/
def dgMorseComplexTrivialActionIso (𝓕 : DGLocalSystem.{uM} Y y₀ R)
    (h𝓕 : ∀ (a : loopChainAlgebra Y y₀ R) (α : 𝓕), op a • α = loopChainAugmentation Y y₀ R a • α) :
    hX.dgMorseComplex hf hdense hθ hc S 𝓕 ≅
      ((hX.barraudCorneaCocycle hf hdense hθ hc S).map
        (loopChainAugmentation Y y₀ R).trivialAction).twistedCochainComplex 𝓕.differential
        𝓕.isDGRightModule :=
  (hX.barraudCorneaCocycle hf hdense hθ hc S).twistedCochainComplexTrivialActionIso
    𝓕.isDGRightModule _ h𝓕

/-- The isomorphism `dgMorseComplexTrivialActionIso` is the identity of the underlying functions on
the critical points. -/
@[simp]
theorem twistedCochainComplexXEquiv_dgMorseComplexTrivialActionIso_hom_f
    (𝓕 : DGLocalSystem.{uM} Y y₀ R)
    (h𝓕 : ∀ (a : loopChainAlgebra Y y₀ R) (α : 𝓕), op a • α = loopChainAugmentation Y y₀ R a • α)
    (n : ℤ) (a : (hX.dgMorseComplex hf hdense hθ hc S 𝓕).X n) :
    twistedCochainComplexXEquiv
        ((hX.barraudCorneaCocycle hf hdense hθ hc S).map
          (loopChainAugmentation Y y₀ R).trivialAction).mem_graded
        ((hX.barraudCorneaCocycle hf hdense hθ hc S).map
          (loopChainAugmentation Y y₀ R).trivialAction).twisting
        𝓕.isDGRightModule n (((hX.dgMorseComplexTrivialActionIso hf hdense hθ hc S 𝓕 h𝓕).hom.f
          n).hom a) =
      twistedCochainComplexXEquiv (hX.barraudCorneaCocycle hf hdense hθ hc S).mem_graded
        (hX.barraudCorneaCocycle hf hdense hθ hc S).twisting 𝓕.isDGRightModule n a :=
  TwistingCocycle.twistedCochainComplexXEquiv_twistedCochainComplexTrivialActionIso_hom_f_apply
    _ _ _ h𝓕 n a

/-- The inverse of `dgMorseComplexTrivialActionIso` is the identity of the underlying functions on
the critical points. -/
@[simp]
theorem twistedCochainComplexXEquiv_dgMorseComplexTrivialActionIso_inv_f
    (𝓕 : DGLocalSystem.{uM} Y y₀ R)
    (h𝓕 : ∀ (a : loopChainAlgebra Y y₀ R) (α : 𝓕), op a • α = loopChainAugmentation Y y₀ R a • α)
    (n : ℤ) (a : (((hX.barraudCorneaCocycle hf hdense hθ hc S).map
      (loopChainAugmentation Y y₀ R).trivialAction).twistedCochainComplex 𝓕.differential
        𝓕.isDGRightModule).X n) :
    twistedCochainComplexXEquiv (hX.barraudCorneaCocycle hf hdense hθ hc S).mem_graded
        (hX.barraudCorneaCocycle hf hdense hθ hc S).twisting 𝓕.isDGRightModule n
        (((hX.dgMorseComplexTrivialActionIso hf hdense hθ hc S 𝓕 h𝓕).inv.f n).hom a) =
      twistedCochainComplexXEquiv
        ((hX.barraudCorneaCocycle hf hdense hθ hc S).map
          (loopChainAugmentation Y y₀ R).trivialAction).mem_graded
        ((hX.barraudCorneaCocycle hf hdense hθ hc S).map
          (loopChainAugmentation Y y₀ R).trivialAction).twisting 𝓕.isDGRightModule n a :=
  TwistingCocycle.twistedCochainComplexXEquiv_twistedCochainComplexTrivialActionIso_inv_f_apply
    _ _ _ h𝓕 n a

end TrivialAction

section TrivialFibration

variable {Y : Type u} [TopologicalSpace Y] {θ : C(M, Y)} {y₀ : Y}
  (hθ : ∀ x : criticalPoints 𝓘(ℝ, E) f, θ x = y₀)
  (hc : ∀ i (x : criticalPoints 𝓘(ℝ, E) f), c i ≠ f x) {R : Type u} [CommRing R]
  (S : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ, E) f ↦
    (manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ)) (hX.morseBrokenTrajectorySpaceComp hc) R)

/-- **The DG Morse complex of a trivial fibration only sees the augmented cocycle**: for the
projection `Y × F → Y`, transport from the fibre of the Moore-path replacement, followed by
`dgMorseComplexTrivialActionIso` for the chains on the fibre, on which the loops act trivially, is
a quasi-isomorphism from the DG Morse complex with coefficients in the DG local system of the
projection to the twisted complex of the augmented Barraud–Cornea cocycle with coefficients in the
chains on the fibre. -/
theorem quasiIso_map_transportLocalSystemHom_fst_comp_dgMorseComplexTrivialActionIso_hom
    (F : Type u) [TopologicalSpace F] :
    QuasiIso ((hX.dgMorseComplexFunctor hf hdense hθ hc S).map
        (transportLocalSystemHom (MooreLiftingFunction.isTransitive_fst (F := F)) y₀) ≫
      (hX.dgMorseComplexTrivialActionIso hf hdense hθ hc S
        (liftingLocalSystem (R := R) (MooreLiftingFunction.isTransitive_fst (F := F)) y₀)
        fun a α ↦ op_smul_liftingLocalSystem_fst y₀ a α).hom) :=
  -- instance search does not identify the functor's `obj` with `dgMorseComplex`, so both
  -- quasi-isomorphisms are passed explicitly
  quasiIso_comp _ _ (hφ := hX.quasiIso_dgMorseComplexFunctor_map_transportLocalSystemHom hf hdense
    hθ hc S (MooreLiftingFunction.isTransitive_fst (F := F)))
    (hφ' := quasiIso_of_isIso (hX.dgMorseComplexTrivialActionIso hf hdense hθ hc S
      (liftingLocalSystem (R := R) (MooreLiftingFunction.isTransitive_fst (F := F)) y₀)
      fun a α ↦ op_smul_liftingLocalSystem_fst y₀ a α).hom)

end TrivialFibration

/-! ### The augmented Barraud–Cornea cocycle -/

namespace IsMorseSmale

variable {Y : Type u} [TopologicalSpace Y] {θ : C(M, Y)} {y₀ : Y}
  (hθ : ∀ x : criticalPoints 𝓘(ℝ, E) f, θ x = y₀)
  (hc : ∀ i (x : criticalPoints 𝓘(ℝ, E) f), c i ≠ f x) {R : Type u} [CommRing R]
  {ind : criticalPoints 𝓘(ℝ, E) f → ℤ} {hX}

/-- **Between consecutive indices the augmented Barraud–Cornea cocycle counts trajectories**: for a
chain system giving every trajectory from `x` to `y` the coefficient `1`, the image of the entry at
`(x, y)` under the trivial action of the augmentation is the number of unparametrized trajectories
from `x` to `y`. -/
theorem map_trivialAction_barraudCorneaCocycle_m (h : hX.IsMorseSmale)
    (S : TwistingChainSystem ind (hX.morseBrokenTrajectorySpaceComp hc) R)
    {x y : criticalPoints 𝓘(ℝ, E) f}
    (hind : manifoldMorseIndex 𝓘(ℝ, E) f x = manifoldMorseIndex 𝓘(ℝ, E) f y + 1)
    (hS : ∀ w, NormalizedCubicalChain.zeroEquiv _ R (S.chain x y 0) w = 1) :
    ((hX.barraudCorneaCocycle hf hdense hθ hc S).map
        (loopChainAugmentation Y y₀ R).trivialAction).m x y =
      algebraMap R (loopChainAlgebra Y y₀ R)
        (Nat.card (Quotient (Flow.connectingOrbitSetoid hX.flow x y))) := by
  rw [TwistingCocycle.map_m, DGAlgAugmentation.trivialAction_apply,
    ← augmentation_loopChainToGroupAlgebra,
    h.augmentation_loopChainToGroupAlgebra_barraudCorneaCocycle_m hf hdense hθ hc S hind hS]

/-- **Modulo two the augmented Barraud–Cornea cocycle is the Morse boundary**: between consecutive
indices, for a chain system giving every trajectory the coefficient `1`, the image of the entry at
`(x, y)` under the trivial action of the augmentation is the coefficient of `y` in the mod-two
Morse boundary of `x`. -/
theorem map_trivialAction_barraudCorneaCocycle_m_eq_morseBoundaryCoeff
    {Y : Type} [TopologicalSpace Y] {θ : C(M, Y)} {y₀ : Y}
    (hθ : ∀ x : criticalPoints 𝓘(ℝ, E) f, θ x = y₀) (h : hX.IsMorseSmale)
    (S : TwistingChainSystem ind (hX.morseBrokenTrajectorySpaceComp hc) (ZMod 2))
    {x y : criticalPoints 𝓘(ℝ, E) f}
    (hind : manifoldMorseIndex 𝓘(ℝ, E) f x = manifoldMorseIndex 𝓘(ℝ, E) f y + 1)
    (hS : ∀ w, NormalizedCubicalChain.zeroEquiv _ (ZMod 2) (S.chain x y 0) w = 1) :
    ((hX.barraudCorneaCocycle hf hdense hθ hc S).map
        (loopChainAugmentation Y y₀ (ZMod 2)).trivialAction).m x y =
      algebraMap (ZMod 2) (loopChainAlgebra Y y₀ (ZMod 2)) (h.morseBoundaryCoeff hf x y) := by
  rw [TwistingCocycle.map_m, DGAlgAugmentation.trivialAction_apply,
    ← augmentation_loopChainToGroupAlgebra,
    h.augmentation_loopChainToGroupAlgebra_barraudCorneaCocycle_m_eq_morseBoundaryCoeff hf hdense
      hc hθ S hind hS]

end IsMorseSmale

end IsAdaptedPseudoGradient

end TauCeti

/-! ### The Künneth theorem for a trivial fibration -/

namespace TauCeti

namespace IsAdaptedPseudoGradient

open CategoryTheory

universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {ι : Type*}
  (hX : IsAdaptedPseudoGradient f X) {c : ι → ℝ} (hf : IsMorse 𝓘(ℝ, E) f)
  (hdense : ∀ x y : criticalPoints 𝓘(ℝ, E) f, Set.Ioo (f y) (f x) ⊆ closure (Set.range c))
  [Fintype (criticalPoints 𝓘(ℝ, E) f)]
  {Y : Type u} [TopologicalSpace Y] {θ : C(M, Y)} {y₀ : Y}
  (hθ : ∀ x : criticalPoints 𝓘(ℝ, E) f, θ x = y₀)
  (hc : ∀ i (x : criticalPoints 𝓘(ℝ, E) f), c i ≠ f x) {R : Type u} [CommRing R]
  (S : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ, E) f ↦
    (manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ)) (hX.morseBrokenTrajectorySpaceComp hc) R)
  (F : Type u) [TopologicalSpace F]

/-- **The Künneth theorem for the DG Morse complex with coefficients acted on trivially.** If the
chains on the loops act on a DG local system `𝓕` through their augmentation, then over a semisimple
ring `R`, for instance a field, the homology of the DG Morse complex of `f` with coefficients in `𝓕`
is

`Hⁿ ≅ ⨁_{p + q = n} Hᵖ(𝓕) ⊗ H^q(𝒦)`,

where `Hᵖ(𝓕)` is the homology of the underlying complex of `𝓕` and `𝒦` is the augmented complex
of the Barraud–Cornea cocycle (`TauCeti.TwistingCocycle.augmentedCochainComplex`), the complex of
augmented counts of trajectories between critical points. It is the map in homology of
`dgMorseComplexTrivialActionIso`, followed by the inverse of the Künneth isomorphism
`TauCeti.TwistingCocycle.mapTrivialActionHomologyKunnethIso`. -/
noncomputable def dgMorseHomologyTrivialActionKunnethIso [IsSemisimpleRing R]
    (𝓕 : DGLocalSystem.{u} Y y₀ R)
    (h𝓕 : ∀ (a : loopChainAlgebra Y y₀ R) (α : 𝓕), op a • α = loopChainAugmentation Y y₀ R a • α)
    (n : ℤ) :
    (hX.dgMorseComplex hf hdense hθ hc S 𝓕).homology n ≅
      GradedObject.Monoidal.tensorObj
        (fun p ↦ 𝓕.toCochainComplex.homology p)
        (fun q ↦ ((hX.barraudCorneaCocycle hf hdense hθ hc S).augmentedCochainComplex
          (loopChainAugmentation Y y₀ R)).homology q) n :=
  HomologicalComplex.homologyMapIso (hX.dgMorseComplexTrivialActionIso hf hdense hθ hc S 𝓕 h𝓕) n ≪≫
    ((hX.barraudCorneaCocycle hf hdense hθ hc S).mapTrivialActionHomologyKunnethIso
      (loopChainAugmentation Y y₀ R) 𝓕.isDGRightModule n).symm

/-- On the summand `Hᵖ(𝓕) ⊗ H^q(𝒦)`, the inverse of `dgMorseHomologyTrivialActionKunnethIso` is the
cross product followed by the map in homology of
`TauCeti.TwistingCocycle.mapTrivialActionTensorIso` and of the inverse of
`dgMorseComplexTrivialActionIso`. -/
@[reassoc (attr := simp)]
theorem ι_dgMorseHomologyTrivialActionKunnethIso_inv [IsSemisimpleRing R]
    (𝓕 : DGLocalSystem.{u} Y y₀ R)
    (h𝓕 : ∀ (a : loopChainAlgebra Y y₀ R) (α : 𝓕), op a • α = loopChainAugmentation Y y₀ R a • α)
    (p q n : ℤ) (hpq : p + q = n) :
    GradedObject.Monoidal.ιTensorObj (fun p ↦ 𝓕.toCochainComplex.homology p)
        (fun q ↦ ((hX.barraudCorneaCocycle hf hdense hθ hc S).augmentedCochainComplex
          (loopChainAugmentation Y y₀ R)).homology q) p q n hpq ≫
        (hX.dgMorseHomologyTrivialActionKunnethIso hf hdense hθ hc S 𝓕 h𝓕 n).inv =
      HomologicalComplex.homologyCross _ _ p q n hpq ≫
        HomologicalComplex.homologyMap
          ((hX.barraudCorneaCocycle hf hdense hθ hc S).mapTrivialActionTensorIso
            (loopChainAugmentation Y y₀ R) 𝓕.isDGRightModule).hom n ≫
          HomologicalComplex.homologyMap
            (hX.dgMorseComplexTrivialActionIso hf hdense hθ hc S 𝓕 h𝓕).inv n := by
  simp [dgMorseHomologyTrivialActionKunnethIso]

/-- **The Künneth theorem for the DG Morse complex of a trivial fibration.** Over a semisimple ring
`R`, for instance a field, the homology of the DG Morse complex of `f` with coefficients in the DG
local system `C_*(F')` of the projection `Y × F → Y` is

`Hⁿ ≅ ⨁_{p + q = n} Hᵖ(C_*(F)) ⊗ H^q(𝒦)`,

where `C_*(F)` is the underlying complex of the chains on the fibre of the projection over `y₀`,
on which the loops act trivially, and `𝒦` is the augmented complex of the Barraud–Cornea cocycle. It
is the map in homology of the quasi-isomorphism given by transport
(`quasiIso_dgMorseComplexFunctor_map_transportLocalSystemHom`), followed by
`dgMorseHomologyTrivialActionKunnethIso`. -/
noncomputable def dgMorseHomologyFstKunnethIso [IsSemisimpleRing R] (n : ℤ) :
    (hX.dgMorseComplex hf hdense hθ hc S
        (fibrationLocalSystem R (ContinuousMap.fst : C(Y × F, Y)) y₀)).homology n ≅
      GradedObject.Monoidal.tensorObj
        (fun p ↦ (liftingLocalSystem (R := R) (MooreLiftingFunction.isTransitive_fst (F := F))
          y₀).toCochainComplex.homology p)
        (fun q ↦ ((hX.barraudCorneaCocycle hf hdense hθ hc S).augmentedCochainComplex
          (loopChainAugmentation Y y₀ R)).homology q) n :=
  haveI := hX.quasiIso_dgMorseComplexFunctor_map_transportLocalSystemHom hf hdense hθ hc S
    (MooreLiftingFunction.isTransitive_fst (F := F))
  isoOfQuasiIsoAt ((hX.dgMorseComplexFunctor hf hdense hθ hc S).map
      (transportLocalSystemHom (MooreLiftingFunction.isTransitive_fst (F := F)) y₀)) n ≪≫
    hX.dgMorseHomologyTrivialActionKunnethIso hf hdense hθ hc S _
      (fun a α ↦ op_smul_liftingLocalSystem_fst y₀ a α) n

/-- The inverse of `dgMorseHomologyFstKunnethIso`, followed by the map in homology of transport, is
the inverse of `dgMorseHomologyTrivialActionKunnethIso` for the chains on the fibre. On the summand
`Hᵖ(C_*(F)) ⊗ H^q(𝒦)` this is, by `ι_dgMorseHomologyTrivialActionKunnethIso_inv`, the cross product
followed by the map in homology of `TauCeti.TwistingCocycle.mapTrivialActionTensorIso` and of the
inverse of `dgMorseComplexTrivialActionIso`. -/
@[reassoc]
theorem dgMorseHomologyFstKunnethIso_inv_comp_homologyMap [IsSemisimpleRing R] (n : ℤ) :
    (hX.dgMorseHomologyFstKunnethIso hf hdense hθ hc S F n).inv ≫
        HomologicalComplex.homologyMap ((hX.dgMorseComplexFunctor hf hdense hθ hc S).map
          (transportLocalSystemHom (MooreLiftingFunction.isTransitive_fst (F := F)) y₀)) n =
      (hX.dgMorseHomologyTrivialActionKunnethIso hf hdense hθ hc S _
        (fun a α ↦ op_smul_liftingLocalSystem_fst y₀ a α) n).inv := by
  have := hX.quasiIso_dgMorseComplexFunctor_map_transportLocalSystemHom hf hdense hθ hc S
    (MooreLiftingFunction.isTransitive_fst (F := F))
  -- The source of `isoOfQuasiIsoAt` is an object of `dgMorseComplexFunctor`, which is
  -- `dgMorseComplex` only after unfolding the functor, so `Iso.trans_inv` and
  -- `isoOfQuasiIsoAt_inv_hom_id` are applied up to that unfolding rather than rewritten with.
  exact (Category.assoc _ _ _).trans <|
    (whisker_eq _ (isoOfQuasiIsoAt_inv_hom_id _ n)).trans (Category.comp_id _)

end IsAdaptedPseudoGradient

end TauCeti
