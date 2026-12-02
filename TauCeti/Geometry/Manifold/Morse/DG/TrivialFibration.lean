/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DG.Twisted.Kunneth.Tor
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
  index, for a chain system giving every trajectory the coefficient `1`, the augmented entry is the
  number of trajectories (`IsMorseSmale.map_barraudCorneaCocycle_m`), and with coefficients in
  `ZMod 2` it is the coefficient of the Morse boundary
  (`IsMorseSmale.map_barraudCorneaCocycle_m_eq_morseBoundaryCoeff`). The free complex
  `R ⊗ ⟨Crit f⟩` of the augmented cocycle is its twisted complex with coefficients in `R`, whose
  differential has these entries. So for a Morse–Smale pseudo-gradient and such a chain system, the
  matrix entries of its differential between critical points of consecutive index are the counts
  of trajectories, and over `ZMod 2` the coefficients of the mod-two Morse boundary of `f`. No
  comparison of this complex with `IsMorseSmale.morseComplex` is made here.
* **The Künneth formula.** With coefficients acted on trivially the twisted complex is the tensor
  product of the coefficients with that free complex
  (`TauCeti.TwistingCocycle.twistedCochainComplexTensorIso`). So over a field `k` the cohomology of
  the DG Morse complex is `⨁_{p + q = n} Hᵖ(𝓕) ⊗ H^q(k ⊗ ⟨Crit f⟩)`
  (`dgMorseComplexHomologyTrivialActionIso`), and for the trivial fibration, with coefficients in
  its DG local system, `⨁_{p + q = n} Hᵖ(C_*(F)) ⊗ H^q(k ⊗ ⟨Crit f⟩)`
  (`dgMorseComplexHomologyFstIso`).
* **The Künneth theorem over a semisimple ring.** The twisted complex of `ε ∘ m` is also the tensor
  product `C_*(F) ⊗ 𝒦` of the coefficients with the complex `𝒦` of free modules on `Crit f` whose
  differential has the augmented matrix `ε(m x y)`
  (`TauCeti.TwistingCocycle.mapTrivialActionTensorIso`). Over a semisimple ring, for instance a
  field, the homology of the DG Morse complex with coefficients acted on trivially is
  `⨁_{p + q = n} Hᵖ(𝓕) ⊗ H^q(𝒦)` (`dgMorseHomologyTrivialActionKunnethIso`), and so is that of the
  DG Morse complex of the trivial fibration, with `C_*(F)` for `𝓕`
  (`dgMorseHomologyFstKunnethIso`).
* **The Künneth theorem over a principal ideal domain.** Over a principal ideal domain `R`, such as
  `ℤ`, torsion in `Hᵖ(𝓕)` and `H^q(𝒦)` contributes to the homology of the DG Morse complex beyond
  the cross products. The Künneth sequence of the twisted complex of `ε ∘ m`
  (`TauCeti.TwistingCocycle.twistedHomologyKunnethShortComplex_shortExact`) gives the exact
  sequence
  `0 ⟶ ⨁_{p + q = n} Hᵖ(𝓕) ⊗ H^q(𝒦) ⟶ Hⁿ(𝓕 ⊗ ⟨Crit f⟩)`
  `  ⟶ ⨁_{p + q = n + 1} Tor₁(Hᵖ(𝓕), H^q(𝒦)) ⟶ 0`
  for coefficients acted on trivially
  (`dgMorseHomologyTrivialActionKunnethShortComplex_shortExact`), split when the cycles of `𝓕`
  split off its terms (`dgMorseHomologyTrivialActionKunnethShortComplexSplitting`), and the same
  sequence with `C_*(F)` for `𝓕` for the DG Morse complex of the trivial fibration, with
  coefficients in its DG local system (`dgMorseHomologyFstKunnethShortComplex_shortExact`).

The declarations cited without the `TauCeti.` prefix are in the namespace
`TauCeti.IsAdaptedPseudoGradient`. The twisting of the Barraud–Cornea cocycle is invisible for the
DG local system of a trivial fibration, unlike for the path-loop fibration, where the loops act on
their own chains: DG Morse homology then only sees the homology of the fibre and that of the free
complex `k ⊗ ⟨Crit f⟩` of the augmented cocycle. For a Morse–Smale pseudo-gradient over `ZMod 2`
and a chain system giving every trajectory the coefficient `1`, the matrix entries of its
differential between critical points of consecutive index are the coefficients of the mod-two
Morse boundary of `f` (`IsMorseSmale.map_barraudCorneaCocycle_m_eq_morseBoundaryCoeff`). Neither
the comparison of this complex with `IsMorseSmale.morseComplex` nor the identification of its
homology with the singular homology of `M`, which would give `H_*(M) ⊗ H_*(F)`, is made here.

## Main definitions

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `dgMorseComplexTrivialActionIso`: with coefficients acted on trivially, the DG Morse complex is
  the twisted complex of the augmented Barraud–Cornea cocycle. Its `hom` and `inv` are the identity
  of the functions on the critical points.
* `dgMorseComplexHomologyTrivialActionIso`: over a field, with coefficients acted on trivially, the
  Künneth isomorphism `Hⁿ(𝓕 ⊗ ⟨Crit f⟩) ≅ ⨁_{p + q = n} Hᵖ(𝓕) ⊗ H^q(k ⊗ ⟨Crit f⟩)`.
* `dgMorseComplexHomologyFstIso`: the same for the DG local system of the trivial fibration
  `Y × F → Y`, with `Hᵖ(C_*(F))` as first factor.
* `dgMorseHomologyTrivialActionKunnethIso`, `dgMorseHomologyFstKunnethIso`: the Künneth
  isomorphisms over a semisimple ring, with the augmented complex `𝒦` as second factor, for
  coefficients acted on trivially and for the trivial fibration.
* `dgMorseHomologyTrivialActionKunnethShortComplex`, `dgMorseHomologyFstKunnethShortComplex`: the
  Künneth short complexes over a principal ideal domain, with the `Tor₁` terms, for coefficients
  acted on trivially and for the trivial fibration, and
  `dgMorseHomologyTrivialActionKunnethShortComplexSplitting` the splitting of the first.

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `quasiIso_map_transportLocalSystemHom_fst_comp_dgMorseComplexTrivialActionIso_hom`: the DG Morse
  complex of the trivial fibration is quasi-isomorphic to the twisted complex of the augmented
  Barraud–Cornea cocycle with coefficients in the chains on the fibre.
* `IsMorseSmale.map_barraudCorneaCocycle_m`: between consecutive indices the augmented entry counts
  trajectories, and `IsMorseSmale.map_trivialAction_barraudCorneaCocycle_m` reads it in the loop
  chains.
* `IsMorseSmale.map_barraudCorneaCocycle_m_eq_morseBoundaryCoeff` and
  `IsMorseSmale.map_trivialAction_barraudCorneaCocycle_m_eq_morseBoundaryCoeff`: modulo two it is
  the coefficient of the Morse boundary.
* `ι_dgMorseComplexHomologyTrivialActionIso_inv`: on each summand the inverse Künneth isomorphism
  is the homology cross product, and `dgMorseComplexHomologyFstIso_hom`: for the trivial fibration
  it is preceded by transport to the fibre of the projection.
* `dgMorseHomologyTrivialActionKunnethShortComplex_shortExact`,
  `dgMorseHomologyFstKunnethShortComplex_shortExact`: the Künneth sequences over a principal ideal
  domain are exact.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapter 7.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §2.1.
* C. Weibel, *An Introduction to Homological Algebra*, Theorem 3.6.3, the Künneth formula.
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
chain system giving every trajectory from `x` to `y` the coefficient `1`, the augmentation of the
entry at `(x, y)` is the number of unparametrized trajectories from `x` to `y`. This is the matrix
of the differential of the free complex `R ⊗ ⟨Crit f⟩` of the augmented cocycle. -/
theorem map_barraudCorneaCocycle_m (h : hX.IsMorseSmale)
    (S : TwistingChainSystem ind (hX.morseBrokenTrajectorySpaceComp hc) R)
    {x y : criticalPoints 𝓘(ℝ, E) f}
    (hind : manifoldMorseIndex 𝓘(ℝ, E) f x = manifoldMorseIndex 𝓘(ℝ, E) f y + 1)
    (hS : ∀ w, NormalizedCubicalChain.zeroEquiv _ R (S.chain x y 0) w = 1) :
    ((hX.barraudCorneaCocycle hf hdense hθ hc S).map (loopChainAugmentation Y y₀ R)).m x y =
      Nat.card (Quotient (Flow.connectingOrbitSetoid hX.flow x y)) := by
  rw [TwistingCocycle.map_m, ← augmentation_loopChainToGroupAlgebra,
    h.augmentation_loopChainToGroupAlgebra_barraudCorneaCocycle_m hf hdense hθ hc S hind hS]

/-- **Between consecutive indices the augmented Barraud–Cornea cocycle counts trajectories**, read
in the loop chains through the trivial action: the image of the entry at `(x, y)` is the number of
unparametrized trajectories from `x` to `y`. -/
theorem map_trivialAction_barraudCorneaCocycle_m (h : hX.IsMorseSmale)
    (S : TwistingChainSystem ind (hX.morseBrokenTrajectorySpaceComp hc) R)
    {x y : criticalPoints 𝓘(ℝ, E) f}
    (hind : manifoldMorseIndex 𝓘(ℝ, E) f x = manifoldMorseIndex 𝓘(ℝ, E) f y + 1)
    (hS : ∀ w, NormalizedCubicalChain.zeroEquiv _ R (S.chain x y 0) w = 1) :
    ((hX.barraudCorneaCocycle hf hdense hθ hc S).map
        (loopChainAugmentation Y y₀ R).trivialAction).m x y =
      algebraMap R (loopChainAlgebra Y y₀ R)
        (Nat.card (Quotient (Flow.connectingOrbitSetoid hX.flow x y))) := by
  rw [TwistingCocycle.map_m, DGAlgAugmentation.trivialAction_apply, ← TwistingCocycle.map_m,
    h.map_barraudCorneaCocycle_m hf hdense hθ hc S hind hS]

/-- **Modulo two the augmented Barraud–Cornea cocycle is the Morse boundary**: between consecutive
indices, for a chain system giving every trajectory the coefficient `1`, the augmentation of the
entry at `(x, y)` is the coefficient of `y` in the mod-two Morse boundary of `x`. So between
consecutive indices the matrix entries of the differential of the free complex `𝔽₂ ⊗ ⟨Crit f⟩` of
the augmented cocycle are the coefficients of the mod-two Morse boundary. -/
theorem map_barraudCorneaCocycle_m_eq_morseBoundaryCoeff
    {Y : Type} [TopologicalSpace Y] {θ : C(M, Y)} {y₀ : Y}
    (hθ : ∀ x : criticalPoints 𝓘(ℝ, E) f, θ x = y₀) (h : hX.IsMorseSmale)
    (S : TwistingChainSystem ind (hX.morseBrokenTrajectorySpaceComp hc) (ZMod 2))
    {x y : criticalPoints 𝓘(ℝ, E) f}
    (hind : manifoldMorseIndex 𝓘(ℝ, E) f x = manifoldMorseIndex 𝓘(ℝ, E) f y + 1)
    (hS : ∀ w, NormalizedCubicalChain.zeroEquiv _ (ZMod 2) (S.chain x y 0) w = 1) :
    ((hX.barraudCorneaCocycle hf hdense hθ hc S).map (loopChainAugmentation Y y₀ (ZMod 2))).m x y =
      h.morseBoundaryCoeff hf x y := by
  rw [TwistingCocycle.map_m, ← augmentation_loopChainToGroupAlgebra,
    h.augmentation_loopChainToGroupAlgebra_barraudCorneaCocycle_m_eq_morseBoundaryCoeff hf hdense
      hc hθ S hind hS]

/-- **Modulo two the augmented Barraud–Cornea cocycle is the Morse boundary**, read in the loop
chains through the trivial action: between consecutive indices, for a chain system giving every
trajectory the coefficient `1`, the image of the entry at `(x, y)` is the coefficient of `y` in the
mod-two Morse boundary of `x`. -/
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
  rw [TwistingCocycle.map_m, DGAlgAugmentation.trivialAction_apply, ← TwistingCocycle.map_m,
    h.map_barraudCorneaCocycle_m_eq_morseBoundaryCoeff hf hdense hc hθ S hind hS]

end IsMorseSmale

end IsAdaptedPseudoGradient

end TauCeti

/-! ### The Künneth formula -/

namespace TauCeti

namespace IsAdaptedPseudoGradient

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {ι : Type*}
  (hX : IsAdaptedPseudoGradient f X) {c : ι → ℝ} (hf : IsMorse 𝓘(ℝ, E) f)
  (hdense : ∀ x y : criticalPoints 𝓘(ℝ, E) f, Ioo (f y) (f x) ⊆ closure (range c))
  [Fintype (criticalPoints 𝓘(ℝ, E) f)]
  {Y : Type u} [TopologicalSpace Y] {θ : C(M, Y)} {y₀ : Y}
  (hθ : ∀ x : criticalPoints 𝓘(ℝ, E) f, θ x = y₀)
  (hc : ∀ i (x : criticalPoints 𝓘(ℝ, E) f), c i ≠ f x) {k : Type u} [Field k]
  (S : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ, E) f ↦
    (manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ)) (hX.morseBrokenTrajectorySpaceComp hc) k)

/-- **The Künneth formula for DG Morse homology with coefficients acted on trivially.** Over a
field `k`, if the chains on the loops act on a DG local system `𝓕` through their augmentation, the
cohomology of the DG Morse complex `𝓕 ⊗ ⟨Crit f⟩` is
`⨁_{p + q = n} Hᵖ(𝓕) ⊗ H^q(k ⊗ ⟨Crit f⟩)`, where `k ⊗ ⟨Crit f⟩` is the free complex of the augmented
Barraud–Cornea cocycle, its twisted complex with coefficients in `k`. For a Morse–Smale
pseudo-gradient and a chain system giving every trajectory the coefficient `1`, the differential of
`k ⊗ ⟨Crit f⟩` counts the trajectories between critical points of consecutive index
(`IsMorseSmale.map_barraudCorneaCocycle_m`). -/
def dgMorseComplexHomologyTrivialActionIso (𝓕 : DGLocalSystem.{u} Y y₀ k)
    (h𝓕 : ∀ (a : loopChainAlgebra Y y₀ k) (α : 𝓕), op a • α = loopChainAugmentation Y y₀ k a • α)
    (n : ℤ) :
    (hX.dgMorseComplex hf hdense hθ hc S 𝓕).homology n ≅
      GradedObject.Monoidal.tensorObj (fun p ↦ 𝓕.toCochainComplex.homology p)
        (fun q ↦ (((hX.barraudCorneaCocycle hf hdense hθ hc S).map
          (loopChainAugmentation Y y₀ k)).twistedCochainComplex 0
          (isDGAlgebra_trivialGrading k).isDGRightModule).homology q) n :=
  ((hX.barraudCorneaCocycle hf hdense hθ hc S).twistedCochainComplexHomologyKunnethIso
    𝓕.isDGRightModule (loopChainAugmentation Y y₀ k) h𝓕 n).symm

/-- On the summand `Hᵖ(𝓕) ⊗ H^q(k ⊗ ⟨Crit f⟩)`, the inverse of
`dgMorseComplexHomologyTrivialActionIso` is the homology cross product followed by the
identification of the tensor product complex with the DG Morse complex. -/
@[reassoc (attr := simp)]
theorem ι_dgMorseComplexHomologyTrivialActionIso_inv (𝓕 : DGLocalSystem.{u} Y y₀ k)
    (h𝓕 : ∀ (a : loopChainAlgebra Y y₀ k) (α : 𝓕), op a • α = loopChainAugmentation Y y₀ k a • α)
    (p q n : ℤ) (hpq : p + q = n) :
    GradedObject.Monoidal.ιTensorObj (fun p ↦ 𝓕.toCochainComplex.homology p)
        (fun q ↦ (((hX.barraudCorneaCocycle hf hdense hθ hc S).map
          (loopChainAugmentation Y y₀ k)).twistedCochainComplex 0
          (isDGAlgebra_trivialGrading k).isDGRightModule).homology q) p q n hpq ≫
      (hX.dgMorseComplexHomologyTrivialActionIso hf hdense hθ hc S 𝓕 h𝓕 n).inv =
    HomologicalComplex.homologyCross 𝓕.toCochainComplex
        (((hX.barraudCorneaCocycle hf hdense hθ hc S).map
          (loopChainAugmentation Y y₀ k)).twistedCochainComplex 0
          (isDGAlgebra_trivialGrading k).isDGRightModule) p q n hpq ≫
      HomologicalComplex.homologyMap
        ((hX.barraudCorneaCocycle hf hdense hθ hc S).twistedCochainComplexTensorIso
          𝓕.isDGRightModule (loopChainAugmentation Y y₀ k) h𝓕).hom n :=
  TwistingCocycle.ι_twistedCochainComplexHomologyKunnethIso_hom _ _ _ h𝓕 p q n hpq

/-- **The Künneth formula for the DG Morse homology of a trivial fibration.** Over a field `k`,
the cohomology of the DG Morse complex with coefficients in the DG local system of the projection
`Y × F → Y`, the chains on the fibre of its Moore-path replacement, is
`⨁_{p + q = n} Hᵖ(C_*(F)) ⊗ H^q(k ⊗ ⟨Crit f⟩)`. Here `C_*(F)` is the complex of chains on the
fibre `{y₀} × F` of the projection, and `k ⊗ ⟨Crit f⟩` is the free complex of the augmented
Barraud–Cornea cocycle, its twisted complex with coefficients in `k`. The isomorphism is transport
from the fibre of the Moore-path replacement to the fibre of the projection, followed by
`dgMorseComplexHomologyTrivialActionIso`. -/
def dgMorseComplexHomologyFstIso (F : Type u) [TopologicalSpace F] (n : ℤ) :
    (hX.dgMorseComplex hf hdense hθ hc S
        (fibrationLocalSystem k (ContinuousMap.fst : C(Y × F, Y)) y₀)).homology n ≅
      GradedObject.Monoidal.tensorObj
        (fun p ↦ (liftingLocalSystem (R := k)
          (MooreLiftingFunction.isTransitive_fst (F := F)) y₀).toCochainComplex.homology p)
        (fun q ↦ (((hX.barraudCorneaCocycle hf hdense hθ hc S).map
          (loopChainAugmentation Y y₀ k)).twistedCochainComplex 0
          (isDGAlgebra_trivialGrading k).isDGRightModule).homology q) n :=
  -- instance search does not identify the functor's `obj` with `dgMorseComplex`, so the
  -- isomorphism on cohomology is extracted from the quasi-isomorphism explicitly
  @asIso _ _ _ _ (HomologicalComplex.homologyMap ((hX.dgMorseComplexFunctor hf hdense hθ hc S).map
      (transportLocalSystemHom (MooreLiftingFunction.isTransitive_fst (F := F)) y₀)) n)
    ((quasiIsoAt_iff_isIso_homologyMap _ n).mp
      ((hX.quasiIso_dgMorseComplexFunctor_map_transportLocalSystemHom hf hdense hθ hc S
        (MooreLiftingFunction.isTransitive_fst (F := F))).quasiIsoAt n)) ≪≫
    hX.dgMorseComplexHomologyTrivialActionIso hf hdense hθ hc S
      (liftingLocalSystem (R := k) (MooreLiftingFunction.isTransitive_fst (F := F)) y₀)
      (fun a α ↦ op_smul_liftingLocalSystem_fst y₀ a α) n

/-- `dgMorseComplexHomologyFstIso` is the map on cohomology of transport from the fibre of the
Moore-path replacement to the fibre of the projection, followed by
`dgMorseComplexHomologyTrivialActionIso`, whose inverse is the homology cross product on each
summand (`ι_dgMorseComplexHomologyTrivialActionIso_inv`). -/
theorem dgMorseComplexHomologyFstIso_hom (F : Type u) [TopologicalSpace F] (n : ℤ) :
    (hX.dgMorseComplexHomologyFstIso hf hdense hθ hc S F n).hom =
      HomologicalComplex.homologyMap ((hX.dgMorseComplexFunctor hf hdense hθ hc S).map
          (transportLocalSystemHom (MooreLiftingFunction.isTransitive_fst (F := F)) y₀)) n ≫
        (hX.dgMorseComplexHomologyTrivialActionIso hf hdense hθ hc S
          (liftingLocalSystem (R := k) (MooreLiftingFunction.isTransitive_fst (F := F)) y₀)
          (fun a α ↦ op_smul_liftingLocalSystem_fst y₀ a α) n).hom :=
  (rfl)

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


/-! ### The Künneth sequence over a principal ideal domain -/

section TorKunneth

variable [NoZeroDivisors R] [IsPrincipalIdealRing R] (𝓕 : DGLocalSystem.{u} Y y₀ R)
  (h𝓕 : ∀ (a : loopChainAlgebra Y y₀ R) (α : 𝓕), op a • α = loopChainAugmentation Y y₀ R a • α)

/-- The Künneth short complex of the twisted complex of the augmented Barraud–Cornea cocycle, with
coefficients in `𝓕`. -/
local notation "𝒮" => TwistingCocycle.twistedHomologyKunnethShortComplex 𝓕.isDGRightModule
  (TwistingCocycle.map (DGAlgAugmentation.trivialAction (loopChainAugmentation Y y₀ R))
    (hX.barraudCorneaCocycle hf hdense hθ hc S))
  (TwistingCocycle.augmentedMatrix (hX.barraudCorneaCocycle hf hdense hθ hc S)
    (loopChainAugmentation Y y₀ R))
  (fun _ _ ↦ TwistingCocycle.augmentedMatrix_degree (hX.barraudCorneaCocycle hf hdense hθ hc S)
    (loopChainAugmentation Y y₀ R))
  (TwistingCocycle.augmentedMatrix_mul_self (hX.barraudCorneaCocycle hf hdense hθ hc S)
    (loopChainAugmentation Y y₀ R))
  (TwistingCocycle.op_smul_map_trivialAction_m (hX.barraudCorneaCocycle hf hdense hθ hc S)
    (loopChainAugmentation Y y₀ R))

/-- The identification of the DG Morse complex with coefficients acted on trivially with the
twisted complex of the augmented Barraud–Cornea cocycle. -/
local notation "𝒥" => hX.dgMorseComplexTrivialActionIso hf hdense hθ hc S 𝓕 h𝓕

/-- The Künneth short complex of the DG Morse complex with coefficients acted on trivially,

`⨁_{p + q = n} Hᵖ(𝓕) ⊗ H^q(𝒦) ⟶ Hⁿ(𝓕 ⊗ ⟨Crit f⟩) ⟶ ⨁_{p + q = n + 1} Tor₁(Hᵖ(𝓕), H^q(𝒦))`,

where `𝒦` is the augmented complex of the Barraud–Cornea cocycle. It is the Künneth short complex
of the twisted complex of the augmented cocycle
(`TauCeti.TwistingCocycle.twistedHomologyKunnethShortComplex`), read on the DG Morse complex
through `dgMorseComplexTrivialActionIso`. -/
noncomputable abbrev dgMorseHomologyTrivialActionKunnethShortComplex (n : ℤ) :
    ShortComplex (ModuleCat.{u} R) :=
  ShortComplex.mk ((𝒮 n).f ≫ HomologicalComplex.homologyMap (𝒥).inv n)
    (HomologicalComplex.homologyMap (𝒥).hom n ≫ (𝒮 n).g) <| by
      rw [Category.assoc, ← Category.assoc (HomologicalComplex.homologyMap (𝒥).inv n),
        ← HomologicalComplex.homologyMap_comp, Iso.inv_hom_id, HomologicalComplex.homologyMap_id,
        Category.id_comp, ShortComplex.zero]

/-- The Künneth short complex of the twisted complex of the augmented Barraud–Cornea cocycle is that
of the DG Morse complex with coefficients acted on trivially, through the isomorphism induced in
homology by `dgMorseComplexTrivialActionIso`. -/
private def trivialActionKunnethShortComplexIso (n : ℤ) :
    𝒮 n ≅ hX.dgMorseHomologyTrivialActionKunnethShortComplex hf hdense hθ hc S 𝓕 h𝓕 n :=
  ShortComplex.isoMk (Iso.refl _) (HomologicalComplex.homologyMapIso (𝒥) n).symm (Iso.refl _)
    (Category.id_comp _).symm <| by
      dsimp only [dgMorseHomologyTrivialActionKunnethShortComplex]
      rw [Iso.refl_hom, Category.comp_id, Iso.symm_hom, HomologicalComplex.homologyMapIso_inv,
        ← Category.assoc, ← HomologicalComplex.homologyMap_comp, Iso.inv_hom_id,
        HomologicalComplex.homologyMap_id, Category.id_comp]

/-- **The Künneth theorem for the DG Morse complex with coefficients acted on trivially, over a
principal ideal domain.** If the chains on the loops act on a DG local system `𝓕` through their
augmentation, then over a principal ideal domain `R`, such as `ℤ`, the sequence

`0 ⟶ ⨁_{p + q = n} Hᵖ(𝓕) ⊗ H^q(𝒦) ⟶ Hⁿ(𝓕 ⊗ ⟨Crit f⟩) ⟶ ⨁_{p + q = n + 1} Tor₁(Hᵖ(𝓕), H^q(𝒦)) ⟶ 0`

is exact, where `Hᵖ(𝓕)` is the homology of the underlying complex of `𝓕` and `𝒦` is the augmented
complex of the Barraud–Cornea cocycle, the complex of augmented counts of trajectories between
critical points. No hypothesis is imposed on `𝓕`. In the homological degrees `H_k = H^{-k}` the
last term is `⨁_{a + b = k - 1} Tor₁(H_a(𝓕), H_b(𝒦))`. -/
theorem dgMorseHomologyTrivialActionKunnethShortComplex_shortExact (n : ℤ) :
    (hX.dgMorseHomologyTrivialActionKunnethShortComplex hf hdense hθ hc S 𝓕 h𝓕 n).ShortExact :=
  ShortComplex.shortExact_of_iso (hX.trivialActionKunnethShortComplexIso hf hdense hθ hc S 𝓕 h𝓕 n)
    (TwistingCocycle.twistedHomologyKunnethShortComplex_shortExact _ _ _ _ _ _ n)

/-- **The Künneth sequence of the DG Morse complex with coefficients acted on trivially splits**
when the cycles of the underlying complex of `𝓕` split off its terms, for instance when its terms
are free over the principal ideal domain `R`. The splitting is transported from that of the
Künneth sequence of the twisted complex
(`TauCeti.TwistingCocycle.twistedHomologyKunnethShortComplexSplitting`), which is built from
chosen splittings of the cycles and is not natural. -/
noncomputable def dgMorseHomologyTrivialActionKunnethShortComplexSplitting
    [∀ p, IsSplitMono (𝓕.toCochainComplex.iCycles p)] (n : ℤ) :
    (hX.dgMorseHomologyTrivialActionKunnethShortComplex hf hdense hθ hc S 𝓕 h𝓕 n).Splitting :=
  (TwistingCocycle.twistedHomologyKunnethShortComplexSplitting _ _ _ _ _ _ n).ofIso
    (hX.trivialActionKunnethShortComplexIso hf hdense hθ hc S 𝓕 h𝓕 n)

/-- The Künneth short complex of the DG Morse complex of the trivial fibration `Y × F → Y`, with
coefficients in its DG local system `C_*(F')`,

`⨁_{p + q = n} Hᵖ(C_*(F)) ⊗ H^q(𝒦) ⟶ Hⁿ(C_*(F') ⊗ ⟨Crit f⟩)`
`  ⟶ ⨁_{p + q = n + 1} Tor₁(Hᵖ(C_*(F)), H^q(𝒦))`,

where `C_*(F)` is the complex of chains on the fibre of the projection over `y₀` and `𝒦` is the
augmented complex of the Barraud–Cornea cocycle. It is the Künneth short complex of the DG Morse
complex with coefficients in `C_*(F)`, on which the loops act trivially, read through the
isomorphism induced in homology by transport from the fibre `F'` of the Moore-path replacement
(`quasiIso_dgMorseComplexFunctor_map_transportLocalSystemHom`). -/
noncomputable abbrev dgMorseHomologyFstKunnethShortComplex (n : ℤ) :
    ShortComplex (ModuleCat.{u} R) :=
  haveI := hX.quasiIso_dgMorseComplexFunctor_map_transportLocalSystemHom hf hdense hθ hc S
    (MooreLiftingFunction.isTransitive_fst (F := F))
  ShortComplex.mk (X₂ := (hX.dgMorseComplex hf hdense hθ hc S
      (fibrationLocalSystem R (ContinuousMap.fst : C(Y × F, Y)) y₀)).homology n)
    ((hX.dgMorseHomologyTrivialActionKunnethShortComplex hf hdense hθ hc S _
        (fun a α ↦ op_smul_liftingLocalSystem_fst y₀ a α) n).f ≫
      (isoOfQuasiIsoAt ((hX.dgMorseComplexFunctor hf hdense hθ hc S).map
        (transportLocalSystemHom (MooreLiftingFunction.isTransitive_fst (F := F)) y₀)) n).inv)
    ((isoOfQuasiIsoAt ((hX.dgMorseComplexFunctor hf hdense hθ hc S).map
        (transportLocalSystemHom (MooreLiftingFunction.isTransitive_fst (F := F)) y₀)) n).hom ≫
      (hX.dgMorseHomologyTrivialActionKunnethShortComplex hf hdense hθ hc S _
        (fun a α ↦ op_smul_liftingLocalSystem_fst y₀ a α) n).g) <|
    -- The source of `isoOfQuasiIsoAt` is an object of `dgMorseComplexFunctor`, which is
    -- `dgMorseComplex` only after unfolding the functor, so the cancellation is applied up to that
    -- unfolding rather than rewritten with.
    (Category.assoc _ _ _).trans <| (whisker_eq _ (Iso.inv_hom_id_assoc _ _)).trans
      (ShortComplex.zero _)

/-- **The Künneth theorem for the DG Morse complex of a trivial fibration, over a principal ideal
domain.** Over a principal ideal domain `R`, such as `ℤ`, the homology of the DG Morse complex of
`f` with coefficients in the DG local system `C_*(F')` of the projection `Y × F → Y` sits in the
exact sequence

`0 ⟶ ⨁_{p + q = n} Hᵖ(C_*(F)) ⊗ H^q(𝒦) ⟶ Hⁿ(C_*(F') ⊗ ⟨Crit f⟩)`
`  ⟶ ⨁_{p + q = n + 1} Tor₁(Hᵖ(C_*(F)), H^q(𝒦)) ⟶ 0`,

where `C_*(F)` is the complex of chains on the fibre of the projection over `y₀` and `𝒦` is the
augmented complex of the Barraud–Cornea cocycle. -/
theorem dgMorseHomologyFstKunnethShortComplex_shortExact (n : ℤ) :
    (hX.dgMorseHomologyFstKunnethShortComplex hf hdense hθ hc S F n).ShortExact := by
  have := hX.quasiIso_dgMorseComplexFunctor_map_transportLocalSystemHom hf hdense hθ hc S
    (MooreLiftingFunction.isTransitive_fst (F := F))
  refine ShortComplex.shortExact_of_iso (ShortComplex.isoMk
    (S₁ := hX.dgMorseHomologyTrivialActionKunnethShortComplex hf hdense hθ hc S _
      (fun a α ↦ op_smul_liftingLocalSystem_fst y₀ a α) n) (Iso.refl _)
    (isoOfQuasiIsoAt ((hX.dgMorseComplexFunctor hf hdense hθ hc S).map
      (transportLocalSystemHom (MooreLiftingFunction.isTransitive_fst (F := F)) y₀)) n).symm
    (Iso.refl _) ?_ ?_) (hX.dgMorseHomologyTrivialActionKunnethShortComplex_shortExact hf hdense
      hθ hc S _ (fun a α ↦ op_smul_liftingLocalSystem_fst y₀ a α) n)
  · exact (Category.id_comp _).symm
  · -- as in `dgMorseHomologyFstKunnethShortComplex`, the cancellation of the transport isomorphism
    -- holds up to unfolding `dgMorseComplexFunctor`, so it is applied rather than rewritten with
    exact (Iso.inv_hom_id_assoc _ _).trans (Category.comp_id _).symm

end TorKunneth

end IsAdaptedPseudoGradient

end TauCeti
