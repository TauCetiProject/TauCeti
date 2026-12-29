/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.DGLocalSystem.Path.BrownModel.BaseChange
public import TauCeti.Geometry.Manifold.Morse.DG.Coefficients
public import TauCeti.Geometry.Manifold.Morse.DG.Fibration
public import TauCeti.Geometry.Manifold.Morse.Stable.Broken.Representing
import TauCeti.Geometry.Manifold.Morse.CriticalPoints.Levels
import TauCeti.Geometry.Manifold.Morse.DG.CriticalLevel.Representing
import TauCeti.Geometry.Manifold.Morse.Stable.Existence
import TauCeti.Topology.Homotopy.Extension.Finite

/-!
# DG Morse homology with coefficients in a fibration is the homology of the total space

Let `f` be a Morse function on a compact boundaryless manifold `M` with a Morse–Smale adapted
pseudo-gradient `X`, `θ : M → Y` a weak homotopy equivalence sending every critical point to one
point `y₀`, and `S` a twisting chain system on the spaces of broken trajectories. The DG Morse
complex (`TauCeti.IsAdaptedPseudoGradient.dgMorseComplex`) has coefficients in any DG local system
on `(Y, y₀)`. For a map `p : Z → Y` there is the DG local system `C_*(F')` of the chains on the
fibre at `y₀` of its Moore-path replacement (`TauCeti.fibrationLocalSystem`). The **fibration
theorem** of Barraud, Damian, Humilière and Oancea (their Theorem 7.2.1) gives a chain map from the
DG Morse complex with these coefficients to the chains on the total space, which induces an
isomorphism

`H_n(M; C_*(F')) ≅ H_n(Z)`

in homology, and an isomorphism of the index spectral sequence with the Serre spectral sequence.

This file constructs such quasi-isomorphisms for coefficients in a commutative ring whose only unit
is `1`, such as `ZMod 2`, and for every chain system `S` representing the fundamental classes of the
trajectory spaces, with no CW structure on the base
(`exists_quasiIso_dgMorseComplex_naturality` in `TauCeti.IsAdaptedPseudoGradient.IsMorseSmale`). The
quasi-isomorphisms are natural in maps over `Y`. For a closed connected manifold `M`, the case
`Y = M` and `θ` homotopic to the identity, all the data exist for every Morse function
(`TauCeti.IsMorse.exists_quasiIso_dgMorseComplex_naturality`). The spectral sequences are compared
in `TauCeti.Geometry.Manifold.Morse.DG.Fibration.SpectralSequence`.

## Outline of the proof

* A Brown model whose cocycle is the Barraud–Cornea cocycle of `S` identifies the DG Morse homology
  with coefficients in `C_*(F')` with the homology of `Z`, over every commutative ring
  (`TauCeti.IsAdaptedPseudoGradient.dgMorseFibrationHomologyIso`): the DG Morse complex is the
  twisted complex of the model (`TauCeti.TwistingCocycle.twistedCochainComplexIsoToRowFinite`), to
  which Brown's theorem applies (`TauCeti.BrownModel.fibrationHomologyIsoOfCocycleEq`).
* When `1` is the only unit, such a model exists for every `S` representing fundamental classes
  (`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.exists_brownModel_cocycle_eq`). The boundaries of
  the Latour cells are manifolds, so a cell chain system over `S` represents the fundamental classes
  of the cells (`IsMorseSmale.exists_cellChainSystem_isRepresenting_of_subsingleton_units`), and the
  evaluations of its chains in the path space of `Y` form a Brown model
  (`TauCeti.IsAdaptedPseudoGradient.morseBrownModel`).
* The space `Y` is path connected, since `f` has a critical point in every path component of `M`
  (`TauCeti.pathConnectedSpace_of_forall_criticalPoints_eq`), so the fibration comparison of this
  model is a quasi-isomorphism.

When `p` has a transitive Moore lifting function `Φ`, transport identifies the DG Morse homology
with coefficients in `C_*(F')` with that with coefficients in the chains on the fibre `p⁻¹(y₀)`
itself, on which the loops act through `Φ`. So the latter is the homology of `Z` too
(`TauCeti.IsAdaptedPseudoGradient.dgMorseLiftingHomologyIso`).

## Main definitions

* `TauCeti.IsAdaptedPseudoGradient.dgMorseFibrationHomologyIso`: the isomorphism
  `H_n(M; C_*(F')) ≅ H_n(Z)` of a Brown model with the Barraud–Cornea cocycle.
* `TauCeti.IsAdaptedPseudoGradient.dgMorseLiftingHomologyIso`: the same with coefficients in the
  chains on the fibre `p⁻¹(y₀)`, for a transitive lifting function.

## Main results

* `homologyMap_dgMorseComplexFunctor_map_dgMorseFibrationHomologyIso_hom`, in the namespace
  `TauCeti.IsAdaptedPseudoGradient`: naturality in maps over `Y`.
* `TauCeti.pathConnectedSpace_of_forall_criticalPoints_eq`: a space is path connected if a map from
  a closed manifold meets every path component and sends the critical points of some function to one
  point.
* `TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.exists_brownModel_cocycle_eq`: the Barraud–Cornea
  cocycle of a representing chain system is the cocycle of a Brown model.
* `exists_quasiIso_dgMorseComplex_naturality`, in the namespace
  `TauCeti.IsAdaptedPseudoGradient.IsMorseSmale`: the fibration theorem, as natural
  quasi-isomorphisms from the DG Morse complex to the chains on the total space.
* `TauCeti.IsMorse.exists_isMorseSmale_representsFundamentalClasses`: over a closed connected
  manifold, every Morse function has the data the fibration theorem needs.
* `TauCeti.IsMorse.exists_quasiIso_dgMorseComplex_naturality`: the fibration theorem over a
  closed connected manifold.

## References

* E. H. Brown, *Twisted tensor products, I*, Ann. of Math. (2) 69 (1959), 223–246.
* J.-F. Barraud, O. Cornea, *Lagrangian intersections and the Serre spectral sequence*, Ann. of
  Math. (2) 166 (2007), 657–722.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapter 7 (Theorem 7.2.1).
-/

public section

noncomputable section

open CategoryTheory HomologicalComplex Set
open scoped ContDiff Manifold

namespace TauCeti

namespace IsAdaptedPseudoGradient

/-! ### The isomorphism of a Brown model -/

section BrownModel

universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {ι : Type*}
  (hX : IsAdaptedPseudoGradient f X) {c : ι → ℝ} (hf : IsMorse 𝓘(ℝ, E) f)
  (hdense : ∀ x y : criticalPoints 𝓘(ℝ, E) f, Ioo (f y) (f x) ⊆ closure (range c))
  {Y : Type u} [TopologicalSpace Y] {θ : C(M, Y)} {y₀ : Y}
  (hθ : ∀ x : criticalPoints 𝓘(ℝ, E) f, θ x = y₀)
  (hc : ∀ i (x : criticalPoints 𝓘(ℝ, E) f), c i ≠ f x)
  {R : Type u} [CommRing R] [Fintype (criticalPoints 𝓘(ℝ, E) f)]
  {S : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ, E) f ↦
    (manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ)) (hX.morseBrokenTrajectorySpaceComp hc) R}
  {K : Type*} {N : BrownModel Y y₀ K R (criticalPoints 𝓘(ℝ, E) f)
    fun x ↦ (manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ)}
  (hN : N.cocycle = (hX.barraudCorneaCocycle hf hdense hθ hc S).toRowFinite)
  {Z W : Type u} [TopologicalSpace Z] [TopologicalSpace W]

/-- **The fibration isomorphism of DG Morse homology**, for a Brown model `N` whose cocycle is the
Barraud–Cornea cocycle of the chain system `S`, such as
`TauCeti.IsAdaptedPseudoGradient.morseBrownModel`. For a map `p : Z → Y` whose fibration comparison
is a quasi-isomorphism, as it always is over a path-connected `Y`
(`TauCeti.BrownModel.quasiIso_projFibrationComparisonCochainMap_of_pathConnectedSpace`), the DG
Morse homology in degree `-n` with coefficients in the chains `C_*(F')` on the fibre of the
Moore-path replacement of `p` is the cubical singular homology `H_n(Z)` of the total space. -/
def dgMorseFibrationHomologyIso (p : C(Z, Y)) [QuasiIso (N.projFibrationComparisonCochainMap p)]
    (n : ℕ) :
    (hX.dgMorseComplex hf hdense hθ hc S (fibrationLocalSystem R p y₀)).homology (-n) ≅
      ((normalizedCubicalChainComplex R).obj (TopCat.of Z)).homology n :=
  (homologyFunctor (ModuleCat R) _ (-(n : ℤ))).mapIso
      ((hX.barraudCorneaCocycle hf hdense hθ hc S).twistedCochainComplexIsoToRowFinite
        (fibrationLocalSystem R p y₀).isDGRightModule) ≪≫
    BrownModel.fibrationHomologyIsoOfCocycleEq hN p n

/-- The fibration isomorphism of DG Morse homology is the identification of the DG Morse complex
with the row-finite twisted complex followed by Brown's isomorphism. -/
theorem dgMorseFibrationHomologyIso_hom (p : C(Z, Y))
    [QuasiIso (N.projFibrationComparisonCochainMap p)] (n : ℕ) :
    (hX.dgMorseFibrationHomologyIso hf hdense hθ hc hN p n).hom =
      homologyMap ((hX.barraudCorneaCocycle hf hdense hθ hc
          S).twistedCochainComplexIsoToRowFinite
            (fibrationLocalSystem R p y₀).isDGRightModule).hom (-n) ≫
        (BrownModel.fibrationHomologyIsoOfCocycleEq hN p n).hom :=
  (rfl)

/-- **Naturality of the fibration isomorphism in maps over `Y`.** For a map `l : Z → W` over `Y`,
from `p` to `q`, the map of DG Morse homology induced by the morphism of DG local systems of `l`
(`TauCeti.fibrationLocalSystemMap`) is `l_*` on the homology of the total spaces. -/
@[reassoc]
theorem homologyMap_dgMorseComplexFunctor_map_dgMorseFibrationHomologyIso_hom {p : C(Z, Y)}
    {q : C(W, Y)} (l : C(Z, W)) (hl : q.comp l = p)
    [QuasiIso (N.projFibrationComparisonCochainMap p)]
    [QuasiIso (N.projFibrationComparisonCochainMap q)] (n : ℕ) :
    homologyMap ((hX.dgMorseComplexFunctor hf hdense hθ hc S).map
        (fibrationLocalSystemMap R l hl)) (-n) ≫
        (hX.dgMorseFibrationHomologyIso hf hdense hθ hc hN q n).hom =
      (hX.dgMorseFibrationHomologyIso hf hdense hθ hc hN p n).hom ≫
        homologyMap ((normalizedCubicalChainComplex R).map (TopCat.ofHom l)) n := by
  -- The DG Morse complex is the twisted complex only up to unfolding `dgMorseComplex`, so the two
  -- naturality squares are pasted as terms.
  have h₁ := congrArg (homologyMap · (-(n : ℤ))) <|
    (hX.barraudCorneaCocycle hf hdense hθ hc
      S).twistedCochainComplexIsoToRowFinite_hom_coefficientCochainComplexMap
        (fibrationLocalSystem R p y₀).isDGRightModule (fibrationLocalSystem R q y₀).isDGRightModule
        (fibrationLocalSystemMap R l hl)
  simp only [homologyMap_comp] at h₁
  have h₂ :=
    BrownModel.homologyMap_coefficientCochainComplexMap_fibrationHomologyIsoOfCocycleEq_hom hN l hl
      n
  rw [dgMorseFibrationHomologyIso_hom, dgMorseFibrationHomologyIso_hom, dgMorseComplexFunctor_map]
  exact (Category.assoc _ _ _).symm.trans <| (eq_whisker h₁.symm _).trans <|
    (Category.assoc _ _ _).trans <| (whisker_eq _ h₂).trans (Category.assoc _ _ _).symm

/-- **The fibration isomorphism for a transitive lifting function.** Let `Φ` be a transitive Moore
lifting function for `p : Z → Y`, so that the Moore loops at `y₀` act on the fibre `p⁻¹(y₀)`. The DG
Morse homology in degree `-n` with coefficients in the chains on this fibre is the homology
`H_n(Z)` of the total space: it is `TauCeti.IsAdaptedPseudoGradient.dgMorseFibrationHomologyIso`
after the inverse of the isomorphism induced by transport from the fibre of the Moore-path
replacement. -/
def dgMorseLiftingHomologyIso {p : C(Z, Y)} {Φ : MooreLiftingFunction p} (hΦ : Φ.IsTransitive)
    [QuasiIso (N.projFibrationComparisonCochainMap p)] (n : ℕ) :
    letI := hΦ.mulAction y₀
    letI := hΦ.continuousSMul y₀
    (hX.dgMorseComplex hf hdense hθ hc S (liftingLocalSystem (R := R) hΦ y₀)).homology (-n) ≅
      ((normalizedCubicalChainComplex R).obj (TopCat.of Z)).homology n :=
  letI := hΦ.mulAction y₀
  letI := hΦ.continuousSMul y₀
  haveI := hX.quasiIso_dgMorseComplexFunctor_map_transportLocalSystemHom hf hdense hθ hc S hΦ
  (isoOfQuasiIsoAt ((hX.dgMorseComplexFunctor hf hdense hθ hc S).map
    (transportLocalSystemHom hΦ y₀)) (-n)).symm ≪≫
      hX.dgMorseFibrationHomologyIso hf hdense hθ hc hN p n

/-- Transport from the fibre of the Moore-path replacement to the fibre `p⁻¹(y₀)`, followed by the
fibration isomorphism for the lifting function, is the fibration isomorphism of `p`. -/
@[reassoc]
theorem homologyMap_dgMorseComplexFunctor_map_dgMorseLiftingHomologyIso_hom {p : C(Z, Y)}
    {Φ : MooreLiftingFunction p} (hΦ : Φ.IsTransitive)
    [QuasiIso (N.projFibrationComparisonCochainMap p)] (n : ℕ) :
    letI := hΦ.mulAction y₀
    letI := hΦ.continuousSMul y₀
    homologyMap ((hX.dgMorseComplexFunctor hf hdense hθ hc S).map
        (transportLocalSystemHom hΦ y₀)) (-n) ≫
        (hX.dgMorseLiftingHomologyIso hf hdense hθ hc hN hΦ n).hom =
      (hX.dgMorseFibrationHomologyIso hf hdense hθ hc hN p n).hom := by
  let := hΦ.mulAction y₀
  let := hΦ.continuousSMul y₀
  have := hX.quasiIso_dgMorseComplexFunctor_map_transportLocalSystemHom hf hdense hθ hc S hΦ
  exact (isoOfQuasiIsoAt ((hX.dgMorseComplexFunctor hf hdense hθ hc S).map
    (transportLocalSystemHom hΦ y₀)) (-n)).hom_inv_id_assoc _

end BrownModel

end IsAdaptedPseudoGradient

/-! ### The fibration theorem -/

/-- Let `θ` be a map out of a closed manifold `M` which meets every path component of `Y` and sends
all the critical points of a function `f` on `M` to one point `y₀`. Then `Y` is path connected: every
path component of `M` contains a critical point of `f`, for instance a minimum if `f` is
differentiable there. A point where `f` is not differentiable is a critical point by convention. -/
theorem pathConnectedSpace_of_forall_criticalPoints_eq {E M Y : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace M] [ChartedSpace E M] [CompactSpace M] {f : M → ℝ}
    [TopologicalSpace Y] {θ : C(M, Y)} {y₀ : Y}
    (hθ : ∀ x : criticalPoints 𝓘(ℝ, E) f, θ x = y₀) (hY : ∀ y, ∃ x, Joined (θ x) y) :
    PathConnectedSpace Y := by
  have := ChartedSpace.locallyPathConnectedSpace E M
  have key (y : Y) : Joined y₀ y := by
    obtain ⟨x, hx⟩ := hY y
    obtain ⟨m, hm, hcrit⟩ : ∃ m ∈ pathComponent x, m ∈ criticalPoints 𝓘(ℝ, E) f := by
      by_cases hd : ∀ m ∈ pathComponent x, MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ) f m
      · obtain ⟨m, hm, hmin⟩ := (IsClosed.pathComponent x).isCompact.exists_isMinOn
          ⟨x, mem_pathComponent_self x⟩
          fun m hm ↦ (hd m hm).continuousAt.continuousWithinAt
        exact ⟨m, hm, (hmin.isLocalMin ((IsOpen.pathComponent x).mem_nhds hm)).mem_criticalPoints
          (BoundarylessManifold.isInteriorPoint' m)⟩
      · push Not at hd
        obtain ⟨m, hm, hmd⟩ := hd
        exact ⟨m, hm, mem_criticalPoints.2 (mvfderiv_zero_of_not_mdifferentiableAt hmd)⟩
    exact hθ ⟨m, hcrit⟩ ▸ ((Joined.map hm θ.continuous).symm.trans hx)
  exact ⟨⟨y₀⟩, fun y z ↦ (key y).symm.trans (key z)⟩

namespace IsAdaptedPseudoGradient

namespace IsMorseSmale

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {ι : Type} [Countable ι]
  {hX : IsAdaptedPseudoGradient f X} (h : hX.IsMorseSmale) {c : ι → ℝ} (hf : IsMorse 𝓘(ℝ, E) f)
  (hdense : ∀ x y : criticalPoints 𝓘(ℝ, E) f, Ioo (f y) (f x) ⊆ closure (range c))
  {Y : Type} [TopologicalSpace Y] {θ : C(M, Y)} {y₀ : Y}
  (hθ : ∀ x : criticalPoints 𝓘(ℝ, E) f, θ x = y₀)
  (hc : ∀ i (x : criticalPoints 𝓘(ℝ, E) f), c i ≠ f x)
  {k : Type} [CommRing k] [Subsingleton kˣ] [Fintype (criticalPoints 𝓘(ℝ, E) f)]
  {S : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ, E) f ↦
    (manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ)) (hX.morseBrokenTrajectorySpaceComp hc) k}

include h in
/-- **The Barraud–Cornea cocycle is the cocycle of a Brown model.** Let `θ : M → Y` be a weak
homotopy equivalence sending the critical points to `y₀`, and `S` a chain system representing the
fundamental classes of the trajectory spaces, over a commutative ring whose only unit is `1`. Then
some Brown model of `Y` at `y₀` has the Barraud–Cornea cocycle of `S` as its cocycle: the evaluated
chains of any cell chain system over `S` representing the fundamental classes of the Latour cells
complete it to one. -/
theorem exists_brownModel_cocycle_eq (hS : hX.RepresentsFundamentalClasses hc S)
    (hθw : θ.IsWeakHomotopyEquivalence) (K : Type*) :
    ∃ N : BrownModel Y y₀ K k (criticalPoints 𝓘(ℝ, E) f)
        fun x ↦ (manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ),
      N.cocycle = (hX.barraudCorneaCocycle hf hdense hθ hc S).toRowFinite := by
  obtain ⟨μ, hμ, hSμ⟩ := (hX.representsFundamentalClasses_iff hc).1 hS
  obtain ⟨ν, hν, Γ, hΓ⟩ :=
    h.exists_cellChainSystem_isRepresenting_of_subsingleton_units hf hc hdense k hμ hSμ
  exact ⟨hX.morseBrownModel h hf hc hdense hθ K Γ fun u w hu hw ↦
    hX.exists_rowFiniteTwistedDifferential_eq_and_linearCombination_add_eq_of_isRepresenting h hf
      hc hdense hθ K Γ (fun _ ↦ rfl) hν hΓ hθw u w hu hw, hX.morseBrownModel_cocycle ..⟩

include h in
/-- **The fibration theorem for the DG Morse complex** (Barraud–Damian–Humilière–Oancea, Theorem
7.2.1, with coefficients in a commutative ring whose only unit is `1`, such as `ZMod 2`). Let
`θ : M → Y` be a weak homotopy equivalence sending the critical points of the Morse function `f` to
`y₀`, and `S` a chain system representing the fundamental classes of the trajectory spaces. For
every map `p : Z → Y`, there is a quasi-isomorphism from the DG Morse complex with coefficients in
the chains on the fibre of the Moore-path replacement of `p` to the normalized cubical chains on
`Z`, reindexed as a cochain complex in nonpositive degrees, and these chain maps are natural in maps
over `Y`. In particular the DG Morse homology in degree `-n` is `H_n(Z)`.

The comparison of spectral sequences in Theorem 7.2.1 is not part of this statement. For Serre
fibrations, `exists_forall_isIso_hom_arbitraryBaseSerreSpectralSequence` in this namespace gives an
isomorphism from `E²` on, not claimed to be induced by these chain maps. -/
theorem exists_quasiIso_dgMorseComplex_naturality
    (hS : hX.RepresentsFundamentalClasses hc S) (hθw : θ.IsWeakHomotopyEquivalence) :
    ∃ Ψ : ∀ (Z : Type) [TopologicalSpace Z] (p : C(Z, Y)),
        hX.dgMorseComplex hf hdense hθ hc S (fibrationLocalSystem k p y₀) ⟶
          ((normalizedCubicalChainComplex k).obj (TopCat.of Z)).extend
            ComplexShape.embeddingDownNat,
      (∀ (Z : Type) [TopologicalSpace Z] (p : C(Z, Y)), QuasiIso (Ψ Z p)) ∧
      ∀ (Z W : Type) [TopologicalSpace Z] [TopologicalSpace W] (p : C(Z, Y)) (q : C(W, Y))
        (l : C(Z, W)) (hl : q.comp l = p),
        (hX.dgMorseComplexFunctor hf hdense hθ hc S).map (fibrationLocalSystemMap k l hl) ≫
            Ψ W q =
          Ψ Z p ≫ extendMap ((normalizedCubicalChainComplex k).map (TopCat.ofHom l))
            ComplexShape.embeddingDownNat := by
  have := pathConnectedSpace_of_forall_criticalPoints_eq hθ hθw.exists_joined
  obtain ⟨N, hN⟩ := h.exists_brownModel_cocycle_eq hf hdense hθ hc hS hθw Unit
  let m := hX.barraudCorneaCocycle hf hdense hθ hc S
  -- The cocycle of `N` is the row-finite form of `m`, so the comparison of `N` starts there.
  have key : ∀ m', N.cocycle = m' → ∃ Φ : ∀ (Z : Type) [TopologicalSpace Z] (p : C(Z, Y)),
      m'.coefficientCochainComplex (fibrationLocalSystem k p y₀).isDGRightModule ⟶
        ((normalizedCubicalChainComplex k).obj (TopCat.of Z)).extend
          ComplexShape.embeddingDownNat,
      (∀ (Z : Type) [TopologicalSpace Z] (p : C(Z, Y)), QuasiIso (Φ Z p)) ∧
      ∀ (Z W : Type) [TopologicalSpace Z] [TopologicalSpace W] (p : C(Z, Y)) (q : C(W, Y))
        (l : C(Z, W)) (hl : q.comp l = p),
        m'.coefficientCochainComplexMap _ _ (fibrationLocalSystemMap k l hl) ≫ Φ W q =
          Φ Z p ≫ extendMap ((normalizedCubicalChainComplex k).map (TopCat.ofHom l))
            ComplexShape.embeddingDownNat := by
    rintro _ rfl
    exact ⟨fun _ _ p ↦ N.projFibrationComparisonCochainMap p,
      fun _ _ p ↦ N.quasiIso_projFibrationComparisonCochainMap_of_pathConnectedSpace p,
      fun _ _ _ _ _ _ l hl ↦
        N.coefficientCochainComplexMap_comp_projFibrationComparisonCochainMap l hl⟩
  obtain ⟨Φ, hΦ, hnat⟩ := key _ hN
  let e {Z : Type} [TopologicalSpace Z] (p : C(Z, Y)) :
      hX.dgMorseComplex hf hdense hθ hc S (fibrationLocalSystem k p y₀) ≅
        m.toRowFinite.coefficientCochainComplex (fibrationLocalSystem k p y₀).isDGRightModule :=
    m.twistedCochainComplexIsoToRowFinite _
  refine ⟨fun Z _ p ↦ (e p).hom ≫ Φ Z p, fun Z _ p ↦ ?_, fun Z W _ _ p q l hl ↦ ?_⟩
  · have := hΦ Z p
    exact quasiIso_comp _ _
  · -- The DG Morse complex is the twisted complex only up to unfolding `dgMorseComplex`, so the two
    -- naturality squares are pasted as terms.
    have h₁ := m.twistedCochainComplexIsoToRowFinite_hom_coefficientCochainComplexMap
      (fibrationLocalSystem k p y₀).isDGRightModule (fibrationLocalSystem k q y₀).isDGRightModule
      (fibrationLocalSystemMap k l hl)
    exact (Category.assoc _ _ _).symm.trans <| (eq_whisker h₁.symm _).trans <|
      (Category.assoc _ _ _).trans <|
        (whisker_eq _ (hnat Z W p q l hl)).trans (Category.assoc _ _ _).symm

end IsMorseSmale

end IsAdaptedPseudoGradient

/-- **Morse data on a closed connected manifold.** Let `f` be a Morse function on a closed connected
manifold `M` and `m₀` a point of `M`. Then `f` has a Morse–Smale adapted pseudo-gradient `X`, levels
`c` on which to record its trajectories, a map `θ : M → M` homotopic to the identity which sends
every critical point to `m₀`, and a chain system `S` representing the fundamental classes of the
trajectory spaces, over any commutative ring whose only unit is `1`, such as `ZMod 2`. These are the
data from which the DG Morse complex of `f` and its comparison with fibrations are built. -/
theorem IsMorse.exists_isMorseSmale_representsFundamentalClasses
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {M : Type} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    [CompactSpace M] [T2Space M] [ConnectedSpace M] {f : M → ℝ} (hf : IsMorse 𝓘(ℝ, E) f) (m₀ : M)
    [Fintype (criticalPoints 𝓘(ℝ, E) f)] (k : Type) [CommRing k] [Subsingleton kˣ] :
    ∃ (X : (x : M) → TangentSpace 𝓘(ℝ, E) x) (hX : IsAdaptedPseudoGradient f X) (ι : Type)
      (_ : Countable ι) (c : ι → ℝ) (hc : ∀ i (x : criticalPoints 𝓘(ℝ, E) f), c i ≠ f x)
      (_ : ∀ x y : criticalPoints 𝓘(ℝ, E) f, Ioo (f y) (f x) ⊆ closure (range c))
      (θ : C(M, M)) (_ : ∀ x : criticalPoints 𝓘(ℝ, E) f, θ x = m₀)
      (S : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ, E) f ↦
        (manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ)) (hX.morseBrokenTrajectorySpaceComp hc) k),
      hX.IsMorseSmale ∧ (ContinuousMap.id M).Homotopic θ ∧
      hX.RepresentsFundamentalClasses hc S := by
  have := ChartedSpace.locallyPathConnectedSpace E M
  have := pathConnectedSpace_iff_connectedSpace.2 ‹ConnectedSpace M›
  obtain ⟨X, hX, h⟩ := hf.exists_isMorseSmale
  obtain ⟨c, hc, hdense⟩ := hf.exists_levels
  obtain ⟨θ, hθ, hθm⟩ := hf.finite_criticalPoints.exists_homotopic_forall_eq E
    (ContinuousMap.id M) (y := fun _ ↦ m₀) fun x _ ↦ PathConnectedSpace.joined x m₀
  obtain ⟨S, hS⟩ := h.exists_representsFundamentalClasses hf hc hdense k
  exact ⟨X, hX, ℕ, inferInstance, c, hc, hdense, θ, fun x ↦ hθm x x.property, S, h, hθ, hS⟩

/-- **The fibration theorem over a closed connected manifold**
(Barraud–Damian–Humilière–Oancea, Theorem 7.2.1, with coefficients in a commutative ring whose only
unit is `1`, such as `ZMod 2`). Let `f` be a Morse function on a closed connected manifold `M` and
`m₀` a point of `M`. Then `f` has a Morse–Smale adapted pseudo-gradient `X`, levels `c` on which to
record its trajectories, a map `θ : M → M` homotopic to the identity which sends every critical
point to `m₀`, and a chain system `S` representing the fundamental classes of the trajectory spaces.
With all these data, for any map `p : Z → M`, in particular for any fibration, there is a
quasi-isomorphism from the DG Morse complex with coefficients in the chains on the fibre of the
Moore-path replacement of `p` to the normalized cubical chains on `Z`, reindexed as a cochain
complex in nonpositive degrees, and these chain maps are natural in maps over `M`. In particular the
DG Morse homology in degree `-n` is `H_n(Z)`.

The comparison of spectral sequences in Theorem 7.2.1 is not part of this statement. For Serre
fibrations, `TauCeti.IsMorse.exists_forall_isIso_hom_arbitraryBaseSerreSpectralSequence` gives an
isomorphism from `E²` on, not claimed to be induced by these chain maps. -/
theorem IsMorse.exists_quasiIso_dgMorseComplex_naturality
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {M : Type} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    [CompactSpace M] [T2Space M] [ConnectedSpace M] {f : M → ℝ} (hf : IsMorse 𝓘(ℝ, E) f) (m₀ : M)
    [Fintype (criticalPoints 𝓘(ℝ, E) f)] (k : Type) [CommRing k] [Subsingleton kˣ] :
    ∃ (X : (x : M) → TangentSpace 𝓘(ℝ, E) x) (hX : IsAdaptedPseudoGradient f X) (ι : Type)
      (_ : Countable ι) (c : ι → ℝ) (hc : ∀ i (x : criticalPoints 𝓘(ℝ, E) f), c i ≠ f x)
      (hdense : ∀ x y : criticalPoints 𝓘(ℝ, E) f, Ioo (f y) (f x) ⊆ closure (range c))
      (θ : C(M, M)) (hθ : ∀ x : criticalPoints 𝓘(ℝ, E) f, θ x = m₀)
      (S : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ, E) f ↦
        (manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ)) (hX.morseBrokenTrajectorySpaceComp hc) k),
      hX.IsMorseSmale ∧ (ContinuousMap.id M).Homotopic θ ∧
      hX.RepresentsFundamentalClasses hc S ∧
      ∃ Ψ : ∀ (Z : Type) [TopologicalSpace Z] (p : C(Z, M)),
          hX.dgMorseComplex hf hdense hθ hc S (fibrationLocalSystem k p m₀) ⟶
            ((normalizedCubicalChainComplex k).obj (TopCat.of Z)).extend
              ComplexShape.embeddingDownNat,
        (∀ (Z : Type) [TopologicalSpace Z] (p : C(Z, M)), QuasiIso (Ψ Z p)) ∧
        ∀ (Z W : Type) [TopologicalSpace Z] [TopologicalSpace W] (p : C(Z, M)) (q : C(W, M))
          (l : C(Z, W)) (hl : q.comp l = p),
          (hX.dgMorseComplexFunctor hf hdense hθ hc S).map (fibrationLocalSystemMap k l hl) ≫
              Ψ W q =
            Ψ Z p ≫ extendMap ((normalizedCubicalChainComplex k).map (TopCat.ofHom l))
              ComplexShape.embeddingDownNat := by
  obtain ⟨X, hX, ι, hι, c, hc, hdense, θ, hθm, S, h, hθ, hS⟩ :=
    hf.exists_isMorseSmale_representsFundamentalClasses m₀ k
  exact ⟨X, hX, ι, hι, c, hc, hdense, θ, hθm, S, h, hθ, hS,
    h.exists_quasiIso_dgMorseComplex_naturality hf hdense _ hc hS
      (.of_homotopic .id hθ)⟩

end TauCeti
