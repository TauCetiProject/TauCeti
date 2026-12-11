/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.DGLocalSystem.Classical.Twisted
public import TauCeti.Geometry.Manifold.Morse.DG.Classical
public import TauCeti.Geometry.Manifold.Morse.DG.CollapseMap
public import TauCeti.Geometry.Manifold.Morse.DG.LocalSystem

/-!
# Classical recovery is natural in the choices

Let `f` be a Morse function on a compact boundaryless manifold `M`, with an adapted
pseudo-gradient satisfying the Morse–Smale condition. Its DG Morse complex
(`TauCeti.IsAdaptedPseudoGradient.dgMorseComplex`) depends on two choices: a twisting chain system
`S` on the trajectory spaces, and a map `θ : M → Y` sending every critical point to `y₀`, through
which the trajectories are evaluated into Moore loops. Changing either choice is compared by a
continuation map: a homotopy `T` from `S` to `S'` gives the continuation isomorphism
`TauCeti.IsAdaptedPseudoGradient.dgMorseComplexIsoOfHomotopy`, and a homotopy `H` from `θ₀` to `θ₁`
(with a marked homotopy of `S`) gives the continuation map
`TauCeti.IsAdaptedPseudoGradient.dgMorseComplexCollapseHom`. For a local system `L` on `Y`, read at
`y₀` as a DG local system concentrated in degree zero, the DG Morse complex is the Morse complex
with coefficients in `θ^* L`
(`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.dgMorseComplexClassicalIso`).
This file shows that this classical recovery is natural in both choices.

* **The degree-zero continuation cocycles.** The image in the group ring `R[π₁(Y, y₀)]` of the
  continuation cocycle `1 + q_* h` of a homotopy of chain systems is the identity matrix
  (`IsMorseSmale.loopChainToGroupAlgebra_barraudCorneaContinuationCocycle_ν`): the chains `h x y`
  have positive dimension when `ind x > ind y`, and vanish otherwise, the trajectory spaces being
  empty. The image of the continuation cocycle of a homotopy `H` of collapse maps is the diagonal
  matrix of the classes of the tracks `t ↦ H (t, x)` at the critical points
  (`IsMorseSmale.loopChainToGroupAlgebra_barraudCorneaCollapseCocycle_ν`), for the same reason.
* **Changing the chain system.** Through the classical recovery for `S` and for `S'`, the
  continuation isomorphism of `T` is the identity of the Morse complex with coefficients in `θ^* L`
  (`IsMorseSmale.dgMorseComplexIsoOfHomotopy_hom_comp_dgMorseComplexClassicalIso_hom`). When
  `Y = M` and `θ` is homotopic to the identity, the same holds for the identification with the
  Morse complex with coefficients in `L` itself
  (`IsMorseSmale.dgMorseComplexIsoOfHomotopy_hom_comp_dgMorseComplexClassicalHomotopyIso_hom`).
* **Changing the collapse map.** Through the classical recovery for `θ₀` and for `θ₁`, the
  continuation map of `H` is the map of Morse complexes induced by the isomorphism
  `θ₀^* L ≅ θ₁^* L` given by transport along the tracks of `H`
  (`LocalCoefficientSystem.pullbackHomotopyIso`,
  `IsMorseSmale.dgMorseComplexCollapseHom_comp_dgMorseComplexClassicalIso_hom`). The track at a
  critical point is a loop at `y₀`, and its point chain acts on the fibre `L(y₀)` by transport along
  the track itself.

So DG Morse homology with coefficients concentrated in degree zero is Morse homology with local
coefficients, compatibly with the identifications of the DG Morse complexes for different choices.

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient.IsMorseSmale`:

* `loopChainToGroupAlgebra_barraudCorneaContinuationCocycle_ν`,
  `loopChainToGroupAlgebra_barraudCorneaCollapseCocycle_ν`: the degree-zero truncations of the two
  continuation cocycles.
* `dgMorseComplexIsoOfHomotopy_hom_comp_dgMorseComplexClassicalIso_hom`,
  `dgMorseComplexIsoOfHomotopy_hom_comp_dgMorseComplexClassicalHomotopyIso_hom`: classical recovery
  does not depend on the chain system.
* `dgMorseComplexCollapseHom_comp_dgMorseComplexClassicalIso_hom`: classical recovery carries the
  change of collapse map to transport along the homotopy.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapters 5 and 6.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §1.4.
-/

public section

open CategoryTheory MulOpposite Set
open scoped ContDiff Manifold

universe u w

namespace TauCeti

namespace IsAdaptedPseudoGradient

namespace IsMorseSmale

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {ι : Type*}
  {hX : IsAdaptedPseudoGradient f X} {c : ι → ℝ}
  (h : hX.IsMorseSmale) (hf : IsMorse 𝓘(ℝ, E) f)
  {Y : TopCat.{u}} {θ : C(M, Y)} {y₀ : Y} {R : Type u} [CommRing R]
  [Fintype (criticalPoints 𝓘(ℝ, E) f)] [DecidableEq (criticalPoints 𝓘(ℝ, E) f)]
  (hdense : ∀ x y : criticalPoints 𝓘(ℝ, E) f, Ioo (f y) (f x) ⊆ closure (range c))
  (hθ : ∀ x : criticalPoints 𝓘(ℝ, E) f, θ x = y₀)
  (hc : ∀ i (x : criticalPoints 𝓘(ℝ, E) f), c i ≠ f x)
  {S S' : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ, E) f ↦
    (manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ)) (hX.morseBrokenTrajectorySpaceComp hc) R}
  (L : LocalCoefficientSystem.{u, u, w} R Y)

omit [DecidableEq (criticalPoints 𝓘(ℝ, E) f)] in
/-- The degree-zero truncation of the push-forward of a homogeneous chain of degree `k` into the
Moore loops vanishes when `k ≠ 0`, and also when `k = 0` if the source space is empty. -/
private theorem loopChainToGroupAlgebra_cubicalChainSumMap_eq_zero {Z : Type*}
    [TopologicalSpace Z] (q : C(Z, MooreLoopSpace Y y₀)) {k : ℤ}
    {a : normalizedCubicalChainAlgebra Z R} (ha : a ∈ cubicalChainGrading Z R k)
    (hZ : k = 0 → IsEmpty Z) :
    loopChainToGroupAlgebra Y y₀ R (cubicalChainSumMap R q a) = 0 := by
  by_cases hk : k = 0
  · have := hZ hk
    rw [Subsingleton.elim a 0, map_zero, map_zero]
  · exact loopChainToGroupAlgebra_eq_zero_of_mem hk (cubicalChainSumMap_mem _ ha)

include h hf in
omit [Fintype (criticalPoints 𝓘(ℝ, E) f)] [DecidableEq (criticalPoints 𝓘(ℝ, E) f)] in
/-- Under the Morse–Smale condition, the trajectory space from `x` to `y` is empty when the
cohomological degree `ind y - ind x` of its chains is zero. -/
private theorem isEmpty_morseBrokenTrajectorySpace_of_sub_eq_zero
    {x y : criticalPoints 𝓘(ℝ, E) f}
    (hk : (manifoldMorseIndex 𝓘(ℝ, E) f y : ℤ) - manifoldMorseIndex 𝓘(ℝ, E) f x = 0) :
    IsEmpty (hX.morseBrokenTrajectorySpace c x y) := by
  rw [h.morseBrokenTrajectorySpace_eq_empty_of_le hf (by omega)]
  infer_instance

include h in
/-- **The continuation cocycle of a homotopy of chain systems is the identity in degree zero.**
Under the Morse–Smale condition, the image in the group ring `R[π₁(Y, y₀)]` of the continuation
cocycle `1 + q_* h` of a homotopy `T` between chain systems graded by the Morse index is the
identity matrix: the chain `h x y` has positive dimension when `ind x > ind y`, and the trajectory
space from `x` to `y` is empty otherwise. -/
theorem loopChainToGroupAlgebra_barraudCorneaContinuationCocycle_ν (T : S.Homotopy S')
    (x y : criticalPoints 𝓘(ℝ, E) f) :
    loopChainToGroupAlgebra Y y₀ R ((hX.barraudCorneaContinuationCocycle hf hdense hθ hc T).ν x y) =
      (1 : Matrix _ _ (MonoidAlgebra R (FundamentalGroup Y y₀))) x y := by
  rw [barraudCorneaContinuationCocycle_ν, map_add, Matrix.one_apply, Matrix.one_apply]
  have hδ : loopChainToGroupAlgebra Y y₀ R (if x = y then 1 else 0) = if x = y then 1 else 0 := by
    split_ifs <;> simp
  rw [hδ, add_eq_left]
  exact loopChainToGroupAlgebra_cubicalChainSumMap_eq_zero _ (T.mem_graded x y)
    (h.isEmpty_morseBrokenTrajectorySpace_of_sub_eq_zero hf)

include h in
/-- On the fibre of a classical local system, the continuation map of a homotopy of chain systems
is the identity. -/
private theorem continuationMap_barraudCorneaContinuationCocycle_ν (T : S.Homotopy S')
    (g : criticalPoints 𝓘(ℝ, E) f → L.obj (FundamentalGroupoid.mk y₀)) :
    continuationMap R (L.obj (FundamentalGroupoid.mk y₀))
      (hX.barraudCorneaContinuationCocycle hf hdense hθ hc T).ν g = g := by
  rw [← continuationMap_loopChainToGroupAlgebra L]
  funext y
  simp only [continuationMap_apply,
    h.loopChainToGroupAlgebra_barraudCorneaContinuationCocycle_ν hf hdense hθ hc T]
  rw [Fintype.sum_eq_single y fun x hx ↦ by simp [Matrix.one_apply_ne hx]]
  simp

variable (𝔬 : MorseOrientation f X)
  (hS : ∀ (x y : criticalPoints 𝓘(ℝ, E) f)
    (hxy : manifoldMorseIndex 𝓘(ℝ, E) f x = manifoldMorseIndex 𝓘(ℝ, E) f y + 1)
    (w : hX.morseBrokenTrajectorySpace c x y),
    NormalizedCubicalChain.zeroEquiv _ R (S.chain x y 0) w =
      hX.trajectorySign (𝔬.chart x) (𝔬.chart y) (𝔬.orientation x) (𝔬.orientation y) hxy
        (h.morseBrokenTrajectorySpaceEquivSlice hf (hdense x y) hxy w))
  (hS' : ∀ (x y : criticalPoints 𝓘(ℝ, E) f)
    (hxy : manifoldMorseIndex 𝓘(ℝ, E) f x = manifoldMorseIndex 𝓘(ℝ, E) f y + 1)
    (w : hX.morseBrokenTrajectorySpace c x y),
    NormalizedCubicalChain.zeroEquiv _ R (S'.chain x y 0) w =
      hX.trajectorySign (𝔬.chart x) (𝔬.chart y) (𝔬.orientation x) (𝔬.orientation y) hxy
        (h.morseBrokenTrajectorySpaceEquivSlice hf (hdense x y) hxy w))

/-- **Classical recovery does not depend on the chain system.** Under the Morse–Smale condition,
let `S` and `S'` be twisting chain systems graded by the Morse index that give each trajectory
between critical points of consecutive index its sign for the orientations `𝔬`, and `T` a homotopy
from `S` to `S'`. For a local system `L` on `Y`, read at `y₀` as a DG local system concentrated in
degree zero, the continuation isomorphism of `T` followed by the classical recovery for `S'` is the
classical recovery for `S`: through the two identifications with the Morse complex with
coefficients in `θ^* L`, the continuation isomorphism is the identity. -/
@[reassoc]
theorem dgMorseComplexIsoOfHomotopy_hom_comp_dgMorseComplexClassicalIso_hom (T : S.Homotopy S') :
    (hX.dgMorseComplexIsoOfHomotopy hf hdense hθ hc h T (classicalDGLocalSystem y₀ L)).hom ≫
        (h.dgMorseComplexClassicalIso hf hdense hθ hc S' 𝔬 hS' L).hom =
      (h.dgMorseComplexClassicalIso hf hdense hθ hc S 𝔬 hS L).hom := by
  refine HomologicalComplex.hom_ext _ _ fun n ↦ ModuleCat.hom_ext (LinearMap.ext fun g ↦ ?_)
  apply (h.twistedMorseComplexXEquiv hf 𝔬 _ n).injective
  apply Subtype.ext
  simp only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply]
  rw [twistedMorseComplexXEquiv_dgMorseComplexClassicalIso_hom_f,
    twistedMorseComplexXEquiv_dgMorseComplexClassicalIso_hom_f, dgMorseComplexIsoOfHomotopy_hom]
  -- `continuationHom_f_apply` is stated for twisted complexes, which `dgMorseComplex` unfolds to;
  -- `rw` cannot match it through that unfolding, so it is applied under `congrArg`.
  exact congrArg _ ((ContinuationCocycle.continuationHom_f_apply _ _ n g).trans
    (h.continuationMap_barraudCorneaContinuationCocycle_ν hf hdense hθ hc L T _))

section Collapse

variable {θ₀ θ₁ : C(M, Y)} (hθ₀ : ∀ x : criticalPoints 𝓘(ℝ, E) f, θ₀ x = y₀)
  (hθ₁ : ∀ x : criticalPoints 𝓘(ℝ, E) f, θ₁ x = y₀) (H : θ₀.Homotopy θ₁)

include h in
/-- **The continuation cocycle of a homotopy of collapse maps in degree zero.** Under the
Morse–Smale condition, the image in the group ring `R[π₁(Y, y₀)]` of the continuation cocycle of a
homotopy `H` from `θ₀` to `θ₁` is the diagonal matrix of the classes of the tracks of `H` at the
critical points, loops at `y₀`: the chains of the marked homotopy have positive dimension when
`ind x > ind y`, and the marked trajectory space from `x` to `y` is empty otherwise. -/
theorem loopChainToGroupAlgebra_barraudCorneaCollapseCocycle_ν
    (T : S.MarkedHomotopy
      (hX.length_morseLevelPath_comp_inclusion_morseBrokenTrajectorySpaceComp hf hdense hc))
    (x y : criticalPoints 𝓘(ℝ, E) f) :
    loopChainToGroupAlgebra Y y₀ R
        ((hX.barraudCorneaCollapseCocycle hf hdense hθ₀ hθ₁ hc H T).ν x y) =
      Matrix.diagonal (fun x ↦ MonoidAlgebra.single
        (MooreLoopSpace.fundamentalGroupHom y₀ (H.mooreTrackLoop (hθ₀ x) (hθ₁ x))) 1) x y := by
  rw [barraudCorneaCollapseCocycle_ν, map_add, Matrix.diagonal_apply, Matrix.diagonal_apply]
  have hδ : loopChainToGroupAlgebra Y y₀ R (if x = y then cubicalChainPoint _ R
      (H.mooreTrackLoop (hθ₀ x) (hθ₁ x)) else 0) = if x = y then MonoidAlgebra.single
        (MooreLoopSpace.fundamentalGroupHom y₀ (H.mooreTrackLoop (hθ₀ x) (hθ₁ x))) 1 else 0 := by
    split_ifs <;> simp
  rw [hδ, add_eq_left]
  -- A marked point of an empty trajectory space would be a point of it.
  exact loopChainToGroupAlgebra_cubicalChainSumMap_eq_zero _ (T.mem_graded x y) fun hk ↦
    ⟨fun p ↦ (h.isEmpty_morseBrokenTrajectorySpace_of_sub_eq_zero hf hk).false p.val.1⟩

include h in
/-- On the fibre of a classical local system, the continuation map of a homotopy of collapse maps
acts at each critical point by the monodromy of the track there. -/
private theorem continuationMap_barraudCorneaCollapseCocycle_ν
    (T : S.MarkedHomotopy
      (hX.length_morseLevelPath_comp_inclusion_morseBrokenTrajectorySpaceComp hf hdense hc))
    (g : criticalPoints 𝓘(ℝ, E) f → L.obj (FundamentalGroupoid.mk y₀))
    (y : criticalPoints 𝓘(ℝ, E) f) :
    continuationMap R (L.obj (FundamentalGroupoid.mk y₀))
      (hX.barraudCorneaCollapseCocycle hf hdense hθ₀ hθ₁ hc H T).ν g y =
        LocalCoefficientSystem.monodromyRepresentation L y₀
          (MooreLoopSpace.fundamentalGroupHom y₀ (H.mooreTrackLoop (hθ₀ y) (hθ₁ y)))⁻¹ (g y) := by
  rw [← continuationMap_loopChainToGroupAlgebra L]
  simp only [continuationMap_apply,
    h.loopChainToGroupAlgebra_barraudCorneaCollapseCocycle_ν hf hdense hc hθ₀ hθ₁ H T]
  rw [Fintype.sum_eq_single y fun x hx ↦ by simp [Matrix.diagonal_apply_ne _ hx]]
  simp [classicalGroupAlgebraAction_op_apply]

include h in
/-- Read in the fibres at the critical points, the continuation map of a homotopy `H` of collapse
maps on the fibre of a classical local system is transport along the paths `t ↦ H (t, x)`. -/
private theorem criticalPointsFiberTransportEquiv_continuationMap_barraudCorneaCollapseCocycle_ν
    (T : S.MarkedHomotopy
      (hX.length_morseLevelPath_comp_inclusion_morseBrokenTrajectorySpaceComp hf hdense hc))
    (g : criticalPoints 𝓘(ℝ, E) f → L.obj (FundamentalGroupoid.mk y₀))
    (y : criticalPoints 𝓘(ℝ, E) f) :
    criticalPointsFiberTransportEquiv hθ₁ L (continuationMap R (L.obj (FundamentalGroupoid.mk y₀))
      (hX.barraudCorneaCollapseCocycle hf hdense hθ₀ hθ₁ hc H T).ν g) y =
        L.map ⟦H.evalAt y⟧ (criticalPointsFiberTransportEquiv hθ₀ L g y) := by
  rw [criticalPointsFiberTransportEquiv_apply, criticalPointsFiberTransportEquiv_apply,
    h.continuationMap_barraudCorneaCollapseCocycle_ν hf hdense hc L hθ₀ hθ₁ H T]
  -- The track loop at `y` is the path `t ↦ H (t, y)` with its ends moved to `y₀`.
  have hp : (H.mooreTrackLoop (hθ₀ y) (hθ₁ y)).toPath =
      (H.evalAt y).cast (hθ₀ y).symm (hθ₁ y).symm := by
    ext s
    simp [MooreLoopSpace.toPath_apply]
  have hγ : (MooreLoopSpace.fundamentalGroupHom y₀ (H.mooreTrackLoop (hθ₀ y) (hθ₁ y)))⁻¹.asHom =
      (Path.Homotopic.Quotient.mk (H.evalAt y)).cast (hθ₀ y).symm (hθ₁ y).symm := by
    simp [hp]
  rw [LocalCoefficientSystem.monodromyRepresentation_apply, hγ,
    ← LocalCoefficientSystem.transport_apply L ((Path.Homotopic.Quotient.mk (H.evalAt y)).cast _ _),
    LocalCoefficientSystem.transport_cast L (Path.Homotopic.Quotient.mk (H.evalAt y))
      (hθ₀ y).symm (hθ₁ y).symm, LinearEquiv.trans_apply, LinearEquiv.trans_apply,
    LinearEquiv.apply_symm_apply, LocalCoefficientSystem.transport_apply]
  -- `⟦H.evalAt y⟧` is notation for `Path.Homotopic.Quotient.mk (H.evalAt y)`.
  rfl

variable (𝔬 : MorseOrientation f X)
  (hS : ∀ (x y : criticalPoints 𝓘(ℝ, E) f)
    (hxy : manifoldMorseIndex 𝓘(ℝ, E) f x = manifoldMorseIndex 𝓘(ℝ, E) f y + 1)
    (w : hX.morseBrokenTrajectorySpace c x y),
    NormalizedCubicalChain.zeroEquiv _ R (S.chain x y 0) w =
      hX.trajectorySign (𝔬.chart x) (𝔬.chart y) (𝔬.orientation x) (𝔬.orientation y) hxy
        (h.morseBrokenTrajectorySpaceEquivSlice hf (hdense x y) hxy w))

/-- **Classical recovery carries the change of collapse map to transport along the homotopy.**
Under the Morse–Smale condition, let `S` be a twisting chain system graded by the Morse index that
gives each trajectory between critical points of consecutive index its sign for the orientations
`𝔬`, `H` a homotopy from `θ₀` to `θ₁`, and `T` a marked homotopy of `S`. For a local system `L` on
`Y`, read at `y₀` as a DG local system concentrated in degree zero, the continuation map of `H`
followed by the classical recovery for `θ₁` is the classical recovery for `θ₀` followed by the map
of Morse complexes induced by the isomorphism `θ₀^* L ≅ θ₁^* L` of transport along the paths
`t ↦ H (t, x)` (`TauCeti.LocalCoefficientSystem.pullbackHomotopyIso`). -/
@[reassoc]
theorem dgMorseComplexCollapseHom_comp_dgMorseComplexClassicalIso_hom
    (T : S.MarkedHomotopy
      (hX.length_morseLevelPath_comp_inclusion_morseBrokenTrajectorySpaceComp hf hdense hc)) :
    hX.dgMorseComplexCollapseHom hf hdense hθ₀ hθ₁ hc H T (classicalDGLocalSystem y₀ L) ≫
        (h.dgMorseComplexClassicalIso hf hdense hθ₁ hc S 𝔬 hS L).hom =
      (h.dgMorseComplexClassicalIso hf hdense hθ₀ hc S 𝔬 hS L).hom ≫
        h.twistedMorseComplexMap hf 𝔬
          ((LocalCoefficientSystem.pullbackHomotopyIso (X := TopCat.of M) H).hom.app L) := by
  refine HomologicalComplex.hom_ext _ _ fun n ↦ ModuleCat.hom_ext (LinearMap.ext fun g ↦ ?_)
  apply (h.twistedMorseComplexXEquiv hf 𝔬 _ n).injective
  apply Subtype.ext
  funext y
  simp only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply]
  rw [twistedMorseComplexXEquiv_dgMorseComplexClassicalIso_hom_f,
    twistedMorseComplexXEquiv_twistedMorseComplexMap_f,
    twistedMorseComplexXEquiv_dgMorseComplexClassicalIso_hom_f, dgMorseComplexCollapseHom_def]
  -- As in `dgMorseComplexIsoOfHomotopy_hom_comp_dgMorseComplexClassicalIso_hom`,
  -- `continuationHom_f_apply` is applied under `congrArg`, through the unfolding of
  -- `dgMorseComplex`.
  refine (congrArg (fun G ↦ criticalPointsFiberTransportEquiv hθ₁ L G y)
    (ContinuationCocycle.continuationHom_f_apply _ _ n g)).trans ?_
  rw [LocalCoefficientSystem.pullbackHomotopyIso_hom_app_app]
  exact h.criticalPointsFiberTransportEquiv_continuationMap_barraudCorneaCollapseCocycle_ν hf hdense
    hc L hθ₀ hθ₁ H T _ y

end Collapse

end IsMorseSmale

end IsAdaptedPseudoGradient

/-! ### Coefficients in a local system on the manifold -/

namespace IsAdaptedPseudoGradient.IsMorseSmale

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {ι : Type*}
  {hX : IsAdaptedPseudoGradient f X} {c : ι → ℝ}
  (h : hX.IsMorseSmale) (hf : IsMorse 𝓘(ℝ, E) f)
  {θ : C(M, TopCat.of M)} {y₀ : TopCat.of M} {R : Type u} [CommRing R]
  [Fintype (criticalPoints 𝓘(ℝ, E) f)] [DecidableEq (criticalPoints 𝓘(ℝ, E) f)]
  (hdense : ∀ x y : criticalPoints 𝓘(ℝ, E) f, Ioo (f y) (f x) ⊆ closure (range c))
  (hθ : ∀ x : criticalPoints 𝓘(ℝ, E) f, θ x = y₀)
  (hc : ∀ i (x : criticalPoints 𝓘(ℝ, E) f), c i ≠ f x)
  {S S' : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ, E) f ↦
    (manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ)) (hX.morseBrokenTrajectorySpaceComp hc) R}
  (𝔬 : MorseOrientation f X)
  (hS : ∀ (x y : criticalPoints 𝓘(ℝ, E) f)
    (hxy : manifoldMorseIndex 𝓘(ℝ, E) f x = manifoldMorseIndex 𝓘(ℝ, E) f y + 1)
    (w : hX.morseBrokenTrajectorySpace c x y),
    NormalizedCubicalChain.zeroEquiv _ R (S.chain x y 0) w =
      hX.trajectorySign (𝔬.chart x) (𝔬.chart y) (𝔬.orientation x) (𝔬.orientation y) hxy
        (h.morseBrokenTrajectorySpaceEquivSlice hf (hdense x y) hxy w))
  (hS' : ∀ (x y : criticalPoints 𝓘(ℝ, E) f)
    (hxy : manifoldMorseIndex 𝓘(ℝ, E) f x = manifoldMorseIndex 𝓘(ℝ, E) f y + 1)
    (w : hX.morseBrokenTrajectorySpace c x y),
    NormalizedCubicalChain.zeroEquiv _ R (S'.chain x y 0) w =
      hX.trajectorySign (𝔬.chart x) (𝔬.chart y) (𝔬.orientation x) (𝔬.orientation y) hxy
        (h.morseBrokenTrajectorySpaceEquivSlice hf (hdense x y) hxy w))
  (H : θ.Homotopy (ContinuousMap.id M)) (L : LocalCoefficientSystem.{u, u, w} R (TopCat.of M))

/-- **Classical recovery on the manifold does not depend on the chain system.** Under the
Morse–Smale condition, let the Barraud–Cornea cocycles be evaluated into the Moore loops of `M`
through a map `θ : M → M` homotopic to the identity by `H`, and let `T` be a homotopy between
chain systems `S` and `S'` as in
`dgMorseComplexIsoOfHomotopy_hom_comp_dgMorseComplexClassicalIso_hom`. For a local system `L` on
`M`, the continuation isomorphism of `T` followed by the identification of the DG Morse complex of
`S'` with the Morse complex with coefficients in `L` is that identification for `S`. -/
@[reassoc]
theorem dgMorseComplexIsoOfHomotopy_hom_comp_dgMorseComplexClassicalHomotopyIso_hom
    (T : S.Homotopy S') :
    (hX.dgMorseComplexIsoOfHomotopy hf hdense hθ hc h T (classicalDGLocalSystem y₀ L)).hom ≫
        (h.dgMorseComplexClassicalHomotopyIso hf hdense hθ hc S' 𝔬 hS' H L).hom =
      (h.dgMorseComplexClassicalHomotopyIso hf hdense hθ hc S 𝔬 hS H L).hom := by
  refine HomologicalComplex.hom_ext _ _ fun n ↦ ModuleCat.hom_ext (LinearMap.ext fun g ↦ ?_)
  apply (h.twistedMorseComplexXEquiv hf 𝔬 _ n).injective
  apply Subtype.ext
  funext x
  simp only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply]
  rw [twistedMorseComplexXEquiv_dgMorseComplexClassicalHomotopyIso_hom_f,
    twistedMorseComplexXEquiv_dgMorseComplexClassicalHomotopyIso_hom_f, ← ModuleCat.comp_apply,
    ← HomologicalComplex.comp_f,
    h.dgMorseComplexIsoOfHomotopy_hom_comp_dgMorseComplexClassicalIso_hom hf hdense hθ hc L 𝔬 hS
      hS' T]

end IsAdaptedPseudoGradient.IsMorseSmale

end TauCeti
