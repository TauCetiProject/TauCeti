/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DG.Twisted.Kunneth.GroupAlgebra
public import TauCeti.AlgebraicTopology.FundamentalGroup.Product
public import TauCeti.Geometry.Manifold.Morse.Boundary.Prod.LocalCoefficient.Basic
public import TauCeti.Geometry.Manifold.Morse.DG.Classical
public import TauCeti.Geometry.Manifold.Morse.Stable.Pair.Prod

/-!
# The truncated Barraud–Cornea cocycle of a product

Let `f` be a Morse function on a compact boundaryless manifold `M` with a Morse–Smale adapted
pseudo-gradient `X`, and likewise `g`, `Y` on `N`. The separated sum `f ∘ Prod.fst + g ∘ Prod.snd`
on `M × N`, with the product field `(X, Y)`, is again Morse–Smale
(`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.prod`). Let `θ₁ : M → Y₁` and `θ₂ : N → Y₂` send the
critical points to base points `y₁` and `y₂`, so that `θ₁ × θ₂` sends the critical points of the
product to `(y₁, y₂)`. This file computes the truncation of the Barraud–Cornea cocycle of the
product, its image in the group ring `R[π₁(Y₁ × Y₂, (y₁, y₂))]` (`TauCeti.loopChainToGroupAlgebra`),
from the truncated cocycles of the factors, when every chain system gives each trajectory of index
difference one its sign for orientations `𝔬` and `𝔬'` of the unstable manifolds, and the product
the product orientations `𝔬.prod 𝔬'`, as the integral representing chain systems do.

Write `π₁(Y₁ × Y₂) ≅ π₁(Y₁) × π₁(Y₂)` (`FundamentalGroup.prodMulEquiv`). Then the entries of the
truncated cocycle of the product are, for critical points `p, p'` of `f` and `q, q'` of `g` (the
results are in the namespace `TauCeti.IsAdaptedPseudoGradient.IsMorseSmale`):

* from `(p, q)` to `(p', q)`, the image of the entry of `f` from `p` to `p'` under the inclusion
  `g ↦ (g, 1)` of `π₁(Y₁)` (`loopChainToGroupAlgebra_barraudCorneaCocycle_m_prod_right`);
* from `(p, q)` to `(p, q')`, `(-1) ^ ind p` times the image of the entry of `g` from `q` to `q'`
  under the inclusion `g ↦ (1, g)` of `π₁(Y₂)`
  (`loopChainToGroupAlgebra_barraudCorneaCocycle_m_prod_left`);
* zero from `(p, q)` to `(p', q')` when `p ≠ p'` and `q ≠ q'`
  (`loopChainToGroupAlgebra_barraudCorneaCocycle_m_prod_eq_zero_of_ne`).

Read through `R[π₁(Y₁ × Y₂)] ≅ R[π₁(Y₁) × π₁(Y₂)]`, induced by `FundamentalGroup.prodMulEquiv`,
and the bijection of the critical points of the product with pairs, these are the entries of the
tensor product `TauCeti.tensorGroupAlgebraMatrix` of the matrices of the factors, with the Koszul
sign on the second factor (in the namespace `TauCeti.IsAdaptedPseudoGradient.IsMorseSmale`,
`mapDomainRingEquiv_loopChainToGroupAlgebra_barraudCorneaCocycle_m_prod`). The matrix of the
truncated cocycle is the differential of the twisted complex over the group ring whose acyclicity
away from a minimum is the remaining hypothesis of the fibration theorem over an aspherical base
(in the namespace `TauCeti.IsAdaptedPseudoGradient`,
`exists_coefficientDifferential_eq_and_morseFibrationComparison_add_eq_of_trajectorySign`), for
instance over a torus, a product of circles; that acyclicity passes from the factors to the product
in `TauCeti.Geometry.Manifold.Morse.DG.Aspherical.Prod`.

Every trajectory of index difference one of the product moves a single factor
(`TauCeti.IsAdaptedPseudoGradient.morseTrajectorySlice_prod_right`,
`TauCeti.IsAdaptedPseudoGradient.morseTrajectorySlice_prod_left`), with the sign of that factor up
to the Koszul sign (`TauCeti.IsAdaptedPseudoGradient.trajectorySign_prod_right`,
`TauCeti.IsAdaptedPseudoGradient.trajectorySign_prod_left`). The truncated entries are the weighted
sums of the classes of the images of the trajectories (in the namespace
`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale`,
`loopChainToGroupAlgebra_barraudCorneaCocycle_m_eq_finsum`), and the class of the image under
`θ₁ × θ₂` of a trajectory moving only the first factor has coordinates the class of the image under
`θ₁` of that trajectory and the trivial class
(`TauCeti.IsAdaptedPseudoGradient.map_fst_trajectoryPathClass_prod_right`,
`TauCeti.IsAdaptedPseudoGradient.map_snd_trajectoryPathClass_prod_right`).

As in `TauCeti.Geometry.Manifold.Morse.Boundary.Prod.LocalCoefficient.Basic`, the charts of `M × N`
are read on the normed space `E × E'` (`TauCeti.chartedSpaceProd` and
`TauCeti.isManifold_chartedSpaceProd`, local instances).

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient.IsMorseSmale`:

* `loopChainToGroupAlgebra_barraudCorneaCocycle_m_prod_right`: the truncated entries of the product
  moving the first factor.
* `loopChainToGroupAlgebra_barraudCorneaCocycle_m_prod_left`: the truncated entries of the product
  moving the second factor.
* `loopChainToGroupAlgebra_barraudCorneaCocycle_m_prod_eq_zero_of_ne`: the truncated entries of the
  product moving both factors vanish.
* `mapDomainRingEquiv_loopChainToGroupAlgebra_barraudCorneaCocycle_m_prod`: the truncated cocycle of
  the product is the tensor product of the truncated cocycles of the factors.

## References

* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, §3, Exercise 2 (the Morse complex of a product is the tensor
  product of the Morse complexes).
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapters 5 and 7.
-/

public section

open Function Set
open scoped ContDiff Manifold

universe u

namespace TauCeti

variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {M N : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M] [TopologicalSpace N] [ChartedSpace E' N]
  [IsManifold 𝓘(ℝ, E') ∞ N] [CompactSpace N] [T2Space N]

attribute [local instance low] chartedSpaceProd

attribute [local instance] isManifold_chartedSpaceProd

namespace IsAdaptedPseudoGradient

section PathClass

variable {f : M → ℝ} {g : N → ℝ} {X : (z : M) → TangentSpace 𝓘(ℝ, E) z}
  {Y : (z : N) → TangentSpace 𝓘(ℝ, E') z} (hX : IsAdaptedPseudoGradient f X)
  (hY : IsAdaptedPseudoGradient g Y) {Y₁ Y₂ : Type*} [TopologicalSpace Y₁] [TopologicalSpace Y₂]
  {θ₁ : C(M, Y₁)} {θ₂ : C(N, Y₂)} {y₁ : Y₁} {y₂ : Y₂}

/-- The class of the image under `θ₁ × θ₂` of a trajectory of the product constant in the second
factor is the class of the image under `θ₁` of its trajectory in the first factor, included by
`g ↦ (g, 1)`. -/
private theorem fromPath_cast_map_trajectoryPathClass_prod_right {y : N} {p p' : M}
    (x : hX.morseTrajectorySlice p p')
    (hz : ((x : M), y) ∈ (hX.prod hY).morseTrajectorySlice (p, y) (p', y))
    (h : θ₁.prodMap θ₂ (p, y) = (y₁, y₂)) (h' : θ₁.prodMap θ₂ (p', y) = (y₁, y₂)) :
    FundamentalGroup.fromPath ((((hX.prod hY).trajectoryPathClass ⟨_, hz⟩).map
        (θ₁.prodMap θ₂)).cast h.symm h'.symm) =
      (FundamentalGroup.prodMulEquiv y₁ y₂).symm
        (FundamentalGroup.fromPath (((hX.trajectoryPathClass x).map θ₁).cast
          (congrArg Prod.fst h).symm (congrArg Prod.fst h').symm), 1) := by
  rw [MulEquiv.eq_symm_apply, FundamentalGroup.prodMulEquiv_fromPath_cast_map_prodMap θ₁ θ₂ _ h h']
  -- The path classes of the product field cannot be rewritten (see
  -- `TauCeti.IsAdaptedPseudoGradient.map_fst_trajectoryPathClass_prod_right`), so the coordinates
  -- are compared through `congrArg`.
  exact Prod.ext (congrArg (fun Q ↦ FundamentalGroup.fromPath ((Q.map θ₁).cast
      (congrArg Prod.fst h).symm (congrArg Prod.fst h').symm))
        (hX.map_fst_trajectoryPathClass_prod_right hY x hz))
    ((congrArg (fun Q ↦ FundamentalGroup.fromPath ((Q.map θ₂).cast (congrArg Prod.snd h).symm
      (congrArg Prod.snd h').symm)) (hX.map_snd_trajectoryPathClass_prod_right hY ⟨_, hz⟩)).trans
        (FundamentalGroup.fromPath_cast_map_refl θ₂ (congrArg Prod.snd h).symm))

/-- The class of the image under `θ₁ × θ₂` of a trajectory of the product constant in the first
factor is the class of the image under `θ₂` of its trajectory in the second factor, included by
`g ↦ (1, g)`. -/
private theorem fromPath_cast_map_trajectoryPathClass_prod_left {x : M} {q q' : N}
    (w : hY.morseTrajectorySlice q q')
    (hz : (x, (w : N)) ∈ (hX.prod hY).morseTrajectorySlice (x, q) (x, q'))
    (h : θ₁.prodMap θ₂ (x, q) = (y₁, y₂)) (h' : θ₁.prodMap θ₂ (x, q') = (y₁, y₂)) :
    FundamentalGroup.fromPath ((((hX.prod hY).trajectoryPathClass ⟨_, hz⟩).map
        (θ₁.prodMap θ₂)).cast h.symm h'.symm) =
      (FundamentalGroup.prodMulEquiv y₁ y₂).symm
        (1, FundamentalGroup.fromPath (((hY.trajectoryPathClass w).map θ₂).cast
          (congrArg Prod.snd h).symm (congrArg Prod.snd h').symm)) := by
  rw [MulEquiv.eq_symm_apply, FundamentalGroup.prodMulEquiv_fromPath_cast_map_prodMap θ₁ θ₂ _ h h']
  -- As in `fromPath_cast_map_trajectoryPathClass_prod_right`, through `congrArg`.
  exact Prod.ext ((congrArg (fun Q ↦ FundamentalGroup.fromPath ((Q.map θ₁).cast
      (congrArg Prod.fst h).symm (congrArg Prod.fst h').symm))
        (hX.map_fst_trajectoryPathClass_prod_left hY ⟨_, hz⟩)).trans
          (FundamentalGroup.fromPath_cast_map_refl θ₁ (congrArg Prod.fst h).symm))
    (congrArg (fun Q ↦ FundamentalGroup.fromPath ((Q.map θ₂).cast (congrArg Prod.snd h).symm
      (congrArg Prod.snd h').symm)) (hX.map_snd_trajectoryPathClass_prod_left hY w hz))

end PathClass

namespace IsMorseSmale

variable {f : M → ℝ} {g : N → ℝ} {X : (z : M) → TangentSpace 𝓘(ℝ, E) z}
  {Y : (z : N) → TangentSpace 𝓘(ℝ, E') z} {hX : IsAdaptedPseudoGradient f X}
  {hY : IsAdaptedPseudoGradient g Y} (hXs : hX.IsMorseSmale) (hYs : hY.IsMorseSmale)
  (hf : IsMorse 𝓘(ℝ, E) f) (hg : IsMorse 𝓘(ℝ, E') g)
  (𝔬 : MorseOrientation f X) (𝔬' : MorseOrientation g Y)
  {Y₁ Y₂ : Type u} [TopologicalSpace Y₁] [TopologicalSpace Y₂] {θ₁ : C(M, Y₁)} {θ₂ : C(N, Y₂)}
  {y₁ : Y₁} {y₂ : Y₂} {R : Type u} [CommRing R]
  [Fintype (criticalPoints 𝓘(ℝ, E) f)] [Fintype (criticalPoints 𝓘(ℝ, E') g)]
  [Fintype (criticalPoints 𝓘(ℝ, E × E') (f ∘ Prod.fst + g ∘ Prod.snd))]
  {ι₁ ι₂ ι : Type*} {c₁ : ι₁ → ℝ} {c₂ : ι₂ → ℝ} {c : ι → ℝ}
  (hdense₁ : ∀ x y : criticalPoints 𝓘(ℝ, E) f, Ioo (f y) (f x) ⊆ closure (range c₁))
  (hdense₂ : ∀ x y : criticalPoints 𝓘(ℝ, E') g, Ioo (g y) (g x) ⊆ closure (range c₂))
  (hdense : ∀ x y : criticalPoints 𝓘(ℝ, E × E') (f ∘ Prod.fst + g ∘ Prod.snd),
    Ioo ((f ∘ Prod.fst + g ∘ Prod.snd : M × N → ℝ) y)
      ((f ∘ Prod.fst + g ∘ Prod.snd : M × N → ℝ) x) ⊆ closure (range c))
  (hθ₁ : ∀ x : criticalPoints 𝓘(ℝ, E) f, θ₁ x = y₁)
  (hθ₂ : ∀ x : criticalPoints 𝓘(ℝ, E') g, θ₂ x = y₂)
  (hθ : ∀ x : criticalPoints 𝓘(ℝ, E × E') (f ∘ Prod.fst + g ∘ Prod.snd),
    θ₁.prodMap θ₂ (x : M × N) = (y₁, y₂))
  (hc₁ : ∀ i (x : criticalPoints 𝓘(ℝ, E) f), c₁ i ≠ f x)
  (hc₂ : ∀ i (x : criticalPoints 𝓘(ℝ, E') g), c₂ i ≠ g x)
  (hc : ∀ i (x : criticalPoints 𝓘(ℝ, E × E') (f ∘ Prod.fst + g ∘ Prod.snd)),
    c i ≠ (f ∘ Prod.fst + g ∘ Prod.snd : M × N → ℝ) x)
  {ind₁ : criticalPoints 𝓘(ℝ, E) f → ℤ} {ind₂ : criticalPoints 𝓘(ℝ, E') g → ℤ}
  {ind : criticalPoints 𝓘(ℝ, E × E') (f ∘ Prod.fst + g ∘ Prod.snd) → ℤ}
  (hind₁ : ∀ x, ind₁ x = manifoldMorseIndex 𝓘(ℝ, E) f x)
  (hind₂ : ∀ x, ind₂ x = manifoldMorseIndex 𝓘(ℝ, E') g x)
  (hind : ∀ x, ind x = manifoldMorseIndex 𝓘(ℝ, E × E') (f ∘ Prod.fst + g ∘ Prod.snd) (x : M × N))
  (S₁ : TwistingChainSystem ind₁ (hX.morseBrokenTrajectorySpaceComp hc₁) R)
  (S₂ : TwistingChainSystem ind₂ (hY.morseBrokenTrajectorySpaceComp hc₂) R)
  (S : TwistingChainSystem ind ((hX.prod hY).morseBrokenTrajectorySpaceComp hc) R)

variable (hX hY) in
omit [CompactSpace M] [T2Space M] [CompactSpace N] [T2Space N]
  [Fintype (criticalPoints 𝓘(ℝ, E) f)] [Fintype (criticalPoints 𝓘(ℝ, E') g)]
  [Fintype (criticalPoints 𝓘(ℝ, E × E') (f ∘ Prod.fst + g ∘ Prod.snd))] in
include hf hg in
/-- The Morse index of the separated sum drops by one from `(p, q)` to `(p', q')` exactly when
`ind p + ind q = ind p' + ind q' + 1`. -/
private theorem manifoldMorseIndex_prod_eq_add_one_iff (p p' : criticalPoints 𝓘(ℝ, E) f)
    (q q' : criticalPoints 𝓘(ℝ, E') g) :
    manifoldMorseIndex 𝓘(ℝ, E × E') (f ∘ Prod.fst + g ∘ Prod.snd)
        ((criticalPointsCompFstAddCompSndEquiv f g hX.mdifferentiable hY.mdifferentiable).symm
          (p, q) : M × N) =
      manifoldMorseIndex 𝓘(ℝ, E × E') (f ∘ Prod.fst + g ∘ Prod.snd)
        ((criticalPointsCompFstAddCompSndEquiv f g hX.mdifferentiable hY.mdifferentiable).symm
          (p', q') : M × N) + 1 ↔
      manifoldMorseIndex 𝓘(ℝ, E) f p + manifoldMorseIndex 𝓘(ℝ, E') g q =
        manifoldMorseIndex 𝓘(ℝ, E) f p' + manifoldMorseIndex 𝓘(ℝ, E') g q' + 1 := by
  rw [manifoldMorseIndex_criticalPointsCompFstAddCompSndEquiv_symm
      (hf.contMDiff.of_le (by norm_num)) (hg.contMDiff.of_le (by norm_num)),
    manifoldMorseIndex_criticalPointsCompFstAddCompSndEquiv_symm
      (hf.contMDiff.of_le (by norm_num)) (hg.contMDiff.of_le (by norm_num))]

variable (hX hY) in
omit [Fintype (criticalPoints 𝓘(ℝ, E) f)] [Fintype (criticalPoints 𝓘(ℝ, E') g)] in
include hind in
/-- The image in `R[π₁(Y₁ × Y₂)]` of the entry from `(p, q)` to `(p', q')` of the Barraud–Cornea
cocycle of the product vanishes unless `ind p + ind q = ind p' + ind q' + 1`: otherwise the entry
has nonzero degree, which the truncation kills. -/
private theorem loopChainToGroupAlgebra_barraudCorneaCocycle_m_prod_eq_zero_of_not
    {p p' : criticalPoints 𝓘(ℝ, E) f} {q q' : criticalPoints 𝓘(ℝ, E') g}
    (hPQ : ¬manifoldMorseIndex 𝓘(ℝ, E) f p + manifoldMorseIndex 𝓘(ℝ, E') g q =
      manifoldMorseIndex 𝓘(ℝ, E) f p' + manifoldMorseIndex 𝓘(ℝ, E') g q' + 1) :
    loopChainToGroupAlgebra (Y₁ × Y₂) (y₁, y₂) R
        (((hX.prod hY).barraudCorneaCocycle (hf.comp_fst_add_comp_snd_chartedSpaceProd hg) hdense
          hθ hc S).m
          ((criticalPointsCompFstAddCompSndEquiv f g hX.mdifferentiable hY.mdifferentiable).symm
            (p, q))
          ((criticalPointsCompFstAddCompSndEquiv f g hX.mdifferentiable hY.mdifferentiable).symm
            (p', q'))) = 0 := by
  refine loopChainToGroupAlgebra_eq_zero_of_mem ?_ (((hX.prod hY).barraudCorneaCocycle
    (hf.comp_fst_add_comp_snd_chartedSpaceProd hg) hdense hθ hc S).mem_graded _ _)
  rw [hind, hind]
  exact fun h ↦ hPQ ((manifoldMorseIndex_prod_eq_add_one_iff hX hY hf hg p p' q q').1 (by omega))

omit [Fintype (criticalPoints 𝓘(ℝ, E') g)] in
include hXs hYs hf hg hind₁ hind in
/-- **The truncated cocycle of a product along the first factor.** Let the chain systems `S₁` of `f`
and `S` of the separated sum be graded by the Morse index and give each trajectory of index
difference one its sign, for orientations `𝔬` of the unstable manifolds of `f` and for the product
orientations `𝔬.prod 𝔬'`. Then the image in `R[π₁(Y₁ × Y₂)]` of the entry from `(p, q)` to `(p', q)`
of the Barraud–Cornea cocycle of the product is the image of the entry from `p` to `p'` of the
cocycle of `f` under the inclusion `g ↦ (g, 1)` of `π₁(Y₁)` in `π₁(Y₁ × Y₂) ≅ π₁(Y₁) × π₁(Y₂)`. -/
theorem loopChainToGroupAlgebra_barraudCorneaCocycle_m_prod_right
    (hS₁ : ∀ {x y : criticalPoints 𝓘(ℝ, E) f}
      (hxy : manifoldMorseIndex 𝓘(ℝ, E) f x = manifoldMorseIndex 𝓘(ℝ, E) f y + 1) (w),
      NormalizedCubicalChain.zeroEquiv _ R (S₁.chain x y 0) w =
        hX.trajectorySign (𝔬.chart x) (𝔬.chart y) (𝔬.orientation x) (𝔬.orientation y) hxy
          (hXs.morseBrokenTrajectorySpaceEquivSlice hf (hdense₁ x y) hxy w))
    (hS : ∀ {x y : criticalPoints 𝓘(ℝ, E × E') (f ∘ Prod.fst + g ∘ Prod.snd)}
      (hxy : manifoldMorseIndex 𝓘(ℝ, E × E') (f ∘ Prod.fst + g ∘ Prod.snd) (x : M × N) =
        manifoldMorseIndex 𝓘(ℝ, E × E') (f ∘ Prod.fst + g ∘ Prod.snd) (y : M × N) + 1) (w),
      NormalizedCubicalChain.zeroEquiv _ R (S.chain x y 0) w =
        (hX.prod hY).trajectorySign ((𝔬.prod 𝔬' hX.mdifferentiable hY.mdifferentiable).chart x)
          ((𝔬.prod 𝔬' hX.mdifferentiable hY.mdifferentiable).chart y)
          ((𝔬.prod 𝔬' hX.mdifferentiable hY.mdifferentiable).orientation x)
          ((𝔬.prod 𝔬' hX.mdifferentiable hY.mdifferentiable).orientation y) hxy
          ((hXs.prod hYs).morseBrokenTrajectorySpaceEquivSlice
            (hf.comp_fst_add_comp_snd_chartedSpaceProd hg) (hdense x y) hxy w))
    (p p' : criticalPoints 𝓘(ℝ, E) f) (q : criticalPoints 𝓘(ℝ, E') g) :
    loopChainToGroupAlgebra (Y₁ × Y₂) (y₁, y₂) R
        (((hX.prod hY).barraudCorneaCocycle (hf.comp_fst_add_comp_snd_chartedSpaceProd hg) hdense
          hθ hc S).m
          ((criticalPointsCompFstAddCompSndEquiv f g hX.mdifferentiable hY.mdifferentiable).symm
            (p, q))
          ((criticalPointsCompFstAddCompSndEquiv f g hX.mdifferentiable hY.mdifferentiable).symm
            (p', q))) =
      MonoidAlgebra.mapDomainRingHom R
        ((FundamentalGroup.prodMulEquiv y₁ y₂).symm.toMonoidHom.comp (MonoidHom.inl _ _))
        (loopChainToGroupAlgebra Y₁ y₁ R
          ((hX.barraudCorneaCocycle hf hdense₁ hθ₁ hc₁ S₁).m p p')) := by
  set e := criticalPointsCompFstAddCompSndEquiv f g hX.mdifferentiable hY.mdifferentiable
  by_cases hpp' : manifoldMorseIndex 𝓘(ℝ, E) f p = manifoldMorseIndex 𝓘(ℝ, E) f p' + 1
  swap
  · -- Both entries have nonzero degree, which the truncation kills.
    rw [loopChainToGroupAlgebra_eq_zero_of_mem ?_
      ((hX.barraudCorneaCocycle hf hdense₁ hθ₁ hc₁ S₁).mem_graded p p'), map_zero,
      loopChainToGroupAlgebra_barraudCorneaCocycle_m_prod_eq_zero_of_not hX hY hf hg hdense hθ hc
        hind S (by omega)]
    rw [hind₁, hind₁]
    omega
  have hPQ := (manifoldMorseIndex_prod_eq_add_one_iff hX hY hf hg p p' q q).2 (by omega)
  -- The trajectories of the product from `(p, q)` to `(p', q)` are those of `X` from `p` to `p'`.
  let φ : hX.morseTrajectorySlice p p' ≃
      (hX.prod hY).morseTrajectorySlice (e.symm (p, q) : M × N) (e.symm (p', q) : M × N) :=
    hX.morseTrajectorySliceProdRightEquiv hY q.property p p'
  have := (hXs.finite_morseTrajectorySlice hf hpp').to_subtype
  rw [(hXs.prod hYs).loopChainToGroupAlgebra_barraudCorneaCocycle_m_eq_finsum
      (hf.comp_fst_add_comp_snd_chartedSpaceProd hg) hdense hθ hc S hPQ,
    hXs.loopChainToGroupAlgebra_barraudCorneaCocycle_m_eq_finsum hf hdense₁ hθ₁ hc₁ S₁ hpp',
    map_finsum _ (Set.toFinite _), ← finsum_comp_equiv φ]
  refine finsum_congr fun u ↦ ?_
  -- `φ u` is the trajectory `(u, q)` of the product.
  have hz := hX.mk_mem_morseTrajectorySlice_prod_right hY q.property u.property
  rw [show φ u = ⟨_, hz⟩ from hX.morseTrajectorySliceProdRightEquiv_apply hY q.property u]
  rw [MonoidAlgebra.mapDomainRingHom_apply, MonoidAlgebra.mapDomain_single, hS hPQ, hS₁ hpp',
    Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  congr 1
  · -- The class of the image of the trajectory has coordinates its class in `Y₁` and `1`.
    refine (congrArg (·⁻¹) (hX.fromPath_cast_map_trajectoryPathClass_prod_right hY u
      hz (hθ (e.symm (p, q))) (hθ (e.symm (p', q))))).trans ?_
    rw [← map_inv, Prod.inv_mk, inv_one, MonoidHom.comp_apply, MonoidHom.inl_apply,
      MulEquiv.coe_toMonoidHom]
  · exact congrArg _ (hX.trajectorySign_prod_right_of_mem hY hf hg 𝔬 𝔬' hXs hpp' hPQ u.property)

omit [Fintype (criticalPoints 𝓘(ℝ, E) f)] in
include hXs hYs hf hg hind₂ hind in
/-- **The truncated cocycle of a product along the second factor.** Let the chain systems `S₂` of
`g` and `S` of the separated sum be graded by the Morse index and give each trajectory of index
difference one its sign, for orientations `𝔬'` of the unstable manifolds of `g` and for the product
orientations `𝔬.prod 𝔬'`. Then the image in `R[π₁(Y₁ × Y₂)]` of the entry from `(p, q)` to `(p, q')`
of the Barraud–Cornea cocycle of the product is `(-1) ^ ind p` times the image of the entry from `q`
to `q'` of the cocycle of `g` under the inclusion `g ↦ (1, g)` of `π₁(Y₂)` in
`π₁(Y₁ × Y₂) ≅ π₁(Y₁) × π₁(Y₂)`. The sign is that of the trajectories of the product moving the
second factor, whose unstable manifolds are oriented by that of `p` first. -/
theorem loopChainToGroupAlgebra_barraudCorneaCocycle_m_prod_left
    (hS₂ : ∀ {x y : criticalPoints 𝓘(ℝ, E') g}
      (hxy : manifoldMorseIndex 𝓘(ℝ, E') g x = manifoldMorseIndex 𝓘(ℝ, E') g y + 1) (w),
      NormalizedCubicalChain.zeroEquiv _ R (S₂.chain x y 0) w =
        hY.trajectorySign (𝔬'.chart x) (𝔬'.chart y) (𝔬'.orientation x) (𝔬'.orientation y) hxy
          (hYs.morseBrokenTrajectorySpaceEquivSlice hg (hdense₂ x y) hxy w))
    (hS : ∀ {x y : criticalPoints 𝓘(ℝ, E × E') (f ∘ Prod.fst + g ∘ Prod.snd)}
      (hxy : manifoldMorseIndex 𝓘(ℝ, E × E') (f ∘ Prod.fst + g ∘ Prod.snd) (x : M × N) =
        manifoldMorseIndex 𝓘(ℝ, E × E') (f ∘ Prod.fst + g ∘ Prod.snd) (y : M × N) + 1) (w),
      NormalizedCubicalChain.zeroEquiv _ R (S.chain x y 0) w =
        (hX.prod hY).trajectorySign ((𝔬.prod 𝔬' hX.mdifferentiable hY.mdifferentiable).chart x)
          ((𝔬.prod 𝔬' hX.mdifferentiable hY.mdifferentiable).chart y)
          ((𝔬.prod 𝔬' hX.mdifferentiable hY.mdifferentiable).orientation x)
          ((𝔬.prod 𝔬' hX.mdifferentiable hY.mdifferentiable).orientation y) hxy
          ((hXs.prod hYs).morseBrokenTrajectorySpaceEquivSlice
            (hf.comp_fst_add_comp_snd_chartedSpaceProd hg) (hdense x y) hxy w))
    (p : criticalPoints 𝓘(ℝ, E) f) (q q' : criticalPoints 𝓘(ℝ, E') g) :
    loopChainToGroupAlgebra (Y₁ × Y₂) (y₁, y₂) R
        (((hX.prod hY).barraudCorneaCocycle (hf.comp_fst_add_comp_snd_chartedSpaceProd hg) hdense
          hθ hc S).m
          ((criticalPointsCompFstAddCompSndEquiv f g hX.mdifferentiable hY.mdifferentiable).symm
            (p, q))
          ((criticalPointsCompFstAddCompSndEquiv f g hX.mdifferentiable hY.mdifferentiable).symm
            (p, q'))) =
      (-1 : ℤ) ^ manifoldMorseIndex 𝓘(ℝ, E) f p • MonoidAlgebra.mapDomainRingHom R
        ((FundamentalGroup.prodMulEquiv y₁ y₂).symm.toMonoidHom.comp (MonoidHom.inr _ _))
        (loopChainToGroupAlgebra Y₂ y₂ R
          ((hY.barraudCorneaCocycle hg hdense₂ hθ₂ hc₂ S₂).m q q')) := by
  set e := criticalPointsCompFstAddCompSndEquiv f g hX.mdifferentiable hY.mdifferentiable
  by_cases hqq' : manifoldMorseIndex 𝓘(ℝ, E') g q = manifoldMorseIndex 𝓘(ℝ, E') g q' + 1
  swap
  · -- Both entries have nonzero degree, which the truncation kills.
    rw [loopChainToGroupAlgebra_eq_zero_of_mem ?_
      ((hY.barraudCorneaCocycle hg hdense₂ hθ₂ hc₂ S₂).mem_graded q q'), map_zero, smul_zero,
      loopChainToGroupAlgebra_barraudCorneaCocycle_m_prod_eq_zero_of_not hX hY hf hg hdense hθ hc
        hind S (by omega)]
    rw [hind₂, hind₂]
    omega
  have hPQ := (manifoldMorseIndex_prod_eq_add_one_iff hX hY hf hg p p q q').2 (by omega)
  -- The trajectories of the product from `(p, q)` to `(p, q')` are those of `Y` from `q` to `q'`.
  let φ : hY.morseTrajectorySlice q q' ≃
      (hX.prod hY).morseTrajectorySlice (e.symm (p, q) : M × N) (e.symm (p, q') : M × N) :=
    hX.morseTrajectorySliceProdLeftEquiv hY p.property q q'
  have := (hYs.finite_morseTrajectorySlice hg hqq').to_subtype
  rw [(hXs.prod hYs).loopChainToGroupAlgebra_barraudCorneaCocycle_m_eq_finsum
      (hf.comp_fst_add_comp_snd_chartedSpaceProd hg) hdense hθ hc S hPQ,
    hYs.loopChainToGroupAlgebra_barraudCorneaCocycle_m_eq_finsum hg hdense₂ hθ₂ hc₂ S₂ hqq',
    map_finsum _ (Set.toFinite _), smul_finsum' _ (Set.toFinite _), ← finsum_comp_equiv φ]
  refine finsum_congr fun w ↦ ?_
  -- `φ w` is the trajectory `(p, w)` of the product.
  have hz := hX.mk_mem_morseTrajectorySlice_prod_left hY p.property w.property
  rw [show φ w = ⟨_, hz⟩ from hX.morseTrajectorySliceProdLeftEquiv_apply hY p.property w]
  rw [MonoidAlgebra.mapDomainRingHom_apply, MonoidAlgebra.mapDomain_single,
    MonoidAlgebra.smul_single, hS hPQ, hS₂ hqq', Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  congr 1
  · -- The class of the image of the trajectory has coordinates `1` and its class in `Y₂`.
    refine (congrArg (·⁻¹) (hX.fromPath_cast_map_trajectoryPathClass_prod_left hY w
      hz (hθ (e.symm (p, q))) (hθ (e.symm (p, q'))))).trans ?_
    rw [← map_inv, Prod.inv_mk, inv_one, MonoidHom.comp_apply, MonoidHom.inr_apply,
      MulEquiv.coe_toMonoidHom]
  · refine (congrArg (Int.cast : ℤ → R)
      (hX.trajectorySign_prod_left_of_mem hY hf hg 𝔬 𝔬' hYs hqq' hPQ w.property)).trans ?_
    -- The orientations differ only by `e (e.symm (p, q))` against `(p, q)`, which agree by
    -- unfolding the exposed `criticalPointsCompFstAddCompSndEquiv`, so the closing `rfl` of `rw`
    -- finishes; `Equiv.apply_symm_apply` cannot rewrite them, since the types of the orientations
    -- depend on these points.
    rw [zsmul_eq_mul, Int.cast_mul]

omit [Fintype (criticalPoints 𝓘(ℝ, E) f)] [Fintype (criticalPoints 𝓘(ℝ, E') g)] in
include hXs hYs hf hg hind in
/-- **The truncated cocycle of a product does not move both factors at once.** For critical points
`p ≠ p'` of `f` and `q ≠ q'` of `g`, the image in `R[π₁(Y₁ × Y₂)]` of the entry from `(p, q)` to
`(p', q')` of the Barraud–Cornea cocycle of the product vanishes: if the index drops by one there
is no trajectory between them, and otherwise the entry has nonzero degree. -/
theorem loopChainToGroupAlgebra_barraudCorneaCocycle_m_prod_eq_zero_of_ne
    {p p' : criticalPoints 𝓘(ℝ, E) f} {q q' : criticalPoints 𝓘(ℝ, E') g} (hpp : p ≠ p')
    (hqq : q ≠ q') :
    loopChainToGroupAlgebra (Y₁ × Y₂) (y₁, y₂) R
        (((hX.prod hY).barraudCorneaCocycle (hf.comp_fst_add_comp_snd_chartedSpaceProd hg) hdense
          hθ hc S).m
          ((criticalPointsCompFstAddCompSndEquiv f g hX.mdifferentiable hY.mdifferentiable).symm
            (p, q))
          ((criticalPointsCompFstAddCompSndEquiv f g hX.mdifferentiable hY.mdifferentiable).symm
            (p', q'))) = 0 := by
  by_cases hPQ : manifoldMorseIndex 𝓘(ℝ, E) f p + manifoldMorseIndex 𝓘(ℝ, E') g q =
    manifoldMorseIndex 𝓘(ℝ, E) f p' + manifoldMorseIndex 𝓘(ℝ, E') g q' + 1
  · -- There are no trajectories of the product between these pairs.
    have hempty := hXs.morseTrajectorySlice_prod_eq_empty hYs hf hg
      (fun h ↦ hpp (Subtype.ext h)) (fun h ↦ hqq (Subtype.ext h)) hPQ.le
    have : IsEmpty ((hX.prod hY).morseTrajectorySlice
        ((criticalPointsCompFstAddCompSndEquiv f g hX.mdifferentiable hY.mdifferentiable).symm
          (p, q) : M × N)
        ((criticalPointsCompFstAddCompSndEquiv f g hX.mdifferentiable hY.mdifferentiable).symm
          (p', q') : M × N)) :=
      Set.isEmpty_coe_sort.2 hempty
    rw [(hXs.prod hYs).loopChainToGroupAlgebra_barraudCorneaCocycle_m_eq_finsum
      (hf.comp_fst_add_comp_snd_chartedSpaceProd hg) hdense hθ hc S
      ((manifoldMorseIndex_prod_eq_add_one_iff hX hY hf hg p p' q q').2 hPQ)]
    exact finsum_of_isEmpty _
  · exact loopChainToGroupAlgebra_barraudCorneaCocycle_m_prod_eq_zero_of_not hX hY hf hg hdense hθ
      hc hind S hPQ

include hXs hYs hf hg hind₁ hind₂ hind in
/-- **The truncated cocycle of a product is the tensor product of the truncated cocycles of the
factors.** Under the chain systems of the two previous theorems, read through the isomorphism
`R[π₁(Y₁ × Y₂)] ≅ R[π₁(Y₁) × π₁(Y₂)]` induced by `FundamentalGroup.prodMulEquiv`, the image in the
group ring of the entry from `(p, q)` to `(p', q')` of the Barraud–Cornea cocycle of the product is
the entry of the tensor product `TauCeti.tensorGroupAlgebraMatrix` of the images of the cocycles of
`f` and of `g`, with the Koszul sign `(-1) ^ ind p` on the second factor. -/
theorem mapDomainRingEquiv_loopChainToGroupAlgebra_barraudCorneaCocycle_m_prod
    [DecidableEq (criticalPoints 𝓘(ℝ, E) f)] [DecidableEq (criticalPoints 𝓘(ℝ, E') g)]
    (hS₁ : ∀ {x y : criticalPoints 𝓘(ℝ, E) f}
      (hxy : manifoldMorseIndex 𝓘(ℝ, E) f x = manifoldMorseIndex 𝓘(ℝ, E) f y + 1) (w),
      NormalizedCubicalChain.zeroEquiv _ R (S₁.chain x y 0) w =
        hX.trajectorySign (𝔬.chart x) (𝔬.chart y) (𝔬.orientation x) (𝔬.orientation y) hxy
          (hXs.morseBrokenTrajectorySpaceEquivSlice hf (hdense₁ x y) hxy w))
    (hS₂ : ∀ {x y : criticalPoints 𝓘(ℝ, E') g}
      (hxy : manifoldMorseIndex 𝓘(ℝ, E') g x = manifoldMorseIndex 𝓘(ℝ, E') g y + 1) (w),
      NormalizedCubicalChain.zeroEquiv _ R (S₂.chain x y 0) w =
        hY.trajectorySign (𝔬'.chart x) (𝔬'.chart y) (𝔬'.orientation x) (𝔬'.orientation y) hxy
          (hYs.morseBrokenTrajectorySpaceEquivSlice hg (hdense₂ x y) hxy w))
    (hS : ∀ {x y : criticalPoints 𝓘(ℝ, E × E') (f ∘ Prod.fst + g ∘ Prod.snd)}
      (hxy : manifoldMorseIndex 𝓘(ℝ, E × E') (f ∘ Prod.fst + g ∘ Prod.snd) (x : M × N) =
        manifoldMorseIndex 𝓘(ℝ, E × E') (f ∘ Prod.fst + g ∘ Prod.snd) (y : M × N) + 1) (w),
      NormalizedCubicalChain.zeroEquiv _ R (S.chain x y 0) w =
        (hX.prod hY).trajectorySign ((𝔬.prod 𝔬' hX.mdifferentiable hY.mdifferentiable).chart x)
          ((𝔬.prod 𝔬' hX.mdifferentiable hY.mdifferentiable).chart y)
          ((𝔬.prod 𝔬' hX.mdifferentiable hY.mdifferentiable).orientation x)
          ((𝔬.prod 𝔬' hX.mdifferentiable hY.mdifferentiable).orientation y) hxy
          ((hXs.prod hYs).morseBrokenTrajectorySpaceEquivSlice
            (hf.comp_fst_add_comp_snd_chartedSpaceProd hg) (hdense x y) hxy w))
    (x y : criticalPoints 𝓘(ℝ, E) f × criticalPoints 𝓘(ℝ, E') g) :
    MonoidAlgebra.mapDomainRingEquiv R (FundamentalGroup.prodMulEquiv y₁ y₂)
        (loopChainToGroupAlgebra (Y₁ × Y₂) (y₁, y₂) R
          (((hX.prod hY).barraudCorneaCocycle (hf.comp_fst_add_comp_snd_chartedSpaceProd hg)
            hdense hθ hc S).m
            ((criticalPointsCompFstAddCompSndEquiv f g hX.mdifferentiable hY.mdifferentiable).symm
              x)
            ((criticalPointsCompFstAddCompSndEquiv f g hX.mdifferentiable hY.mdifferentiable).symm
              y))) =
      tensorGroupAlgebraMatrix ind₁
        (fun p p' ↦ loopChainToGroupAlgebra Y₁ y₁ R
          ((hX.barraudCorneaCocycle hf hdense₁ hθ₁ hc₁ S₁).m p p'))
        (fun q q' ↦ loopChainToGroupAlgebra Y₂ y₂ R
          ((hY.barraudCorneaCocycle hg hdense₂ hθ₂ hc₂ S₂).m q q')) x y := by
  obtain ⟨p, q⟩ := x
  obtain ⟨p', q'⟩ := y
  set Φ := MonoidAlgebra.mapDomainRingEquiv R (FundamentalGroup.prodMulEquiv y₁ y₂)
  -- `Φ` undoes the identification of `π₁(Y₁ × Y₂)` with the product used by the entry formulas.
  have hΦ {G : Type u} [Monoid G] (i : G →* FundamentalGroup Y₁ y₁ × FundamentalGroup Y₂ y₂)
      (a : MonoidAlgebra R G) :
      Φ (MonoidAlgebra.mapDomainRingHom R
        ((FundamentalGroup.prodMulEquiv y₁ y₂).symm.toMonoidHom.comp i) a) =
        MonoidAlgebra.mapDomainRingHom R i a := by
    rw [← RingEquiv.coe_toRingHom, MonoidAlgebra.toRingHom_mapDomainRingEquiv,
      ← RingHom.comp_apply, ← MonoidAlgebra.mapDomainRingHom_comp, ← MonoidHom.comp_assoc]
    exact congrArg (MonoidAlgebra.mapDomainRingHom R · a) (MonoidHom.ext fun g ↦ by simp)
  rw [tensorGroupAlgebraMatrix_apply]
  dsimp only
  by_cases hp : p = p'
  · subst hp
    by_cases hq : q = q'
    · -- Diagonal entries have degree `1`, which the truncation kills.
      subst hq
      rw [loopChainToGroupAlgebra_eq_zero_of_mem (by omega)
          ((hX.barraudCorneaCocycle hf hdense₁ hθ₁ hc₁ S₁).mem_graded p p),
        loopChainToGroupAlgebra_eq_zero_of_mem (by omega)
          ((hY.barraudCorneaCocycle hg hdense₂ hθ₂ hc₂ S₂).mem_graded q q),
        loopChainToGroupAlgebra_eq_zero_of_mem (by omega)
          (((hX.prod hY).barraudCorneaCocycle (hf.comp_fst_add_comp_snd_chartedSpaceProd hg)
            hdense hθ hc S).mem_graded _ _)]
      simp
    · rw [loopChainToGroupAlgebra_barraudCorneaCocycle_m_prod_left hXs hYs hf hg 𝔬 𝔬' hdense₂
        hdense hθ₂ hθ hc₂ hc hind₂ hind S₂ S hS₂ hS, map_zsmul, hΦ, hind₁]
      simp [hq, Units.smul_def, Int.coe_negOnePow_natCast]
  · by_cases hq : q = q'
    · subst hq
      rw [loopChainToGroupAlgebra_barraudCorneaCocycle_m_prod_right hXs hYs hf hg 𝔬 𝔬' hdense₁
        hdense hθ₁ hθ hc₁ hc hind₁ hind S₁ S hS₁ hS, hΦ]
      simp [hp]
    · rw [loopChainToGroupAlgebra_barraudCorneaCocycle_m_prod_eq_zero_of_ne hXs hYs hf hg hdense hθ
        hc hind S hp hq, map_zero]
      simp [hp, hq]

end IsMorseSmale

end IsAdaptedPseudoGradient

end TauCeti
