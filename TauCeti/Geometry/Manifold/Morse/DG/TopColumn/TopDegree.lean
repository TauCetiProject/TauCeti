/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.DG.Opposite.OrientationTwist
public import TauCeti.Geometry.Manifold.Morse.DG.TopColumn.RankOneTwist
import TauCeti.AlgebraicTopology.DGLocalSystem.Classical.Constant
import TauCeti.Geometry.Manifold.Morse.DG.DegreeZero
import TauCeti.Geometry.Manifold.Morse.DG.Opposite.Poincare.Duality

/-!
# The top degree of the DG Morse complex of the opposite function

Let `f` be a Morse function on a compact manifold `B` of dimension `n` with a single minimum
`z_max`, the critical point of top index of `-f`, and let `S` be a twisting chain system for `f`
giving each trajectory between critical points of consecutive index its sign. The DG Morse complex
of `-f` is built on the backward chain system of `S`
(`TauCeti.IsAdaptedPseudoGradient.negMorseTwistingChainSystem`), possibly twisted by a local system
`L` of rank one (`TauCeti.IsAdaptedPseudoGradient.negMorseRankOneTwist`). In the grading
`C^{-n} = C_n` its top degree is `-n`.

The backward system counts the trajectories of `f` with minus their signs
(`TauCeti.IsAdaptedPseudoGradient.zeroEquiv_negMorseTwistingChainSystem_chain`), so the entries of
its cocycle out of `z_max` augment, up to sign, to the coefficients of the Morse boundary of `f`
into its minimum. These vanish, because the two ends of an unstable curve of index one carry
opposite signs. So with constant coefficients `V` the differential out of the top degree is zero,
and the component at `z_max` identifies the homology of degree `-n` with `V`. No orientability is
assumed: on a nonorientable manifold the backward system is not the one of `-f` with the signs of
its own trajectories.

If `K * L = 1`, the same holds for the backward system twisted by `L` with coefficients in
`V ⊗ K`. This applies to `L = K` the orientation local system `o_B`, which is its own inverse
(`TauCeti.RankOneLocalSystem.orientation_mul_self`). Suppose in addition that the collapse map
`θ : B → B` is homotopic to the identity. Then, for suitable orientations of the unstable manifolds
of `-f`, the twisted backward system carries the signs of the trajectories of `-f` up to a gauge
transformation by signs depending only on the index
(`TauCeti.IsAdaptedPseudoGradient.zeroEquiv_gauge_negMorseRankOneTwist_orientation_chain`), and the
statement is the identification `H_n(B; V ⊗ o_B) ≅ V` which defines the twisted fundamental class
`[B]_or`.

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient.IsMorseSmale`:

* `loopChainAugmentation_barraudCorneaCocycle_negMorseTwistingChainSystem_m_eq_zero`: the entries
  of the backward cocycle out of a unique maximum of `-f` have augmentation zero.
* `dgMorseComplex_d_eq_zero_negMorseTwistingChainSystem`: with constant coefficients the
  differential out of the top degree vanishes.
* `bijective_dgMorseMaxComponent_negMorseTwistingChainSystem`: with constant coefficients the
  component at the maximum is bijective in the top degree.
* `bijective_dgMorseMaxComponent_negMorseRankOneTwist`: so it is for the backward system twisted by
  `L`, with coefficients in the inverse twist.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §2.4 (Proposition 2.5).
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapters 5, 9 and 12.
-/

public section

open CategoryTheory Set Module MulOpposite
open scoped ContDiff Manifold

namespace TauCeti

namespace IsAdaptedPseudoGradient

universe u w

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {ι : Type*}
  {hX : IsAdaptedPseudoGradient f X} (h : hX.IsMorseSmale) {c : ι → ℝ} (hf : IsMorse 𝓘(ℝ, E) f)
  (hdense : ∀ x y : criticalPoints 𝓘(ℝ, E) f, Ioo (f y) (f x) ⊆ closure (range c))
  {Y : TopCat.{u}} {θ : C(M, Y)} {y₀ : Y}
  (hθ : ∀ x : criticalPoints 𝓘(ℝ, E) f, θ x = y₀)
  (hc : ∀ i (x : criticalPoints 𝓘(ℝ, E) f), c i ≠ f x)
  {R : Type u} [CommRing R] [Fintype (criticalPoints 𝓘(ℝ, E) f)]
  [Fintype (criticalPoints 𝓘(ℝ, E) (-f))]
  (S : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ, E) f ↦
    (manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ)) (hX.morseBrokenTrajectorySpaceComp hc) R)
  (𝔬 : MorseOrientation f X)
  (hS : ∀ (x y : criticalPoints 𝓘(ℝ, E) f)
    (hxy : manifoldMorseIndex 𝓘(ℝ, E) f x = manifoldMorseIndex 𝓘(ℝ, E) f y + 1)
    (w : hX.morseBrokenTrajectorySpace c x y),
    NormalizedCubicalChain.zeroEquiv _ R (S.chain x y 0) w =
      hX.trajectorySign (𝔬.chart x) (𝔬.chart y) (𝔬.orientation x) (𝔬.orientation y) hxy
        (h.morseBrokenTrajectorySpaceEquivSlice hf (hdense x y) hxy w))
  (V : ModuleCat.{w} R) {zmax : criticalPoints 𝓘(ℝ, E) (-f)}
  (hzmax : manifoldMorseIndex 𝓘(ℝ, E) (-f) zmax = finrank ℝ E)
  (huniq : ∀ z : criticalPoints 𝓘(ℝ, E) (-f),
    manifoldMorseIndex 𝓘(ℝ, E) (-f) z = finrank ℝ E → z = zmax)

namespace IsMorseSmale

include h hS huniq in
/-- **The backward cocycle out of a unique maximum augments to zero.** Let `S` give each trajectory
of `X` between critical points of consecutive index its sign, and let `z_max` be the only critical
point of top index of `-f`. Then every entry out of `z_max` of the Barraud–Cornea cocycle of the
backward system of `S` has augmentation zero: up to sign it is a coefficient of the Morse boundary
of `f` into its only minimum. -/
theorem loopChainAugmentation_barraudCorneaCocycle_negMorseTwistingChainSystem_m_eq_zero
    (y : criticalPoints 𝓘(ℝ, E) (-f)) :
    loopChainAugmentation Y y₀ R (((hX.neg hf).barraudCorneaCocycle hf.neg
        (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense
          (Set.equivOfEq criticalPoints_neg x) y :
          Ioo ((-f) y) ((-f) x) ⊆ closure (range (-c))))
        (fun x ↦ (hθ (Set.equivOfEq criticalPoints_neg x) : θ x = y₀))
        (neg_apply_ne_of_forall_criticalPoints_ne hc)
        (hX.negMorseTwistingChainSystem hf hc S)).m zmax y) = 0 := by
  have hmin (z : M) (hz : mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f z = 0)
      (hz₀ : manifoldMorseIndex 𝓘(ℝ, E) f z = 0) :
      z = (Set.equivOfEq criticalPoints_neg zmax : criticalPoints 𝓘(ℝ, E) f) := by
    have hzc := mem_criticalPoints_iff_mfderiv_eq_zero.2 hz
    exact congrArg Subtype.val (huniq ((Set.equivOfEq criticalPoints_neg).symm ⟨z, hzc⟩)
      ((hf.manifoldMorseIndex_neg_eq_iff hzc (add_zero _)).2 hz₀))
  rw [hX.barraudCorneaCocycle_negMorseTwistingChainSystem_m hf hdense hθ hc S,
    barraudCorneaCochainCocycle_m, map_neg, map_zsmul_unit,
    loopChainAugmentation_unop_loopChainReversal,
    h.loopChainAugmentation_barraudCorneaCocycle_m_eq_zero_of_unique_index_zero_of_trajectorySign hf
      hdense hθ hc (fun _ ↦ rfl) S 𝔬 hmin (fun x hx ↦ hS x _ hx), smul_zero, neg_zero]

include h hS huniq in
/-- **The top-degree chains are cycles.** With constant coefficients, the differential of the DG
Morse complex of `-f`, built on the backward system of a signed chain system for `f`, vanishes out
of the top degree `-n` when `f` has a single minimum. -/
theorem dgMorseComplex_d_eq_zero_negMorseTwistingChainSystem {k : ℤ} (hk : k + finrank ℝ E = 0) :
    ((hX.neg hf).dgMorseComplex hf.neg
        (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense
          (Set.equivOfEq criticalPoints_neg x) y :
          Ioo ((-f) y) ((-f) x) ⊆ closure (range (-c))))
        (fun x ↦ (hθ (Set.equivOfEq criticalPoints_neg x) : θ x = y₀))
        (neg_apply_ne_of_forall_criticalPoints_ne hc)
        (hX.negMorseTwistingChainSystem hf hc S)
        (classicalDGLocalSystem y₀ ((LocalCoefficientSystem.constantFunctor Y).obj V))).d
          k (k + 1) = 0 := by
  -- The DG Morse complex is the twisted complex of the backward cocycle (`dgMorseComplex_def`),
  -- with the carrier, grading and action of the fibre of `classicalDGLocalSystem`. The density
  -- hypothesis passed to it and to the cocycle has its stated type only after unfolding the
  -- identification of the critical points of `-f` with those of `f`, so the motive of a rewrite in
  -- this goal (with `dgMorseComplex_def`, `classicalDGLocalSystem_differential`,
  -- `op_smul_constantFunctor` or the vanishing of a value) is not type-correct, and these lemmas
  -- are applied as terms, matched by unification.
  refine ModuleCat.hom_ext (LinearMap.ext fun g ↦
    (twistedCochainComplex_d_eq_zero_iff _ _ _ rfl g).2 (funext fun y ↦ ?_))
  -- The fibre has zero differential, so only the entries of the cocycle contribute.
  refine (twistedDifferential_apply _ _ _ _).trans ((congrArg₂ (· + ·)
    (LinearMap.congr_fun (classicalDGLocalSystem_differential _) _)
    (Finset.sum_eq_zero fun x _ ↦ ?_)).trans (add_zero 0))
  by_cases hx : x = zmax
  · subst hx
    exact (op_smul_constantFunctor V _ _).trans ((congrArg (· • _)
      (h.loopChainAugmentation_barraudCorneaCocycle_negMorseTwistingChainSystem_m_eq_zero hf hdense
        hθ hc S 𝔬 hS huniq y)).trans (zero_smul R _))
  · -- Away from the maximum the value has degree `ind x - n ≠ 0` in the trivial grading.
    have hx0 := ((mem_trivialGrading_iff R _).1 (mem_twistedTotalGrading_iff.1
      (twistedCochainComplexXEquiv _ _ (isDGRightModule_fiber _) k g).property x)).resolve_left
        fun h0 ↦ hx (huniq x (by omega))
    exact (congrArg _ ((congrArg _ hx0).trans (map_zero _))).trans (smul_zero _)

include h hS huniq in
/-- **The top homology with constant coefficients.** For the backward system of a signed chain
system for `f`, the component at the only maximum of `-f` is a bijection from the DG Morse homology
of top degree, with constant coefficients `V`, onto the cohomology of `V` in degree zero. -/
theorem bijective_dgMorseMaxComponent_negMorseTwistingChainSystem {k : ℤ}
    (hk : k + finrank ℝ E = 0) :
    Function.Bijective ((hX.neg hf).dgMorseMaxComponent hf.neg
        (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense
          (Set.equivOfEq criticalPoints_neg x) y :
          Ioo ((-f) y) ((-f) x) ⊆ closure (range (-c))))
        (fun x ↦ (hθ (Set.equivOfEq criticalPoints_neg x) : θ x = y₀))
        (neg_apply_ne_of_forall_criticalPoints_ne hc) (hX.negMorseTwistingChainSystem hf hc S)
        (classicalDGLocalSystem y₀ ((LocalCoefficientSystem.constantFunctor Y).obj V)) hzmax k) :=
  ⟨(hX.neg hf).injective_dgMorseMaxComponent_classical hf.neg _ _ _ _ _ hzmax huniq hk,
    (hX.neg hf).surjective_dgMorseMaxComponent_classical hf.neg _ _ _ _ _ hzmax hk
      (h.dgMorseComplex_d_eq_zero_negMorseTwistingChainSystem hf hdense hθ hc S 𝔬 hS V huniq hk)⟩

include h hS huniq in
/-- **The top homology with coefficients in the inverse twist.** Let `K * L = 1`. For the backward
system of a signed chain system for `f`, twisted by `L`, the component at the only maximum of `-f`
is a bijection from the DG Morse homology of top degree with coefficients in `V ⊗ K` onto the
cohomology of `V ⊗ K` in degree zero. For `L = K` the orientation local system and `θ` homotopic to
the identity, this is `H_n(B; V ⊗ o_B) ≅ V`. -/
theorem bijective_dgMorseMaxComponent_negMorseRankOneTwist {L K : RankOneLocalSystem Y y₀ R}
    (hKL : K * L = 1) {k : ℤ} (hk : k + finrank ℝ E = 0) :
    Function.Bijective ((hX.neg hf).dgMorseMaxComponent hf.neg
        (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense
          (Set.equivOfEq criticalPoints_neg x) y :
          Ioo ((-f) y) ((-f) x) ⊆ closure (range (-c))))
        (fun x ↦ (hθ (Set.equivOfEq criticalPoints_neg x) : θ x = y₀))
        (neg_apply_ne_of_forall_criticalPoints_ne hc) (hX.negMorseRankOneTwist hf hdense hθ hc L S)
        (K.tensor.obj (classicalDGLocalSystem y₀
          ((LocalCoefficientSystem.constantFunctor Y).obj V))) hzmax k) :=
  ((hX.neg hf).bijective_dgMorseMaxComponent_rankOneTwist_tensor_iff hf.neg _ _ _ _ L _ hzmax hKL
    k).2 (h.bijective_dgMorseMaxComponent_negMorseTwistingChainSystem hf hdense hθ hc S 𝔬 hS V hzmax
      huniq hk)

end IsMorseSmale

end IsAdaptedPseudoGradient

end TauCeti
