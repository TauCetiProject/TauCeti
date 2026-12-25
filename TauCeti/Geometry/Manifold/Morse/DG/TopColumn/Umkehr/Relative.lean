/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.DG.TopColumn.Umkehr.Representing
public import TauCeti.Geometry.Manifold.Morse.DG.Umkehr.Relative
import TauCeti.Dynamics.Flow.Lyapunov

/-!
# Classes living over the fundamental class of a manifold with boundary

Let `φ : M → M'` be a continuous map between compact boundaryless manifolds of dimensions `n` and
`n'`, carrying Morse functions `f₀` and `f₁` with Morse–Smale adapted pseudo-gradients, and let `φ`
send the sublevel `W = {f₀ ≤ a}` into `W' = {f₁ ≤ b}`. For regular values `a` and `b` these are
compact manifolds with boundary, and the relative Umkehr map

`φ_! : H_k(W', ∂W'; 𝓕) → H_{k + n - n'}(W, ∂W; g^* 𝓕)`

(`TauCeti.IsAdaptedPseudoGradient.dgMorseSuperlevelComplexUmkehrHom`) runs from the DG Morse complex
of `-f₁` on the critical points of `f₁` in `W'` to that of `-f₀` on those of `f₀` in `W`. When `W`
is a point it is the shriek map `i_!` of the inclusion of a point in `W'`, and Barraud, Damian,
Humilière and Oancea say that a class `α ∈ H_*(W', ∂W'; 𝓕)` *lives over the fundamental class* of
`W'` when `i_! α ≠ 0` (their Definition 2.3, for a base possibly with boundary). This file
characterizes these classes on the DG Morse complex, as
`TauCeti.Geometry.Manifold.Morse.DG.TopColumn.Umkehr.Representing` and
`TauCeti.Geometry.Manifold.Morse.DG.TopColumn.Umkehr.LivesOver` do for a closed base.

* **The component at the maximum.** A minimum `z_max` of `f₁` in `W'` is a maximum of `-f₁`, and the
  component of a class of `(W', ∂W')` at it is the class of the coefficient at `z_max` of a
  representing cycle (`TauCeti.IsAdaptedPseudoGradient.dgMorseSuperlevelMaxComponent`). The
  relative Umkehr map multiplies this component by the class in `H₀(Ω_{y₀} Y; R)` of the entry
  `νᵀ z_max x_max` of the cochain continuation cocycle, up to sign, when the other minima of `f₁` in
  `W'` have no entry into the minimum `x_max` of `f₀`. Minima of `f₁` outside `W'` play no role.
* **The characterization** (the source's Proposition 2.5). For a Morse–Smale map and a continuation
  chain system representing fundamental classes of the continuation spaces, that class is a unit and
  the other entries vanish. So `i_! α = 0` exactly when the component of `α` at `z_max` vanishes,
  where `z_max` is the minimum of `f₁` whose stable manifold contains the point. It lies in `W'`
  because `f₁` decreases along the flow
  (`TauCeti.IsAdaptedPseudoGradient.apply_le_of_mem_stableSet`).
* **The top column** (Proposition 2.6) and **push-forward along a morphism of coefficients**
  (Corollary 2.13), in their versions for `(W', ∂W')`.
* **Comparison with the closed manifold.** A class of `M'` lives over the fundamental class of `M'`
  exactly when its image under `H_*(M'; 𝓕) → H_*(M', {f₁ ≥ b}; 𝓕) = H_*(W', ∂W'; 𝓕)` lives over that
  of `W'`, for any sublevel `W'` containing the point.

The manifolds with boundary here are sublevels of Morse functions on closed manifolds.

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `coe_dgMorseSuperlevelMaxComponent_shiftMap_dgMorseSuperlevelComplexUmkehrHom`: the relative
  Umkehr map multiplies the component at the maximum by the class of an entry of the cochain
  continuation cocycle, up to the sign of the two Poincaré–Lefschetz dualities.
* `shiftMap_dgMorseSuperlevelComplexUmkehrHom_eq_zero_iff_of_forall_eq`: when that class is a unit,
  the relative shriek map of a point vanishes on a class exactly when its component at the maximum
  does.
* `shiftMap_dgMorseSuperlevelComplexUmkehrHom_homologyMap_g_eq_zero_iff`: the comparison with the
  closed manifold, for any map `φ` when all the critical points of `f₀` lie in `W`.

In the namespace `TauCeti.IsAdaptedPseudoGradient.IsMorseSmaleMap`:

* `shiftMap_dgMorseSuperlevelComplexUmkehrHom_eq_zero_iff`: the same for a Morse–Smale map and a
  continuation chain system representing fundamental classes, without hypotheses on the entries.
* `shiftMap_dgMorseSuperlevelComplexUmkehrHom_eq_zero_iff_indexToTopColumnEInfty_eq_zero`: if `f₁`
  has a single minimum in `W'`, the relative shriek map vanishes on a class exactly when the class
  vanishes on the top column of the index spectral sequence.
* `shiftMap_dgMorseSuperlevelComplexUmkehrHom_homologyMap_eq_zero_iff`: the relative shriek map
  vanishes on the image of a class under a morphism `ψ` of DG local systems exactly when `ψ` kills
  the component of the class at the maximum.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §2.4 (Definition 2.3, Propositions 2.5
  and 2.6, Corollary 2.13).
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, §5.3 (complexes of manifolds with
  boundary) and Chapters 9 and 10 (Poincaré duality and shriek maps).
-/

public section

open CategoryTheory Set HomologicalComplex Module
open scoped ContDiff Manifold

namespace TauCeti

universe u v

section Umkehr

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
  {a b : ℝ} (hφ : MapsTo φ {m | f₀ m ≤ a} {m | f₁ m ≤ b}) (ha : -a ≤ (-f₀) xmax)
  (hb : -b ≤ (-f₁) zmax)

namespace IsAdaptedPseudoGradient

/-! ### The component at the maximum -/

include hxmax hzmax in
/-- **The component at the maximum under the relative Umkehr map.** Let `x_max` be a critical point
of `-f₀` of top index `n` with `f₀ x_max ≤ a`, a minimum of `f₀`, and `z_max` one of `-f₁` of top
index `n'` with `f₁ z_max ≤ b`, a minimum of `f₁`. Suppose that no other critical point of `-f₁` of
index `n'` in the sublevel `{f₁ ≤ b}` has a nonzero entry into `x_max` in the cochain continuation
cocycle `νᵀ` (`morseDirectCochainCocycle`). Then the relative Umkehr map
`φ_! : H_*(W', ∂W'; 𝓕) → H_{* + n - n'}(W, ∂W; g^* 𝓕)` of the sublevels `W' = {f₁ ≤ b}` and
`W = {f₀ ≤ a}` (`dgMorseSuperlevelComplexUmkehrHom`), read in DG Morse homology through
`Functor.shiftMap`, multiplies the component at the maximum by the class in `H₀(Ω_{y₀} Y; R)` of the
entry `νᵀ z_max x_max`, up to the sign of the two Poincaré–Lefschetz dualities:

`m₀(φ_! α) = (-1)^(n' k) (-1)^(n (k + n' - n)) m₁(α) · [νᵀ z_max x_max]`,

where the cohomology of the pulled-back coefficients `g^* 𝓕` is read as that of `𝓕`
(`TauCeti.DGRightModuleCat.restrictScalarsCohomologyEquiv`). The entries from critical points above
`b` do not matter, and need not vanish. -/
theorem coe_dgMorseSuperlevelMaxComponent_shiftMap_dgMorseSuperlevelComplexUmkehrHom
    (hν : ∀ z : criticalPoints 𝓘(ℝ, E') (-f₁), -b ≤ (-f₁) z →
      manifoldMorseIndex 𝓘(ℝ, E') (-f₁) z = finrank ℝ E' → z ≠ zmax →
      (hX₀.morseDirectCochainCocycle φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H
        Tm T).ν (Set.equivOfEq criticalPoints_neg z) (Set.equivOfEq criticalPoints_neg xmax) = 0)
    {k : ℤ}
    (α : ((hX₁.neg hf₁).dgMorseSuperlevelComplex hf₁.neg
        (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₁
          (Set.equivOfEq criticalPoints_neg x) y :
          Ioo ((-f₁) y) ((-f₁) x) ⊆ closure (range (-c₁))))
        (fun x ↦ (hθ (Set.equivOfEq criticalPoints_neg x) : θ x = y₀))
        (neg_apply_ne_of_forall_criticalPoints_ne hc₁)
        (hX₁.negMorseTwistingChainSystem hf₁ hc₁ S₁) (-b) 𝓕).homology k) :
    DGRightModuleCat.restrictScalarsCohomologyEquiv (loopChainMap R g hg) 𝓕
        ((hX₀.neg hf₀).dgMorseSuperlevelMaxComponent hf₀.neg
          (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₀
            (Set.equivOfEq criticalPoints_neg x) y :
            Ioo ((-f₀) y) ((-f₀) x) ⊆ closure (range (-c₀))))
          (fun x ↦ (hθ₀ (Set.equivOfEq criticalPoints_neg x) : θ₀ x = x₀))
          (neg_apply_ne_of_forall_criticalPoints_ne hc₀)
          (hX₀.negMorseTwistingChainSystem hf₀ hc₀ S₀)
          ((DGLocalSystem.pullback R g hg).obj 𝓕) hxmax ha (k + ((finrank ℝ E' : ℤ) - finrank ℝ E))
          (((homologyFunctor _ _ 0).shiftMap
            (hX₀.dgMorseSuperlevelComplexUmkehrHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁
              hθ₀ hθφ hθ g hg H Tm T hφ 𝓕) k (k + ((finrank ℝ E' : ℤ) - finrank ℝ E))
            (add_comm _ _)).hom α)) =
      (((finrank ℝ E' : ℤ) * k).negOnePow *
          ((finrank ℝ E : ℤ) * (k + ((finrank ℝ E' : ℤ) - finrank ℝ E))).negOnePow) •
        (𝓕.isDGRightModule.cohomologyAction (ContinuationCocycle.indexClassicalClass
          (loopChain_isDGAlgebra Y y₀ R)
          (fun _ _ hxy ↦ (hX₀.morseDirectCochainCocycle φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀
            hdense₁ hθ₀ hθφ hθ g hg H Tm T).ν_eq_zero_of_lt_of_nonpos
              (fun _ ↦ cubicalChainGrading_eq_bot _ R) hxy)
          (x := Set.equivOfEq criticalPoints_neg zmax) (y := Set.equivOfEq criticalPoints_neg xmax)
          (congrArg (fun n : ℕ ↦ -(n : ℤ))
            ((hf₁.manifoldMorseIndex_equivOfEq_eq_zero_of_neg_eq_finrank hzmax).trans
              (hf₀.manifoldMorseIndex_equivOfEq_eq_zero_of_neg_eq_finrank hxmax).symm)))).unop
        ((hX₁.neg hf₁).dgMorseSuperlevelMaxComponent hf₁.neg
          (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₁
            (Set.equivOfEq criticalPoints_neg x) y :
            Ioo ((-f₁) y) ((-f₁) x) ⊆ closure (range (-c₁))))
          (fun x ↦ (hθ (Set.equivOfEq criticalPoints_neg x) : θ x = y₀))
          (neg_apply_ne_of_forall_criticalPoints_ne hc₁)
          (hX₁.negMorseTwistingChainSystem hf₁ hc₁ S₁) 𝓕 hzmax
          hb k α) := by
  rw [ContinuationCocycle.indexClassicalClass_def]
  -- The relative Umkehr map is a shifted cochain map whose component at `x_max` reads only that at
  -- `z_max`. `dgMorseSuperlevelComplex` is by definition the twisted complex of the restricted
  -- Barraud–Cornea cocycle, to which the general lemma applies. The identities are given as terms,
  -- because `rw` does not unfold `dgMorseSuperlevelComplex` when it matches them with the goal.
  refine (congrArg (DGRightModuleCat.restrictScalarsCohomologyEquiv (loopChainMap R g hg) 𝓕)
    (coe_dgMorseSuperlevelMaxComponent (hX₀.neg hf₀) hf₀.neg _ _
      (neg_apply_ne_of_forall_criticalPoints_ne hc₀) _ _ hxmax ha _)).trans
    ((TwistingCocycle.restrictScalarsCohomologyEquiv_topComponentCohomology_shiftMap
      (loopChainMap R g hg) 𝓕 _ _ _ _ _ _ (add_comm _ _) _ _ _ (fun u ↦ ?_) α).trans
    (congrArg (_ • ·) (congrArg (𝓕.isDGRightModule.cohomologyAction _).unop
      (coe_dgMorseSuperlevelMaxComponent (hX₁.neg hf₁) hf₁.neg _ _
        (neg_apply_ne_of_forall_criticalPoints_ne hc₁) _ _ hzmax hb _).symm)))
  refine (congrArg (DGRightModuleCat.restrictScalarsEquiv (loopChainMap R g hg) 𝓕) (congrFun
    (hX₀.twistedCochainComplexXEquiv_dgMorseSuperlevelComplexUmkehrHom_f_apply φ hX₁ h₀ h₁ hf₀ hf₁
      hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm T hφ 𝓕 k u) ⟨xmax, ha⟩)).trans ?_
  rw [Pi.smul_apply, Units.smul_def, Units.smul_def, map_zsmul, LinearEquiv.apply_symm_apply]
  congr 1
  -- Only the minimum `z_max` of `f₁` contributes to the sum over the critical points of `f₁` at or
  -- below `b`.
  refine (Finset.sum_eq_single
    ((Set.equivOfEq criticalPoints_neg).subtypeEquiv (fun _ ↦ neg_le_neg_iff) ⟨zmax, hb⟩)
    (fun z _ hz ↦ ?_) (fun h ↦ absurd (Finset.mem_univ _) h)).trans ?_
  · have hz' : (Set.equivOfEq criticalPoints_neg).symm z.val ≠ zmax := fun h' ↦
      hz (Subtype.ext ((Equiv.symm_apply_eq _).1 h'))
    have hν₀ : (hX₀.morseDirectCochainCocycle φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ
        hθ g hg H Tm T).ν z.val (Set.equivOfEq criticalPoints_neg xmax) = 0 := by
      by_cases hz₀ : manifoldMorseIndex 𝓘(ℝ, E') f₁ (z.val : M') = 0
      · -- Another minimum of `f₁` in the sublevel has no entry into `x_max`, by hypothesis.
        exact hν ((Set.equivOfEq criticalPoints_neg).symm z.val) (neg_le_neg z.property)
          ((hf₁.manifoldMorseIndex_neg_eq_iff z.val.property (add_zero _)).mpr hz₀) hz'
      · exact hX₀.morseDirectCochainCocycle_ν_eq_zero_of_lt φ hX₁ h₀ h₁ hf₀
          hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm T
          ((hf₀.manifoldMorseIndex_equivOfEq_eq_zero_of_neg_eq_finrank hxmax).trans_lt
            (Nat.pos_of_ne_zero hz₀))
    rw [hν₀, MulOpposite.op_zero, zero_smul]
  · -- `Set.equivOfEq` and its inverse do not move `z_max` (`Equiv.symm_apply_apply`); the
    -- coefficients agree by `Equiv.subtypeEquiv_apply`, reading `{z | f₁ z ≤ b}` as a subtype.
    exact congrArg (_ • ·) (congrArg _ (Equiv.symm_apply_apply _ _))

include hxmax hzmax in
/-- **Classes with nonzero component at the maximum under the relative Umkehr map.** Under the
hypotheses of
`coe_dgMorseSuperlevelMaxComponent_shiftMap_dgMorseSuperlevelComplexUmkehrHom`, if the class of the
entry `νᵀ z_max x_max` is a unit of `H₀(Ω_{y₀} Y; R)`, the relative Umkehr map of the sublevels
sends a class of `(W', ∂W')` to one with zero component at the maximum exactly when the class has
zero component at the maximum. -/
theorem dgMorseSuperlevelMaxComponent_shiftMap_dgMorseSuperlevelComplexUmkehrHom_eq_zero_iff
    (hν : ∀ z : criticalPoints 𝓘(ℝ, E') (-f₁), -b ≤ (-f₁) z →
      manifoldMorseIndex 𝓘(ℝ, E') (-f₁) z = finrank ℝ E' → z ≠ zmax →
      (hX₀.morseDirectCochainCocycle φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H
        Tm T).ν (Set.equivOfEq criticalPoints_neg z) (Set.equivOfEq criticalPoints_neg xmax) = 0)
    (hu : IsUnit (ContinuationCocycle.indexClassicalClass
          (loopChain_isDGAlgebra Y y₀ R)
          (fun _ _ hxy ↦ (hX₀.morseDirectCochainCocycle φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀
            hdense₁ hθ₀ hθφ hθ g hg H Tm T).ν_eq_zero_of_lt_of_nonpos
              (fun _ ↦ cubicalChainGrading_eq_bot _ R) hxy)
          (x := Set.equivOfEq criticalPoints_neg zmax) (y := Set.equivOfEq criticalPoints_neg xmax)
          (congrArg (fun n : ℕ ↦ -(n : ℤ))
            ((hf₁.manifoldMorseIndex_equivOfEq_eq_zero_of_neg_eq_finrank hzmax).trans
              (hf₀.manifoldMorseIndex_equivOfEq_eq_zero_of_neg_eq_finrank hxmax).symm))))
    {k : ℤ}
    (α : ((hX₁.neg hf₁).dgMorseSuperlevelComplex hf₁.neg
        (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₁
          (Set.equivOfEq criticalPoints_neg x) y :
          Ioo ((-f₁) y) ((-f₁) x) ⊆ closure (range (-c₁))))
        (fun x ↦ (hθ (Set.equivOfEq criticalPoints_neg x) : θ x = y₀))
        (neg_apply_ne_of_forall_criticalPoints_ne hc₁)
        (hX₁.negMorseTwistingChainSystem hf₁ hc₁ S₁) (-b) 𝓕).homology k) :
    (hX₀.neg hf₀).dgMorseSuperlevelMaxComponent hf₀.neg
        (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₀
          (Set.equivOfEq criticalPoints_neg x) y :
          Ioo ((-f₀) y) ((-f₀) x) ⊆ closure (range (-c₀))))
        (fun x ↦ (hθ₀ (Set.equivOfEq criticalPoints_neg x) : θ₀ x = x₀))
        (neg_apply_ne_of_forall_criticalPoints_ne hc₀)
        (hX₀.negMorseTwistingChainSystem hf₀ hc₀ S₀)
        ((DGLocalSystem.pullback R g hg).obj 𝓕) hxmax ha (k + ((finrank ℝ E' : ℤ) - finrank ℝ E))
        (((homologyFunctor _ _ 0).shiftMap
          (hX₀.dgMorseSuperlevelComplexUmkehrHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁
            hθ₀ hθφ hθ g hg H Tm T hφ 𝓕) k (k + ((finrank ℝ E' : ℤ) - finrank ℝ E))
          (add_comm _ _)).hom α) = 0 ↔
      (hX₁.neg hf₁).dgMorseSuperlevelMaxComponent hf₁.neg
          (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₁
            (Set.equivOfEq criticalPoints_neg x) y :
            Ioo ((-f₁) y) ((-f₁) x) ⊆ closure (range (-c₁))))
          (fun x ↦ (hθ (Set.equivOfEq criticalPoints_neg x) : θ x = y₀))
          (neg_apply_ne_of_forall_criticalPoints_ne hc₁)
          (hX₁.negMorseTwistingChainSystem hf₁ hc₁ S₁) 𝓕 hzmax
          hb k α = 0 := by
  rw [← Submodule.coe_eq_zero, ← LinearEquiv.map_eq_zero_iff
      (DGRightModuleCat.restrictScalarsCohomologyEquiv (loopChainMap R g hg) 𝓕),
    coe_dgMorseSuperlevelMaxComponent_shiftMap_dgMorseSuperlevelComplexUmkehrHom hX₀ φ hX₁ h₀ h₁ hf₀
      hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm T 𝓕 hxmax hzmax hφ ha hb hν α,
    Int.units_smul_eq_zero_iff,
    map_eq_zero_iff _ (𝓕.isDGRightModule.injective_cohomologyAction_of_isUnit hu),
    Submodule.coe_eq_zero]

include hxmax hzmax ha in
/-- **The relative Umkehr map of the inclusion of a point is detected by the component at the
maximum.** Let `x_max` be the only critical point of `f₀` at or below `a`, a minimum, as for the
point `M = ℝ⁰`, so that the relative Umkehr map is the shriek map
`i_! : H_*(W', ∂W'; 𝓕) → H_{* - n'}(i^* 𝓕)` of the inclusion of a point in the sublevel
`W' = {f₁ ≤ b}`. Under the hypotheses of
`dgMorseSuperlevelMaxComponent_shiftMap_dgMorseSuperlevelComplexUmkehrHom_eq_zero_iff`, `i_! α`
vanishes exactly when the component of `α` at the maximum of `-f₁` vanishes. -/
theorem shiftMap_dgMorseSuperlevelComplexUmkehrHom_eq_zero_iff_of_forall_eq
    (hall : ∀ x : criticalPoints 𝓘(ℝ, E) (-f₀), -a ≤ (-f₀) x → x = xmax)
    (hν : ∀ z : criticalPoints 𝓘(ℝ, E') (-f₁), -b ≤ (-f₁) z →
      manifoldMorseIndex 𝓘(ℝ, E') (-f₁) z = finrank ℝ E' → z ≠ zmax →
      (hX₀.morseDirectCochainCocycle φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H
        Tm T).ν (Set.equivOfEq criticalPoints_neg z) (Set.equivOfEq criticalPoints_neg xmax) = 0)
    (hu : IsUnit (ContinuationCocycle.indexClassicalClass
          (loopChain_isDGAlgebra Y y₀ R)
          (fun _ _ hxy ↦ (hX₀.morseDirectCochainCocycle φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀
            hdense₁ hθ₀ hθφ hθ g hg H Tm T).ν_eq_zero_of_lt_of_nonpos
              (fun _ ↦ cubicalChainGrading_eq_bot _ R) hxy)
          (x := Set.equivOfEq criticalPoints_neg zmax) (y := Set.equivOfEq criticalPoints_neg xmax)
          (congrArg (fun n : ℕ ↦ -(n : ℤ))
            ((hf₁.manifoldMorseIndex_equivOfEq_eq_zero_of_neg_eq_finrank hzmax).trans
              (hf₀.manifoldMorseIndex_equivOfEq_eq_zero_of_neg_eq_finrank hxmax).symm))))
    {k : ℤ}
    (α : ((hX₁.neg hf₁).dgMorseSuperlevelComplex hf₁.neg
        (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₁
          (Set.equivOfEq criticalPoints_neg x) y :
          Ioo ((-f₁) y) ((-f₁) x) ⊆ closure (range (-c₁))))
        (fun x ↦ (hθ (Set.equivOfEq criticalPoints_neg x) : θ x = y₀))
        (neg_apply_ne_of_forall_criticalPoints_ne hc₁)
        (hX₁.negMorseTwistingChainSystem hf₁ hc₁ S₁) (-b) 𝓕).homology k) :
    ((homologyFunctor _ _ 0).shiftMap
        (hX₀.dgMorseSuperlevelComplexUmkehrHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁
          hθ₀ hθφ hθ g hg H Tm T hφ 𝓕) k (k + ((finrank ℝ E' : ℤ) - finrank ℝ E))
        (add_comm _ _)).hom α = 0 ↔
      (hX₁.neg hf₁).dgMorseSuperlevelMaxComponent hf₁.neg
          (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₁
            (Set.equivOfEq criticalPoints_neg x) y :
            Ioo ((-f₁) y) ((-f₁) x) ⊆ closure (range (-c₁))))
          (fun x ↦ (hθ (Set.equivOfEq criticalPoints_neg x) : θ x = y₀))
          (neg_apply_ne_of_forall_criticalPoints_ne hc₁)
          (hX₁.negMorseTwistingChainSystem hf₁ hc₁ S₁) 𝓕 hzmax
          hb k α = 0 :=
  (dgMorseSuperlevelMaxComponent_eq_zero_iff_of_forall_eq (hX₀.neg hf₀) hf₀.neg _ _
      (neg_apply_ne_of_forall_criticalPoints_ne hc₀) _ _ hxmax ha hall _).symm.trans
    (dgMorseSuperlevelMaxComponent_shiftMap_dgMorseSuperlevelComplexUmkehrHom_eq_zero_iff hX₀ φ hX₁
      h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm T 𝓕 hxmax hzmax hφ ha hb hν hu α)

/-! ### Comparison with the closed manifold -/

/-- **The Umkehr map vanishes on a class exactly when the relative Umkehr map vanishes on its
image in a sublevel relative to its boundary.** Let `φ` send `W = {f₀ ≤ a}` into `W' = {f₁ ≤ b}`,
and suppose that all the critical points of `f₀` lie in `W`. Then the relative Umkehr map
vanishes on the image of a class `α` under `H_*(M'; 𝓕) → H_*(M', {f₁ ≥ b}; 𝓕) = H_*(W', ∂W'; 𝓕)`
exactly when the Umkehr map vanishes on `α`: the two maps correspond under the projection of the DG
Morse complex of `-f₀` onto its superlevel complex at `-a`, which is an isomorphism.

When `M` is a point, both are shriek maps of the inclusion of a point, and a class of `M'` lives
over the fundamental class of `M'` exactly when its image lives over that of `(W', ∂W')`. -/
theorem shiftMap_dgMorseSuperlevelComplexUmkehrHom_homologyMap_g_eq_zero_iff
    [DecidableEq (criticalPoints 𝓘(ℝ, E') (-f₁))]
    (hle : ∀ x : criticalPoints 𝓘(ℝ, E) (-f₀), -a ≤ (-f₀) x) {k : ℤ}
    (α : ((hX₁.neg hf₁).dgMorseComplex hf₁.neg
        (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₁
          (Set.equivOfEq criticalPoints_neg x) y :
          Ioo ((-f₁) y) ((-f₁) x) ⊆ closure (range (-c₁))))
        (fun x ↦ (hθ (Set.equivOfEq criticalPoints_neg x) : θ x = y₀))
        (neg_apply_ne_of_forall_criticalPoints_ne hc₁)
        (hX₁.negMorseTwistingChainSystem hf₁ hc₁ S₁) 𝓕).homology k) :
    ((homologyFunctor _ _ 0).shiftMap
        (hX₀.dgMorseSuperlevelComplexUmkehrHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁
          hθ₀ hθφ hθ g hg H Tm T hφ 𝓕) k (k + ((finrank ℝ E' : ℤ) - finrank ℝ E))
        (add_comm _ _)).hom
        ((homologyMap ((hX₁.neg hf₁).dgMorseStrictSublevelShortComplex hf₁.neg
          (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₁
            (Set.equivOfEq criticalPoints_neg x) y :
            Ioo ((-f₁) y) ((-f₁) x) ⊆ closure (range (-c₁))))
          (fun x ↦ (hθ (Set.equivOfEq criticalPoints_neg x) : θ x = y₀))
          (neg_apply_ne_of_forall_criticalPoints_ne hc₁)
          (hX₁.negMorseTwistingChainSystem hf₁ hc₁ S₁) (-b) 𝓕).g k).hom α) = 0 ↔
      ((homologyFunctor _ _ 0).shiftMap
        (hX₀.dgMorseComplexUmkehrHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁
          hθ₀ hθφ hθ g hg H Tm T 𝓕) k (k + ((finrank ℝ E' : ℤ) - finrank ℝ E))
        (add_comm _ _)).hom α = 0 := by
  classical
  have hS := (hX₀.neg hf₀).dgMorseStrictSublevelShortComplex_shortExact hf₀.neg
    (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₀
      (Set.equivOfEq criticalPoints_neg x) y :
      Ioo ((-f₀) y) ((-f₀) x) ⊆ closure (range (-c₀))))
    (fun x ↦ (hθ₀ (Set.equivOfEq criticalPoints_neg x) : θ₀ x = x₀))
    (neg_apply_ne_of_forall_criticalPoints_ne hc₀) (hX₀.negMorseTwistingChainSystem hf₀ hc₀ S₀) (-a)
    ((DGLocalSystem.pullback R g hg).obj 𝓕)
  -- The strict sublevel complex of `-f₀` at `-a` has no generators, so it vanishes and the
  -- projection is an isomorphism.
  have : IsEmpty {x : criticalPoints 𝓘(ℝ, E) (-f₀) | (-f₀) x < -a} :=
    ⟨fun x ↦ (hle x).not_gt x.property⟩
  have hiso := hS.isIso_g_iff.2 (by
    refine (Limits.IsZero.iff_id_eq_zero _).2 (HomologicalComplex.hom_ext _ _ fun i ↦ ?_)
    ext u
    exact (twistedCochainComplexXEquiv _ _
      ((DGLocalSystem.pullback R g hg).obj 𝓕).isDGRightModule i).injective
        (Subtype.ext (Subsingleton.elim _ _)))
  -- The projections intertwine the two Umkehr maps. The identities are given as terms, because the
  -- terms of `dgMorseStrictSublevelShortComplex` are the complexes of the statement only by
  -- definition, which `rw` does not unfold.
  have h := ((Functor.shiftMap_comp' (homologyFunctor (ModuleCat R) (ComplexShape.up ℤ) 0) _ _ k _
    (add_comm _ _)).symm.trans (congrArg (fun u ↦ (homologyFunctor (ModuleCat R)
      (ComplexShape.up ℤ) 0).shiftMap u k (k + ((finrank ℝ E' : ℤ) - finrank ℝ E)) (add_comm _ _))
      (hX₀.dgMorseStrictSublevelShortComplex_g_comp_dgMorseSuperlevelComplexUmkehrHom φ hX₁ h₀ h₁
        hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm T hφ 𝓕))).trans
    (Functor.shiftMap_comp _ _ _ _ _ _)
  refine (Eq.congr_left (congrArg (fun u ↦ u.hom α) h)).trans ?_
  have hinj {S : ShortComplex (CochainComplex (ModuleCat R) ℤ)} (_ : IsIso S.g) (i : ℤ) :
      Function.Injective (homologyMap S.g i).hom := (ModuleCat.mono_iff_injective _).1 inferInstance
  exact map_eq_zero_iff _ (hinj hiso _)

end IsAdaptedPseudoGradient

end Umkehr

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
  {a b : ℝ} (hφ : MapsTo φ {m | f₀ m ≤ a} {m | f₁ m ≤ b}) (ha : -a ≤ (-f₀) xmax)

namespace IsAdaptedPseudoGradient.IsMorseSmaleMap

variable {hX₀ φ hX₁} (h : IsMorseSmaleMap hX₀ hX₁ φ)

include h hxmax hzmax in
/-- **The relative Umkehr map of a Morse–Smale map on the component at the maximum.** Let `φ` be a
Morse–Smale map for `(X₀, X₁)` sending `W = {f₀ ≤ a}` into `W' = {f₁ ≤ b}`, and `T` a continuation
chain system representing classes `μ` of the continuation spaces relative to their boundaries. Let
`x_max` be a minimum of `f₀` in `W` and `z_max` the minimum of `f₁` whose stable manifold for `X₁`
contains `φ x_max`; it lies in `W'`. If `μ` is a fundamental class of the continuation space from
`x_max` to `z_max`, a single point, then the relative Umkehr map
`φ_! : H_*(W', ∂W'; 𝓕) → H_{* + n - n'}(W, ∂W; g^* 𝓕)` (`dgMorseSuperlevelComplexUmkehrHom`) sends a
class to one with zero component at `x_max` exactly when the class has zero component at `z_max`. -/
theorem dgMorseSuperlevelMaxComponent_shiftMap_dgMorseSuperlevelComplexUmkehrHom_eq_zero_iff
    (hT : T.IsRepresenting
      (N := fun (x : criticalPoints 𝓘(ℝ, E) f₀) (y : criticalPoints 𝓘(ℝ, E') f₁) ↦
        TopCat.of (hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ x y))
      (fun x y ↦ hX₀.morseContinuationSpaceBoundary φ hX₁ hf₁ c₀ c₁ x y) μ)
    (hμ : IsFundamentalClassRel
      (μ (Set.equivOfEq criticalPoints_neg xmax) (Set.equivOfEq criticalPoints_neg zmax)))
    (hst : φ xmax ∈ hX₁.flow.stableSet zmax) {k : ℤ}
    (α : ((hX₁.neg hf₁).dgMorseSuperlevelComplex hf₁.neg
        (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₁
          (Set.equivOfEq criticalPoints_neg x) y :
          Ioo ((-f₁) y) ((-f₁) x) ⊆ closure (range (-c₁))))
        (fun x ↦ (hθ (Set.equivOfEq criticalPoints_neg x) : θ x = y₀))
        (neg_apply_ne_of_forall_criticalPoints_ne hc₁)
        (hX₁.negMorseTwistingChainSystem hf₁ hc₁ S₁) (-b) 𝓕).homology k) :
    (hX₀.neg hf₀).dgMorseSuperlevelMaxComponent hf₀.neg
        (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₀
          (Set.equivOfEq criticalPoints_neg x) y :
          Ioo ((-f₀) y) ((-f₀) x) ⊆ closure (range (-c₀))))
        (fun x ↦ (hθ₀ (Set.equivOfEq criticalPoints_neg x) : θ₀ x = x₀))
        (neg_apply_ne_of_forall_criticalPoints_ne hc₀)
        (hX₀.negMorseTwistingChainSystem hf₀ hc₀ S₀)
        ((DGLocalSystem.pullback R g hg).obj 𝓕) hxmax ha (k + ((finrank ℝ E' : ℤ) - finrank ℝ E))
        (((homologyFunctor _ _ 0).shiftMap
          (hX₀.dgMorseSuperlevelComplexUmkehrHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁
            hθ₀ hθφ hθ g hg H Tm T hφ 𝓕) k (k + ((finrank ℝ E' : ℤ) - finrank ℝ E))
          (add_comm _ _)).hom α) = 0 ↔
      (hX₁.neg hf₁).dgMorseSuperlevelMaxComponent hf₁.neg
          (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₁
            (Set.equivOfEq criticalPoints_neg x) y :
            Ioo ((-f₁) y) ((-f₁) x) ⊆ closure (range (-c₁))))
          (fun x ↦ (hθ (Set.equivOfEq criticalPoints_neg x) : θ x = y₀))
          (neg_apply_ne_of_forall_criticalPoints_ne hc₁)
          (hX₁.negMorseTwistingChainSystem hf₁ hc₁ S₁) 𝓕 hzmax
          (neg_le_neg ((hX₁.apply_le_of_mem_stableSet hst).trans (hφ (neg_le_neg_iff.1 ha))))
          k α = 0 := by
  obtain ⟨⟨u, c, hu, hc⟩, hz⟩ := h.exists_chain_eq_single_and_chain_eq_zero h₀ h₁ hf₀ hf₁ hc₀
    hc₁ T hxmax hT hμ hst
  exact hX₀.dgMorseSuperlevelMaxComponent_shiftMap_dgMorseSuperlevelComplexUmkehrHom_eq_zero_iff
    φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm T 𝓕 hxmax hzmax hφ ha _
    (fun z _ _ hne ↦ morseDirectCochainCocycle_ν_eq_zero_of_chain_eq_zero hX₀ φ hX₁ h₀ h₁ hf₀ hf₁
      hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm T
      (hf₀.manifoldMorseIndex_equivOfEq_eq_zero_of_neg_eq_finrank hxmax) (hz z hne))
    (isUnit_indexClassicalClass_morseDirectCochainCocycle_ν_of_eq_single hX₀ φ hX₁ h₀ h₁ hf₀ hf₁ hc₀
      hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm T hxmax hzmax hu hc) α

include h hxmax hzmax ha in
/-- **Living over the fundamental class of a sublevel relative to its boundary** (the Morse form of
Barraud–Damian–Humilière–Oancea, Proposition 2.5, for a base with boundary). Let `x_max` be the only
critical point of `f₀` in `{f₀ ≤ a}`, a minimum, as for the point `M = ℝ⁰`, so that the relative
Umkehr map along the Morse–Smale map `φ` is the shriek map
`i_! : H_*(W', ∂W'; 𝓕) → H_{* - n'}(i^* 𝓕)` of the inclusion of a point in `W' = {f₁ ≤ b}`. Let `T`
be a continuation chain system representing classes `μ`, and `z_max` the minimum of `f₁` whose
stable manifold contains `φ x_max`. If `μ` is a fundamental class of the continuation space from
`x_max` to `z_max`, then `i_! α` vanishes exactly when the component of `α` at `z_max` vanishes: a
class lives over the fundamental class of `(W', ∂W')` exactly when its component at the maximum is
nonzero. For the class of a cycle `Σ_z u_z ⊗ z`, this says that the coefficient `u_{z_max}` is not a
boundary of `𝓕` (`dgMorseSuperlevelMaxComponent_homologyπ_eq_zero_iff`). -/
theorem shiftMap_dgMorseSuperlevelComplexUmkehrHom_eq_zero_iff
    (hall : ∀ x : criticalPoints 𝓘(ℝ, E) (-f₀), -a ≤ (-f₀) x → x = xmax)
    (hT : T.IsRepresenting
      (N := fun (x : criticalPoints 𝓘(ℝ, E) f₀) (y : criticalPoints 𝓘(ℝ, E') f₁) ↦
        TopCat.of (hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ x y))
      (fun x y ↦ hX₀.morseContinuationSpaceBoundary φ hX₁ hf₁ c₀ c₁ x y) μ)
    (hμ : IsFundamentalClassRel
      (μ (Set.equivOfEq criticalPoints_neg xmax) (Set.equivOfEq criticalPoints_neg zmax)))
    (hst : φ xmax ∈ hX₁.flow.stableSet zmax) {k : ℤ}
    (α : ((hX₁.neg hf₁).dgMorseSuperlevelComplex hf₁.neg
        (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₁
          (Set.equivOfEq criticalPoints_neg x) y :
          Ioo ((-f₁) y) ((-f₁) x) ⊆ closure (range (-c₁))))
        (fun x ↦ (hθ (Set.equivOfEq criticalPoints_neg x) : θ x = y₀))
        (neg_apply_ne_of_forall_criticalPoints_ne hc₁)
        (hX₁.negMorseTwistingChainSystem hf₁ hc₁ S₁) (-b) 𝓕).homology k) :
    ((homologyFunctor _ _ 0).shiftMap
        (hX₀.dgMorseSuperlevelComplexUmkehrHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁
          hθ₀ hθφ hθ g hg H Tm T hφ 𝓕) k (k + ((finrank ℝ E' : ℤ) - finrank ℝ E))
        (add_comm _ _)).hom α = 0 ↔
      (hX₁.neg hf₁).dgMorseSuperlevelMaxComponent hf₁.neg
          (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₁
            (Set.equivOfEq criticalPoints_neg x) y :
            Ioo ((-f₁) y) ((-f₁) x) ⊆ closure (range (-c₁))))
          (fun x ↦ (hθ (Set.equivOfEq criticalPoints_neg x) : θ x = y₀))
          (neg_apply_ne_of_forall_criticalPoints_ne hc₁)
          (hX₁.negMorseTwistingChainSystem hf₁ hc₁ S₁) 𝓕 hzmax
          (neg_le_neg ((hX₁.apply_le_of_mem_stableSet hst).trans (hφ (neg_le_neg_iff.1 ha))))
          k α = 0 :=
  (dgMorseSuperlevelMaxComponent_eq_zero_iff_of_forall_eq (hX₀.neg hf₀) hf₀.neg _ _
      (neg_apply_ne_of_forall_criticalPoints_ne hc₀) _ _ hxmax ha hall _).symm.trans
    (h.dgMorseSuperlevelMaxComponent_shiftMap_dgMorseSuperlevelComplexUmkehrHom_eq_zero_iff h₀ h₁
      hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm T 𝓕 hxmax hzmax hφ ha hT hμ hst α)

/-! ### The top column and coefficients -/

include h hxmax hzmax ha in
/-- **Living over the fundamental class of a sublevel is detected by the top column** (the Morse
form of Barraud–Damian–Humilière–Oancea, Proposition 2.6, for a base with boundary). Under the
hypotheses of `shiftMap_dgMorseSuperlevelComplexUmkehrHom_eq_zero_iff`, if `z_max` is the only
minimum of `f₁` in `W' = {f₁ ≤ b}`, then `i_! α` vanishes exactly when `α` vanishes on the top
column `E^∞_{n',*}` of the index spectral sequence of the DG Morse complex of `(W', ∂W')`. Other
minima of `f₁` above `b` are allowed. -/
theorem shiftMap_dgMorseSuperlevelComplexUmkehrHom_eq_zero_iff_indexToTopColumnEInfty_eq_zero
    (hall : ∀ x : criticalPoints 𝓘(ℝ, E) (-f₀), -a ≤ (-f₀) x → x = xmax)
    (huniq : ∀ z : criticalPoints 𝓘(ℝ, E') (-f₁), -b ≤ (-f₁) z →
      manifoldMorseIndex 𝓘(ℝ, E') (-f₁) z = finrank ℝ E' → z = zmax)
    (hT : T.IsRepresenting
      (N := fun (x : criticalPoints 𝓘(ℝ, E) f₀) (y : criticalPoints 𝓘(ℝ, E') f₁) ↦
        TopCat.of (hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ x y))
      (fun x y ↦ hX₀.morseContinuationSpaceBoundary φ hX₁ hf₁ c₀ c₁ x y) μ)
    (hμ : IsFundamentalClassRel
      (μ (Set.equivOfEq criticalPoints_neg xmax) (Set.equivOfEq criticalPoints_neg zmax)))
    (hst : φ xmax ∈ hX₁.flow.stableSet zmax) {k : ℤ}
    (α : ((hX₁.neg hf₁).dgMorseSuperlevelComplex hf₁.neg
        (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₁
          (Set.equivOfEq criticalPoints_neg x) y :
          Ioo ((-f₁) y) ((-f₁) x) ⊆ closure (range (-c₁))))
        (fun x ↦ (hθ (Set.equivOfEq criticalPoints_neg x) : θ x = y₀))
        (neg_apply_ne_of_forall_criticalPoints_ne hc₁)
        (hX₁.negMorseTwistingChainSystem hf₁ hc₁ S₁) (-b) 𝓕).homology k) :
    ((homologyFunctor _ _ 0).shiftMap
        (hX₀.dgMorseSuperlevelComplexUmkehrHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁
          hθ₀ hθφ hθ g hg H Tm T hφ 𝓕) k (k + ((finrank ℝ E' : ℤ) - finrank ℝ E))
        (add_comm _ _)).hom α = 0 ↔
      ((((hX₁.neg hf₁).barraudCorneaCocycle hf₁.neg
          (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₁
            (Set.equivOfEq criticalPoints_neg x) y :
            Ioo ((-f₁) y) ((-f₁) x) ⊆ closure (range (-c₁))))
          (fun x ↦ (hθ (Set.equivOfEq criticalPoints_neg x) : θ x = y₀))
          (neg_apply_ne_of_forall_criticalPoints_ne hc₁)
          (hX₁.negMorseTwistingChainSystem hf₁ hc₁ S₁)).restrict
          {x | -b ≤ (-f₁) x}
          (((hX₁.neg hf₁).barraudCorneaCocycle hf₁.neg
            (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₁
              (Set.equivOfEq criticalPoints_neg x) y :
              Ioo ((-f₁) y) ((-f₁) x) ⊆ closure (range (-c₁))))
            (fun x ↦ (hθ (Set.equivOfEq criticalPoints_neg x) : θ x = y₀))
            (neg_apply_ne_of_forall_criticalPoints_ne hc₁)
            (hX₁.negMorseTwistingChainSystem hf₁ hc₁ S₁)).mul_eq_zero_of_forall_eq_zero'
            ((hX₁.neg hf₁).barraudCorneaCocycle_m_eq_zero_of_notMem_setOf_le hf₁.neg
              (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₁
                (Set.equivOfEq criticalPoints_neg x) y :
                Ioo ((-f₁) y) ((-f₁) x) ⊆ closure (range (-c₁))))
              (fun x ↦ (hθ (Set.equivOfEq criticalPoints_neg x) : θ x = y₀))
              (neg_apply_ne_of_forall_criticalPoints_ne hc₁)
              (hX₁.negMorseTwistingChainSystem hf₁ hc₁ S₁) (-b)))).indexToTopColumnEInfty
        𝓕.differential 𝓕.isDGRightModule
        (fun x ↦ natCast_manifoldMorseIndex_le_finrank_sub_one_add_one (f := -f₁) x.val) k).hom α =
          0 :=
  (h.shiftMap_dgMorseSuperlevelComplexUmkehrHom_eq_zero_iff h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁
      hθ₀ hθφ hθ g hg H Tm T 𝓕 hxmax hzmax hφ ha hall hT hμ hst α).trans
    ((hX₁.neg hf₁).indexToTopColumnEInfty_eq_zero_iff_dgMorseSuperlevelMaxComponent_eq_zero hf₁.neg
      _ _ (neg_apply_ne_of_forall_criticalPoints_ne hc₁) _ 𝓕 hzmax _ huniq α).symm

include h hxmax hzmax ha in
/-- **The relative shriek map of a point on the image under a morphism of coefficients** (the Morse
form of Barraud–Damian–Humilière–Oancea, Corollary 2.13, for a base with boundary). Under the
hypotheses of `shiftMap_dgMorseSuperlevelComplexUmkehrHom_eq_zero_iff`, for a morphism
`ψ : 𝓕 ⟶ 𝓖` of DG local systems, `i_!` vanishes on the image `ψ_* α` of a class of `(W', ∂W')`
exactly when `ψ` kills the component of `α` at the maximum `z_max`. -/
theorem shiftMap_dgMorseSuperlevelComplexUmkehrHom_homologyMap_eq_zero_iff
    {𝓖 : DGLocalSystem Y y₀ R} (ψ : 𝓕 ⟶ 𝓖)
    (hall : ∀ x : criticalPoints 𝓘(ℝ, E) (-f₀), -a ≤ (-f₀) x → x = xmax)
    (hT : T.IsRepresenting
      (N := fun (x : criticalPoints 𝓘(ℝ, E) f₀) (y : criticalPoints 𝓘(ℝ, E') f₁) ↦
        TopCat.of (hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ x y))
      (fun x y ↦ hX₀.morseContinuationSpaceBoundary φ hX₁ hf₁ c₀ c₁ x y) μ)
    (hμ : IsFundamentalClassRel
      (μ (Set.equivOfEq criticalPoints_neg xmax) (Set.equivOfEq criticalPoints_neg zmax)))
    (hst : φ xmax ∈ hX₁.flow.stableSet zmax) {k : ℤ}
    (α : ((hX₁.neg hf₁).dgMorseSuperlevelComplex hf₁.neg
        (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₁
          (Set.equivOfEq criticalPoints_neg x) y :
          Ioo ((-f₁) y) ((-f₁) x) ⊆ closure (range (-c₁))))
        (fun x ↦ (hθ (Set.equivOfEq criticalPoints_neg x) : θ x = y₀))
        (neg_apply_ne_of_forall_criticalPoints_ne hc₁)
        (hX₁.negMorseTwistingChainSystem hf₁ hc₁ S₁) (-b) 𝓕).homology k) :
    ((homologyFunctor _ _ 0).shiftMap
        (hX₀.dgMorseSuperlevelComplexUmkehrHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁
          hθ₀ hθφ hθ g hg H Tm T hφ 𝓖) k (k + ((finrank ℝ E' : ℤ) - finrank ℝ E))
        (add_comm _ _)).hom
        ((homologyMap ((((hX₁.neg hf₁).barraudCorneaCocycle hf₁.neg
            (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₁
              (Set.equivOfEq criticalPoints_neg x) y :
              Ioo ((-f₁) y) ((-f₁) x) ⊆ closure (range (-c₁))))
            (fun x ↦ (hθ (Set.equivOfEq criticalPoints_neg x) : θ x = y₀))
            (neg_apply_ne_of_forall_criticalPoints_ne hc₁)
            (hX₁.negMorseTwistingChainSystem hf₁ hc₁ S₁)).restrict
            {x | -b ≤ (-f₁) x}
            (((hX₁.neg hf₁).barraudCorneaCocycle hf₁.neg
              (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₁
                (Set.equivOfEq criticalPoints_neg x) y :
                Ioo ((-f₁) y) ((-f₁) x) ⊆ closure (range (-c₁))))
              (fun x ↦ (hθ (Set.equivOfEq criticalPoints_neg x) : θ x = y₀))
              (neg_apply_ne_of_forall_criticalPoints_ne hc₁)
              (hX₁.negMorseTwistingChainSystem hf₁ hc₁ S₁)).mul_eq_zero_of_forall_eq_zero'
              ((hX₁.neg hf₁).barraudCorneaCocycle_m_eq_zero_of_notMem_setOf_le hf₁.neg
                (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₁
                  (Set.equivOfEq criticalPoints_neg x) y :
                  Ioo ((-f₁) y) ((-f₁) x) ⊆ closure (range (-c₁))))
                (fun x ↦ (hθ (Set.equivOfEq criticalPoints_neg x) : θ x = y₀))
                (neg_apply_ne_of_forall_criticalPoints_ne hc₁)
                (hX₁.negMorseTwistingChainSystem hf₁ hc₁ S₁) (-b)))).twistedCochainComplexMap
            𝓕.isDGRightModule 𝓖.isDGRightModule ψ) k).hom α) = 0 ↔
      DGRightModuleHom.cohomologyMap ψ
        ((hX₁.neg hf₁).dgMorseSuperlevelMaxComponent hf₁.neg
          (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₁
            (Set.equivOfEq criticalPoints_neg x) y :
            Ioo ((-f₁) y) ((-f₁) x) ⊆ closure (range (-c₁))))
          (fun x ↦ (hθ (Set.equivOfEq criticalPoints_neg x) : θ x = y₀))
          (neg_apply_ne_of_forall_criticalPoints_ne hc₁)
          (hX₁.negMorseTwistingChainSystem hf₁ hc₁ S₁) 𝓕 hzmax
          (neg_le_neg ((hX₁.apply_le_of_mem_stableSet hst).trans (hφ (neg_le_neg_iff.1 ha))))
          k α) = 0 :=
  (h.shiftMap_dgMorseSuperlevelComplexUmkehrHom_eq_zero_iff h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁
      hθ₀ hθφ hθ g hg H Tm T 𝓖 hxmax hzmax hφ ha hall hT hμ hst _).trans
    (Submodule.coe_eq_zero.symm.trans (Eq.congr_left
      ((hX₁.neg hf₁).coe_dgMorseSuperlevelMaxComponent_homologyMap_twistedCochainComplexMap hf₁.neg
        _ _ (neg_apply_ne_of_forall_criticalPoints_ne hc₁) _ 𝓕 hzmax _ ψ α)))

end IsAdaptedPseudoGradient.IsMorseSmaleMap

end MorseSmale

end TauCeti
