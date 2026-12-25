/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.DGLocalSystem.Path.Reversal
public import TauCeti.Geometry.Manifold.Morse.DG.BasepointChange
public import TauCeti.Geometry.Manifold.Morse.DG.Opposite.Poincare.Duality
import TauCeti.Geometry.Manifold.Morse.DG.BasepointChange.Naturality

/-!
# Change of basepoint for DG Morse cochains

Let `(f, X)` be a Morse function with an adapted pseudo-gradient on a compact boundaryless manifold
`M` of dimension `n`, and let `H` be a homotopy between two maps `θ₀, θ₁ : M → Y` which send the
critical points of `f` to the points `y₀` and `y₁`. The change of basepoint
`TauCeti.IsAdaptedPseudoGradient.dgMorseComplexBasepointHom` of the function `-f` compares the DG
Morse complexes of `-f` for `θ₀` and `θ₁`, with coefficients in a DG local system `𝓕` at `y₀` and
in `𝓕 ⊗ C_*(P_{y₀→y₁} Y)`. The Barraud–Cornea cocycle of `-f` has the same entries as the cochain
cocycle of `f`, and only the gradings differ, by the constant `n`. The continuation cocycle of this
change of basepoint is therefore one between the cochain cocycles of `f`, and it gives the change of
basepoint of the DG Morse cochain complexes
(`TauCeti.IsAdaptedPseudoGradient.dgMorseCochainComplexBasepointHom`). The two changes of basepoint
correspond to each other under the chain-level Poincaré dualities.

## Main definitions

* `TauCeti.IsAdaptedPseudoGradient.barraudCorneaCochainBasepointCocycle`: the continuation cocycle
  through `C_*(P_{y₀→y₁} Y)` between the cochain cocycles for `θ₀` and `θ₁`.
* `TauCeti.IsAdaptedPseudoGradient.dgMorseCochainComplexBasepointHom`: its continuation map.

## Main results

* `TauCeti.IsAdaptedPseudoGradient.isTranspose_barraudCorneaCochainCocycle`: the Barraud–Cornea
  cocycle is the transpose of the cochain cocycle through the reversal of loops.
* `cubicalChainModuleAugmentation_barraudCorneaCochainBasepointCocycle_ν`, in the namespace
  `TauCeti.IsAdaptedPseudoGradient`: the entries of the continuation cocycle have the augmentations
  of the identity matrix.
* `dgMorsePoincareDualityIso_hom_comp_dgMorseCochainComplexBasepointHom`, in the same namespace:
  Poincaré duality intertwines the two changes of basepoint.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapters 6, 7 and 9.
-/

public section

noncomputable section

open CategoryTheory Set
open scoped ContDiff Manifold

namespace TauCeti

universe u v

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {ι : Type*}

namespace IsAdaptedPseudoGradient

variable (hX : IsAdaptedPseudoGradient f X) {c : ι → ℝ} (hf : IsMorse 𝓘(ℝ, E) f)
  (hdense : ∀ x y : criticalPoints 𝓘(ℝ, E) f, Ioo (f y) (f x) ⊆ closure (range c))
  (hc : ∀ i (x : criticalPoints 𝓘(ℝ, E) f), c i ≠ f x)

/-- **The Barraud–Cornea cocycle is the transpose of the cochain cocycle**, through the reversal of
loops. -/
theorem isTranspose_barraudCorneaCochainCocycle {Y : Type*} [TopologicalSpace Y] {θ : C(M, Y)}
    {y₀ : Y} (hθ : ∀ x : criticalPoints 𝓘(ℝ, E) f, θ x = y₀) {R : Type*} [CommRing R]
    [Fintype (criticalPoints 𝓘(ℝ, E) f)] {ind : criticalPoints 𝓘(ℝ, E) f → ℤ}
    (S : TwistingChainSystem ind (hX.morseBrokenTrajectorySpaceComp hc) R) :
    (hX.barraudCorneaCochainCocycle hf hdense hθ hc S).IsTranspose
      (loopChainReversalLinearMap Y y₀ R) (hX.barraudCorneaCocycle hf hdense hθ hc S) :=
  have h : (hX.barraudCorneaCocycle hf hdense hθ hc S).IsTranspose
      (loopChainReversalLinearMap Y y₀ R) (hX.barraudCorneaCochainCocycle hf hdense hθ hc S) :=
    { ind_eq := fun _ ↦ rfl
      m_eq := fun x y ↦ by
        rw [barraudCorneaCochainCocycle_m, loopChainReversalLinearMap_apply] }
  h.symm loopChainReversalLinearMap_loopChainReversalLinearMap

variable {Y : Type u} [TopologicalSpace Y] {θ₀ θ₁ : C(M, Y)} {y₀ y₁ : Y}
  (hθ₀ : ∀ x : criticalPoints 𝓘(ℝ, E) f, θ₀ x = y₀)
  (hθ₁ : ∀ x : criticalPoints 𝓘(ℝ, E) f, θ₁ x = y₁)
  (H : θ₀.Homotopy θ₁) {R : Type u} [CommRing R] [Fintype (criticalPoints 𝓘(ℝ, E) f)]
  [Fintype (criticalPoints 𝓘(ℝ, E) (-f))] [DecidableEq (criticalPoints 𝓘(ℝ, E) (-f))]
  {S : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ, E) f ↦
    (manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ)) (hX.morseBrokenTrajectorySpaceComp hc) R}
  (T : (hX.negMorseTwistingChainSystem hf hc S).MarkedHomotopy
    ((hX.neg hf).length_morseLevelPath_comp_inclusion_morseBrokenTrajectorySpaceComp hf.neg
      (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense
        (Set.equivOfEq criticalPoints_neg x) y :
        Ioo ((-f) y) ((-f) x) ⊆ closure (range (-c))))
      (neg_apply_ne_of_forall_criticalPoints_ne hc)))

/-- **The continuation cocycle of a homotopy of collapse maps onto different points, for DG Morse
cochains**, through the chain bimodule `C_*(P_{y₀→y₁} Y)`, between the Barraud–Cornea cochain
cocycles of `S` for `θ₀` and for `θ₁`: the continuation cocycle `barraudCorneaBasepointCocycle` of
the function `-f`, whose critical points are those of `f`. -/
def barraudCorneaCochainBasepointCocycle :
    BimoduleContinuationCocycle (hX.barraudCorneaCochainCocycle hf hdense hθ₀ hc S)
      (hX.barraudCorneaCochainCocycle hf hdense hθ₁ hc S) (pathChainBimodule Y y₀ y₁ R) :=
  let β := (hX.neg hf).barraudCorneaBasepointCocycle hf.neg
    (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense
      (Set.equivOfEq criticalPoints_neg x) y :
      Ioo ((-f) y) ((-f) x) ⊆ closure (range (-c))))
    (fun x ↦ (hθ₀ (Set.equivOfEq criticalPoints_neg x) : θ₀ x = y₀))
    (fun x ↦ (hθ₁ (Set.equivOfEq criticalPoints_neg x) : θ₁ x = y₁))
    (neg_apply_ne_of_forall_criticalPoints_ne hc) H T
  let σ := (Set.equivOfEq (criticalPoints_neg (I := 𝓘(ℝ, E)) (f := f))).symm
  have hind (x : criticalPoints 𝓘(ℝ, E) f) : (manifoldMorseIndex 𝓘(ℝ, E) (-f) (σ x) : ℤ) =
      -manifoldMorseIndex 𝓘(ℝ, E) f x + Module.finrank ℝ E := by
    rw [hf.natCast_manifoldMorseIndex_neg_eq_neg_add_finrank, Equiv.apply_symm_apply]
  { ν := fun x y ↦ β.ν (σ x) (σ y)
    mem_graded := fun x y ↦ by
      convert β.mem_graded (σ x) (σ y) using 2
      rw [hind, hind]
      ring
    continuation := fun x y ↦ by
      refine (β.continuation (σ x) (σ y)).trans (congrArg₂ (· + ·) ?_ ?_)
      · refine Fintype.sum_equiv (Set.equivOfEq criticalPoints_neg) _ _ fun z ↦ ?_
        rw [hX.barraudCorneaCocycle_negMorseTwistingChainSystem_m hf hdense hθ₀ hc S]
        rw [Equiv.apply_symm_apply, Equiv.symm_apply_apply]
      · refine Fintype.sum_equiv (Set.equivOfEq criticalPoints_neg) _ _ fun z ↦ ?_
        rw [hX.barraudCorneaCocycle_negMorseTwistingChainSystem_m hf hdense hθ₁ hc S,
          Equiv.apply_symm_apply, Equiv.symm_apply_apply, hind,
          hf.natCast_manifoldMorseIndex_neg_eq_neg_add_finrank, add_sub_add_right_eq_sub] }

/-- **The entries of the continuation cocycle for DG Morse cochains** are those of the continuation
cocycle of `-f`, at the same critical points. -/
@[simp]
theorem barraudCorneaCochainBasepointCocycle_ν (x y : criticalPoints 𝓘(ℝ, E) f) :
    (hX.barraudCorneaCochainBasepointCocycle hf hdense hc hθ₀ hθ₁ H T).ν x y =
      ((hX.neg hf).barraudCorneaBasepointCocycle hf.neg
        (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense
          (Set.equivOfEq criticalPoints_neg x) y :
          Ioo ((-f) y) ((-f) x) ⊆ closure (range (-c))))
        (fun x ↦ (hθ₀ (Set.equivOfEq criticalPoints_neg x) : θ₀ x = y₀))
        (fun x ↦ (hθ₁ (Set.equivOfEq criticalPoints_neg x) : θ₁ x = y₁))
        (neg_apply_ne_of_forall_criticalPoints_ne hc) H T).ν
          ((Set.equivOfEq criticalPoints_neg).symm x) ((Set.equivOfEq criticalPoints_neg).symm y) :=
  (rfl)

/-- **The augmentations of the entries of the continuation cocycle for DG Morse cochains are the
identity matrix**, under the Morse–Smale condition. -/
theorem cubicalChainModuleAugmentation_barraudCorneaCochainBasepointCocycle_ν
    [DecidableEq (criticalPoints 𝓘(ℝ, E) f)] (hMS : hX.IsMorseSmale)
    (x y : criticalPoints 𝓘(ℝ, E) f) :
    cubicalChainModuleAugmentation (MoorePathBetween Y y₀ y₁) (MooreLoopSpace Y y₁) R
        ((hX.barraudCorneaCochainBasepointCocycle hf hdense hc hθ₀ hθ₁ H T).ν x y) =
      (1 : Matrix (criticalPoints 𝓘(ℝ, E) f) (criticalPoints 𝓘(ℝ, E) f) R) x y := by
  rw [barraudCorneaCochainBasepointCocycle_ν]
  refine ((hX.neg hf).cubicalChainModuleAugmentation_barraudCorneaBasepointCocycle_ν hf.neg _ _ _ _
    H T (hMS.neg hf) _ _).trans ?_
  simp only [Matrix.one_apply, EmbeddingLike.apply_eq_iff_eq]

/-- **The change of basepoint of DG Morse cochain complexes** along a homotopy of collapse maps onto
different points, from the DG Morse cochain complex of `S` for `θ₀` with coefficients in a DG local
system `𝓕` at `y₀` to the one for `θ₁` with coefficients in `𝓕 ⊗ C_*(P_{y₀→y₁} Y)`: the
continuation map of `barraudCorneaCochainBasepointCocycle`. -/
def dgMorseCochainComplexBasepointHom (𝓕 : DGLocalSystem.{max u v} Y y₀ R) :
    hX.dgMorseCochainComplex hf hdense hθ₀ hc S 𝓕 ⟶
      hX.dgMorseCochainComplex hf hdense hθ₁ hc S
        ((DGLocalSystem.basepointChange R y₀ y₁).obj 𝓕) :=
  (hX.barraudCorneaCochainBasepointCocycle hf hdense hc hθ₀ hθ₁ H T).continuationHom 𝓕

/-- The change of basepoint of DG Morse cochain complexes is the continuation map of its
continuation cocycle. -/
theorem dgMorseCochainComplexBasepointHom_def (𝓕 : DGLocalSystem.{max u v} Y y₀ R) :
    hX.dgMorseCochainComplexBasepointHom hf hdense hc hθ₀ hθ₁ H T 𝓕 =
      (hX.barraudCorneaCochainBasepointCocycle hf hdense hc hθ₀ hθ₁ H T).continuationHom 𝓕 :=
  (rfl)

/-- **Poincaré duality is compatible with changes of basepoint.** The chain-level Poincaré dualities
of `M` for the collapse maps `θ₀` and `θ₁` (`dgMorsePoincareDualityIso`) intertwine the change of
basepoint of the DG Morse complexes of `-f` (`dgMorseComplexBasepointHom`) with the shifted change
of basepoint of the DG Morse cochain complexes of `f`. -/
@[reassoc]
theorem dgMorsePoincareDualityIso_hom_comp_dgMorseCochainComplexBasepointHom
    (𝓕 : DGLocalSystem.{max u v} Y y₀ R) :
    (hX.dgMorsePoincareDualityIso hf hdense hθ₀ hc S 𝓕).hom ≫
        (hX.dgMorseCochainComplexBasepointHom hf hdense hc hθ₀ hθ₁ H T
          𝓕)⟦(Module.finrank ℝ E : ℤ)⟧' =
      (hX.neg hf).dgMorseComplexBasepointHom hf.neg
          (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense
            (Set.equivOfEq criticalPoints_neg x) y :
            Ioo ((-f) y) ((-f) x) ⊆ closure (range (-c))))
          (fun x ↦ (hθ₀ (Set.equivOfEq criticalPoints_neg x) : θ₀ x = y₀))
          (fun x ↦ (hθ₁ (Set.equivOfEq criticalPoints_neg x) : θ₁ x = y₁))
          (neg_apply_ne_of_forall_criticalPoints_ne hc) H T 𝓕 ≫
        (hX.dgMorsePoincareDualityIso hf hdense hθ₁ hc S
          ((DGLocalSystem.basepointChange R y₀ y₁).obj 𝓕)).hom := by
  refine HomologicalComplex.hom_ext _ _ fun k ↦ ModuleCat.hom_ext (LinearMap.ext fun a ↦ ?_)
  -- The hypotheses of the complex of `-f` are given explicitly: their stated types agree with the
  -- expected ones only up to unfolding `Set.equivOfEq`, so `rw` cannot infer them.
  rw [dgMorseCochainComplexBasepointHom_def, (hX.neg hf).dgMorseComplexBasepointHom_def hf.neg
      (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense
        (Set.equivOfEq criticalPoints_neg x) y :
        Ioo ((-f) y) ((-f) x) ⊆ closure (range (-c))))
      (fun x ↦ (hθ₀ (Set.equivOfEq criticalPoints_neg x) : θ₀ x = y₀))
      (fun x ↦ (hθ₁ (Set.equivOfEq criticalPoints_neg x) : θ₁ x = y₁))
      (neg_apply_ne_of_forall_criticalPoints_ne hc) H T 𝓕]
  -- Both sides are compared on the underlying families on the critical points of `f`. The change of
  -- basepoint is a continuation map between twisted complexes with coefficients
  -- `tensorBimoduleObj 𝓕 _`, which is `(basepointChange R y₀ y₁).obj 𝓕` only by definition, so the
  -- composites are computed in term mode, factor by factor.
  refine (twistedCochainComplexXEquiv _ _ ((DGLocalSystem.basepointChange R y₀
    y₁).obj 𝓕).isDGRightModule (k + Module.finrank ℝ E)).injective (Subtype.ext ?_)
  refine (BimoduleContinuationCocycle.continuationHom_f_apply 𝓕
    (hX.barraudCorneaCochainBasepointCocycle hf hdense hc hθ₀ hθ₁ H T) (k + Module.finrank ℝ E)
    (((hX.dgMorsePoincareDualityIso hf hdense hθ₀ hc S 𝓕).hom.f k).hom a)).trans ?_
  refine Eq.trans ?_ (hX.twistedCochainComplexXEquiv_dgMorsePoincareDualityIso_hom_f_apply hf hdense
    hθ₁ hc S ((DGLocalSystem.basepointChange R y₀ y₁).obj 𝓕) k _).symm
  refine (congrArg (bimoduleContinuationMap 𝓕 _ _)
    (hX.twistedCochainComplexXEquiv_dgMorsePoincareDualityIso_hom_f_apply hf hdense hθ₀ hc S 𝓕 k
      a)).trans ?_
  refine Eq.trans ?_ (congrArg
    (fun F : criticalPoints 𝓘(ℝ, E) (-f) → (DGLocalSystem.basepointChange R y₀ y₁).obj 𝓕 ↦
      ((Module.finrank ℝ E : ℤ) * k).negOnePow • (F ∘ (Set.equivOfEq criticalPoints_neg).symm))
    (BimoduleContinuationCocycle.continuationHom_f_apply 𝓕 _ k a)).symm
  rw [LinearMapClass.map_smul_of_tower]
  refine congrArg _ (funext fun y ↦ ?_)
  exact (bimoduleContinuationMap_apply _ _ _).trans
    ((Fintype.sum_equiv (Set.equivOfEq criticalPoints_neg).symm _ _ fun _ ↦ rfl).trans
      (bimoduleContinuationMap_apply _ _ _).symm)

end IsAdaptedPseudoGradient

end TauCeti

end
