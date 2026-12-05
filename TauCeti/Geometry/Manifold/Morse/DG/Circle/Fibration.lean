/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Boundary.OneDimensional
public import TauCeti.Geometry.Manifold.Morse.DG.Circle.PathLoop
public import TauCeti.Geometry.Manifold.Morse.DG.Fibration

/-!
# The fibration theorem for the height function of the circle

Let `X` be a pseudo-gradient adapted to the height function `circleCos` of the circle
`S¹ = ℝ ⧸ 2πℤ`, with its maximum at `0` and its minimum at `π`, and let `θ` be a self-map of the
circle homotopic to the identity relative to `0` that sends both critical points to `0`. A twisting
chain system `S` on the trajectory spaces gives the Barraud–Cornea cocycle over the chains
`C_*(Ω₀ S¹)` on the Moore loops at `0`, and a cell chain system `Γ` over `S` on the Latour cells,
evaluated into the Moore paths from `0`, gives chains `g(x)` of the contractible based path space
`P₀ S¹` (`TauCeti.IsAdaptedPseudoGradient.morseFibrationComparison`).

The fibration theorem of Barraud, Damian, Humilière and Oancea for a Morse function reduces, after
Brown, to the path-loop fibration: once the augmentation `u ↦ ε(g(u))` of the evaluated Latour
cells is a quasi-isomorphism from the DG Morse complex with coefficients in `C_*(Ω₀ S¹)` onto the
ground ring, the cocycle with the evaluated cells is a Brown model
(`TauCeti.IsAdaptedPseudoGradient.morseBrownModel`), and Brown's theorem applies to every map into
the base. This file proves that hypothesis for the circle, for `θ` homotopic to the identity
relative to `0` and for twisting and cell chain systems `S` and `Γ` satisfying the coefficient and
augmentation conditions below, so the fibration theorem holds there for such `θ`, `S` and `Γ`.

* **The path-loop fibration.** Suppose that `S` gives the two trajectories from the maximum to the
  minimum opposite unit coefficients `r` and `-r`, as the integral representing systems do
  (`TauCeti.IsAdaptedPseudoGradient.exists_zeroEquiv_chain_circleCos_eq`), that the grading puts
  the minimum in lower index than the maximum, `ind min < ind max`, and that the chain of
  the Latour cell of the minimum, a point, has unit augmentation, as a chain representing its
  fundamental class does. The augmentation `ε(g(u))` only sees the coefficient of `u` at the
  minimum: the evaluated cell of the maximum is a chain of positive dimension. A cycle on which it
  vanishes is a boundary, by the computation of the DG Morse homology of the circle with
  coefficients in its loop chains
  (`TauCeti.IsAdaptedPseudoGradient.exists_twistedDifferential_eq_circleCos_of_homotopicRel`),
  and the cycle `1 ⊗ π` corrects the augmentation
  (`exists_rowFiniteTwistedDifferential_eq_and_linearCombination_add_eq_circleCos`).
* **The fibration theorem.** Under the same conditions on `θ`, `S`, `Γ` and `ind`, for every map
  `p : Z → S¹` the Morse fibration comparison
  `C_*(F'_0) ⊗ ⟨Crit cos⟩ → C_*(Z')`, from the DG Morse complex with coefficients in the chains on
  the fibre of the Moore-path replacement of `p` to the chains on its total space, is a
  quasi-isomorphism
  (`exists_coefficientDifferential_eq_and_morseFibrationComparison_add_eq_circleCos`).
  So the DG Morse homology `H_*(S¹; C_*(F'))` is the homology of `Z' ≃ Z`. Informally, for the
  double cover `z ↦ z²` the fibre `F'` is homotopy equivalent to the two points over `0`, which the
  loop once around the circle exchanges, so one expects the DG Morse homology to be that of the
  circle; this corollary (the fibre identification, systems `S` and `Γ` satisfying the hypotheses,
  and the homology computation) is not formalized here. As in Brown's
  theorem (`TauCeti.BrownModel.exists_coefficientDifferential_eq_and_fibrationComparison_add_eq`),
  the base is given a CW structure.

The two lemmas named without namespace above are in the namespace
`TauCeti.IsAdaptedPseudoGradient`.

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `exists_rowFiniteTwistedDifferential_eq_and_linearCombination_add_eq_circleCos`: the
  Barraud–Cornea cocycle of the circle with its evaluated Latour cells satisfies the hypothesis of
  `TauCeti.IsAdaptedPseudoGradient.morseBrownModel`.
* `exists_coefficientDifferential_eq_and_morseFibrationComparison_add_eq_circleCos`: the fibration
  theorem for the height function of the circle.

## References

* E. H. Brown, *Twisted tensor products, I*, Ann. of Math. (2) 69 (1959), 223–246.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapter 7 (Theorem 7.2.1).
-/

public section

open Set Finsupp Topology Topology.RelCWComplex
open scoped Manifold Real

namespace TauCeti

local instance morseDGCircleFibrationTwoPiPos : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩

namespace IsAdaptedPseudoGradient

variable {X : (x : AddCircle (2 * π)) → TangentSpace 𝓘(ℝ) x}
  (hX : IsAdaptedPseudoGradient circleCos X) {ι : Type*} [Countable ι] {c : ι → ℝ}
  {θ : C(AddCircle (2 * π), AddCircle (2 * π))}
  {R : Type} [CommRing R] {ind : criticalPoints 𝓘(ℝ) circleCos → ℤ}
  (hdense : ∀ x y : criticalPoints 𝓘(ℝ) circleCos,
    Ioo (circleCos y) (circleCos x) ⊆ closure (range c))
  (hθ : ∀ x : criticalPoints 𝓘(ℝ) circleCos, θ x = 0)
  (hc : ∀ i (x : criticalPoints 𝓘(ℝ) circleCos), c i ≠ circleCos x)
  {S : TwistingChainSystem ind (hX.morseBrokenTrajectorySpaceComp hc) R}
  (K : Type*) (Γ : CellChainSystem (hX.morseLatourCellComp hc) S)
  (hθ' : θ.HomotopicRel (ContinuousMap.id _) {0}) {r : R}
  (hS₁ : NormalizedCubicalChain.zeroEquiv _ R (S.chain circleCosMaxCrit circleCosMinCrit 0)
    (hX.circleCosTrajectory c 1) = r)
  (hS₂ : NormalizedCubicalChain.zeroEquiv _ R (S.chain circleCosMaxCrit circleCosMinCrit 0)
    (hX.circleCosTrajectory c (-1)) = -r)
  (hind : ind circleCosMinCrit < ind circleCosMaxCrit) (hr : IsUnit r)
  (hΓ : IsUnit (NormalizedCubicalChain.augment _ R (Γ.chain circleCosMinCrit 0)))

include hind hΓ in
/-- The augmentation of the evaluated Latour cell of the maximum vanishes: it is a chain of
dimension `ind max > ind min`, and `ind min = 0` unless the ring is trivial. -/
private theorem cubicalChainModuleAugmentation_evaluatedChain_circleCosMaxCrit :
    cubicalChainModuleAugmentation (MoorePathFrom (AddCircle (2 * π)) 0) K R
        (Γ.evaluatedChain (hX.morseCellEvaluation
          (hX.isMorseSmale_of_finrank_eq_one isMorse_circleCos (Module.finrank_self ℝ))
          isMorse_circleCos hc hdense hθ) K circleCosMaxCrit) = 0 := by
  have hmem (x : criticalPoints 𝓘(ℝ) circleCos) :=
    (mem_trivialGrading_iff R R).1 (cubicalChainModuleAugmentation_mem (Γ.evaluatedChain_mem
      (e := hX.morseCellEvaluation
        (hX.isMorseSmale_of_finrank_eq_one isMorse_circleCos (Module.finrank_self ℝ))
        isMorse_circleCos hc hdense hθ) (K := K) x))
  rcases hmem circleCosMaxCrit with hmax | hmax
  · -- If `ind max = 0`, then `ind min < 0`, the augmentation at the minimum vanishes, and the ring
    -- is trivial since it is a unit.
    have hmin := (hmem circleCosMinCrit).resolve_left (by omega)
    rw [CellChainSystem.cubicalChainModuleAugmentation_evaluatedChain] at hmin
    rw [hmin, isUnit_zero_iff] at hΓ
    have : Subsingleton R := subsingleton_of_zero_eq_one hΓ
    exact Subsingleton.elim _ _
  · exact hmax

include hind hΓ in
/-- The augmentation of the image of `v` in the chains on the based path space only sees the
coefficient of `v` at the minimum, since the evaluated cell of the maximum has augmentation zero. -/
private theorem bimoduleOf_symm_linearCombination_circleCos
    (v : criticalPoints 𝓘(ℝ) circleCos →₀ loopChainAlgebra (AddCircle (2 * π)) 0 R) :
    (Bimodule.of (loopChainAugmentation (AddCircle (2 * π)) 0 R).toGradedAlgHom.toAlgHom).symm
        (Finsupp.linearCombination (loopChainAlgebra (AddCircle (2 * π)) 0 R)
          (pathFromChainAugmentationHom (AddCircle (2 * π)) 0 K R ∘
            Γ.evaluatedChain (hX.morseCellEvaluation
              (hX.isMorseSmale_of_finrank_eq_one isMorse_circleCos (Module.finrank_self ℝ))
              isMorse_circleCos hc hdense hθ) K) v) =
      loopChainAugmentation _ 0 R (v circleCosMinCrit) *
        NormalizedCubicalChain.augment _ R (Γ.chain circleCosMinCrit 0) := by
  classical
  rw [← Finsupp.apply_linearCombination, bimoduleOf_symm_pathFromChainAugmentationHom,
    Finsupp.linearCombination_apply, Finsupp.sum_fintype _ _ (by simp), map_sum,
    Finset.sum_eq_single circleCosMinCrit (fun x _ hx ↦ ?_) (by simp)]
  · rw [cubicalChainModuleAugmentation_smul,
      CellChainSystem.cubicalChainModuleAugmentation_evaluatedChain, loopChainAugmentation_def]
  · rw [(eq_circleCosMaxCrit_or_eq_circleCosMinCrit x).resolve_right hx,
      cubicalChainModuleAugmentation_smul,
      hX.cubicalChainModuleAugmentation_evaluatedChain_circleCosMaxCrit hdense hθ hc K Γ hind hΓ,
      mul_zero]

include hθ' hS₁ hS₂ hind hr hΓ in
/-- **The path-loop hypothesis of the Morse Brown model holds for the circle.** Let `θ` be
homotopic to the identity relative to `0` and send the critical points of the cosine to `0`, let `S`
give the two trajectories from the maximum to the minimum opposite unit coefficients, let
`ind min < ind max`, and let the chain of the Latour cell of the minimum have unit augmentation.
Then the augmentation `u ↦ ε(g(u))` of the evaluated Latour cells is a quasi-isomorphism from the
DG Morse complex with coefficients in the chains `C_*(Ω₀ S¹)` onto the ground ring: every relative
cycle `(u, w)` is a relative boundary. This is the hypothesis of
`TauCeti.IsAdaptedPseudoGradient.morseBrownModel`. -/
theorem exists_rowFiniteTwistedDifferential_eq_and_linearCombination_add_eq_circleCos
    (u : criticalPoints 𝓘(ℝ) circleCos →₀ loopChainAlgebra (AddCircle (2 * π)) 0 R)
    (w : Bimodule (loopChainAugmentation (AddCircle (2 * π)) 0 R).toGradedAlgHom.toAlgHom)
    (hu : rowFiniteTwistedDifferential (R := R) (A := loopChainAlgebra (AddCircle (2 * π)) 0 R)
      (𝒜 := cubicalChainGrading (MooreLoopSpace (AddCircle (2 * π)) 0) R)
      (d := cubicalChainDifferential (MooreLoopSpace (AddCircle (2 * π)) 0) R)
      (hX.barraudCorneaCocycle isMorse_circleCos hdense hθ hc S).toRowFinite.m u = 0)
    (hw : Finsupp.linearCombination (loopChainAlgebra (AddCircle (2 * π)) 0 R)
        (pathFromChainAugmentationHom (AddCircle (2 * π)) 0 K R ∘
          Γ.evaluatedChain (hX.morseCellEvaluation
            (hX.isMorseSmale_of_finrank_eq_one isMorse_circleCos (Module.finrank_self ℝ))
            isMorse_circleCos hc hdense hθ) K) u =
      (loopChainAugmentation (AddCircle (2 * π)) 0 R).bimoduleDifferential w) :
    ∃ u' w', rowFiniteTwistedDifferential (R := R) (A := loopChainAlgebra (AddCircle (2 * π)) 0 R)
        (𝒜 := cubicalChainGrading (MooreLoopSpace (AddCircle (2 * π)) 0) R)
        (d := cubicalChainDifferential (MooreLoopSpace (AddCircle (2 * π)) 0) R)
        (hX.barraudCorneaCocycle isMorse_circleCos hdense hθ hc S).toRowFinite.m u' = u ∧
      Finsupp.linearCombination (loopChainAlgebra (AddCircle (2 * π)) 0 R)
          (pathFromChainAugmentationHom (AddCircle (2 * π)) 0 K R ∘
            Γ.evaluatedChain (hX.morseCellEvaluation
              (hX.isMorseSmale_of_finrank_eq_one isMorse_circleCos (Module.finrank_self ℝ))
              isMorse_circleCos hc hdense hθ) K) u' +
        (loopChainAugmentation (AddCircle (2 * π)) 0 R).bimoduleDifferential w' = w := by
  set A := loopChainAlgebra (AddCircle (2 * π)) 0 R
  set m := hX.barraudCorneaCocycle isMorse_circleCos hdense hθ hc S
  set e := Γ.evaluatedChain (hX.morseCellEvaluation
    (hX.isMorseSmale_of_finrank_eq_one isMorse_circleCos (Module.finrank_self ℝ))
    isMorse_circleCos hc hdense hθ) K
  set D := rowFiniteTwistedDifferential (R := R) (A := A)
    (𝒜 := cubicalChainGrading (MooreLoopSpace (AddCircle (2 * π)) 0) R)
    (d := cubicalChainDifferential (MooreLoopSpace (AddCircle (2 * π)) 0) R) m.toRowFinite.m
  set f :=
    (Finsupp.linearCombination A (pathFromChainAugmentationHom _ 0 K R ∘ e)).restrictScalars R
  set εe :=
    (Bimodule.of (loopChainAugmentation (AddCircle (2 * π)) 0 R).toGradedAlgHom.toAlgHom).symm
  set a := NormalizedCubicalChain.augment _ R (Γ.chain circleCosMinCrit 0)
  have hd := (loopChainAugmentation (AddCircle (2 * π)) 0 R).bimoduleDifferential_eq_zero rfl
  -- On functions, `D` is the twisted differential of the circle.
  have hcoe (g : criticalPoints 𝓘(ℝ) circleCos →₀ A) : linearEquivFunOnFinite R A _ g = ⇑g :=
    funext (linearEquivFunOnFinite_apply R A _ g)
  have hD v := linearEquivFunOnFinite_rowFiniteTwistedDifferential (R := R) (A := A)
    (𝒜 := cubicalChainGrading (MooreLoopSpace (AddCircle (2 * π)) 0) R)
    (d := cubicalChainDifferential (MooreLoopSpace (AddCircle (2 * π)) 0) R) m.toRowFinite.m v
  simp only [TwistingCocycle.toRowFinite_m, hcoe] at hD
  -- The augmentation of the image of `v` only sees its coefficient at the minimum.
  have hεf (v : criticalPoints 𝓘(ℝ) circleCos →₀ A) :
      εe (f v) = loopChainAugmentation _ 0 R (v circleCosMinCrit) * a :=
    hX.bimoduleOf_symm_linearCombination_circleCos hdense hθ hc K Γ hind hΓ v
  have hs : D (Finsupp.single circleCosMinCrit 1) = 0 := DFunLike.coe_injective <| by
    rw [hD, Finsupp.single_eq_pi_single,
      hX.twistedDifferential_single_circleCosMinCrit_one hdense hθ hc S hind, Finsupp.coe_zero]
  refine exists_differential_eq_and_add_eq_of_augmentation (dM := D)
    (dN := (loopChainAugmentation (AddCircle (2 * π)) 0 R).bimoduleDifferential) (f := f)
    (εM := εe.toLinearMap ∘ₗ f) (εN := εe.toLinearMap) (fun v ↦ ?_) (fun _ ↦ rfl)
    (fun _ ↦ by simp [hd])
    (s := (↑hΓ.unit⁻¹ : R) • Finsupp.single circleCosMinCrit 1) (by rw [map_smul, hs, smul_zero])
    ?_ (fun {v} hv hεv ↦ ?_) (fun {v} _ hεv ↦ ⟨0, ?_⟩) hu hw
  · -- `f` sends twisted boundaries to zero, since their augmentation vanishes at the minimum.
    rw [hd, LinearMap.zero_apply]
    refine εe.injective ?_
    rw [hεf, map_zero, congrFun (hD v) circleCosMinCrit,
      hX.loopChainAugmentation_twistedDifferential_circleCos hdense hθ hc S hS₁ hS₂, zero_mul]
  · rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, map_smul, map_smul, hεf,
      Finsupp.single_eq_same, map_one, one_mul, smul_eq_mul, IsUnit.val_inv_mul]
  · -- A cycle whose augmentation vanishes at the minimum is a boundary.
    rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, hεf, hΓ.mul_left_eq_zero] at hεv
    obtain ⟨v', hv'⟩ := hX.exists_twistedDifferential_eq_circleCos_of_homotopicRel hdense hθ hc S
      hθ' hS₁ hS₂ hind hr (by rw [← hD, hv, Finsupp.coe_zero]) hεv
    refine ⟨(Finsupp.linearEquivFunOnFinite R A _).symm v', DFunLike.coe_injective ?_⟩
    rw [hD, linearEquivFunOnFinite_symm_apply, hv']
  · rw [hd, LinearMap.zero_apply]
    exact (εe.injective (by rw [← LinearEquiv.coe_toLinearMap, hεv, map_zero])).symm

include hθ' hS₁ hS₂ hind hr hΓ in
/-- **The fibration theorem for the height function of the circle** (Barraud, Damian, Humilière
and Oancea, Theorem 7.2.1, for `B = S¹`). Let `θ` be homotopic to the identity relative to `0` and
send the critical points of the cosine to `0`, let `S` give the two trajectories from the maximum
to the minimum opposite unit coefficients, let `ind min < ind max`, and let the chain of the Latour
cell of the minimum have unit augmentation. Then for every map `p : Z → S¹` and every CW structure
on the circle, the Morse fibration comparison `C_*(F'_0) ⊗ ⟨Crit cos⟩ → C_*(Z')` is a
quasi-isomorphism: every relative cycle `(u, w)`, with `D u = 0` and `Ψ u = ∂ w`, is a relative
boundary `(D u', Ψ u' + ∂ w')`. So the DG Morse homology of the circle with coefficients in the
chains on the fibre of the Moore-path replacement of `p` is the homology of its total space
`Z' ≃ Z`. -/
theorem exists_coefficientDifferential_eq_and_morseFibrationComparison_add_eq_circleCos
    {W : Set (AddCircle (2 * π))} [CWComplex W] (hW : W = univ)
    (τ : ∀ (n : ℕ) (j : cell W n), MoorePathBetween (AddCircle (2 * π)) 0 (map n j 0))
    {Z : Type} [TopologicalSpace Z] {p : C(Z, AddCircle (2 * π))}
    (u : criticalPoints 𝓘(ℝ) circleCos →₀
      cubicalChainModule (MooreReplacement.Fiber p 0) (MooreLoopSpace (AddCircle (2 * π)) 0) R)
    (w : cubicalChainModule (MooreReplacement p) K R)
    (hu : RowFiniteTwistingCocycle.coefficientDifferential
      (hX.barraudCorneaCocycle isMorse_circleCos hdense hθ hc S).toRowFinite
      (cubicalChainModule_isDGRightModule (MooreReplacement.Fiber p 0)
        (MooreLoopSpace (AddCircle (2 * π)) 0) R) u = 0)
    (hw : hX.morseFibrationComparison
        (hX.isMorseSmale_of_finrank_eq_one isMorse_circleCos (Module.finrank_self ℝ))
        isMorse_circleCos hc hdense hθ K Γ p u =
      cubicalChainModuleDifferential (MooreReplacement p) K R w) :
    ∃ u' w', RowFiniteTwistingCocycle.coefficientDifferential
        (hX.barraudCorneaCocycle isMorse_circleCos hdense hθ hc S).toRowFinite
        (cubicalChainModule_isDGRightModule (MooreReplacement.Fiber p 0)
          (MooreLoopSpace (AddCircle (2 * π)) 0) R) u' = u ∧
      hX.morseFibrationComparison
          (hX.isMorseSmale_of_finrank_eq_one isMorse_circleCos (Module.finrank_self ℝ))
          isMorse_circleCos hc hdense hθ K Γ p u' +
        cubicalChainModuleDifferential (MooreReplacement p) K R w' = w :=
  hX.exists_coefficientDifferential_eq_and_morseFibrationComparison_add_eq _ isMorse_circleCos hc
    hdense hθ K Γ
    (hX.exists_rowFiniteTwistedDifferential_eq_and_linearCombination_add_eq_circleCos hdense hθ hc
      K Γ hθ' hS₁ hS₂ hind hr hΓ)
    τ (hW ▸ subset_univ _) (hW ▸ subset_univ _) u w hu hw

end IsAdaptedPseudoGradient

end TauCeti
