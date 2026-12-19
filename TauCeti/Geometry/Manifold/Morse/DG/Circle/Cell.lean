/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.DG.Circle.Signed
public import TauCeti.Geometry.Manifold.Morse.DG.Circle.SpectralSequence
public import TauCeti.Geometry.Manifold.Morse.Stable.LatourCell.Slide.Chain

/-!
# The cell chain system of the height function on the circle

Let `X` be a pseudo-gradient adapted to the height function `circleCos` of the circle
`S¹ = ℝ ⧸ 2πℤ`, with its maximum at `0`, of index `1`, and its minimum at `π`, of index `0`. The
fibration theorem for the circle
(`exists_coefficientDifferential_eq_and_morseFibrationComparison_add_eq_circleCos`, in the
namespace `TauCeti.IsAdaptedPseudoGradient`) and the comparison of its index spectral sequence with
the Serre spectral sequence take a cell chain system over a twisting chain system `S` on the Latour
cells (`TauCeti.CellChainSystem`) as a hypothesis, asking that the chain of the Latour cell of the
minimum have unit augmentation. This file constructs one
(`TauCeti.IsAdaptedPseudoGradient.circleCosCellChainSystem`), and so proves the fibration theorem
for the circle with no hypothesis on chains.

No trajectory of the cosine breaks, since it has no critical value strictly between two others
(`TauCeti.IsAdaptedPseudoGradient.morseBrokenTrajectorySpaceBoundary_circleCos_eq_empty`). The
minimum `q` has index `0`, and the chain of its Latour cell is the point chain of the trivial
half-trajectory at `q` (`TauCeti.IsAdaptedPseudoGradient.morseLatourCellBase`), of augmentation
`1`. The equation of a cell chain system asks for a `1`-chain of the Latour cell of the maximum `p`
whose boundary is the push-forward of the `0`-chain `s` of `S` on the two-point trajectory space
`L(p, q)` along `w ↦ κ (w, (q, (q)ᵢ))`. Sliding along the trajectories
(`TauCeti.IsAdaptedPseudoGradient.morseLatourCellSlide`) is a homotopy from the constant map at the
trivial half-trajectory at `p` to that map, and by the prism identity in degree `0` its prism
applied to `s` has boundary the push-forward of `s` minus `ε(s)` times the point chain of the
trivial half-trajectory at `p`. So it is the chain of `p` exactly when `s` has augmentation zero,
and this is necessary: the boundary of a `1`-chain has augmentation zero. These are the chains of
the cell chain system of the slides to the minimum
(`TauCeti.IsAdaptedPseudoGradient.slideCellChainSystem`), as for the sphere. The integral
representing chain systems give the two trajectories opposite signs `r` and `-r`
(`TauCeti.IsAdaptedPseudoGradient.exists_zeroEquiv_chain_circleCos_eq`), so that `ε(s) = 0`
(`TauCeti.IsAdaptedPseudoGradient.augment_chain_circleCos_eq_zero`).

Unlike the cell chain system of the sphere `Sⁿ`, `n ≥ 2`
(`TauCeti.IsAdaptedPseudoGradient.sphereHeightCellChainSystem`), this one needs a condition on `S`:
on `Sⁿ` the chain `s` has positive dimension, and the constant map kills it whatever its
coefficients.

## Main definitions

* `TauCeti.IsAdaptedPseudoGradient.circleCosCellChainSystem`: a cell chain system over every
  twisting chain system of the cosine whose `0`-chain from the maximum to the minimum has
  augmentation zero.

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `augment_circleCosCellChainSystem_chain`, `isUnit_augment_circleCosCellChainSystem_chain`: the
  chain of the Latour cell of the minimum has augmentation `1`, a unit.
* `exists_coefficientDifferential_eq_and_morseFibrationComparison_add_eq_circleCosCellChainSystem`
  and `isIso_serreSpectralSequenceMap_morseBrownModel_circleCosCellChainSystem`: the fibration
  theorem and the comparison of spectral sequences with this cell chain system, with no hypothesis
  on the cell chains.
* `exists_twistingChainSystem_forall_exists_coefficientDifferential_eq_circleCos`: the fibration
  theorem for the circle, with a twisting and a cell chain system on the trajectory spaces and the
  Latour cells and no hypothesis on chains, over every commutative ring.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapter 7 (the Latour cells and
  the fibration theorem, Theorem 7.2.1).
-/

public section

noncomputable section

open CategoryTheory Set Topology Topology.RelCWComplex
open scoped Manifold Real

namespace TauCeti

local instance morseDGCircleCellTwoPiPos : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩

local instance morseDGCircleCellTwoPiNeZero : NeZero (2 * π) := ⟨Real.two_pi_pos.ne'⟩

namespace IsAdaptedPseudoGradient

variable {X : (x : AddCircle (2 * π)) → TangentSpace 𝓘(ℝ) x}
  (hX : IsAdaptedPseudoGradient circleCos X) {ι : Type*} {c : ι → ℝ}

/-! ### The cell chain system -/

section Cell

variable (hc : ∀ i (x : criticalPoints 𝓘(ℝ) circleCos), c i ≠ circleCos x)
  (hdense : ∀ x y : criticalPoints 𝓘(ℝ) circleCos,
    Ioo (circleCos y) (circleCos x) ⊆ closure (range c))
  {R : Type*} [CommRing R]
  (S : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ) circleCos ↦
    (manifoldMorseIndex 𝓘(ℝ) circleCos x : ℤ)) (hX.morseBrokenTrajectorySpaceComp hc) R)

/-- **The cell chain system of the height function on the circle.** Let `S` be a twisting chain
system on the trajectory spaces of a pseudo-gradient adapted to the cosine, graded by the Morse
index, whose `0`-chain on the two-point trajectory space from the maximum to the minimum has
augmentation zero. The chain of the Latour cell of the minimum `q` is the point chain of the
trivial half-trajectory at `q`, and the chain of the Latour cell of the maximum is the prism of the
slide along the trajectories applied to that `0`-chain
(`TauCeti.IsAdaptedPseudoGradient.slideCellChainSystem`). -/
def circleCosCellChainSystem
    (hS : NormalizedCubicalChain.augment _ R (S.chain circleCosMaxCrit circleCosMinCrit 0) = 0) :
    CellChainSystem (hX.morseLatourCellComp hc) S :=
  hX.slideCellChainSystem hc isMorse_circleCos hdense
    (fun x ↦ hX.morseBrokenTrajectorySpaceBoundary_circleCos_eq_empty x circleCosMinCrit) 0
    (by simp) (fun _ hx ↦ apply_eq_of_ne_circleCosMinCrit
      (f := fun x ↦ manifoldMorseIndex 𝓘(ℝ) circleCos x) (by simp) hx) S fun x hx ↦ by
      obtain rfl := (eq_circleCosMaxCrit_or_eq_circleCosMinCrit x).resolve_right hx
      -- By the prism identity in degree `0`, the boundary of the prism is the push-forward along
      -- the composite minus the augmentation times a point, which vanishes.
      rw [NormalizedCubicalChain.boundary_prism_zero, NormalizedCubicalChain.map_const_zero, hS,
        zero_smul, sub_zero]

/-- The chain of the Latour cell of the minimum is the point chain of the trivial half-trajectory
at the minimum. -/
@[simp]
theorem circleCosCellChainSystem_chain_circleCosMinCrit
    (hS : NormalizedCubicalChain.augment _ R (S.chain circleCosMaxCrit circleCosMinCrit 0) = 0) :
    (hX.circleCosCellChainSystem hc hdense S hS).chain circleCosMinCrit =
      cubicalChainPoint _ R (hX.morseLatourCellBase c circleCosMinCrit) :=
  hX.slideCellChainSystem_chain_self ..

/-- The chain of the Latour cell of the maximum is the prism of the slide along the trajectories
to the minimum applied to the `0`-chain of `S` from the maximum to the minimum. -/
theorem circleCosCellChainSystem_chain_circleCosMaxCrit
    (hS : NormalizedCubicalChain.augment _ R (S.chain circleCosMaxCrit circleCosMinCrit 0) = 0) :
    (hX.circleCosCellChainSystem hc hdense S hS).chain circleCosMaxCrit =
      cubicalChainLof _ R 1 (NormalizedCubicalChain.prism R
        (hX.morseLatourCellSlide hc isMorse_circleCos (hdense circleCosMaxCrit circleCosMinCrit)
          (hX.morseBrokenTrajectorySpaceBoundary_circleCos_eq_empty circleCosMaxCrit
            circleCosMinCrit)) 0
        (S.chain circleCosMaxCrit circleCosMinCrit 0)) :=
  hX.slideCellChainSystem_chain_of_ne (hxq := circleCosMaxCrit_ne_circleCosMinCrit) ..

/-- **The chain of the Latour cell of the minimum has augmentation `1`**: it is the point chain of
the trivial half-trajectory at the minimum. This is the hypothesis on the cell chain system of the
fibration theorem for the circle. -/
theorem augment_circleCosCellChainSystem_chain
    (hS : NormalizedCubicalChain.augment _ R (S.chain circleCosMaxCrit circleCosMinCrit 0) = 0) :
    NormalizedCubicalChain.augment _ R
      ((hX.circleCosCellChainSystem hc hdense S hS).chain circleCosMinCrit 0) = 1 :=
  hX.augment_slideCellChainSystem_chain ..

/-- The augmentation of the chain of the Latour cell of the minimum is a unit. -/
theorem isUnit_augment_circleCosCellChainSystem_chain
    (hS : NormalizedCubicalChain.augment _ R (S.chain circleCosMaxCrit circleCosMinCrit 0) = 0) :
    IsUnit (NormalizedCubicalChain.augment _ R
      ((hX.circleCosCellChainSystem hc hdense S hS).chain circleCosMinCrit 0)) := by
  rw [augment_circleCosCellChainSystem_chain]
  exact isUnit_one

end Cell

/-! ### The fibration theorem with no hypothesis on chains -/

section Fibration

variable [Countable ι] {θ : C(AddCircle (2 * π), AddCircle (2 * π))} {R : Type} [CommRing R]
  (hdense : ∀ x y : criticalPoints 𝓘(ℝ) circleCos,
    Ioo (circleCos y) (circleCos x) ⊆ closure (range c))
  (hθ : ∀ x : criticalPoints 𝓘(ℝ) circleCos, θ x = 0)
  (hc : ∀ i (x : criticalPoints 𝓘(ℝ) circleCos), c i ≠ circleCos x)
  (S : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ) circleCos ↦
    (manifoldMorseIndex 𝓘(ℝ) circleCos x : ℤ)) (hX.morseBrokenTrajectorySpaceComp hc) R)
  (K : Type*) (hθ' : θ.HomotopicRel (ContinuousMap.id _) {0}) {r : R}
  (hS₁ : NormalizedCubicalChain.zeroEquiv _ R (S.chain circleCosMaxCrit circleCosMinCrit 0)
    (hX.circleCosTrajectory c 1) = r)
  (hS₂ : NormalizedCubicalChain.zeroEquiv _ R (S.chain circleCosMaxCrit circleCosMinCrit 0)
    (hX.circleCosTrajectory c (-1)) = -r)
  (hr : IsUnit r)

include hθ' hr in
/-- **The fibration theorem for the height function of the circle, with its cell chain system**
(Barraud, Damian, Humilière and Oancea, Theorem 7.2.1, for `B = S¹`). Let `θ` be homotopic to the
identity relative to `0` and send the critical points of the cosine to `0`, and let `S` give the two
trajectories from the maximum to the minimum opposite unit coefficients `r` and `-r`. Then with the
cell chain system `TauCeti.IsAdaptedPseudoGradient.circleCosCellChainSystem` over `S`, for every
map `p : Z → S¹` and every CW structure on the circle, the Morse fibration comparison
`C_*(F'_0) ⊗ ⟨Crit cos⟩ → C_*(Z')` is a quasi-isomorphism: every relative cycle `(u, w)`, with
`D u = 0` and `Ψ u = ∂ w`, is a relative boundary `(D u', Ψ u' + ∂ w')`. -/
theorem
  exists_coefficientDifferential_eq_and_morseFibrationComparison_add_eq_circleCosCellChainSystem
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
        isMorse_circleCos hc hdense hθ K
        (hX.circleCosCellChainSystem hc hdense S (hX.augment_chain_circleCos_eq_zero hdense hc S
          hS₁ hS₂)) p u =
      cubicalChainModuleDifferential (MooreReplacement p) K R w) :
    ∃ u' w', RowFiniteTwistingCocycle.coefficientDifferential
        (hX.barraudCorneaCocycle isMorse_circleCos hdense hθ hc S).toRowFinite
        (cubicalChainModule_isDGRightModule (MooreReplacement.Fiber p 0)
          (MooreLoopSpace (AddCircle (2 * π)) 0) R) u' = u ∧
      hX.morseFibrationComparison
          (hX.isMorseSmale_of_finrank_eq_one isMorse_circleCos (Module.finrank_self ℝ))
          isMorse_circleCos hc hdense hθ K
          (hX.circleCosCellChainSystem hc hdense S (hX.augment_chain_circleCos_eq_zero hdense hc S
            hS₁ hS₂)) p u' +
        cubicalChainModuleDifferential (MooreReplacement p) K R w' = w :=
  hX.exists_coefficientDifferential_eq_and_morseFibrationComparison_add_eq_circleCos hdense hθ hc K
    _ hθ' hS₁ hS₂ (by simp) hr
    (hX.isUnit_augment_circleCosCellChainSystem_chain hc hdense S _) hW τ u w hu hw

include hθ' hr in
/-- **The index spectral sequence of the DG Morse complex of the circle is the Serre spectral
sequence, with its cell chain system** (Barraud, Damian, Humilière and Oancea, Theorem 7.2.1, the
comparison of spectral sequences, for `B = S¹`). Let `θ` be homotopic to the identity relative to
`0` and send the critical points of the cosine to `0`, and let `S` give the two trajectories from
the maximum to the minimum opposite unit coefficients. Give the circle its two-cell decomposition,
with Moore paths `τ` from `0` to the centres of its cells. Then with the cell chain system
`TauCeti.IsAdaptedPseudoGradient.circleCosCellChainSystem` over `S`, for every map `p : Z → S¹` the
fibration comparison induces an isomorphism from the index spectral sequence of the DG Morse
complex with coefficients in the chains on the fibre `F'_0` of the Moore-path replacement of `p` to
the Serre spectral sequence on cubical chains of `Z' → S¹`, on every page from the first one on. -/
theorem isIso_serreSpectralSequenceMap_morseBrownModel_circleCosCellChainSystem
    (τ : letI := addCircleCWComplex (2 * π)
      ∀ (n : ℕ) (j : cell (univ : Set (AddCircle (2 * π))) n),
        MoorePathBetween (AddCircle (2 * π)) 0 (map n j 0))
    {Z : Type} [TopologicalSpace Z] (p : C(Z, AddCircle (2 * π))) :
    letI := addCircleCWComplex (2 * π)
    IsIso ((hX.morseBrownModel
        (hX.isMorseSmale_of_finrank_eq_one isMorse_circleCos (Module.finrank_self ℝ))
        isMorse_circleCos hc hdense hθ K
        (hX.circleCosCellChainSystem hc hdense S (hX.augment_chain_circleCos_eq_zero hdense hc S
          hS₁ hS₂))
        (exists_rowFiniteTwistedDifferential_eq_and_linearCombination_add_eq_circleCos hX hdense
          hθ hc K _ hθ' hS₁ hS₂ (by simp) hr
          (hX.isUnit_augment_circleCosCellChainSystem_chain hc hdense S
            _))).serreSpectralSequenceMap p
      (hX.morseBrownModel_comparison_mem_pathFromChainSkeleton _ _ hc hdense hθ K _ _ (n := 1)
        circleCos_circleCosMinCrit_le (by simp)
        (fun _ ↦ apply_eq_of_ne_circleCosMinCrit
          (f := fun x ↦ (manifoldMorseIndex 𝓘(ℝ) circleCos x : ℤ)) (by simp))
        (zero_mem_skeletonLT_addCircleCWComplex_one (2 * π))
        (skeletonLT_addCircleCWComplex_two (2 * π)))
      (fun _ _ ↦ hX.morseBrownModel_cocycle_m_eq_zero
        (ind := fun x ↦ (manifoldMorseIndex 𝓘(ℝ) circleCos x : ℤ)) _ _ hc hdense hθ K _ _)) :=
  hX.isIso_serreSpectralSequenceMap_morseBrownModel_circleCos hdense hθ hc K _ hθ' hS₁ hS₂
    (by simp) (by simp) hr (hX.isUnit_augment_circleCosCellChainSystem_chain hc hdense S _) τ p

end Fibration

section Existence

variable [Countable ι] {θ : C(AddCircle (2 * π), AddCircle (2 * π))}
  (hdense : ∀ x y : criticalPoints 𝓘(ℝ) circleCos,
    Ioo (circleCos y) (circleCos x) ⊆ closure (range c))
  (hθ : ∀ x : criticalPoints 𝓘(ℝ) circleCos, θ x = 0)
  (hc : ∀ i (x : criticalPoints 𝓘(ℝ) circleCos), c i ≠ circleCos x)
  (K : Type*) (hθ' : θ.HomotopicRel (ContinuousMap.id _) {0})

include hθ' in
/-- **The fibration theorem for the height function of the circle, with no hypothesis on chains**
(Barraud, Damian, Humilière and Oancea, Theorem 7.2.1, for `B = S¹`). Let `θ` be a map homotopic
to the identity relative to `0` sending the maximum and the minimum of the cosine to `0`, such as
the collapse of the upper half-circle `TauCeti.circleCosArcCollapse`, and let `R` be any
commutative ring, `ℤ` included. Then some twisting chain system `S` on the trajectory spaces and
some cell chain system `Γ` over it on the Latour cells make the Morse fibration comparison
`C_*(F'_0) ⊗ ⟨Crit cos⟩ → C_*(Z')` a quasi-isomorphism for every map `p : Z → S¹` and every CW
structure on the circle: every relative cycle `(u, w)`, with `D u = 0` and `Ψ u = ∂ w`, is a
relative boundary `(D u', Ψ u' + ∂ w')`. -/
theorem exists_twistingChainSystem_forall_exists_coefficientDifferential_eq_circleCos
    (R : Type) [CommRing R] :
    ∃ (S : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ) circleCos ↦
        (manifoldMorseIndex 𝓘(ℝ) circleCos x : ℤ)) (hX.morseBrokenTrajectorySpaceComp hc) R)
      (Γ : CellChainSystem (hX.morseLatourCellComp hc) S),
      ∀ {W : Set (AddCircle (2 * π))} [CWComplex W], W = univ →
      ∀ (_ : ∀ (n : ℕ) (j : cell W n), MoorePathBetween (AddCircle (2 * π)) 0 (map n j 0))
        {Z : Type} [TopologicalSpace Z] {p : C(Z, AddCircle (2 * π))}
        (u : criticalPoints 𝓘(ℝ) circleCos →₀
          cubicalChainModule (MooreReplacement.Fiber p 0) (MooreLoopSpace (AddCircle (2 * π)) 0)
            R)
        (w : cubicalChainModule (MooreReplacement p) K R),
        RowFiniteTwistingCocycle.coefficientDifferential
            (hX.barraudCorneaCocycle isMorse_circleCos hdense hθ hc S).toRowFinite
            (cubicalChainModule_isDGRightModule (MooreReplacement.Fiber p 0)
              (MooreLoopSpace (AddCircle (2 * π)) 0) R) u = 0 →
        hX.morseFibrationComparison
            (hX.isMorseSmale_of_finrank_eq_one isMorse_circleCos (Module.finrank_self ℝ))
            isMorse_circleCos hc hdense hθ K Γ p u =
          cubicalChainModuleDifferential (MooreReplacement p) K R w →
        ∃ u' w', RowFiniteTwistingCocycle.coefficientDifferential
            (hX.barraudCorneaCocycle isMorse_circleCos hdense hθ hc S).toRowFinite
            (cubicalChainModule_isDGRightModule (MooreReplacement.Fiber p 0)
              (MooreLoopSpace (AddCircle (2 * π)) 0) R) u' = u ∧
          hX.morseFibrationComparison
              (hX.isMorseSmale_of_finrank_eq_one isMorse_circleCos (Module.finrank_self ℝ))
              isMorse_circleCos hc hdense hθ K Γ p u' +
            cubicalChainModuleDifferential (MooreReplacement p) K R w' = w := by
  obtain ⟨𝔬⟩ := hX.nonempty_morseOrientation
  obtain ⟨S, hS⟩ := hX.exists_twistingChainSystem_circleCos hdense hc (R := R) 𝔬
  obtain ⟨r, hr₁, hr₂⟩ := hX.exists_zeroEquiv_chain_circleCos_eq hdense hc 𝔬 S hS
  refine ⟨S, hX.circleCosCellChainSystem hc hdense S
    (hX.augment_chain_circleCos_eq_zero hdense hc S hr₁ hr₂), fun hW τ ↦ ?_⟩
  intro Z _ p u w hu hw
  exact
    exists_coefficientDifferential_eq_and_morseFibrationComparison_add_eq_circleCosCellChainSystem
    hX hdense hθ hc S K hθ' hr₁ hr₂ (r.isUnit.map (Int.castRingHom R)) hW τ u w hu hw

end Existence

end IsAdaptedPseudoGradient

end TauCeti
