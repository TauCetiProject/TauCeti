/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.TemperedDistribution.HomogeneousConjugation
public import TauCeti.Analysis.InnerProductSpace.Complexification.Conj
public import TauCeti.Analysis.Sobolev.Homogeneous.Realized
import TauCeti.Analysis.Sobolev.Homogeneous.Complete

/-!
# Conjugation and real elements of the realised homogeneous Sobolev spaces

The Littlewood–Paley blocks act on distributions with values in a complex Banach space, so the
realised homogeneous Sobolev spaces `\dot W^{s,p}` (`TauCeti.HomogeneousSobolevSpace`) have complex
values. This file recovers the spaces of functions and distributions with values in a real inner
product space `V`, inside `\dot W^{s,p}(E; V_ℂ)`, where `V_ℂ` is the complexification of `V`.

A continuous conjugate-linear map `L : F →L⋆[ℂ] G` acts on `\dot W^{s,p}`, since the symbols of
`|D|^s Pⱼ` are real and even, and `|D|^s (L u) = L ∘ |D|^s u`. For the conjugation of `V_ℂ` the
elements fixed by this action are the **real elements** `\dot W^{s,p}(E; V)`. An element is real
exactly when its Riesz derivative has values in `V` almost everywhere, and its distribution then
maps real test functions to `V`.

## Main declarations

* `TauCeti.HomogeneousSobolevSpace.conjPostcompL`: the action of a conjugate-linear map `L`, of norm
  at most `‖L‖` (`TauCeti.HomogeneousSobolevSpace.norm_conjPostcompL_apply_le`). It is isometric if
  `L` is (`TauCeti.HomogeneousSobolevSpace.norm_conjPostcompL_apply`), and involutive if `L` is
  (`TauCeti.HomogeneousSobolevSpace.conjPostcompL_conjPostcompL_of_leftInverse`).
* `TauCeti.HomogeneousSobolevSpace.realSubmodule V φ s p`: the real elements of
  `\dot W^{s,p}(E; V_ℂ)`, a real subspace.
* `TauCeti.HomogeneousSobolevSpace.mem_realSubmodule_iff_toDistr`,
  `TauCeti.HomogeneousSobolevSpace.mem_realSubmodule_iff_rieszDeriv`: an element is real when its
  distribution, or its Riesz derivative, is real.
* `TauCeti.HomogeneousSobolevSpace.complexificationOfRealₗᵢ_complexificationReCLM_toDistribution`:
  a real element maps real test functions to real vectors.
* `TauCeti.HomogeneousSobolevSpace.completeSpace_realSubmodule`: the real elements form a Banach
  space for `s < n / p`.

## References

* S.-J. Oh and D. Tataru, *The Yang–Mills heat flow and the caloric gauge*, Astérisque 436 (2022),
  [arXiv:1709.08599](https://arxiv.org/abs/1709.08599), Section 3 (homogeneous Sobolev spaces of
  functions with values in a real Lie algebra).
-/

public section

noncomputable section

open MeasureTheory TemperedDistribution TopologicalSpace WithLp
open scoped Distributions ENNReal SchwartzMap

namespace TauCeti.HomogeneousSobolevSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  {φ : ContDiffBump (0 : E)} {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

section Conj

variable {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
  [NormedAddCommGroup G] [NormedSpace ℂ G] [CompleteSpace G]

/-- A conjugate-linear map acting on `\dot W^{s,p}`, as a semilinear map. -/
private def conjPostcompₗ (L : F →L⋆[ℂ] G) :
    HomogeneousSobolevSpace F φ s p →ₗ⋆[ℂ] HomogeneousSobolevSpace G φ s p where
  toFun u :=
    { toDistr := conjPostcompCLM L u.toDistr
      mem_vanishingAtLowFrequencies_toDistr :=
        conjPostcompCLM_mem_vanishingAtLowFrequencies φ L u.mem_vanishingAtLowFrequencies_toDistr
      rieszDeriv := L.compLp u.rieszDeriv
      mem_vanishingAtLowFrequencies_rieszDeriv := by
        rw [← conjPostcompCLM_toTemperedDistribution_eq]
        exact conjPostcompCLM_mem_vanishingAtLowFrequencies φ L
          u.mem_vanishingAtLowFrequencies_rieszDeriv
      homogeneousLittlewoodPaleyBlock_rieszDeriv := fun j ↦ by
        rw [← conjPostcompCLM_toTemperedDistribution_eq,
          homogeneousLittlewoodPaleyBlock_conjPostcompCLM, rieszDerivBlock_conjPostcompCLM,
          u.homogeneousLittlewoodPaleyBlock_rieszDeriv] }
  map_add' u v := ext <| by simp only [toDistr_add, map_add]
  map_smul' c u := ext <| by simp only [toDistr_smul, map_smulₛₗ]

/-- **Conjugate-linear maps act on `\dot W^{s,p}`.** For `L : F →L⋆[ℂ] G`, the conjugate-linear map
`u ↦ L ∘ u` from `\dot W^{s,p}(E; F)` to `\dot W^{s,p}(E; G)`, of norm at most `‖L‖`. -/
def conjPostcompL (L : F →L⋆[ℂ] G) :
    HomogeneousSobolevSpace F φ s p →L⋆[ℂ] HomogeneousSobolevSpace G φ s p :=
  (conjPostcompₗ L).mkContinuous ‖L‖ fun u ↦ by
    rw [← norm_rieszDeriv, ← norm_rieszDeriv]
    exact L.norm_compLp_le u.rieszDeriv

@[simp]
theorem toDistr_conjPostcompL (L : F →L⋆[ℂ] G) (u : HomogeneousSobolevSpace F φ s p) :
    (conjPostcompL L u).toDistr = conjPostcompCLM L u.toDistr := (rfl)

/-- **The Riesz derivative commutes with conjugate-linear maps**: `|D|^s (L u) = L ∘ |D|^s u`. -/
@[simp]
theorem rieszDeriv_conjPostcompL (L : F →L⋆[ℂ] G) (u : HomogeneousSobolevSpace F φ s p) :
    (conjPostcompL L u).rieszDeriv = L.compLp u.rieszDeriv := (rfl)

/-- The action of `L` on `\dot W^{s,p}` has norm at most `‖L‖`. -/
theorem norm_conjPostcompL_apply_le (L : F →L⋆[ℂ] G) (u : HomogeneousSobolevSpace F φ s p) :
    ‖conjPostcompL L u‖ ≤ ‖L‖ * ‖u‖ := by
  rw [← norm_rieszDeriv, ← norm_rieszDeriv, rieszDeriv_conjPostcompL]
  exact L.norm_compLp_le u.rieszDeriv

/-- **Conjugation is isometric on `\dot W^{s,p}`**: if `L` preserves norms, so does its action. -/
theorem norm_conjPostcompL_apply (L : F →L⋆[ℂ] G) (hL : ∀ x, ‖L x‖ = ‖x‖)
    (u : HomogeneousSobolevSpace F φ s p) : ‖conjPostcompL L u‖ = ‖u‖ := by
  rw [← norm_rieszDeriv, ← norm_rieszDeriv, rieszDeriv_conjPostcompL,
    L.norm_compLp_of_isometry (AddMonoidHomClass.isometry_of_norm L hL)]

/-- If `L'` is a left inverse of `L`, then the action of `L'` on `\dot W^{s,p}` is a left inverse of
that of `L`. For `L' = L` this says that a conjugation acts as an involution. -/
theorem conjPostcompL_conjPostcompL_of_leftInverse {L' : G →L⋆[ℂ] F} {L : F →L⋆[ℂ] G}
    (h : Function.LeftInverse L' L) (u : HomogeneousSobolevSpace F φ s p) :
    conjPostcompL L' (conjPostcompL L u) = u := by
  ext ψ
  rw [toDistr_conjPostcompL, toDistr_conjPostcompL, conjPostcompCLM_apply_apply,
    conjPostcompCLM_apply_apply, SchwartzMap.conjCLM_conjCLM, h]

end Conj

section Real

variable (V φ s p) in
/-- **The real homogeneous Sobolev space `\dot W^{s,p}(E; V)`** of a real inner product space `V`:
the elements of `\dot W^{s,p}(E; V_ℂ)`, for the complexification `V_ℂ`, that are fixed by
conjugation. -/
def realSubmodule :
    Submodule ℝ (HomogeneousSobolevSpace (WithLp 2 (Complexification V)) φ s p) :=
  realPoints (conjPostcompL (complexificationConj V)).toLinearMap

/-- An element of `\dot W^{s,p}(E; V_ℂ)` is real when it is fixed by conjugation. -/
theorem mem_realSubmodule_iff {u : HomogeneousSobolevSpace (WithLp 2 (Complexification V)) φ s p} :
    u ∈ realSubmodule V φ s p ↔ conjPostcompL (complexificationConj V) u = u := by
  rw [realSubmodule, mem_realPoints, ContinuousLinearMap.coe_coe]

/-- An element of `\dot W^{s,p}(E; V_ℂ)` is real exactly when its distribution is fixed by
conjugation. -/
theorem mem_realSubmodule_iff_toDistr
    {u : HomogeneousSobolevSpace (WithLp 2 (Complexification V)) φ s p} :
    u ∈ realSubmodule V φ s p ↔ conjPostcompCLM (complexificationConj V) u.toDistr = u.toDistr := by
  rw [mem_realSubmodule_iff, HomogeneousSobolevSpace.ext_iff, toDistr_conjPostcompL]

/-- An element of `\dot W^{s,p}(E; V_ℂ)` is real exactly when its Riesz derivative is real almost
everywhere. -/
theorem mem_realSubmodule_iff_rieszDeriv
    {u : HomogeneousSobolevSpace (WithLp 2 (Complexification V)) φ s p} :
    u ∈ realSubmodule V φ s p ↔
      ∀ᵐ x, complexificationConj V (u.rieszDeriv x) = u.rieszDeriv x := by
  rw [mem_realSubmodule_iff, ← rieszDeriv_inj, rieszDeriv_conjPostcompL]
  exact ⟨fun h ↦ by filter_upwards [(complexificationConj V).coeFn_compLp' u.rieszDeriv] with x hx
                    rw [← hx, h],
    fun h ↦ Lp.ext (((complexificationConj V).coeFn_compLp' u.rieszDeriv).trans h)⟩

/-- **The value of a real element at a real test function is a real vector.** For
`u ∈ \dot W^{s,p}(E; V)` and a real test function `ψ`, the vector `u ψ` of `V_ℂ` is the image of
its real part, an element of `V`. -/
theorem complexificationOfRealₗᵢ_complexificationReCLM_toDistribution {Ω : Opens E}
    {u : HomogeneousSobolevSpace (WithLp 2 (Complexification V)) φ s p}
    (hu : u ∈ realSubmodule V φ s p) (ψ : 𝓓(Ω, ℝ)) :
    complexificationOfRealₗᵢ V (complexificationReCLM V (toDistribution Ω u.toDistr ψ)) =
      toDistribution Ω u.toDistr ψ := by
  refine complexificationOfRealₗᵢ_complexificationReCLM_of_complexificationConj_eq ?_
  conv_rhs => rw [← mem_realSubmodule_iff_toDistr.1 hu]
  rw [toDistribution_apply, toDistribution_apply, conjPostcompCLM_apply_apply,
    TestFunction.toSchwartzMapCLM_postcompCLM, SchwartzMap.conjCLM_postcompCLM_ofRealCLM]

variable (V φ) in
/-- The real elements of `\dot W^{s,p}(E; V_ℂ)` form a closed subspace. -/
theorem isClosed_realSubmodule : IsClosed (realSubmodule V φ s p :
    Set (HomogeneousSobolevSpace (WithLp 2 (Complexification V)) φ s p)) := by
  convert isClosed_eq (conjPostcompL (φ := φ) (s := s) (p := p) (complexificationConj V)).continuous
    continuous_id
  exact mem_realSubmodule_iff

variable (V φ) in
/-- **The real homogeneous Sobolev spaces are Banach spaces**, for `s < n / p`, where `n` is the
dimension of `E`. -/
theorem completeSpace_realSubmodule (hs : s < Module.finrank ℝ E * p.toReal⁻¹) :
    CompleteSpace (realSubmodule V φ s p) :=
  haveI := completeSpace (WithLp 2 (Complexification V)) φ hs
  (isClosed_realSubmodule V φ).completeSpace_coe

end Real

end TauCeti.HomogeneousSobolevSpace
