/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.CauchyRiemann.RoughCoefficients.HigherOrder.Basic
import TauCeti.Analysis.Complex.CauchyRiemann.RoughCoefficients.Weak.Morrey
import TauCeti.Data.ENNReal.Holder

/-!
# Normed-space higher-order interior Sobolev regularity for Cauchy–Riemann equations

Let `Ω ⊆ ℂ` be open, write `z = s + i t`, and let `V` be a finite-dimensional real normed space
(not necessarily carrying an inner product). Consider the real linear Cauchy–Riemann operator

`D ξ = ∂_s ξ + J ∂_t ξ + S ξ`

with Sobolev coefficients `J ∈ W^{max 1 k, p}_loc(Ω; V →L[ℝ] V)` satisfying `J² = -1` almost
everywhere on `Ω` and `S ∈ W^{k,p}_loc(Ω; V →L[ℝ] V)` for `2 < p ≤ ∞`.

Transporting along a continuous linear equivalence to Euclidean space reduces to the inner-product
theory (`TauCeti.IsSobolevCRCoefficients.isWeakCRSolution_of_hasWeakFDerivOn` and
`TauCeti.IsWeakCRSolution.memWkpLoc_succ`), yielding inhomogeneous `W^{k+1,r}_loc` regularity
(`1 < r < ∞`, `r ≤ p`) directly from `HasWeakFDerivOn`
(`TauCeti.HasWeakFDerivOn.memWkpLoc_succ_of_ae_cauchyRiemann`) as well as `W^{k+1,r}_loc`
regularity for `TauCeti.IsWeakLinearCauchyRiemannOn` at every exponent `q : ℝ≥0∞`
(`TauCeti.IsWeakLinearCauchyRiemannOn.memWkpLoc_succ`).

Keeping these Sobolev regularity theorems separate from
`TauCeti.Analysis.Complex.CauchyRiemann.RoughCoefficients.HigherOrder.Regularity` avoids importing
the `C^k` and `C^∞` Morrey regularity API for Sobolev-only callers.

## Main declarations

* `TauCeti.HasWeakFDerivOn.memWkpLoc_succ_of_ae_cauchyRiemann`: inhomogeneous `W^{k+1,r}_loc`
  regularity of weakly differentiable solutions valued in any finite-dimensional real normed space.
* `TauCeti.IsWeakLinearCauchyRiemannOn.memWkpLoc_succ`: `W^{k+1,r}_loc` regularity of continuous
  weak linear Cauchy–Riemann solutions valued in any finite-dimensional real normed space.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition,
  Appendix B.4 (Proposition B.4.9).
-/

public noncomputable section

open Complex MeasureTheory Set TopologicalSpace
open scoped Distributions ENNReal NNReal

namespace TauCeti

section NormedSpace

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {Ω : Opens ℂ} {p q r : ℝ≥0∞} {k : ℕ} {J S : ℂ → V →L[ℝ] V} {ξ η : ℂ → V}

/-- **Inhomogeneous interior Sobolev regularity on a finite-dimensional real normed space.** Let
`2 < p ≤ ∞`, `1 < r < ∞`, and `r ≤ p`. If `J ∈ W^{max 1 k, p}_loc(Ω)` with `J² = -1` almost
everywhere on `Ω`, `S ∈ W^{k,p}_loc(Ω)`, `η ∈ W^{k,r}_loc(Ω)`, and `ξ` has weak derivative `Dξ` on
`Ω` satisfying `Dξ z 1 + J z (Dξ z I) + S z (ξ z) = η z` almost everywhere on `Ω`, then
`ξ ∈ W^{k+1,r}_loc(Ω)`. -/
theorem HasWeakFDerivOn.memWkpLoc_succ_of_ae_cauchyRiemann {Dξ : ℂ → ℂ →L[ℝ] V}
    (hp : 2 < p) (hr : 1 < r) (hr_top : r ≠ ⊤) (hrp : r ≤ p)
    (hJ : MemWkpLoc p Ω (max 1 k) J) (hJsq : ∀ᵐ z ∂volume.restrict Ω, J z * J z = -1)
    (hS : MemWkpLoc p Ω k S) (hη : MemWkpLoc r Ω k η)
    (hDξ : HasWeakFDerivOn volume Ω ξ Dξ)
    (heq : ∀ᵐ z ∂volume.restrict Ω, Dξ z 1 + J z (Dξ z I) + S z (ξ z) = η z) :
    MemWkpLoc r Ω (k + 1) ξ := by
  let E := EuclideanSpace ℝ (Fin (Module.finrank ℝ V))
  let A : V ≃L[ℝ] E := ContinuousLinearEquiv.ofFinrankEq (by simp [E])
  let conjA := A.conjContinuousAlgEquiv
  have hJ' : MemWkpLoc p Ω (max 1 k) (fun z => conjA (J z)) :=
    conjA.toContinuousLinearEquiv.comp_memWkpLoc_iff.2 hJ
  have hS' : MemWkpLoc p Ω k (fun z => conjA (S z)) :=
    conjA.toContinuousLinearEquiv.comp_memWkpLoc_iff.2 hS
  have hη' : MemWkpLoc r Ω k (fun z => A (η z)) := A.comp_memWkpLoc_iff.2 hη
  obtain ⟨DJ', hDJ', -⟩ := (hJ'.of_le (le_max_left 1 k)).exists_weakFDeriv_of_isOpen
  have hc' : IsSobolevCRCoefficients p Ω (fun z => conjA (J z)) DJ' (fun z => conjA (S z)) :=
    IsSobolevCRCoefficients.of_memWkpLoc (hJ'.of_le (le_max_left 1 k)) hDJ' hS'.memLpLoc
  have heq' : ∀ᵐ z ∂volume.restrict Ω,
      ((A : V →L[ℝ] E).comp (Dξ z)) 1 + conjA (J z) (((A : V →L[ℝ] E).comp (Dξ z)) I) +
        conjA (S z) (A (ξ z)) = A (η z) := by
    filter_upwards [heq] with z hz
    simpa [conjA, map_add] using congrArg A hz
  have hsol' : IsWeakCRSolution 2 Ω (fun z => conjA (J z)) DJ' (fun z => conjA (S z))
      (fun z => A (ξ z)) (fun z => A (η z)) :=
    hc'.isWeakCRSolution_of_hasWeakFDerivOn hp (hDξ.clm_comp (A : V →L[ℝ] E)) heq'
  have hp2 : p⁻¹ + (2 : ℝ≥0∞)⁻¹ < 1 := ENNReal.inv_add_inv_two_lt_one_iff.2 hp
  have hJsq' : ∀ᵐ z ∂volume.restrict Ω, conjA (J z) * conjA (J z) = -1 := by
    filter_upwards [hJsq] with z hz
    simpa [map_mul, map_neg, map_one] using congrArg conjA hz
  exact A.comp_memWkpLoc_iff.1
    (hsol'.memWkpLoc_succ hc' hp hJsq' hp2 hr hr_top hrp (hJ'.of_le (le_max_right 1 k)) hS' hη')

/-- **Interior Sobolev regularity for `TauCeti.IsWeakLinearCauchyRiemannOn` on a finite-dimensional
real normed space.** If `2 < p ≤ ∞`, `1 < r < ∞`, `r ≤ p`, `J ∈ W^{max 1 k, p}_loc(Ω)` with
`J² = -1` almost everywhere on `Ω`, and `S ∈ W^{k,p}_loc(Ω)`, then every weak solution `ξ` of
`∂_s ξ + J ∂_t ξ + S ξ = 0` on `Ω` at any exponent `q : ℝ≥0∞` lies in `W^{k+1,r}_loc(Ω)`. -/
theorem IsWeakLinearCauchyRiemannOn.memWkpLoc_succ (hp : 2 < p)
    (hr : 1 < r) (hr_top : r ≠ ⊤) (hrp : r ≤ p)
    (hJ : MemWkpLoc p Ω (max 1 k) J) (hJsq : ∀ᵐ z ∂volume.restrict Ω, J z * J z = -1)
    (hS : MemWkpLoc p Ω k S) (h : IsWeakLinearCauchyRiemannOn q Ω J S ξ) :
    MemWkpLoc r Ω (k + 1) ξ := by
  obtain ⟨-, -, Dξ, hDξ, -, heq⟩ := isWeakLinearCauchyRiemannOn_iff_of_isOpen.1 h
  exact hDξ.memWkpLoc_succ_of_ae_cauchyRiemann hp hr hr_top hrp hJ hJsq hS memWkpLoc_zero_fun heq

end NormedSpace

end TauCeti
