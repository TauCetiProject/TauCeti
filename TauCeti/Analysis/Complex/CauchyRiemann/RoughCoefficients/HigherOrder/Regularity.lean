/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.CauchyRiemann.RoughCoefficients.HigherOrder.Basic
public import TauCeti.Analysis.Sobolev.Local.Morrey.Higher
import TauCeti.Analysis.Complex.CauchyRiemann.RoughCoefficients.HigherOrder.Normed

/-!
# `C^k` and `C^∞` interior regularity for Cauchy–Riemann equations

Let `Ω ⊆ ℂ` be open, write `z = s + i t`, and consider the real linear Cauchy–Riemann operator

`D ξ = ∂_s ξ + J ∂_t ξ + S ξ`

with Sobolev coefficients `J ∈ W^{max 1 k, p}_loc(Ω; V →L[ℝ] V)` satisfying `J² = -1` almost
everywhere on `Ω` and `S ∈ W^{k,p}_loc(Ω; V →L[ℝ] V)` for `2 < p ≤ ∞`.

Building on the higher-order interior regularity theorems `TauCeti.IsWeakCRSolution.memWkpLoc_succ`
(`TauCeti.Analysis.Complex.CauchyRiemann.RoughCoefficients.HigherOrder.Basic`) and
`TauCeti.IsWeakLinearCauchyRiemannOn.memWkpLoc_succ`
(`TauCeti.Analysis.Complex.CauchyRiemann.RoughCoefficients.HigherOrder.Normed`), this file proves:

1. **`C^k` representatives for weak solutions**
   (`TauCeti.IsWeakCRSolution.exists_contDiffOn_ae_eq`). When `2 < r ≤ p`, `p⁻¹ + q⁻¹ < 1`, and
   `η ∈ W^{k,r}_loc(Ω)`, every weak solution `ξ ∈ L^q_loc(Ω)` agrees almost everywhere on `Ω` with
   a `C^k` map on `Ω`.
2. **`C^k` and `C^∞` regularity on general finite-dimensional normed spaces**
   (`TauCeti.IsWeakLinearCauchyRiemannOn.contDiffOn` and
   `TauCeti.IsWeakLinearCauchyRiemannOn.contDiffOn_infty`). Morrey's embedding turns the
   `W^{k+1,r}_loc` Sobolev regularity from `HigherOrder.Normed` into `C^k` and `C^∞` regularity for
   `TauCeti.IsWeakLinearCauchyRiemannOn` at every exponent `q : ℝ≥0∞`.

## Main declarations

* `TauCeti.IsWeakCRSolution.exists_contDiffOn_ae_eq`: `C^k` representative almost everywhere on `Ω`
  when `2 < r ≤ p` and `η ∈ W^{k,r}_loc(Ω)`.
* `TauCeti.IsWeakLinearCauchyRiemannOn.contDiffOn` and
  `TauCeti.IsWeakLinearCauchyRiemannOn.contDiffOn_infty`: `C^k` and `C^∞` regularity of continuous
  weak linear Cauchy–Riemann solutions valued in any finite-dimensional real normed space.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition,
  Appendix B.4 (Proposition B.4.9).
-/

public noncomputable section

open Complex MeasureTheory Set TopologicalSpace
open scoped ContDiff Distributions ENNReal InnerProductSpace NNReal

namespace TauCeti

/-! ### `C^k` representatives for weak solutions -/

section HigherRegularity

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {Ω : Opens ℂ} {p q r : ℝ≥0∞} {k : ℕ}
  {J S : ℂ → V →L[ℝ] V} {DJ : ℂ → ℂ →L[ℝ] V →L[ℝ] V} {ξ η : ℂ → V}

/-- **Existence of a `C^k` representative.** Let `2 < r ≤ p` and `p⁻¹ + q⁻¹ < 1` (allowing `p = ∞`,
`r = ∞`, and `q = ∞`). If `J ∈ W^{max 1 k, p}_loc(Ω)` has weak derivative `DJ` with `J² = -1`
almost everywhere on `Ω`, `S ∈ W^{k,p}_loc(Ω)`, and `η ∈ W^{k,r}_loc(Ω)`, then every weak solution
`ξ ∈ L^q_loc(Ω)` agrees almost everywhere on `Ω` with a `C^k` map on `Ω`. -/
theorem IsWeakCRSolution.exists_contDiffOn_ae_eq
    (hr : 2 < r) (hrp : r ≤ p) (hpq : p⁻¹ + q⁻¹ < 1)
    (hJ : MemWkpLoc p Ω (max 1 k) J) (hDJ : HasWeakFDerivOn volume Ω J DJ)
    (hJsq : ∀ᵐ z ∂volume.restrict Ω, J z * J z = -1)
    (hS : MemWkpLoc p Ω k S) (hη : MemWkpLoc r Ω k η)
    (hsol : IsWeakCRSolution q Ω J DJ S ξ η) :
    ∃ g : ℂ → V, ContDiffOn ℝ k g Ω ∧ ξ =ᵐ[volume.restrict Ω] g := by
  obtain ⟨r₀, hr₀, hr₀r⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hr
  have hc : IsSobolevCRCoefficients p Ω J DJ S :=
    IsSobolevCRCoefficients.of_memWkpLoc (hJ.of_le (le_max_left 1 k)) hDJ hS.memLpLoc
  exact (hsol.memWkpLoc_succ hc (hr.trans_le hrp) hJsq hpq
    ((by norm_num : (1 : ℝ≥0∞) < 2).trans hr₀) ENNReal.coe_ne_top (hr₀r.le.trans hrp)
    (hJ.of_le (le_max_right 1 k)) hS (hη.mono_exponent hr₀r.le)).exists_contDiffOn_ae_eq hr₀

end HigherRegularity

/-! ### `C^k` and `C^∞` regularity in finite-dimensional normed spaces -/

section NormedSpace

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {Ω : Opens ℂ} {p q : ℝ≥0∞} {k : ℕ} {J S : ℂ → V →L[ℝ] V} {ξ : ℂ → V}

/-- **`C^k` interior regularity for `TauCeti.IsWeakLinearCauchyRiemannOn`.** If `2 < p ≤ ∞`
(allowing `p = ∞`), `J ∈ W^{max 1 k, p}_loc(Ω)` with `J² = -1` almost everywhere on `Ω`, and
`S ∈ W^{k,p}_loc(Ω)`, then every continuous weak solution `ξ` of `∂_s ξ + J ∂_t ξ + S ξ = 0` on `Ω`
at any exponent `q : ℝ≥0∞` is of class `C^k` on `Ω`. -/
theorem IsWeakLinearCauchyRiemannOn.contDiffOn (hp : 2 < p)
    (hJ : MemWkpLoc p Ω (max 1 k) J) (hJsq : ∀ᵐ z ∂volume.restrict Ω, J z * J z = -1)
    (hS : MemWkpLoc p Ω k S) (h : IsWeakLinearCauchyRiemannOn q Ω J S ξ) :
    ContDiffOn ℝ k ξ Ω := by
  obtain ⟨p₀, hp₀, hp₀p⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hp
  exact (h.memWkpLoc_succ hp ((by norm_num : (1 : ℝ≥0∞) < 2).trans hp₀) ENNReal.coe_ne_top
    hp₀p.le hJ hJsq hS).contDiffOn_of_continuousOn hp₀ h.continuousOn .rfl

/-- **`C^∞` interior regularity for `TauCeti.IsWeakLinearCauchyRiemannOn` with smooth
coefficients.** If `J` and `S` are `C^∞` on `Ω` and `J² = -1` almost everywhere on `Ω`, then every
weak solution `ξ` of `∂_s ξ + J ∂_t ξ + S ξ = 0` at any exponent `q : ℝ≥0∞` is `C^∞` on `Ω`. -/
theorem IsWeakLinearCauchyRiemannOn.contDiffOn_infty
    (hJ : ContDiffOn ℝ ∞ J Ω) (hJsq : ∀ᵐ z ∂volume.restrict Ω, J z * J z = -1)
    (hS : ContDiffOn ℝ ∞ S Ω) (h : IsWeakLinearCauchyRiemannOn q Ω J S ξ) :
    ContDiffOn ℝ ∞ ξ Ω :=
  _root_.contDiffOn_infty.2 fun k =>
    h.contDiffOn (p := ⊤) (by simp) ((hJ.of_le (by simp)).memWkpLoc subset_rfl) hJsq
      ((hS.of_le (by simp)).memWkpLoc subset_rfl)

end NormedSpace

end TauCeti
