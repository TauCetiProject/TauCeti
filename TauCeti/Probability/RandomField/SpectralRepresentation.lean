/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.L2Space.PlaneWave
public import TauCeti.Probability.RandomField.Stationary
import TauCeti.Analysis.InnerProductSpace.Gram.Rigidity

/-!
# The spectral representation of a stationary random field

Let `Z` be a centred second-order stationary random field on a complete second-countable real inner
product space `E`, with spectral measure `F`: a finite measure with
`C(h) = cov(Z h, Z 0) = ∫ exp(i⟪h, ω⟫) dF(ω)` (`charFun F h`). Then there is a linear isometry
`I : L²(F) → L²(P)` with centred values and `I(exp(i⟪t, ·⟫)) = Z t` almost surely for every
`t`, and it is the only linear isometry with this property
(`TauCeti.exists_spectralRepresentation`).

An orthogonally scattered random measure `W` with control measure `F` is encoded by `I` through
`W(A) = I(1_A)`, so this is the representation `Z t = ∫ exp(i⟪t, ω⟫) W(dω)`.

The proof follows M. L. Stein, *Interpolation of Spatial Data*, Springer, 1999, (7), p. 23, and
§2.6, p. 26: the plane waves `expLp F t` and the field values `Z t` have the same Gram kernel,
`⟪expLp F s, expLp F t⟫ = C(t − s) = cov(Z s, Z t)`, and the plane waves span a dense subspace of
`L²(F)`, so `expLp F t ↦ Z t` extends uniquely to a linear isometry
(`TauCeti.linearIsometryOfInnerEq`). Its values are centred because integration against `P` is
the continuous functional `⟪1, ·⟫` on `L²(P)`, which vanishes on the plane waves. See also
R. J. Adler and J. E. Taylor, *Random Fields and Geometry*, Springer, 2007, Theorem 5.4.2, p. 110.

Adapted from `exists_spectralRepresentation` in B. Braams, `lean-MSSS`
(<https://github.com/bjbraams/lean-MSSS>), file `MSSS/RandomFields/Spectral.lean`; uniqueness is
added here.

## Main results

* `TauCeti.exists_spectralRepresentation`: the spectral representation and its uniqueness.
-/

public section

open MeasureTheory MeasureTheory.Measure ProbabilityTheory Complex
open scoped ComplexConjugate InnerProductSpace

namespace TauCeti

variable {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]

/-- **Spectral representation.** A centred second-order stationary field `Z` with spectral
measure `F` is `Z t = I(exp(i⟪t, ·⟫))` almost surely, for a linear isometry `I : L²(F) → L²(P)`
with centred values; `I` is the only linear isometry with `I(exp(i⟪t, ·⟫)) = Z t` for every `t`.
Mean-square continuity of `Z` is not assumed: it follows from the continuity of `charFun F`. -/
theorem exists_spectralRepresentation {P : Measure Ω} [IsFiniteMeasure P]
    {Z : E → Ω → ℝ} (hZ : IsSecondOrderStationary Z P) (hcent : ∀ t, P[Z t] = 0)
    (F : Measure E) [IsFiniteMeasure F]
    (hF : ∀ h, (stationaryCov Z P h : ℂ) = charFun F h) :
    ∃ I : Lp ℂ 2 F →ₗᵢ[ℂ] Lp ℂ 2 P, (∀ f, ∫ ω, I f ω ∂P = 0) ∧
      (∀ t, I (expLp F t) =ᵐ[P] fun ω ↦ (Z t ω : ℂ)) ∧
      ∀ J : Lp ℂ 2 F →ₗᵢ[ℂ] Lp ℂ 2 P,
        (∀ t, J (expLp F t) =ᵐ[P] fun ω ↦ (Z t ω : ℂ)) → J = I := by
  have hw (t : E) : MemLp (fun ω ↦ (Z t ω : ℂ)) 2 P := (hZ.isSecondOrderField.memLp t).ofReal
  set w : E → Lp ℂ 2 P := fun t ↦ (hw t).toLp _
  -- For a centred field the `L²(P)` inner products of the values are the covariances.
  have hGram (s t : E) : ⟪expLp F s, expLp F t⟫_ℂ = ⟪w s, w t⟫_ℂ := by
    rw [inner_expLp_expLp, ← hF, ← hZ.covariance_eq, covariance_comm, covariance, hcent, hcent,
      ← integral_complex_ofReal, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(hw s).coeFn_toLp, (hw t).coeFn_toLp] with ω hs ht
    rw [RCLike.inner_apply, hs, ht, conj_ofReal, sub_zero, sub_zero, ofReal_mul,
      mul_comm]
  have hdense := span_expLp_closure_eq_top F
  set I := linearIsometryOfInnerEq hdense hGram
  have hI (t : E) : I (expLp F t) = w t := linearIsometryOfInnerEq_apply hdense hGram t
  have hrep (t : E) : I (expLp F t) =ᵐ[P] fun ω ↦ (Z t ω : ℂ) := by
    rw [hI t]
    exact (hw t).coeFn_toLp
  refine ⟨I, fun f ↦ ?_, hrep, fun J hJ ↦ ?_⟩
  · -- Integration against `P` is the continuous functional `⟪1, ·⟫`, zero on the plane waves.
    set L := (innerSL ℂ (indicatorConstLp 2 MeasurableSet.univ (measure_ne_top P _) (1 : ℂ))).comp
      I.toContinuousLinearMap
    have hL (x : Lp ℂ 2 F) : ∫ ω, I x ω ∂P = L x := by
      rw [← setIntegral_univ,
        ← L2.inner_indicatorConstLp_one MeasurableSet.univ (measure_ne_top P _)]
      simp only [L, ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
        innerSL_apply_apply]
    have hker : Submodule.span ℂ (Set.range (expLp F)) ≤ LinearMap.ker (L : Lp ℂ 2 F →ₗ[ℂ] ℂ) :=
      Submodule.span_le.2 <| Set.range_subset_iff.2 fun t ↦ by
        rw [SetLike.mem_coe, LinearMap.mem_ker, ContinuousLinearMap.coe_coe, ← hL,
          integral_congr_ae (hrep t), integral_complex_ofReal, hcent t,
          ofReal_zero]
    have hclosed := Submodule.topologicalClosure_minimal _ hker L.isClosed_ker
    rw [hdense] at hclosed
    rw [hL]
    exact hclosed Submodule.mem_top
  · refine eq_linearIsometryOfInnerEq hdense hGram fun t ↦ Lp.ext ?_
    exact (hJ t).trans (hw t).coeFn_toLp.symm

end TauCeti
