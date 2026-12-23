/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.TypeCotype.Basic
public import TauCeti.Analysis.Fourier.BooleanCube.RademacherProjection
public import TauCeti.Probability.Distributions.Rademacher.Basic
import TauCeti.Analysis.Normed.Lp.Dual.Family
import TauCeti.Analysis.Normed.Module.TypeCotype.Endpoints
import TauCeti.MeasureTheory.Function.Lp.BochnerDual
import TauCeti.MeasureTheory.Group.Arithmetic
import TauCeti.Probability.Distributions.Rademacher.Int
import TauCeti.Probability.Distributions.Uniform.Finite.Basic

/-!
# Dual type from bounded Rademacher projections and cotype

If the first-order Rademacher projection is bounded on the `Lˢ` space of the Boolean cube with
values in `E`, then cotype of `E` passes to type of the real continuous dual: the dual type
constant is at most the projection bound times the cotype constant, at Hölder conjugate sequence
exponents and Hölder conjugate moments. In particular, for a K-convex space the real-sign type
constant of the dual at the conjugate exponent `q′` is at most `K(q, E) c(q, E)`, where the
projection bound is the real-sign K-convexity constant of
`TauCeti.exists_uniform_rademacherProjection_bound_iff`. No completeness or reflexivity is
needed.

The random norms use real Rademacher coefficients through `rademacherMeasure`. On the uniform
Boolean cube they are realized by the coordinate characters `walsh {i}`, at every exponent
(`MeasureTheory.Measure.lawNorm_rademacherMeasure_eq_eLpNorm_sum_walsh_smul`).

## Main results

* `TauCeti.TypeCotype.typeAt_dual_le_mul_cotypeAt`: at each length, a bound on the Rademacher
  projection times the cotype constant of `E` bounds the type constant of the dual.
* `TauCeti.TypeCotype.tau_dual_le_mul_cot`: the uniform version, `τ(p, E⋆) ≤ K c(q, E)`.

## Implementation notes

Pairing a dual random sum `∑ rᵢ yᵢ` with an `E`-valued function `g` on the cube gives
`∑ yᵢ(cᵢ)` for the singleton Walsh coefficients `cᵢ` of `g`, whose random sum is the projection
of `g`. Since `E`-valued simple functions norm `L^r` of the dual
(`MeasureTheory.AEStronglyMeasurable.eLpNorm_le_of_forall_enorm_integral_apply_simpleFunc_le`),
the full dual of a Bochner space is never identified.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §7.4, pp. 114–115.
-/

public noncomputable section

open MeasureTheory ProbabilityTheory TauCeti.Probability Finset
open scoped ENNReal BigOperators

namespace MeasureTheory.Measure

/-- The coordinate characters of the uniform Boolean cube realize the random norm with
independent real Rademacher coefficients, at every exponent, including `∞`. -/
theorem lawNorm_rademacherMeasure_eq_eLpNorm_sum_walsh_smul
    {ι E : Type*} [Fintype ι] [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (p : ℝ≥0∞) (x : ι → E) :
    rademacherMeasure.lawNorm p x =
      eLpNorm (fun b : ι → ZMod 2 ↦ ∑ i, TauCeti.walsh {i} b • x i) p (uniformOn Set.univ) := by
  classical
  have hmap : (uniformOn (Set.univ : Set (ι → ℤˣ))).map (fun ε i ↦ ((ε i : ℤ) : ℝ)) =
      Measure.pi (fun _ : ι ↦ rademacherMeasure) := by
    simpa only [← Finset.coe_univ, Finset.uniformOn_coe_finset_eq_uniformOfFinset] using
      uniformOfFinset_univ_map_pi_val_eq_pi_rademacherMeasure (ι := ι)
  have hsum : Continuous (fun z : ι → ℝ ↦ ∑ i, z i • x i) := by fun_prop
  have hcube := eLpNorm_comp_measurePreserving (p := p)
    (.of_discrete : AEStronglyMeasurable
      (fun b : ι → ZMod 2 ↦ ∑ i, TauCeti.walsh {i} b • x i) (uniformOn Set.univ))
    ((TauCeti.signCubeEquiv ι).measurePreserving_uniformOn_univ .of_discrete)
  rw [lawNorm_def, ← hmap, eLpNorm_map_measure hsum.aestronglyMeasurable
    Measurable.of_discrete.aemeasurable, ← hcube]
  congr 1
  ext ε
  simp only [Function.comp_apply, TauCeti.walsh_singleton_signCubeEquiv]

end MeasureTheory.Measure

namespace TauCeti.TypeCotype

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {p q r s K : ℝ≥0∞}

/-- **Dual type from K-convexity and cotype**, at a fixed length. If the first-order
Rademacher projection on `E`-valued functions on the `n`-cube has norm at most `K` in `Lˢ`,
then the real-sign type constant of the dual at length `n` is at most `K` times the cotype
constant of `E`. The sequence exponents `p`, `q` and the moments `r`, `s` are separately
Hölder conjugate; the endpoints are included and the constants may be infinite. -/
theorem typeAt_dual_le_mul_cotypeAt [p.HolderConjugate q] [r.HolderConjugate s] {n : ℕ}
    (hK : ∀ f : (Fin n → ZMod 2) → E,
      eLpNorm (rademacherProjection f) s (uniformOn Set.univ) ≤
        K * eLpNorm f s (uniformOn Set.univ)) :
    typeAt (StrongDual ℝ E) rademacherMeasure p r n ≤
      K * cotypeAt E rademacherMeasure q s n := by
  rw [typeAt_le_iff]
  intro y
  rw [Measure.lawNorm_rademacherMeasure_eq_eLpNorm_sum_walsh_smul]
  refine AEStronglyMeasurable.eLpNorm_le_of_forall_enorm_integral_apply_simpleFunc_le
    (p := s) .of_discrete fun g _ ↦ ?_
  set c : Fin n → E := fun i ↦ walshCoeff g {i}
  -- Pairing the dual random sum with `g` leaves the singleton Walsh coefficients of `g`.
  have hpair : (∫ b, (∑ i, walsh {i} b • y i) (g b) ∂uniformOn Set.univ) = ∑ i, y i (c i) := by
    have h (i : Fin n) : y i (c i) = 𝔼 b, walsh {i} b * y i (g b) := by
      rw [show y i (c i) = (y i).toLinearMap (c i) from rfl, LinearMap.map_walshCoeff,
        walshCoeff_eq_expect_mul_walsh]
      simp only [ContinuousLinearMap.coe_coe, mul_comm]
    simp only [_root_.sum_apply, _root_.smul_apply, smul_eq_mul,
      Probability.integral_uniformOn_univ_eq_expect, h]
    exact Finset.expect_sum_comm ..
  -- The projection of `g` is the random sum of these coefficients.
  have hproj : rademacherMeasure.lawNorm s c =
      eLpNorm (rademacherProjection g) s (uniformOn Set.univ) := by
    rw [Measure.lawNorm_rademacherMeasure_eq_eLpNorm_sum_walsh_smul]
    congr 1
    ext b
    simp only [rademacherProjection_apply, c]
  have hholder : ‖∑ i, y i (c i)‖ₑ ≤
      ENNReal.ofReal ‖WithLp.toLp p y‖ * ENNReal.ofReal ‖WithLp.toLp q c‖ := by
    rw [← ENNReal.ofReal_mul (PiLp.norm_nonneg' _), ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (PiLp.norm_sum_apply_le (p := q) (q := p) y c)
  rw [hpair]
  calc ‖∑ i, y i (c i)‖ₑ
      ≤ ENNReal.ofReal ‖WithLp.toLp p y‖ * ENNReal.ofReal ‖WithLp.toLp q c‖ := hholder
    _ ≤ ENNReal.ofReal ‖WithLp.toLp p y‖ *
        (cotypeAt E rademacherMeasure q s n * (K * eLpNorm g s (uniformOn Set.univ))) := by
      have hc := ofReal_norm_toLp_le_cotypeAt_card_mul_of_ae_norm_eq_one
        HasLaw.id.ae_norm_eq_one_of_rademacherMeasure (ENNReal.HolderConjugate.one_le s r)
        (q := q) c
      rw [Fintype.card_fin] at hc
      refine mul_le_mul' le_rfl (hc.trans (mul_le_mul' le_rfl ?_))
      rw [hproj]
      exact hK g
    _ = K * cotypeAt E rademacherMeasure q s n * ENNReal.ofReal ‖WithLp.toLp p y‖ *
        eLpNorm g s (uniformOn Set.univ) := by ac_rfl

/-- **Dual type from K-convexity and cotype.** If the first-order Rademacher projections on
`E`-valued functions on all finite cubes have norm at most `K` in `Lˢ`, then the real-sign type
constant of the dual is at most `K` times the cotype constant of `E`, at Hölder conjugate
sequence exponents `p`, `q` and moments `r`, `s`. For `p = r = q′` and `q = s` this is
`τ(q′, E⋆) ≤ K(q, E) c(q, E)`. -/
theorem tau_dual_le_mul_cot [p.HolderConjugate q] [r.HolderConjugate s]
    (hK : ∀ (n : ℕ) (f : (Fin n → ZMod 2) → E),
      eLpNorm (rademacherProjection f) s (uniformOn Set.univ) ≤
        K * eLpNorm f s (uniformOn Set.univ)) :
    tau (StrongDual ℝ E) rademacherMeasure p r ≤ K * cot E rademacherMeasure q s :=
  (tau_def (E := StrongDual ℝ E)).trans_le <| iSup_le fun n ↦
    (typeAt_dual_le_mul_cotypeAt (hK n)).trans (mul_le_mul' le_rfl (cotypeAt_le_cot n))

end TauCeti.TypeCotype
