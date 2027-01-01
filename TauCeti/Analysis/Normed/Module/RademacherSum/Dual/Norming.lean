/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.BooleanCube.RademacherProjection
public import TauCeti.Probability.RandomSums.CoefficientLaw
import Mathlib.Analysis.Normed.Module.RCLike.Extend
import TauCeti.Analysis.Fourier.BooleanCube.Observation
import TauCeti.Analysis.Normed.Module.RademacherSum.Projection
import TauCeti.MeasureTheory.Function.Lp.Biorthogonal.Dual
import TauCeti.MeasureTheory.Function.Lp.Duality.Norming
import TauCeti.Probability.RandomSums.Norm.Map
import TauCeti.Probability.RandomSums.Norm.Realification
import TauCeti.Probability.RandomSums.Norm.Symmetric
import TauCeti.Topology.Instances.RealVectorSpace

/-!
# Random norms and dual tuples under a Rademacher projection bound

Let `u` be a unit probability law on `𝕜 = ℝ` or `ℂ`, such as uniform signs or phases, and let `q`
and `r` be conjugate exponents. Hölder's inequality bounds the pairing `∑ i, fᵢ(xᵢ)` of a tuple of
vectors with a tuple of functionals by the product of their random norms of orders `q` and `r`
(`MeasureTheory.Measure.IsUnitLaw.enorm_sum_apply_le_lawNorm_mul`). If the first-order Rademacher
projection on the cube `ι → ZMod 2` has norm at most `C` on `L^q(E)`, the pairing also controls the
random norm from above: if `|∑ i, fᵢ(xᵢ)| ≤ A ‖∑ i, uᵢ fᵢ‖_r` for all tuples of functionals, then
`‖∑ i, uᵢ xᵢ‖_q ≤ (π / 2) C A`
(`MeasureTheory.Measure.IsUnitLaw.lawNorm_le_mul_of_forall_enorm_sum_apply_le`).

For the proof, test the function `ω ↦ ∑ i, εᵢ(ω) xᵢ` on the cube against a function `G` with values
in the real dual. Only the first-order Walsh coefficients of `G` contribute, and their random norm
is the norm of the first-order projection of `G`, which is bounded by duality. The factor `π / 2`
is paid once, to pass from signs to `u` on the dual. Neither completeness nor reflexivity of `E` is
needed.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §7.4, pp. 111–129.
-/

public section

open MeasureTheory ProbabilityTheory TauCeti TauCeti.Probability
open scoped ENNReal Real

namespace MeasureTheory.Measure

variable {ι 𝕜 E : Type*} [Fintype ι] [DecidableEq ι] [RCLike 𝕜] [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] [NormedSpace ℝ E] {u : Measure 𝕜} [IsProbabilityMeasure u] {q r : ℝ≥0∞}

/-- **Dual tuples norm random sums if the Rademacher projection is bounded.** Let `u` be a unit
probability law, let `q` and `r` be conjugate exponents, and suppose that the first-order
Rademacher projection on `E`-valued functions on the cube `ι → ZMod 2` has norm at most `C` on
`L^q`. If the pairing of a tuple `x` with every tuple `f` of functionals is at most `A` times the
random norm of `f` of order `r`, then the random norm of `x` of order `q` is at most
`(π / 2) C A`. The endpoint exponents are included. -/
theorem IsUnitLaw.lawNorm_le_mul_of_forall_enorm_sum_apply_le [q.HolderConjugate r]
    (hu : IsUnitLaw u) {C A : ℝ≥0∞}
    (hC : ∀ f : (ι → ZMod 2) → E, eLpNorm (rademacherProjection f) q (uniformOn Set.univ) ≤
      C * eLpNorm f q (uniformOn Set.univ)) {x : ι → E}
    (h : ∀ f : ι → StrongDual 𝕜 E, ‖∑ i, f i (x i)‖ₑ ≤ A * lawNorm u r f) :
    lawNorm u q x ≤ ENNReal.ofReal (π / 2) * C * A := by
  have := ContinuousSMul.isScalarTower_real 𝕜 E
  have hr : 1 ≤ r := ENNReal.HolderConjugate.one_le r q
  -- It suffices to bound the sign norm of every rotation of `x`, tested against the real dual.
  refine hu.lawNorm_le_of_forall_rotation x fun z hz ↦ ?_
  rw [← eLpNorm_sum_walsh_singleton_smul_eq_lawNorm]
  refine AEStronglyMeasurable.eLpNorm_le_of_forall_enorm_integral_apply_le
    (𝕜 := ℝ) (Y := ⊤) (q' := r) (fun y t ht ↦ ?_) .of_discrete fun G _ _ ↦ ?_
  · obtain ⟨φ, hφ, hφy⟩ := exists_dual_vector'' ℝ y
    exact ⟨φ, Submodule.mem_top, hφ, by simpa [hφy] using ht⟩
  -- Only the first-order Walsh coefficients of `G` contribute.
  let g (i : ι) : StrongDual 𝕜 E := StrongDual.extendRCLikeₗᵢ (walshCoeff G {i})
  have hpair : ∫ ω, G ω (∑ i, walsh {i} ω • z i • x i) ∂uniformOn Set.univ =
      RCLike.re (∑ i, (z • g) i (x i)) := by
    have hG : MemLp G (ENNReal.conjExponent 2) (uniformOn Set.univ) := .of_discrete
    refine (sum_integral_smul_apply (𝕜 := ℝ) (p := 2) (a := fun i ↦ walsh {i})
      (fun _ ↦ .of_discrete) hG fun i ↦ z i • x i).symm.trans ?_
    rw [_root_.map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← walshCoeff_eq_integral, Pi.smul_apply', _root_.smul_apply, ← map_smul]
    simp only [g, StrongDual.extendRCLikeₗᵢ_apply, StrongDual.re_extendRCLike_apply]
  have hnorm : lawNorm rademacherMeasure r g =
      lawNorm rademacherMeasure r (fun i ↦ walshCoeff G {i}) := by
    simpa only [g, LinearIsometryEquiv.coe_toLinearIsometry] using
      (StrongDual.extendRCLikeₗᵢ (𝕜 := 𝕜) (F := E)).toLinearIsometry.lawNorm_comp
        fun i ↦ walshCoeff G {i}
  calc ‖∫ ω, G ω (∑ i, walsh {i} ω • z i • x i) ∂uniformOn Set.univ‖ₑ
      ≤ ‖∑ i, (z • g) i (x i)‖ₑ := by
        rw [hpair, ← ofReal_norm, ← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal (RCLike.norm_re_le_norm _)
    _ ≤ A * lawNorm u r g := by
        rw [← lawNorm_smul_of_forall_norm_eq_one hu.symmetricLaw hz g]
        exact h _
    _ ≤ A * (ENNReal.ofReal (π / 2) * lawNorm rademacherMeasure r g) := by
        gcongr
        exact hu.lawNorm_le_pi_div_two_mul_rademacherMeasure hr g
    _ = A * (ENNReal.ofReal (π / 2) *
          eLpNorm (rademacherProjection G) r (uniformOn Set.univ)) := by
        rw [eLpNorm_rademacherProjection_eq_lawNorm, hnorm]
    _ ≤ A * (ENNReal.ofReal (π / 2) * (C * eLpNorm G r (uniformOn Set.univ))) := by
        gcongr
        exact (rademacherProjection_bound_dual_iff (p := q) (q := r)).2 hC G
    _ = _ := by ring

end MeasureTheory.Measure
