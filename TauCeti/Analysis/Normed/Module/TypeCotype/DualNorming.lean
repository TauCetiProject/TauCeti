/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.BooleanCube.RademacherProjection
public import TauCeti.Analysis.Normed.Module.TypeCotype.Basic
public import TauCeti.Probability.RandomSums.CoefficientLaw
import Mathlib.Analysis.Normed.Module.RCLike.Extend
import TauCeti.Analysis.Normed.Module.RademacherSum.Projection
import TauCeti.Analysis.Normed.Module.TypeCotype.RademacherProjection
import TauCeti.MeasureTheory.Function.Lp.Duality.Norming
import TauCeti.Probability.RandomSums.Norm.Map
import TauCeti.Probability.RandomSums.Norm.Realification
import TauCeti.Probability.RandomSums.Norm.Symmetric

/-!
# Random norms and dual tuples on spaces of nontrivial type

Let `u` be a unit probability law on `𝕜 = ℝ` or `ℂ`, such as uniform signs or phases, and let `q`
and `r` be conjugate exponents. Hölder's inequality bounds the pairing `∑ i, fᵢ(xᵢ)` of a tuple of
vectors with a tuple of functionals by the product of their random norms of orders `q` and `r`
(`MeasureTheory.Measure.IsUnitLaw.enorm_sum_apply_le_lawNorm_mul`). On a space whose first-order
Rademacher projections are bounded the pairing also controls the random norm from above:

* `TauCeti.TypeCotype.lawNorm_le_mul_of_forall_enorm_sum_apply_le`: if the projection on the cube
  `ι → ZMod 2` has norm at most `C` on `L^q(E)` and `|∑ i, fᵢ(xᵢ)| ≤ A ‖∑ i, uᵢ fᵢ‖_r` for all
  tuples of functionals, then `‖∑ i, uᵢ xᵢ‖_q ≤ (π / 2) C A`;
* `TauCeti.TypeCotype.exists_forall_lawNorm_le_mul_of_tau_lt_top`: if `E` has type `p > 1` for `u`,
  this holds for `1 < q < ∞` with one constant for all finite tuples.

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

open MeasureTheory MeasureTheory.Measure ProbabilityTheory TauCeti.Probability
open scoped ENNReal NNReal Real

namespace TauCeti.TypeCotype

variable {ι 𝕜 E : Type*} [Fintype ι] [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {u : Measure 𝕜} [IsProbabilityMeasure u] {p q r s : ℝ≥0∞}

/-- **Dual tuples norm random sums if the Rademacher projection is bounded.** Let `u` be a unit
probability law, let `q` and `r` be conjugate exponents, and suppose that the first-order
Rademacher projection on `E`-valued functions on the cube `ι → ZMod 2` has norm at most `C` on
`L^q`. If the pairing of a tuple `x` with every tuple `f` of functionals is at most `A` times the
random norm of `f` of order `r`, then the random norm of `x` of order `q` is at most
`(π / 2) C A`. The endpoint exponents are included. -/
theorem lawNorm_le_mul_of_forall_enorm_sum_apply_le [DecidableEq ι] [NormedSpace ℝ E]
    [IsScalarTower ℝ 𝕜 E] [q.HolderConjugate r] (hu : IsUnitLaw u) {C A : ℝ≥0∞}
    (hC : ∀ f : (ι → ZMod 2) → E, eLpNorm (rademacherProjection f) q (uniformOn Set.univ) ≤
      C * eLpNorm f q (uniformOn Set.univ)) {x : ι → E}
    (h : ∀ f : ι → StrongDual 𝕜 E, ‖∑ i, f i (x i)‖ₑ ≤ A * lawNorm u r f) :
    lawNorm u q x ≤ ENNReal.ofReal (π / 2) * C * A := by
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
    have hcoeff (i : ι) : walshCoeff G {i} (z i • x i) =
        ∫ ω, walsh {i} ω • G ω (z i • x i) ∂uniformOn Set.univ := by
      have h := LinearMap.map_walshCoeff
        (ContinuousLinearMap.apply ℝ ℝ (z i • x i)).toLinearMap G {i}
      rw [walshCoeff_eq_expect_mul_walsh] at h
      simpa only [integral_uniformOn_univ_eq_expect, smul_eq_mul, ContinuousLinearMap.coe_coe,
        ContinuousLinearMap.apply_apply, mul_comm (walsh {i} _)] using h
    simp only [_root_.map_sum, map_smul]
    rw [integral_finsetSum _ fun i _ ↦ .of_finite]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← hcoeff]
    rw [Pi.smul_apply', _root_.smul_apply, ← map_smul]
    exact (StrongDual.re_extendRCLike_apply (𝕜 := 𝕜) (walshCoeff G {i}) (z i • x i)).symm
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
        rw [eLpNorm_rademacherProjection_eq_lawNorm]
        exact congrArg (fun a ↦ A * (ENNReal.ofReal (π / 2) * a)) (LinearIsometry.lawNorm_comp
          (StrongDual.extendRCLikeₗᵢ (𝕜 := 𝕜) (F := E)).toLinearIsometry _)
    _ ≤ A * (ENNReal.ofReal (π / 2) * (C * eLpNorm G r (uniformOn Set.univ))) := by
        gcongr
        exact (rademacherProjection_bound_dual_iff (p := q) (q := r)).2 hC G
    _ = _ := by ring

/-- **Dual tuples norm random sums on spaces of nontrivial type.** Let `u` be a unit probability
law, let `E` have finite type constant for `u` at some sequence exponent `p > 1` and some random
moment `s ≥ 1`, and let `q` and `r` be conjugate exponents with `1 < q < ∞`. Then there is a finite
constant `K` such that every finite tuple `x` in `E`, whose pairing with each tuple `f` of
functionals is at most `A` times the random norm of `f` of order `r`, has random norm of order `q`
at most `K A`. This is a form of K-convexity of spaces of nontrivial type. -/
theorem exists_forall_lawNorm_le_mul_of_tau_lt_top [q.HolderConjugate r] (hu : IsUnitLaw u)
    (hp : 1 < p) (hs : 1 ≤ s) (ht : tau E u p s < ∞) (hq : 1 < q) (hq' : q ≠ ∞) :
    ∃ K : ℝ≥0, ∀ (n : ℕ) (x : Fin n → E) (A : ℝ≥0∞),
      (∀ f : Fin n → StrongDual 𝕜 E, ‖∑ i, f i (x i)‖ₑ ≤ A * lawNorm u r f) →
        lawNorm u q x ≤ K * A := by
  let := NormedSpace.restrictScalars ℝ 𝕜 E
  let := IsScalarTower.restrictScalars ℝ 𝕜 E
  have ht' : tau E rademacherMeasure p s < ∞ :=
    (tau_le_mul_of_lawNorm_le fun _ ↦ hu.lawNorm_rademacherMeasure_le_pi_div_two_mul
      hs).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ht)
  obtain ⟨C, hC⟩ := exists_uniform_rademacherProjection_bound_of_tau_lt_top hp
    (one_pos.trans_le hs).ne' ht' hq hq'
  exact ⟨(π / 2).toNNReal * C, fun n x A h ↦ by
    simpa only [ENNReal.coe_mul, ENNReal.ofNNReal_toNNReal] using
      lawNorm_le_mul_of_forall_enorm_sum_apply_le hu (hC n) h⟩

end TauCeti.TypeCotype
