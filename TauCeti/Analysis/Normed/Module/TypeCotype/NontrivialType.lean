/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.TypeCotype.Basic
public import TauCeti.Probability.RandomSums.CoefficientLaw
import TauCeti.Analysis.Normed.Module.Dual.Helly
import TauCeti.Analysis.Normed.Module.FinitelyRepresentable.FinitePi
import TauCeti.Analysis.Normed.Module.TypeCotype.MissingBlocks
import TauCeti.Analysis.Normed.Module.TypeCotype.PiLp
import TauCeti.Analysis.Normed.Module.TypeCotype.Transport
import TauCeti.Data.ENNReal.Inv
import TauCeti.Data.ENNReal.Mul
import TauCeti.Analysis.SpecialFunctions.Pow.NNReal

/-!
# Nontrivial type and duality

A real or complex normed space has nontrivial type if and only if its continuous dual
does. The two spaces need not have the same type exponent.

An embedding of a finite ℓ¹ space into the dual gives a quotient onto the corresponding
supremum space. Helly's criterion lifts each vector of a type test through this quotient,
so the type constant of the supremum space costs at most the distortion of the embedding.
Uniform ℓ¹ blocks in the dual would therefore give uniform type estimates on all finite
supremum spaces, hence also on all finite ℓ¹ spaces. Their coordinate vectors rule this
out at every exponent above one.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §§7.3–7.4, pp. 96–108 and 124–129.
-/

public section

open MeasureTheory MeasureTheory.Measure
open scoped ENNReal NNReal

namespace TauCeti.TypeCotype

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {ν : Measure 𝕜} {p s : ℝ≥0∞}

/-- An ℓ¹ block of distortion at most `D` in the dual bounds the type constant of the
corresponding supremum space by `D` times that of the primal space. The coefficient law
and random moment are arbitrary. -/
theorem typeAt_pi_le_of_dual_l1 {ι : Type*} [Fintype ι] [Fact (1 ≤ p)] {n : ℕ}
    {T : PiLp 1 (fun _ : ι ↦ 𝕜) →L[𝕜] StrongDual 𝕜 E} {b : ℝ} {D : ℝ≥0} (hb : 0 < b)
    (hT : ∀ x, b * ‖x‖ ≤ ‖T x‖ ∧ ‖T x‖ ≤ D * b * ‖x‖) :
    typeAt (ι → 𝕜) ν p s n ≤ D * typeAt E ν p s n := by
  classical
  lift b to ℝ≥0 using hb.le
  let e := PiLp.basisFun 1 𝕜 ι
  let f := fun i ↦ T (e i)
  have hf (a : ι → 𝕜) : b * ∑ i, ‖a i‖ ≤ ‖∑ i, a i • f i‖ := by
    have he : ∑ i, a i • f i = T (WithLp.toLp 1 a) := by
      rw [← e.sum_repr (WithLp.toLp 1 a), _root_.map_sum]
      simp only [map_smul, f, e, PiLp.basisFun_repr]
    simpa only [he, PiLp.norm_eq_of_L1] using (hT (WithLp.toLp 1 a)).1
  -- The coordinate map `x ↦ (f i x)` is a quotient map up to the distortion.
  refine ((LinearMap.pi fun i ↦ (f i).toLinearMap).typeAt_le_of_forall_exists_lift
    (M := D * b) (K := b⁻¹) (fun x ↦ ?_) fun d hd y ↦ ?_).trans_eq ?_
  · refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦ ?_
    exact (f i).le_of_opNorm_le (by simpa [f, e] using (hT (e i)).2) x
  · obtain ⟨x, hx, hfx⟩ := exists_mul_norm_le_and_forall_apply_eq hb hf hd y
    refine ⟨x, funext hfx, ?_⟩
    rw [NNReal.coe_inv, mul_right_comm, ← div_eq_mul_inv]
    exact (le_div_iff₀' hb).mpr hx
  · rw [← ENNReal.coe_inv_mul_mul_coe_mul (NNReal.coe_pos.mp hb).ne' D]
    ring

/-- If the dual contains all finite ℓ¹ spaces with uniformly bounded distortion, then the
primal space has infinite type constant at every exponent above one and every moment
at least one, provided the coefficient law is not concentrated at zero. -/
theorem tau_eq_top_of_forall_dual_l1 [IsProbabilityMeasure ν] (hν : eLpNorm id 1 ν ≠ 0)
    {D : ℝ≥0} (h : ∀ N : ℕ, ∃ (T : PiLp 1 (fun _ : Fin N ↦ 𝕜) →L[𝕜] StrongDual 𝕜 E)
      (b : ℝ), 0 < b ∧ ∀ x, b * ‖x‖ ≤ ‖T x‖ ∧ ‖T x‖ ≤ D * b * ‖x‖)
    (hp : 1 < p) (hs : 1 ≤ s) : tau E ν p s = ∞ := by
  have : Fact (1 ≤ p) := ⟨hp.le⟩
  by_contra hfin
  apply (ENNReal.mul_ne_top (by norm_num : (2 : ℝ≥0∞) ≠ ∞)
    (ENNReal.mul_ne_top (ENNReal.coe_ne_top (r := D)) hfin))
  refine ENNReal.eq_top_of_forall_mul_natCast_rpow_le
    (sub_pos.mpr (ENNReal.toReal_inv_lt_toReal_inv one_ne_zero hp)) hν fun m hm ↦ ?_
  -- Embed ℓ¹ of dimension m in a finite supremum space before applying the quotient bound.
  obtain ⟨N, S, hS⟩ := exists_continuousLinearMap_fin_pi 𝕜
    (PiLp 1 (fun _ : Fin m ↦ 𝕜)) (by norm_num : (1 : ℝ) < 2)
  obtain ⟨T, b, hb, hT⟩ := h N
  have hlo := eLpNorm_mul_rpow_le_typeAt_of_norm_sum_smul_eq (ν := ν) (p := p)
    (r := 1) (y := PiLp.basisFun 1 𝕜 (Fin m)) (fun a ↦ by
      simpa only [PiLp.basisFun_repr, PiLp.toLp_apply] using
        congrArg norm ((PiLp.basisFun 1 𝕜 (Fin m)).sum_repr (WithLp.toLp 1 a))) hm hs
  have hS' := S.toLinearMap.typeAt_le (K := 2) (M := 1) (ν := ν) (p := p)
    (s := s) (n := m) (fun x ↦ by simpa using (hS x).2)
    (fun x ↦ by simpa using (hS x).1)
  rw [ENNReal.coe_one, mul_one, ENNReal.coe_ofNat] at hS'
  exact (hlo.trans hS').trans (mul_le_mul' le_rfl ((typeAt_pi_le_of_dual_l1 hb hT).trans
    (mul_le_mul' le_rfl (typeAt_le_tau m))))

variable [IsProbabilityMeasure ν]

/-- Nontrivial type passes to the continuous dual, possibly with a smaller exponent.
One can choose the new exponent so that its matched type constant is at most five. -/
theorem exists_tau_dual_le_five (hν : IsUnitLaw ν) (hp : 1 < p) (hs : 1 ≤ s)
    (h : tau E ν p s < ∞) :
    ∃ q : ℝ≥0∞, 1 < q ∧ q ≤ 2 ∧ tau (StrongDual 𝕜 E) ν q q ≤ 5 := by
  have hmiss : ¬ ∀ N : ℕ, ∃ (T : PiLp 1 (fun _ : Fin N ↦ 𝕜) →L[𝕜] StrongDual 𝕜 E)
      (b : ℝ), 0 < b ∧ ∀ x, b * ‖x‖ ≤ ‖T x‖ ∧ ‖T x‖ ≤ (1 + 1) * b * ‖x‖ := by
    intro hall
    exact h.ne (tau_eq_top_of_forall_dual_l1 (D := 2)
      (by rw [hν.eLpNorm_id one_ne_zero]; exact one_ne_zero)
      (by simpa only [NNReal.coe_ofNat, one_add_one_eq_two] using hall) hp hs)
  obtain ⟨N, hN⟩ := not_forall.mp hmiss
  have hn : N ≠ 0 := by
    rintro rfl
    exact hN ⟨0, 1, one_pos, fun x ↦ by simp [Subsingleton.elim x 0]⟩
  let q := ENNReal.ofReal (1 + (1 / (50 * (N : ℝ))) ^ (N + 1))
  have hq : 1 < q := ENNReal.one_lt_ofReal.mpr (lt_add_of_pos_right _ (by positivity))
  exact ⟨min q 2, lt_min hq ENNReal.one_lt_two, min_le_right _ _,
    tau_le_five_of_not_exists_continuousLinearMap_l1 hν one_pos le_rfl hN (min_le_left _ _)⟩

/-- **Self-duality of nontrivial type.** For any unit probability law, a normed space
and its continuous dual have nontrivial type simultaneously. -/
theorem exists_tau_dual_lt_top_iff (hν : IsUnitLaw ν) :
    (∃ p : ℝ≥0∞, 1 < p ∧ p ≤ 2 ∧ tau (StrongDual 𝕜 E) ν p p < ∞) ↔
      ∃ p : ℝ≥0∞, 1 < p ∧ p ≤ 2 ∧ tau E ν p p < ∞ := by
  constructor
  · rintro ⟨p, hp, -, h⟩
    obtain ⟨q, hq, hq₂, hq'⟩ := exists_tau_dual_le_five hν hp hp.le h
    exact ⟨q, hq, hq₂, (NormedSpace.inclusionInDoubleDualLi 𝕜).tau_le.trans_lt
      (hq'.trans_lt (by simp))⟩
  · rintro ⟨p, hp, -, h⟩
    obtain ⟨q, hq, hq₂, hq'⟩ := exists_tau_dual_le_five hν hp hp.le h
    exact ⟨q, hq, hq₂, hq'.trans_lt (by simp)⟩

end TauCeti.TypeCotype
