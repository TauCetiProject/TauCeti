/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.TypeCotype.Basic
public import TauCeti.Probability.RandomSums.CoefficientLaw
import TauCeti.Analysis.Normed.Lp.PiLp.Holder
import TauCeti.Analysis.Normed.Module.Dual.Helly
import TauCeti.Analysis.Normed.Module.FinitelyRepresentable.FinitePi
import TauCeti.Analysis.Normed.Module.TypeCotype.MissingBlocks
import TauCeti.Analysis.Normed.Module.TypeCotype.PiLp
import TauCeti.Analysis.Normed.Module.TypeCotype.Transport
import TauCeti.Data.ENNReal.Inv
import TauCeti.Analysis.SpecialFunctions.Pow.NNReal
import TauCeti.Topology.Instances.ENNReal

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
  let e := PiLp.basisFun 1 𝕜 ι
  let f := fun i ↦ T (e i)
  refine ENNReal.le_of_forall_one_lt_le_ofReal_pow_mul 1 fun d hd ↦ ?_
  refine typeAt_le_iff.mpr fun y ↦ ?_
  have lift (c : ι → 𝕜) : ∃ x : E, ‖x‖ ≤ d * ‖c‖ ∧ ∀ i, f i x = (b : 𝕜) * c i := by
    by_cases hc : c = 0
    · exact ⟨0, by simp [hc]⟩
    have h := (exists_norm_lt_and_forall_apply_eq_iff f (fun i ↦ (b : 𝕜) * c i)
      (norm_nonneg c)).mpr fun a ↦ by
        have he : ∑ i, a i • f i = T (WithLp.toLp 1 a) := by
          rw [← e.sum_repr (WithLp.toLp 1 a), _root_.map_sum]
          simp only [map_smul, f, e, PiLp.basisFun_repr]
        rw [he]
        simp_rw [mul_left_comm _ (b : 𝕜), ← Finset.mul_sum, norm_mul, RCLike.norm_ofReal,
          abs_of_pos hb]
        have hmul := PiLp.norm_sum_mul_le (WithLp.toLp 1 a) (WithLp.toLp ∞ c)
        rw [PiLp.norm_toLp] at hmul
        refine (mul_le_mul_of_nonneg_left hmul hb.le).trans ?_
        rw [← mul_assoc, mul_comm _ ‖c‖]
        exact mul_le_mul_of_nonneg_left (hT _).1 (norm_nonneg _)
    obtain ⟨x, hx, hfx⟩ := h (d * ‖c‖ - ‖c‖)
      (sub_pos.mpr (lt_mul_of_one_lt_left (norm_pos_iff.mpr hc) hd))
    exact ⟨x, by linarith, hfx⟩
  -- Lift the vectors separately. The lifts need not depend linearly on the data.
  choose x hx hfx using fun j ↦ lift (y j)
  have hsum (a : Fin n → 𝕜) : ‖∑ j, a j • y j‖ ≤ D * ‖∑ j, a j • x j‖ := by
    apply le_of_mul_le_mul_left _ hb
    conv_lhs => rw [← (RCLike.norm_ofReal (K := 𝕜) b).trans (abs_of_pos hb), ← norm_smul]
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦ ?_
    have he : ((b : 𝕜) • ∑ j, a j • y j) i = f i (∑ j, a j • x j) := by
      simp [Finset.sum_apply, Finset.mul_sum, hfx, mul_left_comm]
    rw [he]
    have hi : ‖f i‖ ≤ b * D := by simpa [f, e, mul_comm] using (hT (e i)).2
    rw [← mul_assoc]
    exact (f i).le_of_opNorm_le hi _
  have hseq := PiLp.norm_le_mul_of_forall_norm_le_mul
    (x := WithLp.toLp p x) (y := WithLp.toLp p y) hx
  refine (lawNorm_le_ofReal_mul_of_forall_norm_sum_le hsum ν s).trans
    ((mul_le_mul' le_rfl ((lawNorm_le_typeAt_mul (p := p) x).trans
      (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal hseq)))).trans_eq ?_)
  rw [ENNReal.ofReal_mul (zero_le_one.trans hd.le), ENNReal.ofReal_coe_nnreal, pow_one]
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
