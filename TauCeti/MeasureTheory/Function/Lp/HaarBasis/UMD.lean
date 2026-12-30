/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.Lp.HaarBasis.Bochner
public import TauCeti.Analysis.Normed.Module.UMD.Martingale
import TauCeti.Analysis.Normed.Module.UMD.FiniteRepresentability
import TauCeti.MeasureTheory.Function.Lp.HaarBasis.Martingale
import TauCeti.MeasureTheory.Function.LpSeminorm.Comp
import TauCeti.MeasureTheory.Function.LpSeminorm.PhaseContraction

/-!
# UMD bounds for Banach-valued Haar sums

A UMD cube bound controls every finite multiplier of the Haar expansion on the unit
interval with the same constant, including the mean component. Coefficients in the
closed scalar unit disk may differ between intervals in the same generation. The
estimates apply both to arbitrary vector coefficients and to the Haar coefficients of
any Bochner Lᵖ function; no mean-zero assumption is needed.

The ordered Haar partial sums are dyadic conditional expectations. Their scalar
martingale transforms multiply one Haar component at a time, including the initial
expectation. The general-filtration estimate
`TauCeti.UMD.CubeBound.eLpNorm_scalarTransform_le_of_martingaleOnCover` therefore retains
the cube constant. Finite phase contraction gives arbitrary coefficients in the closed
scalar unit disk.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, §4.2, pp. 287–290.
-/

public noncomputable section

open MeasureTheory Filter
open scoped ENNReal NNReal Topology unitInterval

namespace TauCeti.unitInterval

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [NormedSpace 𝕜 E]
  {p : ℝ≥0∞} {C : ℝ≥0}

private theorem eLpNorm_sum_range_haarFun_phase_haarCoeff_le [CompleteSpace E]
    (hC : UMD.CubeBound 𝕜 E p C) (hp1 : 1 ≤ p) (hp : p ≠ ∞)
    {f : I → E} (hf : MemLp f p) (N : ℕ) (c : ℕ → 𝕜) (hc : ∀ k, ‖c k‖ = 1) :
    eLpNorm (fun x : I ↦ ∑ k ∈ Finset.range N,
      haarFun k x • c k • haarCoeff f k) p volume ≤ C * eLpNorm f p volume := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  let F := dyadicFiltration.comp (τ := fun j : ℕ ↦ j + 1) (monotone_id.add_const 1)
  have heq (j : ℕ) :
      (fun x : I ↦ ∑ k ∈ Finset.range (j + 1), haarFun k x • haarCoeff f k) =ᵐ[volume]
        volume[f | F j] :=
    by simpa only [F, Filtration.comp_apply] using
      sum_range_haarFun_smul_haarCoeff_ae_eq_condExp (N := j + 1)
        (hf.integrable hp1) (Nat.succ_pos j)
  have ht := hC.eLpNorm_scalarTransform_le_of_martingaleOnCover
    (martingale_condExp f F volume).martingaleOnCover hp1 hp c (fun j _ ↦ hc j) (n := N - 1)
  have htrans := scalarTransform_congr_ae (fun j _ ↦ c j)
    (fun j _ ↦ (heq j).symm) (n := N - 1)
  rw [scalarTransform_sum_range_haarFun_smul, Nat.sub_add_cancel hN] at htrans
  rw [eLpNorm_congr_ae htrans] at ht
  exact ht.trans (mul_le_mul' le_rfl (eLpNorm_condExp_le_eLpNorm f hp1))

/-- Finite contractive multipliers of the Haar coefficients of any Bochner function
have norm at most its UMD cube bound times the input norm. The mean component is
included, and different intervals in one generation may have different coefficients. -/
theorem _root_.TauCeti.UMD.CubeBound.eLpNorm_sum_haarFun_smul_smul_haarCoeff_le
    [CompleteSpace E] (hC : UMD.CubeBound 𝕜 E p C) (hp1 : 1 ≤ p) (hp : p ≠ ∞)
    {f : I → E} (hf : MemLp f p)
    (s : Finset ℕ) (a : ℕ → 𝕜) (ha : ∀ k ∈ s, ‖a k‖ ≤ 1) :
    eLpNorm (fun x : I ↦ ∑ k ∈ s, haarFun k x • a k • haarCoeff f k) p volume ≤
      C * eLpNorm f p volume := by
  classical
  let t := Finset.range (s.sup id + 1)
  have hsub : s ⊆ t := Finset.subset_range_sup_succ s
  have hphase (c : ℕ → 𝕜) (hc : ∀ k, ‖c k‖ = 1) :
      eLpNorm (∑ k ∈ t, c k • (fun x : I ↦ haarFun k x • haarCoeff f k)) p volume ≤
        C * eLpNorm f p volume := by
    simpa only [Finset.sum_fn, Pi.smul_apply, smul_comm (c _) (_ : ℝ)] using
      eLpNorm_sum_range_haarFun_phase_haarCoeff_le hC hp1 hp hf (s.sup id + 1) c hc
  have h := eLpNorm_sum_const_smul_le_of_forall_norm_eq_one hp1
    (s := t) (fun k _ ↦ (memLp_haarFun ∞ k).smul (memLp_const (p := p) (haarCoeff f k)))
    hphase (t := 1) (a := fun k ↦ if k ∈ s then a k else 0)
    (fun k _ ↦ by split_ifs with hk <;> simp [ha, hk])
  simp only [Finset.sum_fn, Pi.smul_apply, Pi.smul_apply'] at h
  simpa only [smul_comm (_ : 𝕜) (_ : ℝ),
    ite_smul, smul_ite, zero_smul, smul_zero, Finset.sum_ite_mem,
    Finset.inter_eq_right.mpr hsub,
    ENNReal.coe_one, one_mul] using h

/-- Contractive multipliers constant on each of finitely many distinct Haar levels
on the unit interval are bounded by the UMD cube constant. -/
theorem _root_.TauCeti.UMD.CubeBound.eLpNorm_sum_smul_haar_level_le
    {ι : Type*} [CompleteSpace E] (hB : UMD.CubeBound 𝕜 E p C) (hp : 1 ≤ p) (ht : p ≠ ∞)
    {g : I → E} (hg : MemLp g p volume) (s : Finset ι) (l : ι → ℕ)
    (hl : Set.InjOn l s) (c : ι → 𝕜) (hc : ∀ i ∈ s, ‖c i‖ ≤ 1) :
    eLpNorm (fun t ↦ ∑ i ∈ s, c i • ∑ n ∈ Finset.Ico (2 ^ l i) (2 ^ (l i + 1)),
      haarFun n t • haarCoeff g n) p volume ≤ C * eLpNorm g p volume := by
  classical
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  have := hs.to_type
  let J (i : ι) := Finset.Ico (2 ^ l i) (2 ^ (l i + 1))
  have hlog (i : ι) (n : ℕ) (hn : n ∈ J i) : Nat.log 2 n = l i :=
    Nat.log_eq_of_pow_le_of_lt_pow (Finset.mem_Ico.mp hn).1 (Finset.mem_Ico.mp hn).2
  have hd : Set.PairwiseDisjoint (↑s) J := by
    intro i hi j hj hij
    exact Finset.disjoint_left.mpr fun n hni hnj ↦
      hij (hl hi hj ((hlog i n hni).symm.trans (hlog j n hnj)))
  let a (n : ℕ) := c (Function.invFunOn l s (Nat.log 2 n))
  have ha (i) (hi : i ∈ s) (n) (hn : n ∈ J i) : a n = c i := by
    dsimp only [a]
    rw [hlog i n hn, hl.leftInvOn_invFunOn hi]
  have hb (n) (hn : n ∈ s.biUnion J) : ‖a n‖ ≤ 1 := by
    obtain ⟨i, hi, hn⟩ := Finset.mem_biUnion.mp hn
    rw [ha i hi n hn]
    exact hc i hi
  refine le_of_eq_of_le ?_ (hB.eLpNorm_sum_haarFun_smul_smul_haarCoeff_le hp ht hg _ a hb)
  congr 1
  funext t
  rw [Finset.sum_biUnion hd]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.smul_sum]
  exact Finset.sum_congr rfl fun n hn ↦ by rw [ha i hi n hn, smul_comm]

/-- A UMD cube bound controls all finite Haar multipliers with coefficients in the
scalar unit disk, including the mean component, with no change in constant.
No completeness assumption is needed on the fibre. -/
theorem _root_.TauCeti.UMD.CubeBound.eLpNorm_sum_haarFun_smul_le
    (hC : UMD.CubeBound 𝕜 E p C) (hp1 : 1 ≤ p) (hp : p ≠ ∞)
    (s : Finset ℕ) (v : ℕ → E) (a : ℕ → 𝕜) (ha : ∀ k ∈ s, ‖a k‖ ≤ 1) :
    eLpNorm (fun x : I ↦ ∑ k ∈ s, haarFun k x • a k • v k) p volume ≤
      C * eLpNorm (fun x : I ↦ ∑ k ∈ s, haarFun k x • v k) p volume := by
  let J := (UniformSpace.Completion.toComplₗᵢ : E →ₗᵢ[𝕜] UniformSpace.Completion E)
  let f : I → UniformSpace.Completion E := fun x ↦ ∑ k ∈ s, haarFun k x • J (v k)
  have hf : MemLp f p := memLp_finsetSum s fun k _ ↦
    (memLp_haarFun ∞ k).smul (memLp_const (p := p) (J (v k)))
  have hcoeff (k : ℕ) (hk : k ∈ s) : haarCoeff f k = J (v k) := by
    simp only [f, haarCoeff_finsetSum_haarFun_smul, ite_eq_left hk]
  have h := (UMD.cubeBound_completion_iff.mpr hC).eLpNorm_sum_haarFun_smul_smul_haarCoeff_le
    hp1 hp hf s a ha
  have heq : (fun x : I ↦ ∑ k ∈ s, haarFun k x • a k • haarCoeff f k) =
      fun x ↦ ∑ k ∈ s, haarFun k x • a k • J (v k) := by
    ext x
    exact Finset.sum_congr rfl fun k hk ↦ by rw [hcoeff k hk]
  rw [heq] at h
  let R := (UniformSpace.Completion.toComplₗᵢ : E →ₗᵢ[ℝ] UniformSpace.Completion E)
  have hmap (w : ℕ → E) :
      (fun x : I ↦ ∑ k ∈ s, haarFun k x • J (w k)) =
        fun x ↦ R (∑ k ∈ s, haarFun k x • w k) := by
    ext x
    simp only [map_sum, map_smul, J, R, UniformSpace.Completion.coe_toComplₗᵢ]
  simp only [← J.map_smul, f, hmap, LinearIsometry.eLpNorm_comp] at h
  exact h

end TauCeti.unitInterval
