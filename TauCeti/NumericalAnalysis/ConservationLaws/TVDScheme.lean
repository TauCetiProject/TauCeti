/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumericalAnalysis.ConservationLaws.ConservativeScheme
public import TauCeti.NumericalAnalysis.ConservationLaws.GridFunction
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.MetricSpace.Lipschitz
import TauCeti.Topology.Algebra.InfiniteSum.NatInt

/-!
# Contractive and total variation diminishing schemes

An operator `S` on real grid functions is an `ℓ¹` contraction on the data with values in a set
`I` (`TauCeti.IsL1ContractiveOn`) if `∑ ‖S v - S w‖ₑ ≤ ∑ ‖v - w‖ₑ` in `ℝ≥0∞`, total variation
diminishing on `I` (`TauCeti.IsTVDOn`) if `gridTV (S v) ≤ gridTV v`, and monotonicity preserving
on `I` (`TauCeti.IsMonotonicityPreservingOn`) if it maps monotone (antitone) data of finite
variation to monotone (antitone) grid functions. Monotonicity on `I` is written, as in
`TauCeti.NumericalAnalysis.ConservationLaws.MonotoneScheme`, as `MonotoneOn` the set
`Set.univ.pi fun _ ↦ I` of grid functions.

## Main results

* `TauCeti.conservativeUpdate_mem_Icc_of_monotoneOn`: a conservative update monotone on the data
  with values in `[m, M]` maps such data to such data.
* `TauCeti.isL1ContractiveOn_of_monotoneOn` (Crandall–Tartar): a conservative update with
  locally Lipschitz flux that is monotone on the data with values in `[m, M]` is an `ℓ¹`
  contraction there.
* `TauCeti.isTVDOn_of_isL1ContractiveOn`: an `ℓ¹` contraction that commutes with translation is
  total variation diminishing.
* `TauCeti.isMonotonicityPreservingOn_of_isTVDOn`: a total variation diminishing conservative
  update with continuous flux preserves monotonicity.

The monotonicity of the Lax–Friedrichs scheme under the CFL condition is
`TauCeti.monotoneOn_conservativeUpdate_laxFriedrichsFlux`.

## References

* H. Holden and N. H. Risebro, *Front Tracking for Hyperbolic Conservation Laws*, 2nd ed.,
  Springer, 2015: Lemma 2.13, p. 82 (Crandall–Tartar), Theorem 3.6, pp. 107–108.
* M. G. Crandall and L. Tartar, *Some relations between nonexpansive and order preserving
  mappings*, Proceedings of the American Mathematical Society 78 (1980), 385–390.
-/

public section

open Filter Set
open scoped ENNReal NNReal Topology

namespace TauCeti

section Properties

/-- A grid operator is an `ℓ¹` contraction on the data with values in `I`. -/
def IsL1ContractiveOn (S : (ℤ → ℝ) → ℤ → ℝ) (I : Set ℝ) : Prop :=
  ∀ v w : ℤ → ℝ, (∀ j, v j ∈ I) → (∀ j, w j ∈ I) →
    ∑' j, ‖S v j - S w j‖ₑ ≤ ∑' j, ‖v j - w j‖ₑ

/-- The defining condition of `IsL1ContractiveOn`. -/
theorem isL1ContractiveOn_iff {S : (ℤ → ℝ) → ℤ → ℝ} {I : Set ℝ} :
    IsL1ContractiveOn S I ↔ ∀ v w : ℤ → ℝ, (∀ j, v j ∈ I) → (∀ j, w j ∈ I) →
      ∑' j, ‖S v j - S w j‖ₑ ≤ ∑' j, ‖v j - w j‖ₑ :=
  Iff.rfl

/-- A grid operator is total variation diminishing on the data with values in `I`. -/
def IsTVDOn (S : (ℤ → ℝ) → ℤ → ℝ) (I : Set ℝ) : Prop :=
  ∀ v : ℤ → ℝ, (∀ j, v j ∈ I) → gridTV (S v) ≤ gridTV v

/-- The defining condition of `IsTVDOn`. -/
theorem isTVDOn_iff {S : (ℤ → ℝ) → ℤ → ℝ} {I : Set ℝ} :
    IsTVDOn S I ↔ ∀ v : ℤ → ℝ, (∀ j, v j ∈ I) → gridTV (S v) ≤ gridTV v :=
  Iff.rfl

/-- A grid operator preserves the monotonicity of data of finite variation with values
in `I`. -/
def IsMonotonicityPreservingOn (S : (ℤ → ℝ) → ℤ → ℝ) (I : Set ℝ) : Prop :=
  ∀ v : ℤ → ℝ, (∀ j, v j ∈ I) → gridTV v ≠ ⊤ →
    (Monotone v → Monotone (S v)) ∧ (Antitone v → Antitone (S v))

/-- The defining condition of `IsMonotonicityPreservingOn`. -/
theorem isMonotonicityPreservingOn_iff {S : (ℤ → ℝ) → ℤ → ℝ} {I : Set ℝ} :
    IsMonotonicityPreservingOn S I ↔ ∀ v : ℤ → ℝ, (∀ j, v j ∈ I) → gridTV v ≠ ⊤ →
      (Monotone v → Monotone (S v)) ∧ (Antitone v → Antitone (S v)) :=
  Iff.rfl

end Properties

section CrandallTartar

variable {p q : ℕ} {F : (Fin (p + q + 1) → ℝ) → ℝ} {μ : ℝ}

/-- A conservative update monotone on the data with values in `[m, M]` maps such data to such
data, since constants are fixed points. -/
theorem conservativeUpdate_mem_Icc_of_monotoneOn {m M : ℝ}
    (hmono : MonotoneOn (conservativeUpdate p q F μ) (univ.pi fun _ ↦ Icc m M))
    {v : ℤ → ℝ} (hv : ∀ j, v j ∈ Icc m M) (j : ℤ) : conservativeUpdate p q F μ v j ∈ Icc m M := by
  have hm : m ≤ M := (hv 0).1.trans (hv 0).2
  have hpi : v ∈ univ.pi fun _ ↦ Icc m M := fun j _ ↦ hv j
  constructor
  · simpa using hmono (fun _ _ ↦ ⟨le_rfl, hm⟩) hpi (fun i ↦ (hv i).1) j
  · simpa using hmono hpi (fun _ _ ↦ ⟨hm, le_rfl⟩) (fun i ↦ (hv i).2) j

/-- Conservation for a difference of bounded data: if `F` is `K`-Lipschitz on the states in a
set `s`, `v` and `w` take values in `s` and `v - w` is summable, then the differences of the
updates have the same sum as `v - w`. -/
private theorem hasSum_conservativeUpdate_sub {s : Set ℝ} {K : ℝ≥0}
    (hF : LipschitzOnWith K F (univ.pi fun _ ↦ s)) {v w : ℤ → ℝ} (hv : ∀ j, v j ∈ s)
    (hw : ∀ j, w j ∈ s) (hvw : Summable fun j ↦ ‖v j - w j‖) :
    HasSum (fun j ↦ conservativeUpdate p q F μ v j - conservativeUpdate p q F μ w j)
      (∑' j, (v j - w j)) := by
  set g : ℤ → ℝ := fun j ↦ numericalFlux p q F v j - numericalFlux p q F w j
  set t : ℤ → ℝ := fun j ↦ ∑ i : Fin (p + q + 1), ‖v (j - p + i) - w (j - p + i)‖
  have ht : Summable t := summable_sum fun i _ ↦
    hvw.comp_injective fun _ _ h ↦ by simpa using h
  have hg : Summable g := by
    refine Summable.of_norm_bounded (ht.mul_left (K : ℝ)) fun j ↦ ?_
    simp only [g, t, numericalFlux_def]
    have h := hF.norm_sub_le (x := fun i ↦ v (j - p + i)) (y := fun i ↦ w (j - p + i))
      (fun i _ ↦ hv _) (fun i _ ↦ hw _)
    refine h.trans (mul_le_mul_of_nonneg_left ?_ K.coe_nonneg)
    exact (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)).2 fun i ↦
      Finset.single_le_sum (f := fun i : Fin (p + q + 1) ↦ ‖v (j - p + i) - w (j - p + i)‖)
        (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ i)
  have hlim := hg.tendsto_cofinite_zero
  rw [Int.cofinite_eq, tendsto_sup] at hlim
  have hd := (hg.sub (hg.comp_injective (sub_left_injective (b := (1 : ℤ))))).hasSum_int_sub_sub_one
    hlim.2 hlim.1
  rw [sub_self] at hd
  have h := hvw.of_norm.hasSum.sub (hd.mul_left μ)
  rw [mul_zero, sub_zero] at h
  refine h.congr_fun fun j ↦ ?_
  simp only [conservativeUpdate_def, g]
  ring

/-- **Crandall–Tartar.** A conservative update with locally Lipschitz flux that is monotone on
the data with values in `[m, M]` is an `ℓ¹` contraction there. -/
theorem isL1ContractiveOn_of_monotoneOn (hF : LocallyLipschitz F) {m M : ℝ}
    (hmono : MonotoneOn (conservativeUpdate p q F μ) (univ.pi fun _ ↦ Icc m M)) :
    IsL1ContractiveOn (conservativeUpdate p q F μ) (Icc m M) := by
  intro v w hv hw
  set S := conservativeUpdate p q F μ
  by_cases htop : ∑' j, ‖v j - w j‖ₑ = ⊤
  · exact htop ▸ le_top
  have hs : Summable fun j ↦ |v j - w j| := by
    simpa only [Real.norm_eq_abs] using tsum_eNorm_ne_top_iff_summable_norm.1 htop
  obtain ⟨K, hK⟩ := hF.locallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (isCompact_univ_pi fun _ ↦ isCompact_Icc)
  have hsup (j : ℤ) : (v ⊔ w) j ∈ Icc m M := ⟨le_sup_of_le_left (hv j).1, sup_le (hv j).2 (hw j).2⟩
  have hinf (j : ℤ) : (v ⊓ w) j ∈ Icc m M := ⟨le_inf (hv j).1 (hw j).1, inf_le_left.trans (hv j).2⟩
  have hdiff (j : ℤ) : (v ⊔ w) j - (v ⊓ w) j = |v j - w j| := by
    simp only [Pi.sup_apply, Pi.inf_apply, max_sub_min_eq_abs']
  have hsum := hasSum_conservativeUpdate_sub (μ := μ) hK hsup hinf
    (hs.abs.congr fun j ↦ by rw [Real.norm_eq_abs, hdiff])
  simp only [hdiff] at hsum
  have hpi {u : ℤ → ℝ} (hu : ∀ j, u j ∈ Icc m M) : u ∈ univ.pi fun _ ↦ Icc m M := fun j _ ↦ hu j
  have hle (j : ℤ) : |S v j - S w j| ≤ S (v ⊔ w) j - S (v ⊓ w) j := by
    have h₁ := hmono (hpi hv) (hpi hsup) le_sup_left j
    have h₂ := hmono (hpi hw) (hpi hsup) le_sup_right j
    have h₃ := hmono (hpi hinf) (hpi hv) inf_le_left j
    have h₄ := hmono (hpi hinf) (hpi hw) inf_le_right j
    exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩
  calc ∑' j, ‖S v j - S w j‖ₑ ≤ ∑' j, ENNReal.ofReal (S (v ⊔ w) j - S (v ⊓ w) j) :=
        tsum_le_tsum fun j ↦ by
          rw [Real.eNorm_eq_ofReal_abs]
          exact ENNReal.ofReal_le_ofReal (hle j)
    _ = ∑' j, ‖v j - w j‖ₑ := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun j ↦ (abs_nonneg _).trans (hle j)) hsum.summable,
        hsum.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun j ↦ abs_nonneg _) hs]
      simp only [Real.eNorm_eq_ofReal_abs]

end CrandallTartar

/-- An `ℓ¹` contraction that commutes with translation is total variation diminishing. -/
theorem isTVDOn_of_isL1ContractiveOn {S : (ℤ → ℝ) → ℤ → ℝ} {I : Set ℝ}
    (hS : ∀ v j, S (fun i ↦ v (i + 1)) j = S v (j + 1)) (hL : IsL1ContractiveOn S I) :
    IsTVDOn S I := by
  intro v hv
  simpa only [gridTV_def, hS] using hL (fun i ↦ v (i + 1)) v (fun j ↦ hv _) hv

section MonotonicityPreserving

/-- A real grid function with summable jumps converges at `+∞`. -/
private theorem exists_tendsto_atTop_of_summable {v : ℤ → ℝ}
    (hv : Summable fun j ↦ ‖v (j + 1) - v j‖) : ∃ B, Tendsto v atTop (𝓝 B) := by
  have hn : Summable fun n : ℕ ↦ dist (v n) (v (n.succ : ℕ)) :=
    (hv.comp_injective Nat.cast_injective).congr fun n ↦ by
      rw [Function.comp_apply, dist_comm, Real.dist_eq, Real.norm_eq_abs, Nat.cast_succ]
  obtain ⟨B, hB⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_summable_dist hn)
  refine ⟨B, ?_⟩
  rw [← Nat.map_cast_int_atTop, tendsto_map'_iff]
  exact hB

/-- A real grid function of finite variation converges at `±∞`. -/
private theorem exists_tendsto_of_gridTV_ne_top {v : ℤ → ℝ} (hv : gridTV v ≠ ⊤) :
    ∃ A B, Tendsto v atBot (𝓝 A) ∧ Tendsto v atTop (𝓝 B) := by
  rw [gridTV_def, tsum_eNorm_ne_top_iff_summable_norm] at hv
  obtain ⟨B, hB⟩ := exists_tendsto_atTop_of_summable hv
  have hv' : Summable fun j ↦ ‖v (-(j + 1)) - v (-j)‖ := by
    refine (hv.comp_injective (i := fun j : ℤ ↦ -j - 1) fun a b h ↦ by linarith [h]).congr
      fun j ↦ ?_
    rw [Function.comp_apply, sub_add_cancel, neg_add', norm_sub_rev]
  obtain ⟨A, hA⟩ := exists_tendsto_atTop_of_summable (v := fun j ↦ v (-j)) hv'
  exact ⟨A, B, (hA.comp tendsto_neg_atBot_atTop).congr fun j ↦ by
    rw [Function.comp_apply, neg_neg], hB⟩

/-- The jumps of a grid function with limits `A` at `-∞` and `B` at `+∞` that are summable
add up to `B - A`. -/
private theorem hasSum_sub_of_tendsto {v : ℤ → ℝ} {A B : ℝ} (hA : Tendsto v atBot (𝓝 A))
    (hB : Tendsto v atTop (𝓝 B)) (hv : Summable fun j ↦ v (j + 1) - v j) :
    HasSum (fun j ↦ v (j + 1) - v j) (B - A) := by
  have h := (hv.congr fun j ↦ by rw [sub_add_cancel]).hasSum_int_sub_sub_one
    (g := fun j ↦ v (j + 1))
    (hB.comp (tendsto_atTop_add_const_right _ _ tendsto_id))
    (hA.comp (tendsto_atBot_add_const_right _ _ tendsto_id))
  simpa only [sub_add_cancel] using h

/-- A grid function with limits `A` at `-∞` and `B` at `+∞` whose variation is at most
`B - A` is monotone. -/
private theorem monotone_of_gridTV_le {w : ℤ → ℝ} {A B : ℝ} (hA : Tendsto w atBot (𝓝 A))
    (hB : Tendsto w atTop (𝓝 B)) (hT : gridTV w ≤ ENNReal.ofReal (B - A)) : Monotone w := by
  have he : Summable fun j ↦ |w (j + 1) - w j| := by
    have h0 : gridTV w ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hT
    rw [gridTV_def, tsum_eNorm_ne_top_iff_summable_norm] at h0
    simpa only [Real.norm_eq_abs] using h0
  have hsum := hasSum_sub_of_tendsto hA hB he.of_abs
  rw [gridTV_def] at hT
  simp only [Real.eNorm_eq_ofReal_abs] at hT
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ abs_nonneg _) he, ← hsum.tsum_eq,
    ENNReal.ofReal_le_ofReal_iff'] at hT
  have hle : ∑' j, |w (j + 1) - w j| ≤ ∑' j, (w (j + 1) - w j) := by
    rcases hT with hT | hT
    · exact hT
    · have : 0 ≤ ∑' j, |w (j + 1) - w j| := tsum_nonneg fun _ ↦ abs_nonneg _
      have h₂ : ∑' j, -|w (j + 1) - w j| ≤ ∑' j, (w (j + 1) - w j) :=
        Summable.tsum_le_tsum (fun _ ↦ neg_abs_le _) he.neg he.of_abs
      rw [tsum_neg] at h₂
      linarith
  refine monotone_int_of_le_succ fun j ↦ ?_
  have hj := (he.sub he.of_abs).le_tsum j fun _ _ ↦ sub_nonneg.2 (le_abs_self _)
  rw [Summable.tsum_sub he he.of_abs] at hj
  have : |w (j + 1) - w j| = w (j + 1) - w j := by linarith [le_abs_self (w (j + 1) - w j)]
  linarith [abs_eq_self.1 this]

/-- The variation of `-v` is the variation of `v`. -/
private theorem gridTV_neg (v : ℤ → ℝ) : gridTV (fun j ↦ -v j) = gridTV v := by
  simp only [gridTV_def, ← neg_sub', eNorm_neg]

/-- The variation of a monotone grid function with limits `A` at `-∞` and `B` at `+∞`
is `B - A`. -/
private theorem gridTV_eq_of_monotone {v : ℤ → ℝ} (hmono : Monotone v) (hv : gridTV v ≠ ⊤)
    {A B : ℝ} (hA : Tendsto v atBot (𝓝 A)) (hB : Tendsto v atTop (𝓝 B)) :
    gridTV v = ENNReal.ofReal (B - A) := by
  have hnn (j : ℤ) : 0 ≤ v (j + 1) - v j := sub_nonneg.2 (hmono (Int.le_add_one le_rfl))
  rw [gridTV_def, tsum_eNorm_ne_top_iff_summable_norm] at hv
  have hs : Summable fun j ↦ v (j + 1) - v j := hv.of_norm
  rw [gridTV_def, ← (hasSum_sub_of_tendsto hA hB hs).tsum_eq,
    ENNReal.ofReal_tsum_of_nonneg hnn hs]
  simp only [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hnn _)]

variable {p q : ℕ} {F : (Fin (p + q + 1) → ℝ) → ℝ} {μ : ℝ}

/-- For a continuous flux, the conservative update has the limits of the data at `±∞`. -/
private theorem tendsto_conservativeUpdate {l : Filter ℤ} (hl : ∀ c : ℤ, Tendsto (· + c) l l)
    (hF : Continuous F) {v : ℤ → ℝ} {B : ℝ} (hv : Tendsto v l (𝓝 B)) :
    Tendsto (conservativeUpdate p q F μ v) l (𝓝 B) := by
  have hst (c : ℤ) : Tendsto (fun j ↦ fun i : Fin (p + q + 1) ↦ v (j + c - p + i)) l
      (𝓝 fun _ ↦ B) :=
    tendsto_pi_nhds.2 fun i ↦ ((hv.comp (hl (c - p + i))).congr fun j ↦ by
      simp only [Function.comp_apply]
      ring_nf)
  have h := hv.sub ((((hF.tendsto _).comp (hst 0)).sub ((hF.tendsto _).comp (hst (-1)))).const_mul
    μ)
  rw [sub_self, mul_zero, sub_zero] at h
  refine h.congr fun j ↦ ?_
  simp only [conservativeUpdate_def, numericalFlux_def, Function.comp_apply, add_zero,
    ← sub_eq_add_neg]

/-- A total variation diminishing conservative update with continuous flux preserves
monotonicity. -/
theorem isMonotonicityPreservingOn_of_isTVDOn (hF : Continuous F) {I : Set ℝ}
    (hT : IsTVDOn (conservativeUpdate p q F μ) I) :
    IsMonotonicityPreservingOn (conservativeUpdate p q F μ) I := by
  intro v hv htop
  obtain ⟨A, B, hA, hB⟩ := exists_tendsto_of_gridTV_ne_top htop
  have hS := hT v hv
  have hA' := tendsto_conservativeUpdate (μ := μ)
    (fun c ↦ tendsto_atBot_add_const_right _ c tendsto_id) hF hA
  have hB' := tendsto_conservativeUpdate (μ := μ)
    (fun c ↦ tendsto_atTop_add_const_right _ c tendsto_id) hF hB
  refine ⟨fun hmono ↦ monotone_of_gridTV_le hA' hB' ?_, fun hanti ↦ ?_⟩
  · exact hS.trans (gridTV_eq_of_monotone hmono htop hA hB).le
  · have h := gridTV_eq_of_monotone hanti.neg ((gridTV_neg v).symm ▸ htop) hA.neg hB.neg
    rw [gridTV_neg] at h
    have := monotone_of_gridTV_le hA'.neg hB'.neg ((gridTV_neg _).trans_le (hS.trans h.le))
    simpa using this.neg

end MonotonicityPreserving

end TauCeti
