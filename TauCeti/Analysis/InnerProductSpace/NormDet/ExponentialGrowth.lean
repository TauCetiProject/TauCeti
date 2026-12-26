/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.NormDet
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import TauCeti.Analysis.InnerProductSpace.Projection.MinAngle
import TauCeti.Analysis.Asymptotics.LogRate
import TauCeti.Analysis.InnerProductSpace.NormDet.Basic
import TauCeti.Analysis.InnerProductSpace.NormDet.Sup
import TauCeti.Order.SupIndep

/-!
# Exponential growth of volumes and angles along a splitting

Let `B n` be a sequence of injective linear maps of a finite-dimensional inner product space `E`,
and let `E` be the direct sum of finitely many subspaces `F i`. Suppose that `B n` grows on `F i` at
an exponential rate at most `r i`, and that the volume growth of `B n` on the whole space has the
largest rate that these bounds allow, namely `∑ i, dim (F i) * r i`. Then nothing is lost in any
partial sum: on `⨆ i ∈ I, F i` the volume growth has the rate `∑ i ∈ I, dim (F i) * r i`, and the
angle between the images of two such sums over disjoint sets of indices does not decrease
exponentially.

## Main results

* `LinearMap.tendsto_log_normDet_domRestrict_biSup`: the volume growth on partial sums.
* `LinearMap.tendsto_log_sin_minAngle_map_biSup`: the angles between partial sums are
  subexponential.

## References

* M. Viana, *Lectures on Lyapunov Exponents*, Cambridge Studies in Advanced Mathematics 145,
  Cambridge University Press, 2014, Section 4.3, pp. 53–59.
-/

public section

open Filter Module Topology TauCeti

namespace LinearMap

section Volume

variable {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [FiniteDimensional 𝕜 E] {B : ℕ → E →ₗ[𝕜] E} {F : ι → Submodule 𝕜 E} {r : ι → ℝ} {Λ : Finset ι}

/-- The logarithm of the volume growth of `B n` on a subspace, per unit of time. -/
private noncomputable def volumeRate (B : ℕ → E →ₗ[𝕜] E) (U : Submodule 𝕜 E) (n : ℕ) : ℝ :=
  (n : ℝ)⁻¹ * Real.log ((B n).domRestrict U).normDet

private theorem volumeRate_top (n : ℕ) :
    volumeRate B ⊤ n = (n : ℝ)⁻¹ * Real.log (B n).normDet := by
  rw [volumeRate, domRestrict, normDet_comp_of_finrank_eq _ _ (finrank_top 𝕜 E), normDet_subtype,
    mul_one]

omit [FiniteDimensional 𝕜 E] in
/-- Members of an independent family outside a set over which it spans contribute nothing to the
total rate. -/
private theorem sum_finrank_union [DecidableEq ι] (hF : iSupIndep F) (hFtop : ⨆ i ∈ Λ, F i = ⊤)
    (I : Finset ι) : ∑ i ∈ I ∪ Λ \ I, finrank 𝕜 (F i) * r i = ∑ i ∈ Λ, finrank 𝕜 (F i) * r i := by
  rw [Finset.union_sdiff_self_eq_union]
  refine (Finset.sum_subset Finset.subset_union_right fun i _ hi ↦ ?_).symm
  have h : F i = ⊥ := by_contra fun h ↦
    hi (Finset.mem_coe.1 (hF.mem_of_biSup_eq_top (s := (Λ : Set ι)) hFtop h))
  rw [h, finrank_bot, Nat.cast_zero, zero_mul]

variable (hB : ∀ n, Function.Injective (B n))
include hB

private theorem normDet_domRestrict_pos (U : Submodule 𝕜 E) (n : ℕ) :
    0 < ((B n).domRestrict U).normDet := by
  refine (normDet_nonneg _).lt_of_ne' ?_
  rw [Ne, normDet_eq_zero_iff_ker_ne_bot, not_not, ker_eq_bot]
  exact (hB n).comp Subtype.val_injective

/-- For disjoint `U` and `W` the volume rate on `U ⊔ W` exceeds the sum of those on `U` and on `W`
by at most `c / n`. -/
private theorem exists_volumeRate_sup_le {U W : Submodule 𝕜 E} (h : Disjoint U W) :
    ∃ c : ℝ, ∀ n : ℕ,
      volumeRate B (U ⊔ W) n ≤ c / n + (volumeRate B U n + volumeRate B W n) := by
  obtain ⟨C, hC, hle⟩ := exists_normDet_domRestrict_sup_le (F := E) h
  refine ⟨Real.log C, fun n ↦ ?_⟩
  have hU := normDet_domRestrict_pos hB U n
  have hW := normDet_domRestrict_pos hB W n
  have hlog := Real.log_le_log (normDet_domRestrict_pos hB _ n) (hle (B n) (hB n)).1
  rw [Real.log_mul hC.ne' (mul_pos hU hW).ne', Real.log_mul hU.ne' hW.ne'] at hlog
  rw [volumeRate, volumeRate, volumeRate, div_eq_inv_mul, ← mul_add, ← mul_add]
  gcongr

variable (hF : iSupIndep F) (hrate : ∀ i, ∀ ε > 0, ∃ C : ℝ, ∀ n : ℕ, ∀ v ∈ F i,
  ‖B n v‖ ≤ C * Real.exp (n * (r i + ε)) * ‖v‖)
include hrate

/-- The volume growth on `F i` is bounded by a power of the norm growth. -/
private theorem eventually_volumeRate_lt (i : ι) {b : ℝ} (hb : finrank 𝕜 (F i) * r i < b) :
    ∀ᶠ n in atTop, volumeRate B (F i) n < b := by
  set d := finrank 𝕜 (F i)
  set ε := (b - d * r i) / (d + 1)
  have hε0 : 0 < ε := div_pos (sub_pos.2 hb) (by positivity)
  obtain ⟨C, hC⟩ := hrate i ε hε0
  refine eventually_inv_mul_log_lt_of_le_mul_exp (C := C ^ d) (s := d * (r i + ε))
    (.of_forall (normDet_domRestrict_pos hB _)) (.of_forall fun n ↦ ?_) ?_
  · refine (normDet_le_pow_finrank_of_norm_le ((B n).domRestrict (F i)) fun v ↦
      hC n v v.property).trans_eq ?_
    rw [mul_pow, ← Real.exp_natCast_mul]
    change C ^ d * Real.exp (d * (n * (r i + ε))) = _
    ring_nf
  · have : ε * (d + 1) = b - d * r i := div_mul_cancel₀ _ (by positivity)
    linarith

include hF

/-- The volume growth on a partial sum has at most the rate given by the summands. -/
private theorem eventually_volumeRate_biSup_lt (I : Finset ι) {b : ℝ}
    (hb : ∑ i ∈ I, finrank 𝕜 (F i) * r i < b) :
    ∀ᶠ n in atTop, volumeRate B (⨆ i ∈ I, F i) n < b := by
  classical
  induction I using Finset.induction_on generalizing b with
  | empty =>
    refine .of_forall fun n ↦ lt_of_le_of_lt ?_ (Finset.sum_empty (M := ℝ) ▸ hb)
    have h0 : finrank 𝕜 (⨆ i ∈ (∅ : Finset ι), F i : Submodule 𝕜 E) = 0 := by simp
    refine mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (Real.log_nonpos (normDet_nonneg _) ?_)
    refine (normDet_le_pow_finrank_of_norm_le _ (c := 0) fun u ↦ ?_).trans_eq (by rw [h0, pow_zero])
    have := finrank_zero_iff.1 h0
    simp [Subsingleton.elim u 0]
  | insert i I hi ih =>
    rw [Finset.sum_insert hi] at hb
    obtain ⟨c, hc⟩ := exists_volumeRate_sup_le hB
      (hF.disjoint_biSup (y := (I : Set ι)) (mt Finset.mem_coe.1 hi))
    set δ := (b - (finrank 𝕜 (F i) * r i + ∑ i ∈ I, finrank 𝕜 (F i) * r i)) / 3 with hδ
    have hδ0 : 0 < δ := by linarith
    filter_upwards [eventually_volumeRate_lt hB hrate i (lt_add_of_pos_right _ hδ0),
      ih (lt_add_of_pos_right _ hδ0),
      (tendsto_const_div_atTop_nhds_zero_nat c).eventually_lt_const hδ0] with n h₁ h₂ h₃
    rw [Finset.iSup_insert]
    have h := hc n
    simp only [Finset.mem_coe] at h
    linarith

variable (hFtop : ⨆ i ∈ Λ, F i = ⊤) (hdet : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log (B n).normDet)
  atTop (𝓝 (∑ i ∈ Λ, finrank 𝕜 (F i) * r i)))
include hFtop hdet

/-- **Volume growth on partial sums of a splitting.** Let `B n` be injective linear maps of `E`, and
let `E` be the direct sum of the subspaces `F i` with `i` in the finite set `Λ`, the others being
zero: the family is independent and `⨆ i ∈ Λ, F i = ⊤`. Suppose that for every `i` and every `ε > 0`
there is `C` with `‖B n v‖ ≤ C e^(n (r i + ε)) ‖v‖` for all `n` and `v ∈ F i`, and that
`(1 / n) log (normDet (B n)) → ∑ i ∈ Λ, dim (F i) * r i`. Then for every finite set `I` of indices
the `normDet` of the restriction of `B n` to `⨆ i ∈ I, F i` has the exponential rate
`∑ i ∈ I, dim (F i) * r i`. -/
theorem tendsto_log_normDet_domRestrict_biSup (I : Finset ι) :
    Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ *
      Real.log ((B n).domRestrict (⨆ i ∈ I, F i)).normDet) atTop
      (𝓝 (∑ i ∈ I, finrank 𝕜 (F i) * r i)) := by
  classical
  refine tendsto_order.2 ⟨fun b hb ↦ ?_, fun b hb ↦ eventually_volumeRate_biSup_lt hB hF hrate I hb⟩
  -- The whole space is the sum of the parts over `I` and over the rest of `Λ`.
  have hsup : (⨆ i ∈ I, F i) ⊔ (⨆ i ∈ Λ \ I, F i) = ⊤ := by
    rw [← Finset.iSup_union, eq_top_iff, ← hFtop]
    exact biSup_mono fun i hi ↦ by simp [hi]
  obtain ⟨c, hc⟩ := exists_volumeRate_sup_le hB
    (hF.disjoint_biSup_biSup (Finset.disjoint_coe.2 (Finset.disjoint_sdiff (s := I) (t := Λ))))
  have hsum := sum_finrank_union (r := r) hF hFtop I
  rw [Finset.sum_union Finset.disjoint_sdiff] at hsum
  set δ := (∑ i ∈ I, finrank 𝕜 (F i) * r i - b) / 3 with hδ
  have hδ0 : 0 < δ := by linarith
  filter_upwards [eventually_volumeRate_biSup_lt hB hF hrate (Λ \ I) (lt_add_of_pos_right _ hδ0),
    hdet.eventually_const_lt (sub_lt_self _ hδ0),
    (tendsto_const_div_atTop_nhds_zero_nat c).eventually_lt_const hδ0] with n h₁ h₂ h₃
  have h := hc n
  simp only [Finset.mem_coe] at h
  rw [hsup, volumeRate_top] at h
  change b < volumeRate B _ n
  linarith

end Volume

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {B : ℕ → E →ₗ[ℝ] E} {F : ι → Submodule ℝ E} {r : ι → ℝ} {Λ : Finset ι}

/-- **Angles between partial sums of a splitting.** Let `B n` be injective linear maps of the real
inner product space `E`, and let `E` be the direct sum of the subspaces `F i` with `i` in the finite
set `Λ`, the others being zero: the family is independent and `⨆ i ∈ Λ, F i = ⊤`. Suppose that for
every `i` and every `ε > 0` there is `C` with `‖B n v‖ ≤ C e^(n (r i + ε)) ‖v‖` for all `n` and
`v ∈ F i`, and that `(1 / n) log (normDet (B n)) → ∑ i ∈ Λ, dim (F i) * r i`. Then for disjoint
finite sets `I` and `J` of indices the least angle between the images under `B n` of `⨆ i ∈ I, F i`
and `⨆ i ∈ J, F i` satisfies `(1 / n) log (sin (angle)) → 0`. -/
theorem tendsto_log_sin_minAngle_map_biSup (hB : ∀ n, Function.Injective (B n)) (hF : iSupIndep F)
    (hrate : ∀ i, ∀ ε > 0, ∃ C : ℝ, ∀ n : ℕ, ∀ v ∈ F i,
      ‖B n v‖ ≤ C * Real.exp (n * (r i + ε)) * ‖v‖)
    (hFtop : ⨆ i ∈ Λ, F i = ⊤)
    (hdet : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log (B n).normDet) atTop
      (𝓝 (∑ i ∈ Λ, finrank ℝ (F i) * r i))) {I J : Finset ι} (hIJ : Disjoint I J) :
    Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log (Real.sin
      (((⨆ i ∈ I, F i).map (B n)).minAngle ((⨆ i ∈ J, F i).map (B n))))) atTop (𝓝 0) := by
  classical
  have hvol := tendsto_log_normDet_domRestrict_biSup hB hF hrate hFtop hdet
  have hunion := hvol (I ∪ J)
  rw [Finset.sum_union hIJ] at hunion
  simp only [normDet_domRestrict_congr (B _) (Finset.iSup_union (f := F) (s := I) (t := J))]
    at hunion
  have hdisj : Disjoint (⨆ i ∈ I, F i) (⨆ i ∈ J, F i) :=
    hF.disjoint_biSup_biSup (Finset.disjoint_coe.2 hIJ)
  replace hvol := (hvol I).add (hvol J)
  set U := ⨆ i ∈ I, F i
  set W := ⨆ i ∈ J, F i
  rcases eq_or_ne U ⊥ with hU | hU
  · simp [hU]
  rcases eq_or_ne W ⊥ with hW | hW
  · simp [hW]
  have hpos (U : Submodule ℝ E) := normDet_domRestrict_pos hB U
  obtain ⟨C, hC, hle⟩ := exists_normDet_domRestrict_sup_le (F := E) hdisj
  -- The factor by which vectors of the two images may be closer than orthogonal ones.
  have hK (n : ℕ) := mul_pos hC (mul_pos (hpos U n) (hpos W n))
  have hsin (n : ℕ) : ((B n).domRestrict (U ⊔ W)).normDet /
      (C * (((B n).domRestrict U).normDet * ((B n).domRestrict W).normDet)) ≤
        Real.sin ((U.map (B n)).minAngle (W.map (B n))) := by
    have hne {U : Submodule ℝ E} : U.map (B n) ≠ ⊥ ↔ U ≠ ⊥ :=
      (Submodule.map_injective_of_injective (hB n)).ne_iff' (Submodule.map_bot (B n))
    have := Submodule.nontrivial_iff_ne_bot.2 (hne.2 hU)
    rw [Submodule.sin_minAngle_eq_minimalStretch (hne.2 hW), le_minimalStretch_iff]
    rintro ⟨_, u, hu, rfl⟩
    obtain ⟨w, hw, hw'⟩ := (W.map (B n)).starProjection_apply_mem (B n u)
    rw [ContinuousLinearMap.coe_coe, Submodule.sinThetaEmbedding_apply,
      Submodule.starProjection_orthogonal_val, ← hw', div_mul_eq_mul_div, div_le_iff₀' (hK n)]
    exact (hle (B n) (hB n)).2 u hu w hw
  have hlow : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log (((B n).domRestrict (U ⊔ W)).normDet /
      (C * (((B n).domRestrict U).normDet * ((B n).domRestrict W).normDet)))) atTop (𝓝 0) := by
    have h := hunion.sub ((tendsto_const_div_atTop_nhds_zero_nat (Real.log C)).add hvol)
    rw [zero_add, sub_self] at h
    refine h.congr fun n ↦ ?_
    rw [Real.log_div (hpos _ n).ne' (hK n).ne', Real.log_mul hC.ne' (mul_pos (hpos U n)
      (hpos W n)).ne', Real.log_mul (hpos U n).ne' (hpos W n).ne']
    ring
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds (fun n ↦ ?_) fun n ↦
    mul_nonpos_of_nonneg_of_nonpos (by positivity) (Real.log_nonpos
      ((div_pos (hpos _ n) (hK n)).le.trans (hsin n)) (Real.sin_le_one _))
  exact mul_le_mul_of_nonneg_left (Real.log_le_log (div_pos (hpos _ n) (hK n)) (hsin n))
    (by positivity)

end LinearMap
