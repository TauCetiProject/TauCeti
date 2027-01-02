/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.TypeCotype.Basic
public import TauCeti.Probability.RandomSums.CoefficientLaw
import TauCeti.Analysis.Normed.Module.TypeCotype.MissingBlocks
import TauCeti.Analysis.Normed.Module.TypeCotype.PiLp
import TauCeti.Analysis.Normed.Module.TypeCotype.Sum
import TauCeti.Analysis.Normed.Module.TypeCotype.Transport
import TauCeti.Analysis.Normed.Module.TypeCotype.Universality

/-!
# The Maurey–Pisier theorem

Fix a unit probability law, that is, real signs or uniform phases over `ℝ` or `ℂ`, and a
distortion `D > 1`. A normed space has nontrivial type exactly when some finite `ℓ¹_N` admits
no linear embedding into it with distortion at most `D`, and it has finite cotype exactly when
some finite `ℓ∞_N` admits no such embedding. An embedding with distortion `D` means a
continuous linear map `T` with `b ‖x‖ ≤ ‖T x‖ ≤ D b ‖x‖` for one scale `b > 0`.

One direction compares the sharp constants of the coordinate spaces with those of the ambient
space. An embedding of `ℓ¹_N` with distortion `D` forces `N ^ (1 - 1 / p) ≤ D τ(p)`, and an
embedding of `ℓ∞_N` forces `N ^ (1 / q) ≤ D c(q)`. These bounds grow without limit in `N` when
`p > 1` and `q < ∞`. For the other direction a missing block bounds a type or cotype constant
by five, by the quantitative estimates
`TauCeti.TypeCotype.tau_le_five_of_not_exists_continuousLinearMap_l1` and
`TauCeti.TypeCotype.cot_le_five_of_not_exists_continuousLinearMap_pi`.

## Main results

* `TauCeti.TypeCotype.exists_tau_lt_top_iff_exists_not_exists_continuousLinearMap_l1`: nontrivial
  type is equivalent to the failure of uniform `ℓ¹_N` containment with distortion `D`.
* `TauCeti.TypeCotype.exists_cot_lt_top_iff_exists_not_exists_continuousLinearMap_pi`: finite
  cotype is equivalent to the failure of uniform `ℓ∞_N` containment with distortion `D`.
* `TauCeti.TypeCotype.exists_cot_lt_top_of_tau_lt_top`: nontrivial type implies finite cotype.
  Without finite cotype every `ℓ¹_N` is finitely representable in the space, so no `ℓ¹_N` is
  missing.

## References

* B. Maurey and G. Pisier, *Séries de variables aléatoires vectorielles indépendantes et
  propriétés géométriques des espaces de Banach*, Studia Math. 58 (1976), 45–90.
* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §7.3, Theorems 7.3.8 and 7.3.9, pp. 96–97 and p. 108.
-/

public section

open Filter MeasureTheory MeasureTheory.Measure
open scoped ENNReal NNReal

namespace TauCeti.TypeCotype

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {ν : Measure 𝕜} [IsProbabilityMeasure ν]

/-- The two bounds of an embedding with distortion `D`, tested on one nonzero vector,
force `1 ≤ D`. -/
private theorem one_le_of_forall_mul_norm_le {F : Type*} [NormedAddCommGroup F] {x : F}
    {b D y : ℝ} (hb : 0 < b) (hx : x ≠ 0) (h : b * ‖x‖ ≤ y ∧ y ≤ D * b * ‖x‖) : 1 ≤ D := by
  refine le_of_mul_le_mul_right (a := b * ‖x‖) ?_ (mul_pos hb (norm_pos_iff.mpr hx))
  linarith [h.1, h.2]

/-- An embedding of `ℓ¹_N` into `E` with distortion `D` forces `N ^ (1 - 1 / p) ≤ D τ(p, s)` for
every coefficient probability law concentrated on the scalars of norm one, at every sequence
exponent `p ≥ 1` and positive finite random moment `s`. -/
theorem ofReal_rpow_le_mul_tau_of_continuousLinearMap_l1 (hν : ∀ᵐ z ∂ν, ‖z‖ = 1)
    {N : ℕ} (hN : 0 < N) {p s D b : ℝ} (hp : 1 ≤ p) (hs : 0 < s) (hb : 0 < b)
    (T : PiLp 1 (fun _ : Fin N ↦ 𝕜) →L[𝕜] E)
    (hT : ∀ x, b * ‖x‖ ≤ ‖T x‖ ∧ ‖T x‖ ≤ D * b * ‖x‖) :
    ENNReal.ofReal ((N : ℝ) ^ (1 - 1 / p)) ≤
      ENNReal.ofReal D * tau E ν (.ofReal p) (.ofReal s) := by
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  have : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp⟩
  have hD : 0 ≤ D := zero_le_one.trans <| one_le_of_forall_mul_norm_le hb
    (x := PiLp.single 1 (⟨0, hN⟩ : Fin N) (1 : 𝕜)) (by simp) (hT _)
  lift b to ℝ≥0 using hb.le
  lift D to ℝ≥0 using hD
  simpa [Fintype.card_fin] using (ofReal_rpow_le_tau_piLp_one (κ := Fin N) (𝕜 := 𝕜) hν
    (zero_lt_one.trans_le hp) hs).trans (T.toLinearMap.tau_le_of_distortion (D := D) hb
      (fun x ↦ (hT x).1) (fun x ↦ by simpa using (hT x).2))

/-- An embedding of `ℓ∞_N` into `E` with distortion `D` forces `N ^ (1 / q) ≤ D c(q, s)` for
every coefficient probability law supported in the closed unit ball, at every sequence exponent
`q ≥ 1` and every random moment `s`. -/
theorem ofReal_rpow_le_mul_cot_of_continuousLinearMap_pi (hν : ∀ᵐ z ∂ν, ‖z‖ ≤ 1)
    {N : ℕ} (hN : 0 < N) {q s : ℝ≥0∞} [Fact (1 ≤ q)] {D b : ℝ} (hb : 0 < b)
    (T : (Fin N → 𝕜) →L[𝕜] E) (hT : ∀ x, b * ‖x‖ ≤ ‖T x‖ ∧ ‖T x‖ ≤ D * b * ‖x‖) :
    ENNReal.ofReal ((N : ℝ) ^ (1 / q.toReal)) ≤ ENNReal.ofReal D * cot E ν q s := by
  have hD : 0 ≤ D := zero_le_one.trans <| one_le_of_forall_mul_norm_le hb
    (x := (Pi.single (⟨0, hN⟩ : Fin N) (1 : 𝕜) : Fin N → 𝕜)) (by simp) (hT _)
  -- The coordinate vectors span `ℓ∞_N` isometrically, and the unit-ball bound on `ν` makes
  -- its essential supremum at most one.
  have hc : ENNReal.ofReal ((N : ℝ) ^ (1 / q.toReal)) ≤ cot (Fin N → 𝕜) ν q s := by
    have hν₁ : eLpNorm id ⊤ ν ≤ 1 :=
      (eLpNorm_le_of_ae_bound aestronglyMeasurable_id (C := 1) (by simpa using hν)).trans
        (by simp)
    calc
      _ = (N : ℝ≥0∞) ^ (q.toReal⁻¹ - (⊤ : ℝ≥0∞).toReal⁻¹) * 1 := by
        rw [← ENNReal.ofReal_rpow_of_nonneg N.cast_nonneg
          (by positivity : (0 : ℝ) ≤ 1 / q.toReal), ENNReal.ofReal_natCast]
        simp
      _ ≤ (N : ℝ≥0∞) ^ (q.toReal⁻¹ - (⊤ : ℝ≥0∞).toReal⁻¹) * (eLpNorm id ⊤ ν)⁻¹ := by
        gcongr
        exact ENNReal.one_le_inv.mpr hν₁
      _ ≤ cotypeAt (Fin N → 𝕜) ν q s N :=
        rpow_mul_inv_eLpNorm_le_cotypeAt_of_norm_sum_smul_eq (r := ⊤)
          (y := fun i ↦ Pi.single i 1)
          (fun c ↦ by
            rw [PiLp.norm_toLp]
            congr 1
            ext j
            simp [Finset.sum_apply, Pi.single_apply]) hN.ne' le_top
      _ ≤ _ := cotypeAt_le_cot _
  lift b to ℝ≥0 using hb.le
  lift D to ℝ≥0 using hD
  simpa using hc.trans (T.toLinearMap.cot_le_of_distortion (D := D) hb (fun x ↦ (hT x).1)
    (fun x ↦ by simpa using (hT x).2))

/-- If `N ^ a` with `a > 0` is bounded by one finite constant for every positive `N` satisfying
`P`, then `P` fails for some `N`. -/
private theorem exists_not_of_forall_rpow_le {P : ℕ → Prop} {a : ℝ} (ha : 0 < a) {C : ℝ≥0∞}
    (hC : C ≠ ∞) (h : ∀ N, 0 < N → P N → ENNReal.ofReal ((N : ℝ) ^ a) ≤ C) :
    ∃ N, ¬ P N := by
  obtain ⟨N, hN, hlt⟩ := ((eventually_gt_atTop 0).and
    (((tendsto_rpow_atTop ha).comp tendsto_natCast_atTop_atTop).eventually_gt_atTop
      C.toReal)).exists
  refine ⟨N, fun hP ↦ (h N hN hP).not_gt ?_⟩
  rw [← ENNReal.ofReal_toReal hC]
  exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hlt

/-- A missing block with distortion `D > 1` is also missing with distortion `1 + min (D - 1) 1`,
which is the form taken by the quantitative missing-block estimates. -/
private theorem not_exists_one_add_min_of_not_exists {F G : Type*} [NormedAddCommGroup F]
    [NormedSpace 𝕜 F] [NormedAddCommGroup G] [NormedSpace 𝕜 G] {D : ℝ}
    (hmiss : ¬ ∃ (T : F →L[𝕜] G) (b : ℝ), 0 < b ∧
      ∀ x, b * ‖x‖ ≤ ‖T x‖ ∧ ‖T x‖ ≤ D * b * ‖x‖) :
    ¬ ∃ (T : F →L[𝕜] G) (b : ℝ), 0 < b ∧
      ∀ x, b * ‖x‖ ≤ ‖T x‖ ∧ ‖T x‖ ≤ (1 + min (D - 1) 1) * b * ‖x‖ := by
  rintro ⟨T, b, hb, hT⟩
  refine hmiss ⟨T, b, hb, fun x ↦ ⟨(hT x).1, (hT x).2.trans ?_⟩⟩
  have : 1 + min (D - 1) 1 ≤ D := by linarith [min_le_left (D - 1) 1]
  gcongr

/-- A block of dimension zero embeds isometrically, so a missing block has positive dimension. -/
private theorem pos_of_not_exists {F : ℕ → Type*} [∀ N, NormedAddCommGroup (F N)]
    [∀ N, NormedSpace 𝕜 (F N)] [Subsingleton (F 0)] {N : ℕ} {D : ℝ}
    (hmiss : ¬ ∃ (T : F N →L[𝕜] E) (b : ℝ), 0 < b ∧
      ∀ x, b * ‖x‖ ≤ ‖T x‖ ∧ ‖T x‖ ≤ D * b * ‖x‖) : 0 < N := by
  refine Nat.pos_of_ne_zero fun hN ↦ hmiss ?_
  subst hN
  refine ⟨0, 1, one_pos, fun x ↦ ?_⟩
  simp [Subsingleton.elim x 0]

/-- **Maurey–Pisier theorem for type.** Let `ν` be a unit law and `D > 1`. A normed space has
nontrivial type for `ν`, at some matched exponent `p > 1`, exactly when some `ℓ¹_N` admits no
linear embedding into it with distortion at most `D`. -/
theorem exists_tau_lt_top_iff_exists_not_exists_continuousLinearMap_l1 (hν : IsUnitLaw ν)
    {D : ℝ} (hD : 1 < D) :
    (∃ p : ℝ≥0∞, 1 < p ∧ tau E ν p p < ∞) ↔
      ∃ N : ℕ, ¬ ∃ (T : PiLp 1 (fun _ : Fin N ↦ 𝕜) →L[𝕜] E) (b : ℝ), 0 < b ∧
        ∀ x, b * ‖x‖ ≤ ‖T x‖ ∧ ‖T x‖ ≤ D * b * ‖x‖ := by
  constructor
  · rintro ⟨p, hp, hτ⟩
    -- Lower the exponent to `r = min p 2`, a real number in `(1, 2]`.
    set r := (min p 2).toReal with hr_def
    have hr_ne : min p 2 ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofNat_ne_top (min_le_right p 2)
    have hr : 1 < r := by
      rw [hr_def, ← ENNReal.toReal_one]
      exact (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hr_ne).mpr (lt_min hp ENNReal.one_lt_two)
    have hrp : ENNReal.ofReal r = min p 2 := ENNReal.ofReal_toReal hr_ne
    have hτr : tau E ν (.ofReal r) (.ofReal r) < ∞ := by
      rw [hrp]
      exact (tau_mono_matched_exponent (by positivity) (min_le_left p 2)).trans_lt hτ
    refine exists_not_of_forall_rpow_le (a := 1 - 1 / r) (by
      have : 1 / r < 1 := (div_lt_one (by linarith)).mpr hr
      linarith) (C := ENNReal.ofReal D * tau E ν (.ofReal r) (.ofReal r))
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hτr.ne) ?_
    rintro N hN ⟨T, b, hb, hT⟩
    exact ofReal_rpow_le_mul_tau_of_continuousLinearMap_l1 hν.ae_norm_eq_one hN hr.le
      (by linarith) hb T hT
  · rintro ⟨N, hmiss⟩
    have hN : 0 < N := pos_of_not_exists (F := fun N ↦ PiLp 1 (fun _ : Fin N ↦ 𝕜)) hmiss
    set ε := min (D - 1) 1
    have hε : 0 < ε := lt_min (by linarith) one_pos
    have ha : 0 < (ε / (50 * N)) ^ (N + 1) := by positivity
    refine ⟨.ofReal (1 + (ε / (50 * N)) ^ (N + 1)), ?_, ?_⟩
    · rw [← ENNReal.ofReal_one]
      exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith)
    · exact (tau_le_five_of_not_exists_continuousLinearMap_l1 hν hε (min_le_right _ _)
        (not_exists_one_add_min_of_not_exists hmiss) le_rfl).trans_lt (by simp)

/-- **Maurey–Pisier theorem for cotype.** Let `ν` be a unit law and `D > 1`. A normed space has
finite cotype for `ν`, at some finite matched exponent `q ≥ 2`, exactly when some `ℓ∞_N` admits
no linear embedding into it with distortion at most `D`. -/
theorem exists_cot_lt_top_iff_exists_not_exists_continuousLinearMap_pi (hν : IsUnitLaw ν)
    {D : ℝ} (hD : 1 < D) :
    (∃ q : ℝ≥0∞, 2 ≤ q ∧ q < ∞ ∧ cot E ν q q < ∞) ↔
      ∃ N : ℕ, ¬ ∃ (T : (Fin N → 𝕜) →L[𝕜] E) (b : ℝ), 0 < b ∧
        ∀ x, b * ‖x‖ ≤ ‖T x‖ ∧ ‖T x‖ ≤ D * b * ‖x‖ := by
  constructor
  · rintro ⟨q, hq, hq', hc⟩
    have : Fact (1 ≤ q) := ⟨one_le_two.trans hq⟩
    have hq₀ : 0 < q.toReal := ENNReal.toReal_pos (by positivity) hq'.ne
    refine exists_not_of_forall_rpow_le (a := 1 / q.toReal) (by positivity)
      (C := ENNReal.ofReal D * cot E ν q q) (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hc.ne) ?_
    rintro N hN ⟨T, b, hb, hT⟩
    exact ofReal_rpow_le_mul_cot_of_continuousLinearMap_pi
      (hν.ae_norm_eq_one.mono fun _ hz ↦ hz.le) hN hb T hT
  · rintro ⟨N, hmiss⟩
    have hN : 0 < N := pos_of_not_exists (F := fun N ↦ Fin N → 𝕜) hmiss
    set ε := min (D - 1) 1
    have hε : 0 < ε := lt_min (by linarith) one_pos
    have hε₁ : ε ≤ 1 := min_le_right _ _
    refine ⟨.ofReal ((50 * N / ε) ^ (2 * (N + 1))), ?_, ENNReal.ofReal_lt_top,
      (cot_le_five_of_not_exists_continuousLinearMap_pi hν hε hε₁
        (not_exists_one_add_min_of_not_exists hmiss) le_rfl).trans_lt (by simp)⟩
    -- The base `50 N / ε` is at least `50`, so the exponent is at least two.
    have hbase : (2 : ℝ) ≤ 50 * N / ε := by
      have hn : (1 : ℝ) ≤ N := by exact_mod_cast hN
      rw [le_div_iff₀ hε]
      nlinarith
    rw [← ENNReal.ofReal_ofNat]
    exact ENNReal.ofReal_le_ofReal (hbase.trans (le_self_pow₀ (by linarith) (by positivity)))

/-- **Nontrivial type implies finite cotype.** If a normed space has nontrivial type for a unit
law `ν`, at some matched exponent `p > 1`, it has finite cotype for `ν`. -/
theorem exists_cot_lt_top_of_tau_lt_top (hν : IsUnitLaw ν) {p : ℝ≥0∞} (hp : 1 < p)
    (hτ : tau E ν p p < ∞) : ∃ q : ℝ≥0∞, 2 ≤ q ∧ q < ∞ ∧ cot E ν q q < ∞ := by
  by_contra h
  obtain ⟨N, hmiss⟩ := (exists_tau_lt_top_iff_exists_not_exists_continuousLinearMap_l1 hν
    (by norm_num : (1 : ℝ) < 3)).mp ⟨p, hp, hτ⟩
  -- Without finite cotype, `ℓ¹_N` embeds with distortion bounds `1 / 2` and `3 / 2`.
  obtain ⟨T, hT⟩ := (finitelyRepresentable_of_not_exists_cot_lt_top
    (F := PiLp 1 (fun _ : Fin N ↦ 𝕜)) hν h).exists_continuousLinearMap ⊤
      (by norm_num : (0 : ℝ) < 1 / 2)
  let e := LinearIsometryEquiv.ofTop _ (⊤ : Submodule 𝕜 (PiLp 1 (fun _ : Fin N ↦ 𝕜))) rfl
  refine hmiss ⟨T.comp e.symm.toContinuousLinearEquiv.toContinuousLinearMap, 1 / 2,
    by norm_num, fun x ↦ ?_⟩
  obtain ⟨hlo, hhi⟩ := hT (e.symm x)
  rw [LinearIsometryEquiv.norm_map] at hlo hhi
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv]
  constructor <;> linarith

end TauCeti.TypeCotype
