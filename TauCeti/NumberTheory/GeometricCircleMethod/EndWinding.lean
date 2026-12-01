/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
public import TauCeti.NumberTheory.GeometricCircleMethod.FermatEscapingLoop
public import TauCeti.NumberTheory.GeometricCircleMethod.PrescribedGerm
public import TauCeti.Topology.Circle.Degree

import Mathlib.Topology.Compactness.Compact

/-!
# Common projective chart and the end-winding homomorphism

Following Browning–Sawin (*A geometric version of the circle method*, §7), we construct the
end-winding homomorphism `endWind` on the fundamental group of the compact-open prescribed-germ
space `Hco` and show that it is surjective on the cubic Fermat hypersurface in `ℂ⁴⁰`.

## Main definitions and results

* `TauCeti.exists_forall_mem_affineOpen_of_compact`: for any nonzero coordinate `x i₀ ≠ 0`, every
  compact parameter family `K → Hco Y d x` lands in a common projective chart `affineOpen i₀.succ`
  for all sufficiently large `‖T‖`.
* `TauCeti.endWind`: the group homomorphism `FundamentalGroup (Hco Y d x) g →* Multiplicative ℤ`
  for `x i₀ ≠ 0`, measuring the winding number of the normalized chart coordinate at large positive
  `R`, shown to be independent of `R` and based homotopy, equal to `-1` on `fermatEscapingLoop`,
  and hence surjective onto `Multiplicative ℤ` (`TauCeti.endWind_fermatRefMap_surjective`).

## References

* T. Browning and W. Sawin, *A geometric version of the circle method*, Ann. of Math. **191**
  (2020), 893–948, §7, (7.1) and Lemma 7.2.
-/

public section

open Filter Set Topology
open scoped LinearAlgebra.Projectivization unitInterval

namespace TauCeti

/-! ### Common projective chart for compact families -/

private lemma affineChart_succ_zero_ne_zero {n : ℕ} (i₀ : Fin n)
    {p : Projectivization ℂ (Fin (n + 1) → ℂ)}
    (hp0 : p ∈ Projectivization.affineOpen 0) (hp : p ∈ Projectivization.affineOpen i₀.succ) :
    Projectivization.affineChart i₀.succ p ⟨0, i₀.pos⟩ ≠ 0 := by
  have h0 : i₀.succ.succAbove ⟨0, i₀.pos⟩ = 0 := by
    rw [Fin.succAbove_of_castSucc_lt _ _ (by simp [Fin.lt_def])]
    exact Fin.ext rfl
  exact Projectivization.affineChart_apply_ne_zero hp (h0 ▸ hp0)

/-- **Common projective chart at infinity.** Any compact parameter family `γ : C(K, Hco Y d x)`
with `x i₀ ≠ 0` lands in `affineOpen i₀.succ ∩ affineOpen 0` at `ProjectiveLine.affineParam 1 T`
for all `T` outside a single disk `‖T‖ ≥ R`. -/
theorem exists_forall_mem_affineOpen_of_compact {n d : ℕ}
    {Y : Set (Projectivization ℂ (Fin (n + 1) → ℂ))} {x : Fin n → ℂ} {i₀ : Fin n}
    (hi₀ : x i₀ ≠ 0) {K : Type*} [TopologicalSpace K] [CompactSpace K]
    (γ : C(K, Hco Y d x)) :
    ∃ R : ℝ, 0 < R ∧ ∀ (k : K) (T : ℂ), R ≤ ‖T‖ →
      ((γ k).val (ProjectiveLine.affineParam 1 T)).val ∈ Projectivization.affineOpen i₀.succ ∧
        ((γ k).val (ProjectiveLine.affineParam 1 T)).val ∈ Projectivization.affineOpen 0 := by
  let evalVal : C(K × Projectivization ℂ (Fin 2 → ℂ), Projectivization ℂ (Fin (n + 1) → ℂ)) :=
    ⟨fun q ↦ ((γ q.1).val q.2).val,
      Hco.continuous_eval_val.comp (γ.continuous.prodMap continuous_id)⟩
  let W : Set (K × Projectivization ℂ (Fin 2 → ℂ)) :=
    evalVal ⁻¹' Projectivization.affineOpen i₀.succ
  have hW : IsOpen W := (Projectivization.isOpen_affineOpen i₀.succ).preimage evalVal.continuous
  have hK : Set.univ ×ˢ ({ProjectiveLine.affineParam 0 0} :
      Set (Projectivization ℂ (Fin 2 → ℂ))) ⊆ W := by
    rintro ⟨k, p⟩ ⟨_, hp⟩
    rw [Set.mem_singleton_iff] at hp
    dsimp only at hp
    rw [Set.mem_preimage]
    have hev : evalVal (k, p) = ((γ k).val (ProjectiveLine.affineParam 0 0)).val := by
      simp [evalVal, hp]
    rw [hev]
    exact (γ k).property.affineParam_zero_zero_mem_affineOpen_succ hi₀
  obtain ⟨U, V, _, hVopen, hUuniv, hV0, hUV⟩ :=
    generalized_tube_lemma isCompact_univ isCompact_singleton hW hK
  have hVpre : IsOpen (ProjectiveLine.affineParam 0 ⁻¹' V) :=
    hVopen.preimage (ProjectiveLine.continuous_affineParam 0)
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hVpre 0 (hV0 (Set.mem_singleton _))
  refine ⟨2 / r, by positivity, fun k T hTR ↦ ?_⟩
  have hTnorm : 0 < ‖T‖ := lt_of_lt_of_le (by positivity) hTR
  have hTne : T ≠ 0 := norm_pos_iff.1 hTnorm
  have hinv_ball : T⁻¹ ∈ Metric.ball (0 : ℂ) r := by
    rw [Metric.mem_ball, dist_zero_right, norm_inv]
    have h1 : ‖T‖⁻¹ ≤ r / 2 := by
      rw [inv_le_iff_one_le_mul₀ hTnorm]
      have := mul_le_mul_of_nonneg_right hTR hr.le
      have hmul : 2 / r * r = 2 := by field_simp [hr.ne']
      linarith
    linarith
  have hmemV : ProjectiveLine.affineParam 1 T ∈ V := by
    rw [ProjectiveLine.affineParam_inv (by decide : (1 : Fin 2) ≠ 0) hTne]
    exact hball hinv_ball
  have hmemW : (k, ProjectiveLine.affineParam 1 T) ∈ W :=
    hUV ⟨hUuniv (Set.mem_univ k), hmemV⟩
  exact ⟨hmemW, (γ k).property.affineParam_one_mem_affineOpen T⟩

private lemma exists_forall_real_mem_affineOpen_of_compact {n d : ℕ}
    {Y : Set (Projectivization ℂ (Fin (n + 1) → ℂ))} {x : Fin n → ℂ} {i₀ : Fin n}
    (hi₀ : x i₀ ≠ 0) {K : Type*} [TopologicalSpace K] [CompactSpace K]
    (γ : C(K, Hco Y d x)) :
    ∃ R : ℝ, 0 < R ∧ ∀ (k : K) (T : ℝ), R ≤ T →
      ((γ k).val (ProjectiveLine.affineParam 1 (T : ℂ))).val ∈
        Projectivization.affineOpen i₀.succ := by
  obtain ⟨R, hRpos, hR⟩ := exists_forall_mem_affineOpen_of_compact hi₀ γ
  refine ⟨R, hRpos, fun k T hTR ↦ (hR k (T : ℂ) ?_).1⟩
  simpa [Complex.norm_real, Real.norm_of_nonneg (hRpos.le.trans hTR)] using hTR

/-! ### The end-winding homomorphism -/

/-- The circle loop of directions of
`affineChart i₀.succ ((γ s) [T : 1]) 0 / affineChart i₀.succ (g [T : 1]) 0` at a finite point
`T : ℂ` where the whole loop lies in `affineOpen i₀.succ`. -/
noncomputable def endEvalCircleLoop {n : ℕ} (i₀ : Fin n)
    {Y : Set (Projectivization ℂ (Fin (n + 1) → ℂ))} {d : ℕ} {x : Fin n → ℂ}
    {g : Hco Y d x} (γ : Path g g) (T : ℂ)
    (hT : ∀ s : I, ((γ s).val (ProjectiveLine.affineParam 1 T)).val ∈
      Projectivization.affineOpen i₀.succ) :
    Path (1 : Circle) 1 :=
  let denom := Projectivization.affineChart i₀.succ
    (g.val (ProjectiveLine.affineParam 1 T)).val ⟨0, i₀.pos⟩
  have hdenom : denom ≠ 0 := by
    have h0 := hT 0
    rw [γ.source] at h0
    exact affineChart_succ_zero_ne_zero i₀ (g.property.affineParam_one_mem_affineOpen T) h0
  let w : I → ℂ := fun s ↦
    Projectivization.affineChart i₀.succ ((γ s).val (ProjectiveLine.affineParam 1 T)).val
      ⟨0, i₀.pos⟩ / denom
  have hw_cont : Continuous w := by
    have hmap : Continuous fun s : I ↦ ((γ s).val (ProjectiveLine.affineParam 1 T)).val :=
      Hco.continuous_eval_val.comp (γ.continuous.prodMk continuous_const)
    have hnum := (Projectivization.continuousOn_affineChart_apply (K := ℂ) i₀.succ
      ⟨0, i₀.pos⟩).comp_continuous hmap hT
    exact hnum.div_const denom
  have hw_ne (s : I) : w s ≠ 0 :=
    div_ne_zero (affineChart_succ_zero_ne_zero i₀
      ((γ s).property.affineParam_one_mem_affineOpen T) (hT s)) hdenom
  { toFun s := ⟨w s / ‖w s‖, mem_sphere_zero_iff_norm.2 (by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
        div_self (norm_ne_zero_iff.2 (hw_ne s))])⟩
    continuous_toFun := Continuous.subtype_mk
      (hw_cont.div (Complex.continuous_ofReal.comp hw_cont.norm)
        fun s ↦ Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (hw_ne s))) _
    source' := Circle.ext (by simp [w, denom, γ.source, hdenom])
    target' := Circle.ext (by simp [w, denom, γ.target, hdenom]) }

@[simp]
theorem endEvalCircleLoop_coe_apply {n : ℕ} (i₀ : Fin n)
    {Y : Set (Projectivization ℂ (Fin (n + 1) → ℂ))} {d : ℕ} {x : Fin n → ℂ}
    {g : Hco Y d x} (γ : Path g g) (T : ℂ)
    (hT : ∀ s : I, ((γ s).val (ProjectiveLine.affineParam 1 T)).val ∈
      Projectivization.affineOpen i₀.succ)
    (s : I) :
    (endEvalCircleLoop i₀ γ T hT s : ℂ) =
      (Projectivization.affineChart i₀.succ ((γ s).val (ProjectiveLine.affineParam 1 T)).val
          ⟨0, i₀.pos⟩ /
        Projectivization.affineChart i₀.succ (g.val (ProjectiveLine.affineParam 1 T)).val
          ⟨0, i₀.pos⟩) /
        ‖Projectivization.affineChart i₀.succ ((γ s).val (ProjectiveLine.affineParam 1 T)).val
            ⟨0, i₀.pos⟩ /
          Projectivization.affineChart i₀.succ (g.val (ProjectiveLine.affineParam 1 T)).val
            ⟨0, i₀.pos⟩‖ :=
  (rfl)

private noncomputable def pathEndWind {n d : ℕ}
    {Y : Set (Projectivization ℂ (Fin (n + 1) → ℂ))} {x : Fin n → ℂ} {i₀ : Fin n}
    (hi₀ : x i₀ ≠ 0) {g : Hco Y d x} (γ : Path g g) : ℤ :=
  let R := Classical.choose (exists_forall_real_mem_affineOpen_of_compact hi₀ γ.toContinuousMap)
  have hR : ∀ (s : I) (T : ℝ), R ≤ T →
      ((γ s).val (ProjectiveLine.affineParam 1 (T : ℂ))).val ∈
        Projectivization.affineOpen i₀.succ :=
    (Classical.choose_spec
      (exists_forall_real_mem_affineOpen_of_compact hi₀ γ.toContinuousMap)).2
  Circle.degree (endEvalCircleLoop i₀ γ (R : ℂ) fun s ↦ hR s R le_rfl)

private lemma degree_endEvalCircleLoop_eq_of_forall_ge {n : ℕ} (i₀ : Fin n)
    {Y : Set (Projectivization ℂ (Fin (n + 1) → ℂ))} {d : ℕ} {x : Fin n → ℂ}
    {g : Hco Y d x} (γ : Path g g) (R₁ R₂ : ℝ)
    (hR₁ : ∀ (s : I) (T : ℝ), min R₁ R₂ ≤ T →
      ((γ s).val (ProjectiveLine.affineParam 1 (T : ℂ))).val ∈
        Projectivization.affineOpen i₀.succ) :
    Circle.degree (endEvalCircleLoop i₀ γ (R₁ : ℂ) fun s ↦ hR₁ s R₁ (min_le_left _ _)) =
      Circle.degree (endEvalCircleLoop i₀ γ (R₂ : ℂ) fun s ↦ hR₁ s R₂ (min_le_right _ _)) := by
  -- Interpolate the radius linearly between `R₁` and `R₂` inside `[min R₁ R₂, max R₁ R₂]`.
  let rad : I → ℝ := fun t ↦ (1 - t.val) * R₁ + t.val * R₂
  have hrad_ge (t : I) : min R₁ R₂ ≤ rad t := by
    have h1 := mul_le_mul_of_nonneg_left (min_le_left R₁ R₂) (sub_nonneg.2 t.property.2)
    have h2 := mul_le_mul_of_nonneg_left (min_le_right R₁ R₂) t.property.1
    calc min R₁ R₂ = (1 - t.val) * min R₁ R₂ + t.val * min R₁ R₂ := by ring
      _ ≤ (1 - t.val) * R₁ + t.val * R₂ := add_le_add h1 h2
  have hrad_cont : Continuous rad :=
    ((continuous_const.sub continuous_subtypeVal).mul continuous_const).add
      (continuous_subtypeVal.mul continuous_const)
  let evalF : C(I × I, Projectivization ℂ (Fin (n + 1) → ℂ)) :=
    ⟨fun p ↦ ((γ p.2).val (ProjectiveLine.affineParam 1 (rad p.1 : ℂ))).val,
      Hco.continuous_eval_val.comp ((γ.continuous.comp continuous_snd).prodMk
        ((ProjectiveLine.continuous_affineParam 1).comp
          (Complex.continuous_ofReal.comp (hrad_cont.comp continuous_fst))))⟩
  let evalG : C(I × I, Projectivization ℂ (Fin (n + 1) → ℂ)) :=
    ⟨fun p ↦ (g.val (ProjectiveLine.affineParam 1 (rad p.1 : ℂ))).val,
      Hco.continuous_eval_val.comp (continuous_const.prodMk
        ((ProjectiveLine.continuous_affineParam 1).comp
          (Complex.continuous_ofReal.comp (hrad_cont.comp continuous_fst))))⟩
  have hevalF_mem (p : I × I) : evalF p ∈ Projectivization.affineOpen i₀.succ :=
    hR₁ p.2 (rad p.1) (hrad_ge p.1)
  have hevalG_mem (p : I × I) : evalG p ∈ Projectivization.affineOpen i₀.succ := by
    simpa [evalG, γ.source] using hR₁ 0 (rad p.1) (hrad_ge p.1)
  have hchart := Projectivization.continuousOn_affineChart_apply (K := ℂ) i₀.succ ⟨0, i₀.pos⟩
  have hden_ne (p : I × I) :
      Projectivization.affineChart i₀.succ (evalG p) ⟨0, i₀.pos⟩ ≠ 0 :=
    affineChart_succ_zero_ne_zero i₀ (g.property.affineParam_one_mem_affineOpen _) (hevalG_mem p)
  let F : C(I × I, ℂ) :=
    ⟨fun p ↦ Projectivization.affineChart i₀.succ (evalF p) ⟨0, i₀.pos⟩ /
        Projectivization.affineChart i₀.succ (evalG p) ⟨0, i₀.pos⟩,
      (hchart.comp_continuous evalF.continuous hevalF_mem).div
        (hchart.comp_continuous evalG.continuous hevalG_mem) hden_ne⟩
  refine Circle.degree_eq_of_homotopy_div_norm _ _ F (fun p ↦ ?_) (fun s ↦ ?_) (fun s ↦ ?_)
    (fun t ↦ ?_)
  · exact div_ne_zero
      (affineChart_succ_zero_ne_zero i₀ ((γ p.2).property.affineParam_one_mem_affineOpen _)
        (hevalF_mem p))
      (hden_ne p)
  · simp [F, evalF, evalG, rad]
  · simp [F, evalF, evalG, rad]
  · simp [F, evalF, evalG, γ.source, γ.target]

private lemma pathEndWind_eq_degree_of_forall_ge {n d : ℕ}
    {Y : Set (Projectivization ℂ (Fin (n + 1) → ℂ))} {x : Fin n → ℂ} {i₀ : Fin n}
    (hi₀ : x i₀ ≠ 0) {g : Hco Y d x} (γ : Path g g) {R : ℝ}
    (hR : ∀ (s : I) (T : ℝ), R ≤ T →
      ((γ s).val (ProjectiveLine.affineParam 1 (T : ℂ))).val ∈
        Projectivization.affineOpen i₀.succ) :
    pathEndWind hi₀ γ =
      Circle.degree (endEvalCircleLoop i₀ γ (R : ℂ) fun s ↦ hR s R le_rfl) := by
  let R₀ := Classical.choose (exists_forall_real_mem_affineOpen_of_compact hi₀ γ.toContinuousMap)
  have hR₀ : ∀ (s : I) (T : ℝ), R₀ ≤ T →
      ((γ s).val (ProjectiveLine.affineParam 1 (T : ℂ))).val ∈
        Projectivization.affineOpen i₀.succ :=
    (Classical.choose_spec
      (exists_forall_real_mem_affineOpen_of_compact hi₀ γ.toContinuousMap)).2
  let R' := max R₀ R
  have hR' : ∀ (s : I) (T : ℝ), min R₀ R' ≤ T →
      ((γ s).val (ProjectiveLine.affineParam 1 (T : ℂ))).val ∈
        Projectivization.affineOpen i₀.succ := fun s T hT ↦
    hR₀ s T (by simpa [R', min_eq_left (le_max_left R₀ R)] using hT)
  have hR'' : ∀ (s : I) (T : ℝ), min R R' ≤ T →
      ((γ s).val (ProjectiveLine.affineParam 1 (T : ℂ))).val ∈
        Projectivization.affineOpen i₀.succ := fun s T hT ↦
    hR s T (by simpa [R', min_eq_left (le_max_right R₀ R)] using hT)
  have h1 := degree_endEvalCircleLoop_eq_of_forall_ge i₀ γ R₀ R' hR'
  have h2 := degree_endEvalCircleLoop_eq_of_forall_ge i₀ γ R R' hR''
  unfold pathEndWind
  refine h1.trans (Eq.trans (Circle.degree_congr _ _ fun _ ↦ rfl) h2.symm)

private lemma pathEndWind_congr_homotopic {n d : ℕ}
    {Y : Set (Projectivization ℂ (Fin (n + 1) → ℂ))} {x : Fin n → ℂ} {i₀ : Fin n}
    (hi₀ : x i₀ ≠ 0) {g : Hco Y d x} {γ₀ γ₁ : Path g g} (h : γ₀.Homotopic γ₁) :
    pathEndWind hi₀ γ₀ = pathEndWind hi₀ γ₁ := by
  obtain ⟨H⟩ := h
  obtain ⟨R, _, hR⟩ := exists_forall_real_mem_affineOpen_of_compact hi₀ H.toContinuousMap
  have hR₀ : ∀ (s : I) (T : ℝ), R ≤ T →
      ((γ₀ s).val (ProjectiveLine.affineParam 1 (T : ℂ))).val ∈
        Projectivization.affineOpen i₀.succ := fun s T hTR ↦ by
    simpa using hR (0, s) T hTR
  have hR₁ : ∀ (s : I) (T : ℝ), R ≤ T →
      ((γ₁ s).val (ProjectiveLine.affineParam 1 (T : ℂ))).val ∈
        Projectivization.affineOpen i₀.succ := fun s T hTR ↦ by
    simpa using hR (1, s) T hTR
  rw [pathEndWind_eq_degree_of_forall_ge hi₀ γ₀ hR₀,
    pathEndWind_eq_degree_of_forall_ge hi₀ γ₁ hR₁]
  let evalH : ContinuousMap (I × I) (Projectivization ℂ (Fin (n + 1) → ℂ)) :=
    ⟨fun p ↦ ((H p).val (ProjectiveLine.affineParam 1 (R : ℂ))).val,
      Hco.continuous_eval_val.comp (H.continuous.prodMk continuous_const)⟩
  have hevalH_mem (p : I × I) : evalH p ∈ Projectivization.affineOpen i₀.succ :=
    hR p R le_rfl
  let denom : ℂ := Projectivization.affineChart i₀.succ
    (g.val (ProjectiveLine.affineParam 1 (R : ℂ))).val ⟨0, i₀.pos⟩
  have hdenom : denom ≠ 0 := by
    have h00 : evalH (0, 0) ∈ Projectivization.affineOpen i₀.succ := hevalH_mem (0, 0)
    rw [show evalH (0, 0) = (g.val (ProjectiveLine.affineParam 1 (R : ℂ))).val by
      simp [evalH, γ₀.source]] at h00
    exact affineChart_succ_zero_ne_zero i₀ (g.property.affineParam_one_mem_affineOpen _) h00
  let F : C(I × I, ℂ) :=
    ⟨fun p ↦ Projectivization.affineChart i₀.succ (evalH p) ⟨0, i₀.pos⟩ / denom,
      ((Projectivization.continuousOn_affineChart_apply (K := ℂ) i₀.succ
        ⟨0, i₀.pos⟩).comp_continuous evalH.continuous hevalH_mem).div_const denom⟩
  refine Circle.degree_eq_of_homotopy_div_norm _ _ F (fun p ↦ ?_) (fun s ↦ ?_) (fun s ↦ ?_)
    (fun t ↦ ?_)
  · exact div_ne_zero
      (affineChart_succ_zero_ne_zero i₀ ((H p).property.affineParam_one_mem_affineOpen _)
        (hevalH_mem p))
      hdenom
  · simp [F, evalH, denom]
  · simp [F, evalH, denom]
  · simp [F, evalH, denom]

private lemma pathEndWind_refl {n d : ℕ}
    {Y : Set (Projectivization ℂ (Fin (n + 1) → ℂ))} {x : Fin n → ℂ} {i₀ : Fin n}
    (hi₀ : x i₀ ≠ 0) (g : Hco Y d x) :
    pathEndWind hi₀ (Path.refl g) = 0 := by
  obtain ⟨R, _, hR⟩ :=
    exists_forall_real_mem_affineOpen_of_compact hi₀ (Path.refl g).toContinuousMap
  rw [pathEndWind_eq_degree_of_forall_ge hi₀ (Path.refl g) hR]
  refine (Circle.degree_congr _ (Path.refl 1) fun s ↦ Circle.ext ?_).trans (Circle.degree_refl 1)
  have hne : Projectivization.affineChart i₀.succ
      (g.val (ProjectiveLine.affineParam 1 (R : ℂ))).val ⟨0, i₀.pos⟩ ≠ 0 :=
    affineChart_succ_zero_ne_zero i₀ (g.property.affineParam_one_mem_affineOpen _) (hR 0 R le_rfl)
  simp [hne]

private lemma pathEndWind_trans {n d : ℕ}
    {Y : Set (Projectivization ℂ (Fin (n + 1) → ℂ))} {x : Fin n → ℂ} {i₀ : Fin n}
    (hi₀ : x i₀ ≠ 0) {g : Hco Y d x} (γ₁ γ₂ : Path g g) :
    pathEndWind hi₀ (γ₁.trans γ₂) = pathEndWind hi₀ γ₁ + pathEndWind hi₀ γ₂ := by
  obtain ⟨R₁, _, hR₁⟩ := exists_forall_real_mem_affineOpen_of_compact hi₀ γ₁.toContinuousMap
  obtain ⟨R₂, _, hR₂⟩ := exists_forall_real_mem_affineOpen_of_compact hi₀ γ₂.toContinuousMap
  let R := max R₁ R₂
  have hR_one : ∀ (s : I) (T : ℝ), R ≤ T →
      ((γ₁ s).val (ProjectiveLine.affineParam 1 (T : ℂ))).val ∈
        Projectivization.affineOpen i₀.succ := fun s T hTR ↦
    hR₁ s T ((le_max_left R₁ R₂).trans hTR)
  have hR_two : ∀ (s : I) (T : ℝ), R ≤ T →
      ((γ₂ s).val (ProjectiveLine.affineParam 1 (T : ℂ))).val ∈
        Projectivization.affineOpen i₀.succ := fun s T hTR ↦
    hR₂ s T ((le_max_right R₁ R₂).trans hTR)
  have hR_trans : ∀ (s : I) (T : ℝ), R ≤ T →
      (((γ₁.trans γ₂) s).val (ProjectiveLine.affineParam 1 (T : ℂ))).val ∈
        Projectivization.affineOpen i₀.succ := fun s T hTR ↦ by
    rw [Path.trans_apply]
    split_ifs
    · exact hR_one _ T hTR
    · exact hR_two _ T hTR
  rw [pathEndWind_eq_degree_of_forall_ge hi₀ (γ₁.trans γ₂) hR_trans,
    pathEndWind_eq_degree_of_forall_ge hi₀ γ₁ hR_one,
    pathEndWind_eq_degree_of_forall_ge hi₀ γ₂ hR_two,
    ← Circle.degree_trans]
  refine Circle.degree_congr _ _ fun s ↦ Circle.ext ?_
  -- Both branches of `Circle.trans` match `(γ₁.trans γ₂) s` by `Path.trans_apply`.
  simp only [Path.trans_apply, endEvalCircleLoop_coe_apply]
  split_ifs <;> rfl

private noncomputable def endWindAux {n d : ℕ}
    {Y : Set (Projectivization ℂ (Fin (n + 1) → ℂ))} {x : Fin n → ℂ} {i₀ : Fin n}
    (hi₀ : x i₀ ≠ 0) (g : Hco Y d x) (q : Path.Homotopic.Quotient g g) : Multiplicative ℤ :=
  Quotient.lift (s := Path.Homotopic.setoid g g)
    (fun γ ↦ Multiplicative.ofAdd (pathEndWind hi₀ γ))
    (fun _ _ h ↦ congrArg Multiplicative.ofAdd (pathEndWind_congr_homotopic hi₀ h))
    q

private lemma endWindAux_mk {n d : ℕ}
    {Y : Set (Projectivization ℂ (Fin (n + 1) → ℂ))} {x : Fin n → ℂ} {i₀ : Fin n}
    (hi₀ : x i₀ ≠ 0) {g : Hco Y d x} (γ : Path g g) :
    endWindAux hi₀ g (Path.Homotopic.Quotient.mk γ) =
      Multiplicative.ofAdd (pathEndWind hi₀ γ) :=
  rfl

/-- The **end-winding homomorphism** `π₁(Hco Y d x, g) →* Multiplicative ℤ` for any nonzero
coordinate `x i₀ ≠ 0`: it evaluates the normalized chart coordinate `x₀ / x_{i₀.succ}` at a
sufficiently large positive real `R` and takes the oriented circle winding number. -/
noncomputable def endWind {n d : ℕ}
    {Y : Set (Projectivization ℂ (Fin (n + 1) → ℂ))} {x : Fin n → ℂ} {i₀ : Fin n}
    (hi₀ : x i₀ ≠ 0) (g : Hco Y d x) :
    FundamentalGroup (Hco Y d x) g →* Multiplicative ℤ where
  toFun p := endWindAux hi₀ g p.toPath
  map_one' := by
    rw [FundamentalGroup.one_def]
    exact (endWindAux_mk hi₀ (Path.refl g)).trans (by rw [pathEndWind_refl]; rfl)
  map_mul' p q := by
    -- By `FundamentalGroup.mul_def`, multiplication in `FundamentalGroup` reverses path
    -- concatenation: `(p * q).toPath = q.toPath.trans p.toPath`.
    obtain ⟨p⟩ := p
    obtain ⟨q⟩ := q
    induction p using Path.Homotopic.Quotient.ind with | mk γ₁ =>
    induction q using Path.Homotopic.Quotient.ind with | mk γ₂ =>
    change endWindAux hi₀ g (Path.Homotopic.Quotient.mk (γ₂.trans γ₁)) =
      endWindAux hi₀ g (Path.Homotopic.Quotient.mk γ₁) *
        endWindAux hi₀ g (Path.Homotopic.Quotient.mk γ₂)
    rw [endWindAux_mk, endWindAux_mk, endWindAux_mk, pathEndWind_trans, ← ofAdd_add, add_comm]

/-- Computing `endWind` on a representative loop `γ` from any radius `R` beyond which
`(γ s) [T : 1]` remains in `affineOpen i₀.succ` for all real `T ≥ R`. -/
theorem endWind_fromPath_eq_degree {n d : ℕ}
    {Y : Set (Projectivization ℂ (Fin (n + 1) → ℂ))} {x : Fin n → ℂ} {i₀ : Fin n}
    (hi₀ : x i₀ ≠ 0) {g : Hco Y d x} (γ : Path g g) {R : ℝ}
    (hR : ∀ (s : I) (T : ℝ), R ≤ T →
      ((γ s).val (ProjectiveLine.affineParam 1 (T : ℂ))).val ∈
        Projectivization.affineOpen i₀.succ) :
    endWind hi₀ g (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) =
      Multiplicative.ofAdd
        (Circle.degree (endEvalCircleLoop i₀ γ (R : ℂ) fun s ↦ hR s R le_rfl)) := by
  unfold endWind
  simp only [MonoidHom.coe_mk]
  exact (endWindAux_mk hi₀ γ).trans
    (congrArg Multiplicative.ofAdd (pathEndWind_eq_degree_of_forall_ge hi₀ γ hR))

/-- On the escaping Fermat loop, the reciprocal normal coordinate `x₀ / x₁ = a_s(R)⁻¹` reverses
orientation, so `endWind` takes the value `-1`. -/
theorem endWind_fermatEscapingLoop (ζ : ℂ) (hζ : ζ ^ 3 = -1) (d : ℕ) (hd : 1 ≤ d) :
    endWind (by simp : fermatLeadingVector ζ 0 ≠ 0) (fermatRefMap ζ hζ d hd)
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (fermatEscapingLoop ζ hζ d hd))) =
      Multiplicative.ofAdd (-1) := by
  have hR : ∀ (s : I) (T : ℝ), (1 : ℝ) ≤ T →
      (((fermatEscapingLoop ζ hζ d hd s).val
        (ProjectiveLine.affineParam 1 (T : ℂ))).val) ∈
          Projectivization.affineOpen (0 : Fin 40).succ := by
    intro s T hT1
    rw [fermatEscapingLoop_affineParam_one, Projectivization.mk_mem_affineOpen_iff]
    have hTne : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by linarith)
    simpa [escapingCoeff_def, Circle.coe_ne_zero] using pow_ne_zero d hTne
  rw [endWind_fromPath_eq_degree _ (fermatEscapingLoop ζ hζ d hd) hR]
  have hdeg :
      Circle.degree (endEvalCircleLoop 0 (fermatEscapingLoop ζ hζ d hd) ((1 : ℝ) : ℂ)
        fun s ↦ hR s 1 le_rfl) =
        Circle.degree (shrinkingPhaseLoop (escapingRadius 1) (escapingRadius_pos 1)
          ((escapingRadius_le 1).trans (by norm_num))).inv := by
    refine Circle.degree_congr _ _ fun s ↦ Circle.ext ?_
    have hnum :
        Projectivization.affineChart (0 : Fin 40).succ
            (((fermatEscapingLoop ζ hζ d hd s).val
              (ProjectiveLine.affineParam 1 ((1 : ℝ) : ℂ))).val)
            ⟨0, (0 : Fin 40).pos⟩ =
          (shrinkingPhase s.val (escapingRadius 1) : ℂ)⁻¹ := by
      rw [Complex.ofReal_one, fermatEscapingLoop_affineParam_one,
        Projectivization.affineChart_succ_mk_zero]
      simp [escapingCoeff_def]
    have hden :
        Projectivization.affineChart (0 : Fin 40).succ
            (((fermatRefMap ζ hζ d hd).val
              (ProjectiveLine.affineParam 1 ((1 : ℝ) : ℂ))).val)
            ⟨0, (0 : Fin 40).pos⟩ = 1 := by
      rw [Complex.ofReal_one, fermatRefMap_affineParam_one,
        Projectivization.affineChart_succ_mk_zero]
      simp
    simp only [endEvalCircleLoop_coe_apply, Complex.ofReal_one] at hnum hden ⊢
    rw [hnum, hden]
    simp
  rw [hdeg, Circle.degree_inv, degree_shrinkingPhaseLoop]

/-- The end-winding homomorphism at the Fermat reference basepoint is surjective onto
`Multiplicative ℤ` for every `d ≥ 1` and `ζ³ = -1`. -/
theorem endWind_fermatRefMap_surjective (ζ : ℂ) (hζ : ζ ^ 3 = -1) (d : ℕ) (hd : 1 ≤ d) :
    Function.Surjective
      (endWind (by simp : fermatLeadingVector ζ 0 ≠ 0) (fermatRefMap ζ hζ d hd)) := by
  intro m
  let γ := FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (fermatEscapingLoop ζ hζ d hd))
  refine ⟨γ ^ (-m.toAdd), ?_⟩
  rw [map_zpow, endWind_fermatEscapingLoop, ← ofAdd_zsmul]
  simp

/-- For `ζ ^ 3 = -1`, the compact-open germ space `Hco fermatCubicClosure 2 (fermatLeadingVector ζ)`
admits a basepoint whose fundamental group surjects onto `Multiplicative ℤ`. -/
theorem exists_surjective_fundamentalGroup_fermat (ζ : ℂ) (hζ : ζ ^ 3 = -1) :
    ∃ g : Hco fermatCubicClosure 2 (fermatLeadingVector ζ),
      ∃ φ : FundamentalGroup (Hco fermatCubicClosure 2 (fermatLeadingVector ζ)) g →*
        Multiplicative ℤ, Function.Surjective φ :=
  ⟨fermatRefMap ζ hζ 2 (by decide),
    endWind (by simp : fermatLeadingVector ζ 0 ≠ 0) (fermatRefMap ζ hζ 2 (by decide)),
    endWind_fermatRefMap_surjective ζ hζ 2 (by decide)⟩

end TauCeti
