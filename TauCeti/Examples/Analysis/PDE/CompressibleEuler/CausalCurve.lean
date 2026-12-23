/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.CompressibleEuler.CausalCurve.CausalPast

/-!
# Causal curves and causal pasts for the static cone field

Checks for `TauCeti.CompressibleEuler.IsCausalCurve` and `TauCeti.CompressibleEuler.causalPast` with
the cone field `(c, v) = (1, 0)` in one space dimension.

* A uniform motion is causal on an interval of positive length exactly when its speed is at most
  `1`, and `t ↦ |t|` is a causal curve with a corner.
* The causal past of `(1, 0)` in the half-space `{t ≥ 0}` contains the end `(0, 1)` of a null curve,
  but not `(0, 11/10)`.
* The causal past in `D` is not the intersection of `D` with the causal past in a larger set: after
  removing the slit `{1/2} × [-1, 1]`, the point `(0, 0)` is no longer in the causal past of
  `(1, 0)`.
* After removing only the point `(1/2, 0)`, the causal past of `(1, 0)` is not compact, and `(1, 0)`
  does not depend on the initial slice. The curves `x = ε`, `ε > 0`, on `[1/2, 1]` stay in this set,
  and their limit is past-inextendible on `(1/2, 1]`: a limit of causal curves need not reach the
  limit of their starting times.
-/

public section

open Set Filter Topology

namespace TauCeti.CompressibleEuler.Examples

/-- The static cone field `(c, v) = (1, 0)` in one space dimension. -/
def staticCone : ℝ × ℝ → ℝ × ℝ := fun _ ↦ (1, 0)

/-- The value of the static cone field. -/
@[simp] theorem staticCone_apply (q : ℝ × ℝ) : staticCone q = (1, 0) := (rfl)

/-- The static cone field is continuous. -/
theorem continuous_staticCone : Continuous staticCone :=
  (continuous_const (y := ((1, 0) : ℝ × ℝ))).congr fun q ↦ (staticCone_apply q).symm

/-- A uniform motion of speed at most `1` in `D` is causal for the static cone field. -/
theorem isCausalCurve_staticCone {D : Set (ℝ × ℝ)} {J : Set ℝ} (hJ : J.OrdConnected) {a y w : ℝ}
    (hD : ∀ t ∈ J, (t, y + (t - a) * w) ∈ D) (hw : |w| ≤ 1) :
    IsCausalCurve staticCone D J fun t ↦ y + (t - a) * w :=
  isCausalCurve_add_smul hJ a y w hD fun _ _ ↦ by simpa using hw

/-- The displacement of a causal curve of the static cone field is at most the elapsed time. -/
theorem abs_sub_le_of_isCausalCurve {D : Set (ℝ × ℝ)} {J : Set ℝ} {x : ℝ → ℝ}
    (hx : IsCausalCurve staticCone D J x) {s t : ℝ} (hs : s ∈ J) (ht : t ∈ J) (hst : s ≤ t) :
    |x t - x s| ≤ t - s := by
  simpa using hx.norm_sub_le (M := 1) (by simp) hs ht hst

/-- A uniform motion on an interval of positive length is causal exactly when its speed is at most
`1`; for example the speed `1/2` is allowed and the speed `2` is not. -/
theorem isCausalCurve_mul_iff {a b w : ℝ} (hab : a < b) :
    IsCausalCurve staticCone univ (Icc a b) (fun t ↦ t * w) ↔ |w| ≤ 1 := by
  refine ⟨fun h ↦ ?_, fun hw ↦ by
    simpa using isCausalCurve_staticCone (a := 0) (y := 0) ordConnected_Icc
      (fun _ _ ↦ mem_univ _) hw⟩
  have := abs_sub_le_of_isCausalCurve h ⟨le_rfl, hab.le⟩ ⟨hab.le, le_rfl⟩ hab.le
  rw [← sub_mul, abs_mul, abs_of_pos (sub_pos.2 hab)] at this
  exact le_of_mul_le_mul_left (by linarith) (sub_pos.2 hab)

/-- The curve `t ↦ |t|`, with a corner at the time `0`, is causal on `[-1, 1]`. -/
theorem isCausalCurve_abs : IsCausalCurve staticCone univ (Icc (-1) 1) fun t ↦ |t| := by
  have h₁ := (isCausalCurve_mul_iff (w := -1) (show (-1 : ℝ) < 0 by norm_num)).2 (by simp)
  have h₂ := (isCausalCurve_mul_iff (w := 1) (show (0 : ℝ) < 1 by norm_num)).2 (by simp)
  have h := (h₁.congr (y := fun t ↦ |t|) fun t ht ↦ by simp [abs_of_nonpos ht.2]).union
    (h₂.congr (y := fun t ↦ |t|) fun t ht ↦ by simp [abs_of_nonneg ht.1])
    (isGreatest_Icc (by norm_num)) (isLeast_Icc (by norm_num))
  rwa [Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)] at h

/-! ### Causal pasts -/

/-- The causal past of `(1, 0)` in the half-space is the triangle `0 ≤ t ≤ 1`, `|x| ≤ 1 - t`. -/
theorem causalPast_staticCone : causalPast staticCone (Ici 0 ×ˢ univ) (1, 0) =
    {q | q.1 ∈ Icc 0 1 ∧ |q.2| ≤ 1 - q.1} := by
  have h := causalPast_const 1 (0 : ℝ) 0 (1, 0)
  rw [show (fun _ ↦ (1, 0)) = staticCone from funext fun q ↦ (staticCone_apply q).symm] at h
  simpa using h

/-- The null curve `x = 1 - t` starts in the causal past of `(1, 0)`. -/
theorem zero_one_mem_causalPast :
    ((0, 1) : ℝ × ℝ) ∈ causalPast staticCone (Ici 0 ×ˢ univ) (1, 0) := by
  simp [causalPast_staticCone]

/-- Points outside the cone are not in the causal past. -/
theorem notMem_causalPast :
    ((0, 11 / 10) : ℝ × ℝ) ∉ causalPast staticCone (Ici 0 ×ˢ univ) (1, 0) := by
  rw [causalPast_staticCone]
  rintro ⟨-, h⟩
  norm_num [abs_of_pos] at h

/-- The causal past is taken inside the given set: in the half-space without the slit
`{1/2} × [-1, 1]`, the point `(0, 0)` is not in the causal past of `(1, 0)`. -/
theorem zero_notMem_causalPast_slit : ((0, 0) : ℝ × ℝ) ∉
    causalPast staticCone ((Ici 0 ×ˢ univ) \ ({1 / 2} ×ˢ Icc (-1) 1)) (1, 0) := by
  intro h
  obtain ⟨-, x, hx, -, hx₁⟩ := mem_causalPast_iff_exists_Icc.1 h
  have hmem : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  have h₁ := abs_sub_le_of_isCausalCurve hx hmem ⟨zero_le_one, le_rfl⟩ hmem.2
  simp only at hx₁
  rw [hx₁, zero_sub, abs_neg, abs_le] at h₁
  exact (hx.mem _ hmem).2 ⟨rfl, by linarith [h₁.1], by linarith [h₁.2]⟩

/-! ### The punctured half-space -/

/-- The half-space `{t ≥ 0}` without the point `(1/2, 0)`. -/
noncomputable def puncturedHalfSpace : Set (ℝ × ℝ) := (Ici 0 ×ˢ univ) \ {(1 / 2, 0)}

/-- Membership in the punctured half-space. -/
@[simp] theorem mem_puncturedHalfSpace {q : ℝ × ℝ} :
    q ∈ puncturedHalfSpace ↔ 0 ≤ q.1 ∧ q ≠ (1 / 2, 0) := by
  simp [puncturedHalfSpace]

/-- The causal past of `(1, 0)` in the punctured half-space is not compact: it contains the points
`(1/2, 1/(n + 2))`, but not their limit. -/
theorem not_isCompact_causalPast_puncturedHalfSpace :
    ¬ IsCompact (causalPast staticCone puncturedHalfSpace (1, 0)) := by
  intro h
  have hlim : Tendsto (fun n : ℕ ↦ ((1 / 2, 1 / 2 * (1 / ((n : ℝ) + 1))) : ℝ × ℝ)) atTop
      (𝓝 (1 / 2, 0)) := by
    refine tendsto_const_nhds.prodMk_nhds ?_
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (1 / 2 : ℝ)
  refine (mem_puncturedHalfSpace.1 (causalPast_subset (h.isClosed.mem_of_tendsto hlim
    (.of_forall fun n ↦ ?_)))).2 rfl
  have hn : 0 < 1 / ((n : ℝ) + 1) := by positivity
  have hn₁ : 1 / ((n : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith [n.cast_nonneg (α := ℝ)]
  refine mem_causalPast_iff_exists_Icc.2 ⟨by norm_num, _, isCausalCurve_staticCone (a := 1) (y := 0)
    (w := -(1 / ((n : ℝ) + 1))) ordConnected_Icc (fun t ht ↦ ?_) ?_, by ring, by simp⟩
  · refine mem_puncturedHalfSpace.2 ⟨by linarith [ht.1], fun h ↦ ?_⟩
    obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 h
    simp only at h₁ h₂
    subst h₁
    linarith
  · rwa [abs_neg, abs_of_pos hn]

/-- The point `(1, 0)` does not depend on the initial slice in the punctured half-space. -/
theorem notMem_futureDomainOfDependence_puncturedHalfSpace :
    ((1, 0) : ℝ × ℝ) ∉ futureDomainOfDependence staticCone puncturedHalfSpace ({0} ×ˢ univ) := by
  refine fun h ↦ not_isCompact_causalPast_puncturedHalfSpace (isCompact_causalPast ?_ ?_
    continuous_staticCone.continuousOn Subset.rfl h)
  · exact (isClosed_Ici.prod isClosed_univ).isLocallyClosed.inter
      isClosed_singleton.isOpen_compl.isLocallyClosed
  · exact sdiff_subset

/-- For `ε ≠ 0` the constant curve `x = ε` on `[1/2, 1]` is causal in the punctured half-space. -/
theorem isPastCausalCurve_const_puncturedHalfSpace {ε : ℝ} (hε : ε ≠ 0) :
    IsPastCausalCurve staticCone puncturedHalfSpace (1, ε) (Icc (1 / 2) 1) fun _ ↦ ε := by
  refine ⟨?_, isGreatest_Icc (by norm_num), rfl⟩
  simpa using isCausalCurve_staticCone (a := 0) (y := ε) (w := 0) ordConnected_Icc
    (fun t ht ↦ mem_puncturedHalfSpace.2 ⟨by linarith [ht.1], by simp [hε]⟩) (by simp)

/-- The limit `x = 0` of these curves is causal on `(1/2, 1]` only, and it is past-inextendible in
the punctured half-space. -/
theorem isPastInextendible_zero_puncturedHalfSpace :
    IsPastCausalCurve staticCone puncturedHalfSpace (1, 0) (Ioc (1 / 2) 1) (fun _ ↦ 0) ∧
      IsPastInextendible staticCone puncturedHalfSpace (1, 0) (Ioc (1 / 2) 1) fun _ ↦ 0 := by
  constructor
  · refine ⟨?_, ⟨⟨by norm_num, le_rfl⟩, fun t ht ↦ ht.2⟩, rfl⟩
    simpa using isCausalCurve_staticCone (a := 0) (y := 0) (w := 0) ordConnected_Ioc
      (fun t ht ↦ mem_puncturedHalfSpace.2 ⟨by linarith [ht.1], by simp [ht.1.ne']⟩) (by simp)
  · refine isPastInextendible_iff.2 fun J y hy hJ hyx ↦ Subset.antisymm (fun t ht ↦ ?_) hJ
    refine ⟨not_le.1 fun hle ↦ ?_, hy.isGreatest.2 ht⟩
    -- An extension to earlier times passes through the missing point.
    have hmem : (1 / 2 : ℝ) ∈ J := hy.ordConnected.out ht hy.isGreatest.1 ⟨hle, by norm_num⟩
    have hcl : (1 / 2 : ℝ) ∈ closure (Ioc (1 / 2 : ℝ) 1) := by
      rw [closure_Ioc (by norm_num)]
      norm_num
    have := mem_closure_iff_nhdsWithin_neBot.1 hcl
    have hy₀ : y (1 / 2) = 0 := tendsto_nhds_unique
      ((hy.continuousOn _ hmem).mono hJ).tendsto
      (tendsto_const_nhds.congr' (eventually_mem_nhdsWithin.mono fun t ht ↦ (hyx ht).symm))
    exact (mem_puncturedHalfSpace.1 (hy.mem _ hmem)).2 (by rw [hy₀])

end TauCeti.CompressibleEuler.Examples
