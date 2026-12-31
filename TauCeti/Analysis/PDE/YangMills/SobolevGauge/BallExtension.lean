/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.Ball.Opens
public import TauCeti.Analysis.PDE.YangMills.SobolevGauge.HomotopyClass
import TauCeti.Analysis.Normed.MulAction
import TauCeti.Analysis.PDE.YangMills.SobolevGauge.Approximation
import TauCeti.Analysis.PDE.YangMills.SobolevGauge.Critical
import TauCeti.Geometry.Lie.Subgroup.Unitary.NearestPoint
import TauCeti.Geometry.Manifold.SmoothApprox.Retract
import TauCeti.Topology.Homotopy.Extension.Shell

/-!
# Extending critical gauge transformations from an annulus to the ball

Let `G` be a closed subgroup of `U(n)`, let `E` be a real inner product space of finite dimension
`d`, let `1 ≤ k < d`, and let `O ∈ G^{k,d/k}` on the annulus `{a₀ < ‖x‖ < b}`, `0 ≤ a₀`. For
`a₀ < a < b` there is a map in `G^{k,d/k}` of the ball `{‖x‖ < b}` that is equal to `O` on the
smaller annulus `{a < ‖x‖ < b}` exactly when the homotopy class `[O]` on spheres
(`ClosedSubgroup.sphereClass`) is that of a constant map
(`ClosedSubgroup.MemWkp.exists_memWkp_ballOpens_iff`). The group `G` need not be connected, and the
constant need not be homotopic to `1`.

That the class of a map on the ball is that of a constant is
`ClosedSubgroup.MemWkpLoc.exists_sphereClass_eq_mk_const`. For the converse, `O` is approximated in
`W^{k,d/k}` by maps with values in `G` that are smooth on a shell inside `{a₀ < ‖x‖ < a}` and equal
to `O` off this shell (`ClosedSubgroup.MemWkpLoc.exists_seq_contDiffOn_tendstoWkpLoc`). Close
approximations have the class of `O`. A smooth map on a shell with the class of a constant map
extends smoothly over the ball after a change near the inner sphere of the shell
(`ClosedSubgroup.exists_contDiffOn_ball_of_sphereClass_eq_mk_const`): a null-homotopy fills the ball
continuously, and the filling is made smooth with the nearest-point retraction onto `G`.

## Main results

* `ClosedSubgroup.exists_contDiffOn_ball_of_sphereClass_eq_mk_const`: extension of smooth maps.
* `ClosedSubgroup.MemWkpLoc.exists_memWkpLoc_sup_ballOpens`,
  `ClosedSubgroup.MemWkp.exists_memWkp_sup_ballOpens`: an element of `G^{k,d/k}_loc(Ω)` or of
  `G^{k,d/k}(Ω)`, where `Ω` contains the annulus, whose homotopy class there is that of a constant
  map, agrees on `{a ≤ ‖x‖}` with an element of `G^{k,d/k}_loc(Ω ∪ {‖x‖ < b})`, respectively of
  `G^{k,d/k}(Ω ∪ {‖x‖ < b})`. For the exterior domain `Ω = {a₀ < ‖x‖}` the extension is defined on
  all of `E`.
* `ClosedSubgroup.MemWkp.exists_memWkp_ballOpens_iff`: the extension criterion.

## References

* S.-J. Oh and D. Tataru, *The hyperbolic Yang–Mills equation for connections in an arbitrary
  topological class*, Comm. Math. Phys. 365 (2019), arXiv:1709.08604, Lemmas 3.20–3.22.
-/

public section

open Filter MeasureTheory Metric Module Set TopologicalSpace TauCeti
open scoped ContDiff ENNReal Topology Matrix.Norms.Frobenius

namespace ClosedSubgroup

variable {n 𝕜 E : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜] [NormedAddCommGroup E]
  {G : ClosedSubgroup (Matrix.unitaryGroup n 𝕜)} {a₀ a b : ℝ} {O : E → Matrix n n 𝕜}

section Smooth

variable [NormedSpace ℝ E]

/-- A continuous `G`-valued map on the shell `a < ‖x‖ < b` whose restriction to the sphere of radius
`r` is null-homotopic agrees on `r ≤ ‖x‖ ≤ s` with a continuous `G`-valued map on `E`. -/
private theorem exists_continuous_eqOn_of_nullhomotopic
    (hO : ContinuousOn O (normShell E a b))
    (hG : ∀ x ∈ normShell E a b, O x ∈ ((↑) : Matrix.unitaryGroup n 𝕜 → Matrix n n 𝕜) '' G)
    {r s : ℝ} (hr : 0 < r) (har : a < r) (hsb : s < b) {γ : C(sphere (0 : E) 1, G)}
    (hγ : ∀ θ, ((γ θ : Matrix.unitaryGroup n 𝕜) : Matrix n n 𝕜) = O (r • (θ : E)))
    (hrs : r ≤ s) (hnull : γ.Nullhomotopic) :
    ∃ F : E → Matrix n n 𝕜, Continuous F ∧
      (∀ x, F x ∈ ((↑) : Matrix.unitaryGroup n 𝕜 → Matrix n n 𝕜) '' G) ∧
      EqOn F O ((fun x : E ↦ ‖x‖) ⁻¹' Icc r s) := by
  classical
  have hsub : (fun x : E ↦ ‖x‖) ⁻¹' Icc r s ⊆ normShell E a b := fun x hx ↦
    mem_normShell.2 ⟨har.trans_le hx.1, hx.2.trans_lt hsb⟩
  -- Lift `O` to a map into `G` on the closed shell.
  obtain ⟨c, hc⟩ := exists_continuousMap_coe_eq (G := G)
    (continuousOn_iff_continuous_domRestrict.1 (hO.mono hsub)) fun x ↦ hG x (hsub x.property)
  let f : E → G := fun x ↦ if h : x ∈ (fun x : E ↦ ‖x‖) ⁻¹' Icc r s then c ⟨x, h⟩ else 1
  have hfc {x : E} (hx : x ∈ (fun x : E ↦ ‖x‖) ⁻¹' Icc r s) : f x = c ⟨x, hx⟩ := dite_eq_left hx
  have hf : ContinuousOn f ((fun x : E ↦ ‖x‖) ⁻¹' Icc r s) :=
    continuousOn_iff_continuous_domRestrict.2 (c.continuous.congr fun x ↦ (hfc x.property).symm)
  have hθ (θ : sphere (0 : E) 1) : r • (θ : E) ∈ (fun x : E ↦ ‖x‖) ⁻¹' Icc r s := by
    rw [mem_preimage, norm_smul_of_mem_sphere hr.le]
    exact ⟨le_rfl, hrs⟩
  obtain ⟨F, hF⟩ := hf.exists_continuousMap_eqOn_shell hnull fun θ ↦ by
    rw [hfc (hθ θ)]
    exact Subtype.ext (Subtype.ext ((hc _).trans (hγ θ).symm))
  refine ⟨fun x ↦ ((F x : Matrix.unitaryGroup n 𝕜) : Matrix n n 𝕜),
    continuous_subtypeVal.comp (continuous_subtypeVal.comp F.continuous),
    fun x ↦ mem_image_of_mem _ (F x).property, fun x hx ↦ ?_⟩
  simp only [hF hx, hfc hx, hc, domRestrict_apply]

omit [DecidableEq n] in
/-- A smooth map `V` and a map `O` that is smooth on `t < ‖x‖ < b` and equal to `V` on
`t ≤ ‖x‖ < c`, `t < c`, glue to a smooth map on the ball `‖x‖ < b`. -/
private theorem contDiffOn_ball_ite {V : E → Matrix n n 𝕜} {t c : ℝ} (hV : ContDiff ℝ ∞ V)
    (hO : ContDiffOn ℝ ∞ O (normShell E t b)) (htc : t < c) (hVO : ∀ x, ‖x‖ ∈ Ico t c → V x = O x) :
    ContDiffOn ℝ ∞ (fun x ↦ if ‖x‖ < c then V x else O x) (ball 0 b) := by
  refine ((hV.contDiffOn (s := ball 0 c)).congr fun x hx ↦
    ite_eq_left (mem_ball_zero_iff.1 hx)).union_of_isOpen (hO.congr fun x hx ↦ ?_) isOpen_ball
      (normShell E t b).isOpen |>.mono fun x hx ↦ ?_
  · split_ifs with h
    · exact hVO x ⟨(mem_normShell.1 hx).1.le, h⟩
    · rfl
  · exact (lt_or_ge ‖x‖ c).imp mem_ball_zero_iff.2 fun h ↦
      mem_normShell.2 ⟨htc.trans_le h, mem_ball_zero_iff.1 hx⟩

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
  [μ.IsAddHaarMeasure]

/-- **Smooth extension from a shell to the ball.** Let `O` be smooth on the shell `a₀ < ‖x‖ < b`,
`0 ≤ a₀`, with values in `G`, and suppose that its class is that of a constant map. Then for every
`a > a₀` there is a map, smooth on the ball `‖x‖ < b` with values in `G`, that is equal to `O`
wherever `a ≤ ‖x‖`. -/
theorem exists_contDiffOn_ball_of_sphereClass_eq_mk_const (ha₀ : 0 ≤ a₀) (ha : a₀ < a) (hb : a₀ < b)
    (hO : ContDiffOn ℝ ∞ O (normShell E a₀ b))
    (hG : ∀ x ∈ normShell E a₀ b, O x ∈ ((↑) : Matrix.unitaryGroup n 𝕜 → Matrix n n 𝕜) '' G)
    {g : G} (hg : G.sphereClass a₀ b O μ = HomotopyClassGroup.mk _ G (ContinuousMap.const _ g)) :
    ∃ O' : E → Matrix n n 𝕜, ContDiffOn ℝ ∞ O' (ball 0 b) ∧
      (∀ x ∈ ball (0 : E) b, O' x ∈ ((↑) : Matrix.unitaryGroup n 𝕜 → Matrix n n 𝕜) '' G) ∧
      ∀ x, a ≤ ‖x‖ → O' x = O x := by
  classical
  -- Choose radii `a₀ < r < t < c < s < b` with `c ≤ a`.
  obtain ⟨c, hc₀, hc⟩ := exists_between (lt_min ha hb)
  obtain ⟨r, hr, hrc⟩ := exists_between hc₀
  obtain ⟨t, hrt, htc⟩ := exists_between hrc
  obtain ⟨s, hcs, hsb⟩ := exists_between (hc.trans_le (min_le_right _ _))
  have hr0 : 0 < r := ha₀.trans_lt hr
  have hrs : r < s := hrc.trans hcs
  have hrI : r ∈ Ioo a₀ b := ⟨hr, hrs.trans hsb⟩
  -- The restriction to the sphere of radius `r` is null-homotopic.
  obtain ⟨γ, hγ⟩ := exists_continuousMap_coe_eq (G := G)
    (hO.continuousOn.comp_continuous (f := fun θ : sphere (0 : E) 1 ↦ r • (θ : E)) (by fun_prop)
      fun θ ↦ (coe_normShell E a₀ b).superset (norm_smul_mem_Ioo_of_mem_sphere ha₀ hrI θ))
    fun θ ↦ hG _ ((coe_normShell E a₀ b).superset (norm_smul_mem_Ioo_of_mem_sphere ha₀ hrI θ))
  have hnull : γ.Nullhomotopic := by
    refine ⟨g, HomotopyClassGroup.mk_eq_mk_iff.1 ?_⟩
    rw [← hg]
    exact (sphereClass_eq_mk_of_continuousOn ha₀
      (hO.continuousOn.mono (coe_normShell E a₀ b).superset)
      (fun x hx ↦ hG x (mem_normShell.2 hx)) hrI hγ).symm
  obtain ⟨F, hF, hFG, hFO⟩ :=
    exists_continuous_eqOn_of_nullhomotopic hO.continuousOn hG hr0 hr hsb hγ hrs.le hnull
  -- Smooth the filling, keeping it fixed on `t ≤ ‖x‖ ≤ c`.
  obtain ⟨ε, hε, hπ, -, -⟩ := G.exists_pos_contDiffOn_matrixNearestPoint
  obtain ⟨V, hV, hVG, hVF, -⟩ := hF.exists_contDiff_mem_eqOn_of_retraction (n := ⊤) hFG
    isOpen_thickening (self_subset_thickening hε _) hπ (fun M _ ↦ G.matrixNearestPoint_mem M)
    (by rintro _ ⟨g, hg, rfl⟩; exact G.matrixNearestPoint_coe hg)
    (S := (fun x : E ↦ ‖x‖) ⁻¹' Icc t c) (U := normShell E r s)
    (isClosed_Icc.preimage continuous_norm)
    ((normShell E r s).isOpen.mem_nhdsSet.2 fun x hx ↦
      mem_normShell.2 ⟨hrt.trans_le hx.1, hx.2.trans_lt hcs⟩)
    ((hO.mono (normShell_mono hr.le hsb.le)).congr fun x hx ↦
      hFO (Ioo_subset_Icc_self (mem_normShell.1 hx)))
    univ_mem
  have hVO {x : E} (hx : ‖x‖ ∈ Icc t c) : V x = O x :=
    (hVF hx).trans (hFO (Icc_subset_Icc hrt.le hcs.le hx))
  -- Glue `V` and `O` along the overlap `t ≤ ‖x‖ ≤ c`.
  refine ⟨fun x ↦ if ‖x‖ < c then V x else O x,
    contDiffOn_ball_ite hV (hO.mono (normShell_mono (hr.trans hrt).le le_rfl)) htc
      fun x hx ↦ hVO (Ico_subset_Icc_self hx), fun x hx ↦ ?_, fun x hx ↦
    ite_eq_right ((hc.trans_le (min_le_left _ _)).le.trans hx).not_gt⟩
  · dsimp only
    split_ifs with hxc
    · exact hVG x
    · exact hG x (mem_normShell.2 ⟨hc₀.trans_le (not_lt.1 hxc), mem_ball_zero_iff.1 hx⟩)

end Smooth

/-- If `Ω` contains the shell `a₀ < ‖x‖ < b`, then `Ω ∪ {‖x‖ < b}` is covered by the ball `‖x‖ < s`
and the part `r < ‖x‖` of `Ω`, for `a₀ < r < s`. -/
private theorem sup_ballOpens_le_iSup {Ω : Opens E} (hΩ : (fun x : E ↦ ‖x‖) ⁻¹' Ioo a₀ b ⊆ Ω)
    {r s : ℝ} (hr : a₀ < r) (hrs : r < s) :
    Ω ⊔ ballOpens E b ≤ ⨆ i : Bool, Bool.rec (ballOpens E s) (Ω ⊓ normExterior E r) i := by
  intro x hx
  rw [iSup_bool_eq]
  rcases lt_or_ge ‖x‖ s with hxs | hxs
  · exact .inr (mem_ballOpens.2 hxs)
  · exact .inl ⟨hx.elim id fun hxb ↦ hΩ ⟨(hr.trans hrs).trans_le hxs, mem_ballOpens.1 hxb⟩,
      (mem_normExterior E x).2 (hrs.trans_le hxs)⟩

variable [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [μ.IsAddHaarMeasure] {k : ℕ} {Ω : Opens E}

/-- **Extension over the ball, for the local classes.** In dimension `d`, let `1 ≤ k < d` and
`O ∈ G^{k,d/k}_loc(Ω)`, where `Ω` contains the annulus `a₀ < ‖x‖ < b`, `0 ≤ a₀`, and suppose that
the class of `O` on this annulus is that of a constant map. Then for every `a > a₀` there is
`O' ∈ G^{k,d/k}_loc(Ω ∪ {‖x‖ < b})` with `O' x = O x` whenever `a ≤ ‖x‖`. -/
theorem MemWkpLoc.exists_memWkpLoc_sup_ballOpens (hk : 1 ≤ k) (hkd : k < finrank ℝ E)
    (h : G.MemWkpLoc k (finrank ℝ E / k) Ω O μ) (ha₀ : 0 ≤ a₀) (ha : a₀ < a) (hb : a₀ < b)
    (hΩ : (fun x : E ↦ ‖x‖) ⁻¹' Ioo a₀ b ⊆ Ω) {g : G}
    (hg : G.sphereClass a₀ b O μ = HomotopyClassGroup.mk _ G (ContinuousMap.const _ g)) :
    ∃ O' : E → Matrix n n 𝕜, G.MemWkpLoc k (finrank ℝ E / k) (Ω ⊔ ballOpens E b) O' μ ∧
      ∀ x, a ≤ ‖x‖ → O' x = O x := by
  -- Choose radii `a₀ < a₁ < c < a₂` with `a₂ < a` and `a₂ < b`.
  obtain ⟨a₂, ha₂, ha₂'⟩ := exists_between (lt_min ha hb)
  obtain ⟨a₁, ha₁, ha₁₂⟩ := exists_between ha₂
  obtain ⟨c, hc₁, hc₂⟩ := exists_between ha₁₂
  have ha₂b : a₂ < b := ha₂'.trans_le (min_le_right _ _)
  have hcl : closure (normShell E a₁ a₂ : Set E) ⊆ Ω :=
    (closure_normShell_subset_normShell ha₁ ha₂b).trans ((coe_normShell E a₀ b).subset.trans hΩ)
  -- Approximate `O` by maps that are smooth on `a₁ < ‖x‖ < a₂` and equal to `O` elsewhere.
  obtain ⟨V, hV, -, hVO, hVs, hVG, hVt⟩ := h.exists_seq_contDiffOn_tendstoWkpLoc hk hkd
    isCompact_closure_normShell hcl (V := ⊥) le_rfl (by simp)
  obtain ⟨j, hj⟩ :=
    (eventually_sphereClass_eq_of_tendstoWkpLoc hk hkd.le (.of_forall hV) h hVt ha₀ hΩ).exists
  have hj' : G.sphereClass a₁ a₂ (V j) μ =
      HomotopyClassGroup.mk _ G (ContinuousMap.const _ g) := by
    rw [((hV j).memWkpLoc_one_finrank hk hkd.le).sphereClass_eq_of_le ha₀ hΩ ha₁.le ha₁₂ ha₂b.le,
      hj, hg]
  obtain ⟨O', hO's, hO'G, hO'V⟩ := exists_contDiffOn_ball_of_sphereClass_eq_mk_const
    (ha₀.trans ha₁.le) hc₁ ha₁₂ (hVs j) (hVG j) hj'
  refine ⟨O', ?_, fun x hx ↦ ?_⟩
  · -- `O'` is smooth on `‖x‖ < a₂` and equal to `V j` on `c < ‖x‖`.
    have h₁ : G.MemWkpLoc k (finrank ℝ E / k) (ballOpens E a₂) O' μ :=
      memWkpLoc_of_contDiffOn
        ((hO's.of_le (by exact_mod_cast le_top)).mono (coe_ballOpens E a₂).subset)
        fun x hx ↦ hO'G x (mem_ball_zero_iff.2 (mem_ballOpens.1 hx))
    have h₂ : G.MemWkpLoc k (finrank ℝ E / k) (Ω ⊓ normExterior E c) O' μ :=
      ((hV j).mono inf_le_left).congr_ae <|
        ae_restrict_of_forall_mem (Ω ⊓ normExterior E c).isOpen.measurableSet fun x hx ↦
          (hO'V x ((mem_normExterior E x).1 hx.2).le).symm
    exact ((memWkpLoc_iSup_iff _).2 (Bool.rec h₁ h₂)).mono
      (sup_ballOpens_le_iSup hΩ (ha₁.trans hc₁) hc₂)
  · have hxa₂ : a₂ ≤ ‖x‖ := (ha₂'.trans_le (min_le_left _ _)).le.trans hx
    rw [hO'V x (hc₂.le.trans hxa₂), hVO j x fun hx' ↦ (mem_normShell.1 hx').2.not_ge hxa₂]

/-- **Extension over the ball.** In dimension `d`, let `1 ≤ k < d` and `O ∈ G^{k,d/k}(Ω)`, where `Ω`
contains the annulus `a₀ < ‖x‖ < b`, `0 ≤ a₀`, and suppose that the class of `O` on this annulus is
that of a constant map. Then for every `a > a₀` there is `O' ∈ G^{k,d/k}(Ω ∪ {‖x‖ < b})` with
`O' x = O x` whenever `a ≤ ‖x‖`. -/
theorem MemWkp.exists_memWkp_sup_ballOpens (hk : 1 ≤ k) (hkd : k < finrank ℝ E)
    (h : G.MemWkp k (finrank ℝ E / k) Ω O μ) (ha₀ : 0 ≤ a₀) (ha : a₀ < a) (hb : a₀ < b)
    (hΩ : (fun x : E ↦ ‖x‖) ⁻¹' Ioo a₀ b ⊆ Ω) {g : G}
    (hg : G.sphereClass a₀ b O μ = HomotopyClassGroup.mk _ G (ContinuousMap.const _ g)) :
    ∃ O' : E → Matrix n n 𝕜, G.MemWkp k (finrank ℝ E / k) (Ω ⊔ ballOpens E b) O' μ ∧
      ∀ x, a ≤ ‖x‖ → O' x = O x := by
  obtain ⟨a₂, ha₂, ha₂'⟩ := exists_between (lt_min ha hb)
  obtain ⟨c, hc₂, hcb⟩ := exists_between (ha₂'.trans_le (min_le_right _ _))
  obtain ⟨O', hO', hO'O⟩ :=
    h.memWkpLoc.exists_memWkpLoc_sup_ballOpens hk hkd ha₀ ha₂ hb hΩ hg
  refine ⟨O', memWkp_iff.2 ⟨?_, hO'.ae_mem⟩, fun x hx ↦
    hO'O x ((ha₂'.trans_le (min_le_left _ _)).le.trans hx)⟩
  -- The closure of the ball `‖x‖ < c` is compact in the domain, and `O' = O` on `a₂ < ‖x‖`.
  have hcl : closure (ballOpens E c : Set E) ⊆ closedBall 0 c := by
    rw [coe_ballOpens]
    exact closure_ball_subset_closedBall
  have h₁ : TauCeti.MemWkp k (finrank ℝ E / k) (ballOpens E c) O' μ :=
    hO'.memWkp ((isCompact_closedBall (0 : E) c).of_isClosed_subset isClosed_closure hcl)
      fun x hx ↦ .inr (mem_ballOpens.2 ((mem_closedBall_zero_iff.1 (hcl hx)).trans_lt hcb))
  have h₂ : TauCeti.MemWkp k (finrank ℝ E / k) (Ω ⊓ normExterior E a₂) O' μ :=
    (h.memWkp.mono inf_le_left).congr_ae <|
      ae_restrict_of_forall_mem (Ω ⊓ normExterior E a₂).isOpen.measurableSet fun x hx ↦
        (hO'O x ((mem_normExterior E x).1 hx.2).le).symm
  exact memWkp_of_le_iSup _ (sup_ballOpens_le_iSup hΩ ha₂ hc₂) (Bool.rec h₁ h₂)

/-- **The extension criterion.** In dimension `d`, let `1 ≤ k < d`, `0 ≤ a₀ < a < b`, and let
`O ∈ G^{k,d/k}` on the annulus `a₀ < ‖x‖ < b`. There is an element of `G^{k,d/k}` of the ball
`‖x‖ < b` that is equal to `O` almost everywhere on the annulus `a < ‖x‖ < b` exactly when the class
of `O` is that of a constant map. Since `G` may be disconnected, the constant need not be homotopic
to `1`. -/
theorem MemWkp.exists_memWkp_ballOpens_iff (hk : 1 ≤ k) (hkd : k < finrank ℝ E)
    (h : G.MemWkp k (finrank ℝ E / k) (normShell E a₀ b) O μ) (ha₀ : 0 ≤ a₀) (ha : a₀ < a)
    (hab : a < b) :
    (∃ O' : E → Matrix n n 𝕜, G.MemWkp k (finrank ℝ E / k) (ballOpens E b) O' μ ∧
      O' =ᵐ[μ.restrict (normShell E a b)] O) ↔
      ∃ g : G, G.sphereClass a₀ b O μ = HomotopyClassGroup.mk _ G (ContinuousMap.const _ g) := by
  constructor
  · rintro ⟨O', hO', hO'O⟩
    rw [coe_normShell] at hO'O
    obtain ⟨g, hg⟩ := (hO'.memWkpLoc.memWkpLoc_one_finrank hk hkd.le).exists_sphereClass_eq_mk_const
      (ha₀.trans ha.le) (coe_ballOpens E b).superset
    refine ⟨g, ?_⟩
    rw [← (h.memWkpLoc.memWkpLoc_one_finrank hk hkd.le).sphereClass_eq_of_le ha₀
      (coe_normShell E a₀ b).superset ha.le hab le_rfl,
      ← sphereClass_congr_ae (ha₀.trans ha.le) hO'O, hg]
  · rintro ⟨g, hg⟩
    obtain ⟨O', hO', hO'O⟩ := h.exists_memWkp_sup_ballOpens hk hkd ha₀ ha (ha.trans hab)
      (coe_normShell E a₀ b).superset hg
    exact ⟨O', hO'.mono le_sup_right, ae_restrict_of_forall_mem
      (normShell E a b).isOpen.measurableSet fun x hx ↦ hO'O x (mem_normShell.1 hx).1.le⟩

end ClosedSubgroup
