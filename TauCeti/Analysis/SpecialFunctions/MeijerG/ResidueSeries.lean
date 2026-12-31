/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.MeijerG.Basic
public import TauCeti.Analysis.SpecialFunctions.FoxH.Contour
import TauCeti.Analysis.Contour.Residue.ChangeOfVariables
import TauCeti.Analysis.InnerProductSpace.FarFieldDistance
import TauCeti.Analysis.SpecialFunctions.Gamma.Recurrence

/-!
# The Meijer G-function and its residue series

We use the logarithmic variable `w`, so the power in the integrand is `exp (-s * w)`.
`hasSum_meijerGLog` gives the left expansion for `p < q`, and for `p = q` with `w.re < 0`.
`hasSum_meijerGLog_right` gives the right expansion for `q < p`, and for `p = q` with `0 < w.re`.

The Gamma recurrence bounds the integrand on successive translates of a small circle
by a geometric progression. The radius can be fixed along a pole progression because
the weights are one. This handles poles of arbitrary multiplicity without expanding any
Laurent series. Each distinct pole contributes only once.

The residue prescription follows Prudnikov, Brychkov and Marichev, *Integrals and Series*,
vol. 3, 8.2.1.1 and 8.2.2.3, and Brychkov, Marichev and Savischenko, *Handbook of Mellin
Transforms*, §3.36. Prior formal statements include lean-SFIT at 33d8c89,
`SFIT/Mellin/MeijerG.lean`, and lean-DLMF at 6f46232b, `DLMF/GeneralizedHypergeometric/`.
The convergence proof here is independent.
-/

public section

noncomputable section

open Complex Filter Topology Set Metric Bornology

namespace TauCeti.MeijerGParams

variable (P : MeijerGParams) {w : ℂ}

/-- The residue prescription for the Meijer G-function. In the balanced case on the
imaginary axis we use the Fox H contour. The intended domain is `P.domain` for separated
parameters. -/
def meijerGLog (w : ℂ) : ℂ :=
  if P.p < P.q ∨ (P.p = P.q ∧ w.re < 0) then
    ∑' s : P.toFoxH.leftPoles, Contour.residue (P.toFoxH.foxHIntegrand w) s
  else if P.q < P.p ∨ (P.p = P.q ∧ 0 < w.re) then
    -∑' s : P.toFoxH.rightPoles, Contour.residue (P.toFoxH.foxHIntegrand w) s
  else P.toFoxH.foxHLog w

theorem meijerGLog_def (w : ℂ) :
    P.meijerGLog w =
      if P.p < P.q ∨ (P.p = P.q ∧ w.re < 0) then
        ∑' s : P.toFoxH.leftPoles, Contour.residue (P.toFoxH.foxHIntegrand w) s
      else if P.q < P.p ∨ (P.p = P.q ∧ 0 < w.re) then
        -∑' s : P.toFoxH.rightPoles, Contour.residue (P.toFoxH.foxHIntegrand w) s
      else P.toFoxH.foxHLog w := (rfl)

theorem meijerGLog_eq_tsum_left (hw : P.p < P.q ∨ (P.p = P.q ∧ w.re < 0)) :
    P.meijerGLog w = ∑' s : P.toFoxH.leftPoles, Contour.residue (P.toFoxH.foxHIntegrand w) s :=
  ite_eq_left hw

theorem meijerGLog_eq_neg_tsum_right (hw : P.q < P.p ∨ (P.p = P.q ∧ 0 < w.re)) :
    P.meijerGLog w = -∑' s : P.toFoxH.rightPoles, Contour.residue (P.toFoxH.foxHIntegrand w) s := by
  rw [meijerGLog_def]
  split_ifs <;> grind

theorem meijerGLog_eq_foxHLog (hpq : P.p = P.q) (hw : w.re = 0) :
    P.meijerGLog w = P.toFoxH.foxHLog w := by
  simp [meijerGLog_def, hpq, hw]

/-! ## Contraction under translation -/

private def factors (L : List ℂ) (s : ℂ) : ℝ :=
  (L.map fun c => ‖c + s - 1‖).prod

private theorem norm_foxHKernel_sub_one (s : ℂ)
    (hs : ∀ c ∈ P.aTop ++ P.bBot, c + s - 1 ≠ 0) :
    ‖P.toFoxH.foxHKernel (s - 1)‖ =
      factors (P.aTop ++ P.aBot) s / factors (P.bTop ++ P.bBot) s *
        ‖P.toFoxH.foxHKernel s‖ := by
  have h₁ (c : ℂ) :
      ‖Gamma (c + (s - 1))‖ = ‖c + s - 1‖⁻¹ * ‖Gamma (c + s)‖ := by
    rw [← add_sub_assoc, ← Gamma_add_one_div_self (c + s - 1), sub_add_cancel,
      norm_div, div_eq_mul_inv, mul_comm]
  have h₂ (c : ℂ) (hc : c + s - 1 ≠ 0) :
      ‖Gamma (1 - c - (s - 1))‖ = ‖c + s - 1‖ * ‖Gamma (1 - c - s)‖ := by
    have he : 1 - c - s = -(c + s - 1) := by ring
    rw [sub_sub_eq_add_sub, add_sub_right_comm, Gamma_add_one _ (he ▸ neg_ne_zero.mpr hc),
      norm_mul, he, norm_neg]
  have hb := List.map_congr_left (l := P.bTop) fun c _ => h₁ c
  have ha := List.map_congr_left (l := P.aTop) fun c hc => h₂ c (hs c (by simp [hc]))
  have hb' := List.map_congr_left (l := P.bBot) fun c hc =>
    congrArg Inv.inv (h₂ c (hs c (by simp [hc])))
  have ha' := List.map_congr_left (l := P.aBot) fun c _ => congrArg Inv.inv (h₁ c)
  simp only [foxHKernel_toFoxH, norm_mul, List.norm_prod, List.map_map, Function.comp_def,
    norm_inv, hb, ha, hb', ha', factors, List.map_append, List.prod_append, mul_inv,
    _root_.inv_inv, List.prod_map_mul, div_eq_mul_inv]
  simp only [List.prod_inv, List.map_map, Function.comp_def]
  ring

private theorem tendsto_factors_ratio (hp : P.p ≤ P.q) :
    Tendsto (fun s : ℂ => factors (P.aTop ++ P.aBot) s / factors (P.bTop ++ P.bBot) s)
      (cobounded ℂ) (𝓝 (if P.p = P.q then 1 else 0)) := by
  have tendsto_factors_div (L : List ℂ) :
      Tendsto (fun s : ℂ => factors L s / ‖s‖ ^ L.length) (cobounded ℂ) (𝓝 1) := by
    have he (s c : ℂ) : s - (1 - c) = c + s - 1 := by ring
    simpa only [List.map_map, List.length_map, Function.comp_def, ← he, factors] using
      tendsto_list_prod_norm_sub_div_norm_pow (L.map (1 - ·))
  have h := (tendsto_factors_div (P.aTop ++ P.aBot)).div
    (tendsto_factors_div (P.bTop ++ P.bBot)) one_ne_zero
  simp only [List.length_append, ← p_def, ← q_def, div_one] at h
  have hd : Tendsto (fun s : ℂ => (‖s‖ ^ (P.q - P.p))⁻¹) (cobounded ℂ)
      (𝓝 (if P.p = P.q then 1 else 0)) := by
    split_ifs with he
    · simp [he]
    · exact tendsto_inv_atTop_zero.comp
        ((tendsto_pow_atTop (n := P.q - P.p) (by omega)).comp tendsto_norm_cobounded_atTop)
  have hlim := h.mul hd
  rw [one_mul] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ne_cobounded (0 : ℂ)] with s hs
  simp only [Pi.div_apply]
  rw [pow_sub₀ _ (norm_ne_zero_iff.mpr hs) hp]
  field_simp

/-- Outside a sufficiently large disk, translating one unit to the left contracts the
integrand by a uniform factor. This also applies along vertical sides of truncated loops. -/
theorem eventually_norm_foxHIntegrand_sub_one_le
    (hw : P.p < P.q ∨ (P.p = P.q ∧ w.re < 0)) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ᶠ s in cobounded ℂ,
      ‖P.toFoxH.foxHIntegrand w (s - 1)‖ ≤ r * ‖P.toFoxH.foxHIntegrand w s‖ := by
  have hp : P.p ≤ P.q := by omega
  have hlt : (if P.p = P.q then (1 : ℝ) else 0) * Real.exp w.re < 1 := by
    rcases hw with h | ⟨h, hw⟩
    · simp [h.ne]
    · simp [h, hw]
  obtain ⟨r, hr, hr'⟩ := exists_between hlt
  refine ⟨r, lt_of_le_of_lt (by split <;> positivity) hr, hr', ?_⟩
  have hne : ∀ᶠ s in cobounded ℂ, ∀ c ∈ P.aTop ++ P.bBot,
      c + s - 1 ≠ 0 := by
    refine (eventually_all_finite (List.finite_toSet _)).2 fun c _ => ?_
    filter_upwards [eventually_ne_cobounded (1 - c)] with s hs
    exact fun h => hs (by linear_combination h)
  filter_upwards [hne, ((P.tendsto_factors_ratio hp).mul_const (Real.exp w.re)).eventually
    (gt_mem_nhds hr)] with s hs h
  have he : -((s - 1) * w) = w + -(s * w) := by ring
  rw [FoxHParams.foxHIntegrand_def, FoxHParams.foxHIntegrand_def, he, Complex.exp_add,
    norm_mul, P.norm_foxHKernel_sub_one s hs, norm_mul, Complex.norm_exp w, norm_mul]
  rw [mul_mul_mul_comm]
  exact mul_le_mul_of_nonneg_right (le_of_lt h) (by positivity)

/-! ## Circles about translates of a point -/

private theorem exists_radius (c : ℂ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ n : ℕ, ∀ z ∈ closedBall (c - n) ρ \ {c - n},
      z ∉ P.toFoxH.leftPoles ∪ P.toFoxH.rightPoles := by
  have h : ∀ᶠ z in 𝓝 c, ∀ a ∈ P.aTop ++ P.bTop, ∀ k : ℤ, z + a = k → z = c := by
    refine (eventually_all_finite (List.finite_toSet _)).2 fun a _ => ?_
    have hc := Complex.isClosedEmbedding_intCast.isClosedMap _
      (isClosed_discrete {k : ℤ | (k : ℂ) ≠ c + a})
    have hn : c + a ∈ ((Int.cast : ℤ → ℂ) '' {k : ℤ | (k : ℂ) ≠ c + a})ᶜ := by
      rintro ⟨k, hk, he⟩
      exact hk he
    filter_upwards [(continuousAt_id.add_const a).eventually (hc.isOpen_compl.mem_nhds hn)]
      with z hz
    intro k hk
    by_contra hzc
    exact hz ⟨k, fun he => hzc (add_right_cancel (hk.trans he)), hk.symm⟩
  obtain ⟨ρ, hρ, hball⟩ := nhds_basis_closedBall.eventually_iff.mp h
  refine ⟨ρ, hρ, fun n z hz hp => ?_⟩
  have hd : z + n ∈ closedBall c ρ := by
    simpa [mem_closedBall, dist_eq_norm, sub_sub_eq_add_sub] using hz.1
  apply hz.2
  apply eq_sub_iff_add_eq.mpr
  rcases hp with hl | hr
  · obtain ⟨b, hb, k, hk⟩ := (P.mem_leftPoles_toFoxH_iff.mp hl)
    exact hball hd b (by simp [hb]) ((n : ℤ) - k) (by push_cast; linear_combination hk)
  · obtain ⟨a, ha, k, hk⟩ := (P.mem_rightPoles_toFoxH_iff.mp hr)
    exact hball hd a (by simp [ha]) (1 + (k : ℤ) + n) (by push_cast; linear_combination hk)

private theorem summable_residue_sub_natCast (c : ℂ)
    (hw : P.p < P.q ∨ (P.p = P.q ∧ w.re < 0)) :
    Summable fun n : ℕ => Contour.residue (P.toFoxH.foxHIntegrand w) (c - n) := by
  obtain ⟨ρ, hρ, hd⟩ := P.exists_radius c
  obtain ⟨r, hr, hr', hstep⟩ := P.eventually_norm_foxHIntegrand_sub_one_le hw
  have hfar : Tendsto (fun p : ℂ × ℂ => p.2 - p.1)
      (cobounded ℂ ×ˢ 𝓟 (sphere c ρ)) (cobounded ℂ) := by
    rw [← tendsto_norm_atTop_iff_cobounded]
    simpa only [Function.comp_def, norm_sub_rev] using
      tendsto_norm_sub_cobounded_prod (isBounded_sphere (x := c) (r := ρ))
  obtain ⟨N, hN⟩ := eventually_atTop.1 (tendsto_natCast_atTop_cobounded.eventually
    (eventually_prod_principal_iff.mp (hfar.eventually hstep)))
  have hdiff (n : ℕ) (z : ℂ) (hz : z ∈ closedBall (c - n) ρ \ {c - n}) :=
    P.toFoxH.differentiableAt_foxHIntegrand w (hd n z hz)
  have hcont : ContinuousOn (P.toFoxH.foxHIntegrand w) (sphere (c - N) ρ) := by
    intro z hz
    exact (hdiff N z ⟨sphere_subset_closedBall hz, ne_of_mem_sphere hz hρ.ne'⟩).continuousAt
      |>.continuousWithinAt
  obtain ⟨C, hC⟩ := (isCompact_sphere _ _).exists_bound_of_continuousOn hcont
  have hbound (n : ℕ) : ∀ z ∈ sphere (c - ↑(n + N)) ρ,
      ‖P.toFoxH.foxHIntegrand w z‖ ≤ r ^ n * C := by
    induction n with
    | zero => simpa using hC
    | succ n ih =>
      intro z hz
      have hz' : z + 1 ∈ sphere (c - ↑(n + N)) ρ := by
        rw [mem_sphere, dist_eq_norm] at hz ⊢
        convert hz using 2
        push_cast
        ring
      have hmem : z + 1 + ↑(n + N) ∈ sphere c ρ := by
        rw [mem_sphere, dist_eq_norm, ← sub_sub_eq_add_sub, ← dist_eq_norm]
        exact mem_sphere.mp hz'
      have h := hN (n + N) (Nat.le_add_left _ _) _ hmem
      simp only [add_sub_cancel_right] at h
      rw [pow_succ', mul_assoc]
      exact h.trans (mul_le_mul_of_nonneg_left (ih _ hz') hr.le)
  refine (summable_nat_add_iff N).mp (Summable.of_norm_bounded
    (((summable_geometric_of_lt_one hr.le hr').mul_right C).mul_left ρ) fun n => ?_)
  rw [Contour.residue_eq_circleIntegral hρ
    (fun z hz => (hdiff (n + N) z hz).differentiableWithinAt)]
  exact circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const hρ.le (hbound n)

/-- Absolute convergence of the left residue series, including multiple poles.
Separation is needed to interpret the sum by a contour, but convergence itself is
unaffected by coincidences between the two pole families. -/
theorem hasSum_meijerGLog (hw : P.p < P.q ∨ (P.p = P.q ∧ w.re < 0)) :
    HasSum (fun s : P.toFoxH.leftPoles => Contour.residue (P.toFoxH.foxHIntegrand w) s)
      (P.meijerGLog w) := by
  rw [P.meijerGLog_eq_tsum_left hw]
  apply Summable.hasSum
  -- Select one representative per pole, even when progressions overlap.
  let B := {b : ℂ | b ∈ P.bTop}
  let : Finite B := P.bTop.finite_toSet
  let g : B × ℕ → P.toFoxH.leftPoles := fun x =>
    ⟨-x.1.val - x.2, P.mem_leftPoles_toFoxH_iff.mpr ⟨_, x.1.property, x.2, rfl⟩⟩
  have hg : Function.Surjective g := by
    rintro ⟨s, hs⟩
    obtain ⟨b, hb, k, rfl⟩ := P.mem_leftPoles_toFoxH_iff.mp hs
    exact ⟨(⟨b, hb⟩, k), rfl⟩
  let f : P.toFoxH.leftPoles → ℂ := fun s => Contour.residue (P.toFoxH.foxHIntegrand w) s
  have h : Summable (fun x => ‖f (g x)‖) := by
    refine (summable_prod_of_nonneg (fun _ => norm_nonneg _)).mpr ⟨?_, Summable.of_finite⟩
    exact fun b => (P.summable_residue_sub_natCast (-b.val) hw).norm
  exact (h.of_norm.comp_injective (Function.injective_surjInv hg)).congr fun s =>
    congrArg f (Function.rightInverse_surjInv hg s)

/-- Absolute convergence on the right. Reversing the direction of closure gives
the negative of the sum of the right residues. -/
theorem hasSum_meijerGLog_right (hw : P.q < P.p ∨ (P.p = P.q ∧ 0 < w.re)) :
    HasSum (fun s : P.toFoxH.rightPoles => -Contour.residue (P.toFoxH.foxHIntegrand w) s)
      (P.meijerGLog w) := by
  have hw' : P.inv.p < P.inv.q ∨ (P.inv.p = P.inv.q ∧ (-w).re < 0) := by
    simpa [eq_comm] using hw
  let e : P.inv.toFoxH.leftPoles ≃ P.toFoxH.rightPoles :=
    Equiv.subtypeEquiv (Equiv.neg ℂ) fun _ => by
      simp only [toFoxH_inv, FoxHParams.mem_leftPoles_inv_iff, Equiv.neg_apply]
  rw [P.meijerGLog_eq_neg_tsum_right hw, ← tsum_neg]
  apply Summable.hasSum
  refine e.summable_iff.mp ((P.inv.hasSum_meijerGLog hw').summable.congr fun s => ?_)
  have hf : P.inv.toFoxH.foxHIntegrand (-w) =
      fun z => P.toFoxH.foxHIntegrand w (-1 * z) := by
    funext z
    simp
  rw [hf, Contour.residue_comp_const_mul]
  -- The subtype map changes only the proof of membership after negating the point.
  have he : (e s).val = -s.val := by
    exact congrArg Subtype.val (Equiv.subtypeEquiv_apply (Equiv.neg ℂ) _ s)
  simp [he]

end TauCeti.MeijerGParams
