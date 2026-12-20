/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Pregluing.ThinNeck
import TauCeti.Analysis.SpecialFunctions.Exp.Limits
import TauCeti.Analysis.SpecialFunctions.Exp.Shift

/-!
# Thin necks of cylinders with domain-dependent data converging to a broken configuration

Many of the cylinders that break in the one-dimensional moduli spaces of Floer theory carry
domain-dependent data, which are cylindrical only near the ends of the cylinder: a continuation
cylinder from `H₋` to `H₊`, or the pair of pants capped at one input by a PSS plane, read on the
cylinder (`TauCeti.Floer.cappedCylinderComponent`), which is `H_∞(t) dt` for `s ≤ -3` and
`H_0(t) dt` for `s ≥ 2`. At the boundary of such a moduli space a Floer cylinder `u` of the datum
`H₋(t) dt` breaks off the negative end of a solution `v` of the domain-dependent data, at an
orbit `x` of `H₋`, and the solutions near the broken configuration are those near the pre-glued
maps `w_R = TauCeti.Floer.preglue x u v R`, which carry the data translated by `-R`. The
surjectivity of this gluing
(`TauCeti.SymplecticForm.`
`exists_pos_forall_eventually_exists_rightInverse_ae_eq_jet_sub_preglue_comp_sub`)
asks for uniform exponential bounds on the neck and the ends of the solutions `w_k` converging to
`(u, v)`. This file derives them from the convergence and the actions at the ends, as
`TauCeti.Geometry.Symplectic.Floer.Pregluing.ThinNeck` and
`TauCeti.Geometry.Symplectic.Floer.Pregluing.APriori` do for Floer cylinders.

Let `w_k` be `C³` cylinders of period one in `t`, and `R_k → ∞`, such that `w_k` solves the Floer
equation of `H₋(t) dt` with structures `J₋(t)` on `(-∞, R_k - S₀) × ℝ` and that of `H₊(t) dt` with
structures `J₊(t)` on `(R_k + S₀, ∞) × ℝ`, with loops there in a compact set `K` on which both
families are tame and every one-periodic orbit of `H₋` and of `H₊` is nondegenerate. Suppose that
the translates `w_k(s - R_k, t)` and `w_k(s + R_k, t)` converge in `C¹`, locally uniformly, to `u`
and to `v`, where `u` runs from an orbit `x₋` of `H₋` to `x` and `v` from `x` to an orbit `x₊` of
`H₊`, and that the loops of `w_k` have actions tending to `A_{H₋}(x₋)` as `s → -∞` and to
`A_{H₊}(x₊)` as `s → ∞`.

There are then `C`, `κ > 0` and `ρ ≥ 0` such that for all large `k` the distance in `C¹` of `w_k`
to the stationary cylinder over `x` is at most `C e^{-κ (R_k - |s|)}` on the neck `|s| ≤ R_k - ρ`,
to that over `x₋` at most `C e^{κ (s + R_k)}` for `s ≤ -R_k - ρ`, and to that over `x₊` at most
`C e^{-κ (s - R_k)}` for `s ≥ R_k + ρ`, provided `u` and `v` converge exponentially in `C¹` to their
asymptotic orbits
(`TauCeti.SymplecticForm.`
`exists_pos_eventually_norm_sub_add_norm_fderiv_sub_smulRight_le_of_tendsto`). Since
`deriv y t = X_{H_t}(y(t))` along an orbit `y`, these are the neck and end hypotheses `hwx`, `hwm`
and `hwp` of the surjectivity of gluing for domain-dependent data.

* **Thin neck and negative end.** Both lie where `w_k` solves the Floer equation of `H₋`, and are
  thin there: for every `δ > 0` and every large `T`, for all large `k`, `w_k` is `δ`-close to `x`
  with energy at most `δ` on the neck `[-(R_k - T), R_k - T] × [0, 1]`, and `δ`-close to `x₋` with
  energy at most `δ` on every window `[a, -(R_k + T)] × [0, 1]` (in
  `TauCeti.Geometry.Symplectic.Floer.Pregluing.ThinNeck`,
  `TauCeti.SymplecticForm.`
  `eventually_eventually_norm_sub_le_and_integral_floerEnergyDensity_le_neck_of_Iio` and
  `TauCeti.SymplecticForm.`
  `eventually_eventually_forall_norm_sub_le_and_integral_floerEnergyDensity_le_negEnd_of_Iio`).
* **Thin positive end.** Translated by `R_k`, `w_k` is a Floer half-cylinder of `H₊` on
  `(S₀, ∞) × ℝ` whose loops converge to those of `v`, so the end beyond `v` is thin by
  `TauCeti.SymplecticForm.`
  `eventually_eventually_forall_norm_sub_le_and_integral_floerEnergyDensity_le_end`.
* **Decay.** The bounds then come from the exponential decay of Floer necks of small energy
  (`TauCeti.SymplecticForm.exists_pos_forall_norm_sub_add_norm_fderiv_sub_smulRight_le_mul_exp_min`)
  on windows inside the two cylindrical regions, as for Floer cylinders in
  `TauCeti.SymplecticForm.exists_pos_eventually_norm_sub_add_norm_fderiv_sub_smulRight_le_of_neck`.

Floer cylinders are the case `H₋ = H₊`, `J₋ = J₊`. The target is a symplectic vector space.

## References

* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lectures 1 and 3, on the behaviour of necks under breaking and on the
  surjectivity of the gluing map.
* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, on the
  capped pair of pants and the unit of the pair-of-pants product.
-/

public section

open Set Filter Topology MeasureTheory Function
open scoped ENNReal NNReal Manifold

namespace TauCeti.SymplecticForm

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {H : ℝ → V → ℝ} {J : ℝ → V → AlmostComplexStructure V}
  {W : Set (ℝ × V)} {K : Set V}

/-- The neck and negative-end bounds of
`exists_pos_eventually_norm_sub_add_norm_fderiv_sub_smulRight_le_of_tendsto`, from thin necks and
negative ends of cylinders solving the Floer equation of `H₋` on `(-∞, R_k - S₀) × ℝ`: the decay
of Floer necks of small energy on the windows `[-(R_k - T), R_k - T]` and
`[2 s + R_k + T, -(R_k + T)]`, the latter centred at the point `s` where the bound is read. -/
private theorem exists_pos_eventually_norm_sub_add_norm_fderiv_sub_smulRight_le_of_thin_Iio
    {ι : Type*} {l : Filter ι} {Hm : ℝ → V → ℝ} {Jm : ℝ → V → AlmostComplexStructure V}
    {Wm : Set (ℝ × V)}
    (hHm : ContDiff ℝ 3 (uncurry Hm)) (hHmper : Periodic Hm 1) (hWm : IsOpen Wm)
    (hJm : ContDiffOn ℝ 2 (fun p : ℝ × V ↦ (Jm p.1 p.2).toLinearMap.toContinuousLinearMap) Wm)
    (hJmper : Periodic Jm 1) (hK : IsCompact K) (hKWm : univ ×ˢ K ⊆ Wm)
    (hJmt : ∀ t, ∀ y ∈ K, ω.Tames (Jm t y)) {x xm : ℝ → V}
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (Hm t) (x t)) t) (hx1 : x 1 = x 0)
    (hndx : ∀ v,
      dysonSeriesLeft (fun t ↦ fderiv ℝ (ω.hamiltonianVectorField (Hm t)) (x t)) 1 v = v → v = 0)
    (hxm : ∀ t, HasDerivAt xm (ω.hamiltonianVectorField (Hm t) (xm t)) t) (hxm1 : xm 1 = xm 0)
    (hndxm : ∀ v,
      dysonSeriesLeft (fun t ↦ fderiv ℝ (ω.hamiltonianVectorField (Hm t)) (xm t)) 1 v = v → v = 0)
    {w : ι → ℝ × ℝ → V} {R : ι → ℝ} (hR : Tendsto R l atTop) {S₀ : ℝ}
    (hw : ∀ k, ContDiff ℝ 3 (w k)) (hwper : ∀ k s, Periodic (fun t ↦ w k (s, t)) 1)
    (hwKm : ∀ k, ∀ s ∈ Iio (R k - S₀), ∀ t, w k (s, t) ∈ K)
    (hwFm : ∀ k, ∀ z ∈ Iio (R k - S₀) ×ˢ Icc 0 1, IsComplexLinearMap
      (AlmostComplexStructure.product ℝ) (Jm z.2 (w k z))
      (ω.perturbedFDeriv (fun _ _ ↦ 0) (fun z ↦ Hm z.2) (w k) z : ℝ × ℝ →ₗ[ℝ] V))
    (hneck : ∀ δ > 0, ∀ᶠ T in atTop, ∀ᶠ k in l,
      (∀ z ∈ Icc (-(R k - T)) (R k - T) ×ˢ Icc 0 1, ‖w k z - x z.2‖ ≤ δ) ∧
      ∫ z in Icc (-(R k - T)) (R k - T) ×ˢ Icc 0 1,
        ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ Hm z.2) (w k) z ≤ δ)
    (hendm : ∀ δ > 0, ∀ᶠ T in atTop, ∀ᶠ k in l, ∀ a,
      (∀ z ∈ Icc a (-(R k + T)) ×ˢ Icc 0 1, ‖w k z - xm z.2‖ ≤ δ) ∧
      ∫ z in Icc a (-(R k + T)) ×ˢ Icc 0 1,
        ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ Hm z.2) (w k) z ≤ δ) :
    ∃ C, ∃ κ > 0, ∃ ρ ≥ 0,
      (∀ᶠ k in l, ∀ s, |s| ≤ R k - ρ → ∀ t ∈ Icc (0 : ℝ) 1, ‖w k (s, t) - x t‖ +
        ‖fderiv ℝ (w k) (s, t) -
          (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (Hm t) (x t))‖ ≤
            C * Real.exp (-(κ * (R k - |s|)))) ∧
      (∀ᶠ k in l, ∀ s ≤ -R k - ρ, ∀ t ∈ Icc (0 : ℝ) 1, ‖w k (s, t) - xm t‖ +
        ‖fderiv ℝ (w k) (s, t) -
          (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (Hm t) (xm t))‖ ≤
            C * Real.exp (κ * (s + R k))) := by
  -- The decay of necks of small energy near `x` and `x₋`, on windows `δ`-close to them.
  obtain ⟨δx, hδx, ρx, -, κx, hκx, Cx, hdx⟩ :=
    exists_pos_forall_norm_sub_add_norm_fderiv_sub_smulRight_le_mul_exp_min hHm hHmper hWm hJm
      hJmper hK hKWm hJmt hx hx1 hndx
  obtain ⟨δm, hδm, ρm, -, κm, hκm, Cm, hdm⟩ :=
    exists_pos_forall_norm_sub_add_norm_fderiv_sub_smulRight_le_mul_exp_min hHm hHmper hWm hJm
      hJmper hK hKWm hJmt hxm hxm1 hndxm
  -- Thin necks and ends at these thresholds, the neck inside the region `s < R_k - S₀`.
  obtain ⟨Tx, hTx, hTxS⟩ := ((hneck δx hδx).and (eventually_gt_atTop S₀)).exists
  obtain ⟨Tm, hTm, hTm₀⟩ := ((hendm δm hδm).and (eventually_ge_atTop 0)).exists
  obtain ⟨ρ, hρx, hρm, hρ⟩ : ∃ ρ, Tx + ρx ≤ ρ ∧ Tm + ρm ≤ ρ ∧ 0 ≤ ρ :=
    ⟨max (max (Tx + ρx) (Tm + ρm)) 0, by simp⟩
  set C := max (max Cx 0 * Real.exp (κx * Tx)) (max Cm 0 * Real.exp (κm * Tm))
  have hCx : max (max Cx 0) 0 * Real.exp (κx * Tx) ≤ C := by
    rw [max_eq_left (le_max_right Cx 0)]
    exact le_max_left _ _
  have hCm : max (max Cm 0) 0 * Real.exp (κm * Tm) ≤ C := by
    rw [max_eq_left (le_max_right Cm 0)]
    exact le_max_right _ _
  refine ⟨C, min κx κm, lt_min hκx hκm, ρ, hρ, ?_, ?_⟩
  · -- On the neck, the window `[-(R_k - T), R_k - T]`, at distance `R_k - T - |s|` from `s`.
    filter_upwards [hTx] with k ⟨hclose, hE⟩ s hs t ht
    obtain ⟨hs₁, hs₂⟩ := abs_le.1 hs
    have hU : Icc (-(R k - Tx)) (R k - Tx) ⊆ Iio (R k - S₀) := fun r hr ↦
      mem_Iio.2 (by linarith [hr.2])
    exact ((hdx (isOpen_Iio.prod isOpen_univ)
      (hw k).contDiffOn (prod_mono hU le_rfl) (fun r _ ↦ hwper k r)
      (fun r hr t ↦ hwKm k r (hU hr) t) (fun z hz ↦ hwFm k z ⟨hU hz.1, hz.2⟩) hclose hE s
      ⟨by linarith, by linarith⟩ t ht).trans (mul_exp_neg_mul_le_max_mul_exp_neg_mul hκx.le
      (d := R k - |s| - Tx)
      (le_min (by linarith [neg_abs_le s]) (by linarith [le_abs_self s])))).trans
      (mul_exp_neg_mul_sub_le hCx (min_le_left _ _) (by linarith))
  · -- On the negative end, the window `[2 s + R_k + T, -(R_k + T)]` centred at `s`.
    filter_upwards [hTm, hR.eventually_gt_atTop (max S₀ 0)] with k hk hRk s hs t ht
    have hU : Icc (2 * s + (R k + Tm)) (-(R k + Tm)) ⊆ Iio (R k - S₀) := fun r hr ↦
      mem_Iio.2 (by linarith [hr.2, le_max_left S₀ 0, le_max_right S₀ 0])
    simpa only [mul_neg, neg_neg] using ((hdm (isOpen_Iio.prod isOpen_univ) (hw k).contDiffOn
        (prod_mono hU le_rfl)
        (fun r _ ↦ hwper k r) (fun r hr t ↦ hwKm k r (hU hr) t)
        (fun z hz ↦ hwFm k z ⟨hU hz.1, hz.2⟩) (hk (2 * s + (R k + Tm))).1
        (hk (2 * s + (R k + Tm))).2 s ⟨by linarith, by linarith⟩ t ht).trans
      (mul_exp_neg_mul_le_max_mul_exp_neg_mul hκm.le (d := -(s + R k) - Tm)
        (le_min (by linarith) (by linarith)))).trans
      (mul_exp_neg_mul_sub_le hCm (min_le_right _ _) (by linarith))
/-- The positive-end bound of
`exists_pos_eventually_norm_sub_add_norm_fderiv_sub_smulRight_le_of_tendsto`: translated by `R_k`,
the cylinders are Floer half-cylinders of `H₊` on `(S₀, ∞) × ℝ` whose loops converge to those of
`v`, so the end beyond `v` is thin, and the decay of Floer necks of small energy on the windows
`[T, 2 (s - R_k) - T]` of the translate, centred at `s - R_k`, bounds it. -/
private theorem exists_pos_eventually_norm_sub_add_norm_fderiv_sub_smulRight_le_of_tendsto_Ioi
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {Hp : ℝ → V → ℝ}
    {Jp : ℝ → V → AlmostComplexStructure V} {Wp : Set (ℝ × V)}
    (hHp : ContDiff ℝ 3 (uncurry Hp)) (hHpper : Periodic Hp 1) (hWp : IsOpen Wp)
    (hJp : ContDiffOn ℝ 2 (fun p : ℝ × V ↦ (Jp p.1 p.2).toLinearMap.toContinuousLinearMap) Wp)
    (hJpper : Periodic Jp 1) (hK : IsCompact K) (hKWp : univ ×ˢ K ⊆ Wp)
    (hJpt : ∀ t, ∀ y ∈ K, ω.Tames (Jp t y))
    {Lp : ℝ≥0} (hLp : LipschitzWith Lp (ω.timeDependentHamiltonianSuspension Hp))
    (hndp : ∀ y : ℝ → V, Periodic y 1 →
      (∀ t, HasDerivAt y (ω.hamiltonianVectorField (Hp t) (y t)) t) → (∀ t, y t ∈ K) →
      IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow Hp hLp 0 1) (y 0))
    {xp : ℝ → V} (hxp : ∀ t, HasDerivAt xp (ω.hamiltonianVectorField (Hp t) (xp t)) t)
    (hxpper : Periodic xp 1) (hxpK : ∀ t, xp t ∈ K) {v : ℝ × ℝ → V} (hv : ContDiff ℝ 1 v)
    (hvxp₀ : Tendsto (fun s ↦ v (s, 0)) atTop (𝓝 (xp 0)))
    (hAvxp : Tendsto (fun s ↦ ω.hamiltonianAction Hp (fun t ↦ v (s, t))) atTop
      (𝓝 (ω.hamiltonianAction Hp xp)))
    {w : ι → ℝ × ℝ → V} {R : ι → ℝ} {S₀ : ℝ}
    (hw : ∀ k, ContDiff ℝ 3 (w k)) (hwper : ∀ k s, Periodic (fun t ↦ w k (s, t)) 1)
    (hwKp : ∀ k, ∀ s ∈ Ioi (R k + S₀), ∀ t, w k (s, t) ∈ K)
    (hwFp : ∀ k, ∀ z ∈ Ioi (R k + S₀) ×ˢ Icc 0 1, IsComplexLinearMap
      (AlmostComplexStructure.product ℝ) (Jp z.2 (w k z))
      (ω.perturbedFDeriv (fun _ _ ↦ 0) (fun z ↦ Hp z.2) (w k) z : ℝ × ℝ →ₗ[ℝ] V))
    (hAwp : ∀ᶠ k in l, Tendsto (fun s ↦ ω.hamiltonianAction Hp (fun t ↦ w k (s, t))) atTop
      (𝓝 (ω.hamiltonianAction Hp xp)))
    (hwv : TendstoLocallyUniformly (fun k z ↦ w k (z + (R k, 0))) v l)
    (hdwv : TendstoLocallyUniformly (fun k z ↦ fderiv ℝ (w k) (z + (R k, 0))) (fderiv ℝ v) l) :
    ∃ C, ∃ κ > 0, ∃ ρ ≥ 0,
      ∀ᶠ k in l, ∀ s, R k + ρ ≤ s → ∀ t ∈ Icc (0 : ℝ) 1, ‖w k (s, t) - xp t‖ +
        ‖fderiv ℝ (w k) (s, t) -
          (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (Hp t) (xp t))‖ ≤
            C * Real.exp (-(κ * (s - R k))) := by
  have hw1 (k : ι) : ContDiff ℝ 1 (w k) := (hw k).of_le (by norm_num)
  have hendp := eventually_eventually_forall_norm_sub_le_and_integral_floerEnergyDensity_le_end
    hHp hHpper hWp hJp hJpper hK hKWp hJpt hLp hndp hxpper hxp hxpK hvxp₀ hAvxp
    (w := fun k z ↦ w k (z + (R k, 0))) (a₀ := S₀) (c := fun _ ↦ 0) (.of_forall fun _ ↦ le_rfl)
    (fun k ↦ ((hw k).comp (contDiff_id.add contDiff_const)).contDiffOn)
    (fun k s _ ↦ by simpa only [Prod.mk_add_mk, add_zero] using hwper k (s + R k))
    (fun k s hs t ↦ by
      simpa only [Prod.mk_add_mk, add_zero] using
        hwKp k (s + R k) (mem_Ioi.2 (by linarith [mem_Ioi.1 hs])) t)
    (fun k z hz ↦ isComplexLinearMap_perturbedFDeriv_comp_add_right (R k) z
      (hwFp k _ ⟨mem_Ioi.2 (by simp only [Prod.fst_add]; linarith [mem_Ioi.1 hz.1]),
        by simpa only [Prod.snd_add, add_zero] using hz.2⟩))
    (hAwp.mono fun k hk ↦ by
      simpa only [Prod.mk_add_mk, add_zero, comp_def, id] using
        hk.comp (tendsto_atTop_add_const_right _ (R k) tendsto_id))
    (.of_forall fun s ↦ by
      simpa only [add_zero] using
        (hwv.tendstoLocallyUniformlyOn (s := univ)).tendsto_at (mem_univ (s, 0)))
    (.of_forall fun s ↦ by
      simpa only [Prod.mk_add_mk, add_zero] using
        ω.tendsto_hamiltonianAction_comp_add hHp.continuous (.of_forall hw1) hv hwv hdwv s)
  -- The decay of necks of small energy near `x₊`, on windows `δ`-close to it.
  obtain ⟨δp, hδp, ρp, -, κp, hκp, Cp, hdp⟩ :=
    exists_pos_forall_norm_sub_add_norm_fderiv_sub_smulRight_le_mul_exp_min hHp hHpper hWp hJp
      hJpper hK hKWp hJpt hxp (by simpa using hxpper 0)
      (fun _ ↦ ω.eq_zero_of_dysonSeriesLeft_apply_eq_self hLp (hHp.of_le (by norm_num)) hxp
        (hndp xp hxpper hxp hxpK))
  obtain ⟨Tp, hTp, hTpS⟩ := ((hendp δp hδp).and (eventually_gt_atTop S₀)).exists
  have hCp : max (max Cp 0) 0 * Real.exp (κp * Tp) ≤ max Cp 0 * Real.exp (κp * Tp) := by
    rw [max_eq_left (le_max_right Cp 0)]
  refine ⟨max Cp 0 * Real.exp (κp * Tp), κp, hκp, max (Tp + ρp) 0, le_max_right _ _, ?_⟩
  -- On the positive end, the window `[T, 2 (s - R_k) - T]` of the translate by `R_k`, centred
  -- at `s - R_k`.
  filter_upwards [hTp] with k hk s hs t ht
  have hs₀ : R k ≤ s := by linarith [le_max_right (Tp + ρp) 0]
  replace hs : R k + (Tp + ρp) ≤ s := by linarith [le_max_left (Tp + ρp) 0]
  have hk' := hk (2 * (s - R k) - Tp)
  simp only [zero_add] at hk'
  have hU : Icc Tp (2 * (s - R k) - Tp) ⊆ Ioi S₀ := fun r hr ↦ mem_Ioi.2 (by linarith [hr.1])
  have hb := ((hdp (u := fun z ↦ w k (z + (R k, 0))) (isOpen_Ioi.prod isOpen_univ)
      ((hw k).comp (contDiff_id.add contDiff_const)).contDiffOn (prod_mono hU le_rfl)
      (fun r _ ↦ by simpa only [Prod.mk_add_mk, add_zero] using hwper k (r + R k))
      (fun r hr t ↦ by
        simpa only [Prod.mk_add_mk, add_zero] using
          hwKp k (r + R k) (mem_Ioi.2 (by linarith [mem_Ioi.1 (hU hr)])) t)
      (fun z hz ↦ isComplexLinearMap_perturbedFDeriv_comp_add_right (R k) z
        (hwFp k _ ⟨mem_Ioi.2 (by simp only [Prod.fst_add]; linarith [mem_Ioi.1 (hU hz.1)]),
          by simpa only [Prod.snd_add, add_zero] using hz.2⟩))
      hk'.1 hk'.2 (s - R k) ⟨by linarith, by linarith⟩ t ht).trans
    (mul_exp_neg_mul_le_max_mul_exp_neg_mul hκp.le (d := s - R k - Tp)
      (le_min (by linarith) (by linarith)))).trans
    (mul_exp_neg_mul_sub_le hCp le_rfl (by linarith))
  rwa [fderiv_comp_add_right, Prod.mk_add_mk, sub_add_cancel, add_zero] at hb

/-- **Cylinders converging to a Floer cylinder broken off the negative end of domain-dependent
data decay uniformly.** Let `H₋`, `H₊` be `C³` Hamiltonians of period one in time and `J₋`, `J₊`
families of almost complex structures of period one, `C²` on open sets `W₋, W₊ ⊇ ℝ × K` and tamed
by `ω` on a compact set `K`, such that the suspensions of the Hamiltonian vector fields are
globally Lipschitz and every one-periodic orbit of `H₋` or of `H₊` in `K` is nondegenerate. Let
`x` and `x₋` be one-periodic orbits of `H₋` and `x₊` one of `H₊`, all in `K`. Let `u` and `v` be
`C¹` maps such that, for some `κ₀ > 0` and `C₀`, in `C¹` and for `t ∈ [0, 1]`, `u` is within
`C₀ e^{-κ₀ s}` of the stationary cylinder over `x` as `s → +∞` and within `C₀ e^{κ₀ s}` of that
over `x₋` as `s → -∞`, and `v` is within `C₀ e^{κ₀ s}` of the stationary cylinder over `x` as
`s → -∞` and within `C₀ e^{-κ₀ s}` of that over `x₊` as `s → +∞`.

Let `w_k` be `C³` cylinders with loops of period one, and `R_k → ∞`, such that `w_k` solves the
Floer equation of `H₋(t) dt` and `J₋(t)` on `(-∞, R_k - S₀) × ℝ` and that of `H₊(t) dt` and
`J₊(t)` on `(R_k + S₀, ∞) × ℝ`, with loops in `K` there, such as a solution of domain-dependent
data translated by `-R_k` that are cylindrical outside `[-S₀, S₀] × ℝ`. Suppose that for all large
`k` the loops of `w_k` have actions tending to `A_{H₋}(x₋)` as `s → -∞` and to `A_{H₊}(x₊)` as
`s → ∞`, and that the translates `w_k(s - R_k, t)` and `w_k(s + R_k, t)` converge to `u` and `v`
in `C¹`, locally uniformly.

Then there are `C`, `κ > 0` and `ρ ≥ 0` such that, for all large `k` and `t ∈ [0, 1]`, the
distance `‖w_k(s, t) - y(t)‖ + ‖dw_k(s, t) - dt ⊗ X_{H_t}(y(t))‖` to the stationary cylinder over
the orbit `y` of `H` is at most `C e^{-κ (R_k - |s|)}` for `y = x`, `H = H₋` and `|s| ≤ R_k - ρ`,
at most `C e^{κ (s + R_k)}` for `y = x₋`, `H = H₋` and `s ≤ -R_k - ρ`, and at most
`C e^{-κ (s - R_k)}` for `y = x₊`, `H = H₊` and `s ≥ R_k + ρ`. Since `deriv y t = X_{H_t}(y(t))`,
these are the neck and end hypotheses of the surjectivity of gluing for domain-dependent data,
`exists_pos_forall_eventually_exists_rightInverse_ae_eq_jet_sub_preglue_comp_sub`; for Floer
cylinders, `H₋ = H₊`, they are the conclusion of
`exists_pos_eventually_norm_sub_add_norm_fderiv_sub_smulRight_le_of_neck`, with its thinness
hypotheses derived from the convergence. -/
theorem exists_pos_eventually_norm_sub_add_norm_fderiv_sub_smulRight_le_of_tendsto
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {Hm Hp : ℝ → V → ℝ} {Jm Jp : ℝ → V → AlmostComplexStructure V} {Wm Wp : Set (ℝ × V)}
    (hHm : ContDiff ℝ 3 (uncurry Hm)) (hHmper : Periodic Hm 1) (hWm : IsOpen Wm)
    (hJm : ContDiffOn ℝ 2 (fun p : ℝ × V ↦ (Jm p.1 p.2).toLinearMap.toContinuousLinearMap) Wm)
    (hJmper : Periodic Jm 1) (hKWm : univ ×ˢ K ⊆ Wm) (hJmt : ∀ t, ∀ y ∈ K, ω.Tames (Jm t y))
    {Lm : ℝ≥0} (hLm : LipschitzWith Lm (ω.timeDependentHamiltonianSuspension Hm))
    (hndm : ∀ y : ℝ → V, Periodic y 1 →
      (∀ t, HasDerivAt y (ω.hamiltonianVectorField (Hm t) (y t)) t) → (∀ t, y t ∈ K) →
      IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow Hm hLm 0 1) (y 0))
    (hHp : ContDiff ℝ 3 (uncurry Hp)) (hHpper : Periodic Hp 1) (hWp : IsOpen Wp)
    (hJp : ContDiffOn ℝ 2 (fun p : ℝ × V ↦ (Jp p.1 p.2).toLinearMap.toContinuousLinearMap) Wp)
    (hJpper : Periodic Jp 1) (hKWp : univ ×ˢ K ⊆ Wp) (hJpt : ∀ t, ∀ y ∈ K, ω.Tames (Jp t y))
    {Lp : ℝ≥0} (hLp : LipschitzWith Lp (ω.timeDependentHamiltonianSuspension Hp))
    (hndp : ∀ y : ℝ → V, Periodic y 1 →
      (∀ t, HasDerivAt y (ω.hamiltonianVectorField (Hp t) (y t)) t) → (∀ t, y t ∈ K) →
      IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow Hp hLp 0 1) (y 0))
    (hK : IsCompact K) {x xm xp : ℝ → V}
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (Hm t) (x t)) t) (hxper : Periodic x 1)
    (hxK : ∀ t, x t ∈ K)
    (hxm : ∀ t, HasDerivAt xm (ω.hamiltonianVectorField (Hm t) (xm t)) t)
    (hxmper : Periodic xm 1) (hxmK : ∀ t, xm t ∈ K)
    (hxp : ∀ t, HasDerivAt xp (ω.hamiltonianVectorField (Hp t) (xp t)) t)
    (hxpper : Periodic xp 1) (hxpK : ∀ t, xp t ∈ K)
    {u v : ℝ × ℝ → V} (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v) {C₀ κ₀ : ℝ} (hκ₀ : 0 < κ₀)
    (hux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1, ‖u (s, t) - x t‖ +
      ‖fderiv ℝ u (s, t) -
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (Hm t) (x t))‖ ≤
          C₀ * Real.exp (-(κ₀ * s)))
    (hum : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖u (s, t) - xm t‖ +
      ‖fderiv ℝ u (s, t) -
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (Hm t) (xm t))‖ ≤
          C₀ * Real.exp (κ₀ * s))
    (hvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ +
      ‖fderiv ℝ v (s, t) -
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (Hm t) (x t))‖ ≤
          C₀ * Real.exp (κ₀ * s))
    (hvxp : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - xp t‖ +
      ‖fderiv ℝ v (s, t) -
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (Hp t) (xp t))‖ ≤
          C₀ * Real.exp (-(κ₀ * s)))
    {w : ι → ℝ × ℝ → V} {R : ι → ℝ} (hR : Tendsto R l atTop) {S₀ : ℝ}
    (hw : ∀ k, ContDiff ℝ 3 (w k)) (hwper : ∀ k s, Periodic (fun t ↦ w k (s, t)) 1)
    (hwKm : ∀ k, ∀ s ∈ Iio (R k - S₀), ∀ t, w k (s, t) ∈ K)
    (hwKp : ∀ k, ∀ s ∈ Ioi (R k + S₀), ∀ t, w k (s, t) ∈ K)
    (hwFm : ∀ k, ∀ z ∈ Iio (R k - S₀) ×ˢ Icc 0 1, IsComplexLinearMap
      (AlmostComplexStructure.product ℝ) (Jm z.2 (w k z))
      (ω.perturbedFDeriv (fun _ _ ↦ 0) (fun z ↦ Hm z.2) (w k) z : ℝ × ℝ →ₗ[ℝ] V))
    (hwFp : ∀ k, ∀ z ∈ Ioi (R k + S₀) ×ˢ Icc 0 1, IsComplexLinearMap
      (AlmostComplexStructure.product ℝ) (Jp z.2 (w k z))
      (ω.perturbedFDeriv (fun _ _ ↦ 0) (fun z ↦ Hp z.2) (w k) z : ℝ × ℝ →ₗ[ℝ] V))
    (hAwm : ∀ᶠ k in l, Tendsto (fun s ↦ ω.hamiltonianAction Hm (fun t ↦ w k (s, t))) atBot
      (𝓝 (ω.hamiltonianAction Hm xm)))
    (hAwp : ∀ᶠ k in l, Tendsto (fun s ↦ ω.hamiltonianAction Hp (fun t ↦ w k (s, t))) atTop
      (𝓝 (ω.hamiltonianAction Hp xp)))
    (hwu : TendstoLocallyUniformly (fun k z ↦ w k (z - (R k, 0))) u l)
    (hdwu : TendstoLocallyUniformly (fun k z ↦ fderiv ℝ (w k) (z - (R k, 0))) (fderiv ℝ u) l)
    (hwv : TendstoLocallyUniformly (fun k z ↦ w k (z + (R k, 0))) v l)
    (hdwv : TendstoLocallyUniformly (fun k z ↦ fderiv ℝ (w k) (z + (R k, 0))) (fderiv ℝ v) l) :
    ∃ C, ∃ κ > 0, ∃ ρ ≥ 0,
      (∀ᶠ k in l, ∀ s, |s| ≤ R k - ρ → ∀ t ∈ Icc (0 : ℝ) 1, ‖w k (s, t) - x t‖ +
        ‖fderiv ℝ (w k) (s, t) -
          (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (Hm t) (x t))‖ ≤
            C * Real.exp (-(κ * (R k - |s|)))) ∧
      (∀ᶠ k in l, ∀ s ≤ -R k - ρ, ∀ t ∈ Icc (0 : ℝ) 1, ‖w k (s, t) - xm t‖ +
        ‖fderiv ℝ (w k) (s, t) -
          (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (Hm t) (xm t))‖ ≤
            C * Real.exp (κ * (s + R k))) ∧
      (∀ᶠ k in l, ∀ s, R k + ρ ≤ s → ∀ t ∈ Icc (0 : ℝ) 1, ‖w k (s, t) - xp t‖ +
        ‖fderiv ℝ (w k) (s, t) -
          (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (Hp t) (xp t))‖ ≤
            C * Real.exp (-(κ * (s - R k)))) := by
  -- The exponential convergence of `u` and `v` gives the convergence of their loops at `t = 0`
  -- and of their actions.
  obtain ⟨hux₀, hAux⟩ := ω.tendsto_and_tendsto_hamiltonianAction_of_norm_sub_add_norm_fderiv_sub_le
    hHm.continuous hu hx (Real.tendsto_const_mul_exp_neg_mul_atTop C₀ hκ₀) hux
  obtain ⟨hum₀, hAum⟩ := ω.tendsto_and_tendsto_hamiltonianAction_of_norm_sub_add_norm_fderiv_sub_le
    hHm.continuous hu hxm (Real.tendsto_const_mul_exp_mul_atBot C₀ hκ₀) hum
  obtain ⟨-, hAvx⟩ := ω.tendsto_and_tendsto_hamiltonianAction_of_norm_sub_add_norm_fderiv_sub_le
    hHm.continuous hv hx (Real.tendsto_const_mul_exp_mul_atBot C₀ hκ₀) hvx
  obtain ⟨hvxp₀, hAvxp⟩ :=
    ω.tendsto_and_tendsto_hamiltonianAction_of_norm_sub_add_norm_fderiv_sub_le hHp.continuous hv
      hxp (Real.tendsto_const_mul_exp_neg_mul_atTop C₀ hκ₀) hvxp
  -- The neck and the negative end are thin, where `w_k` solves the Floer equation of `H₋`, so
  -- they decay uniformly.
  have hHm2 : ContDiff ℝ 2 (uncurry Hm) := hHm.of_le (by norm_num)
  obtain ⟨C₁, κ₁, hκ₁, ρ₁, hρ₁, hN, hM⟩ :=
    exists_pos_eventually_norm_sub_add_norm_fderiv_sub_smulRight_le_of_thin_Iio hHm hHmper hWm hJm
      hJmper hK hKWm hJmt hx (by simpa using hxper 0)
      (fun _ ↦ ω.eq_zero_of_dysonSeriesLeft_apply_eq_self hLm hHm2 hx (hndm x hxper hx hxK))
      hxm (by simpa using hxmper 0)
      (fun _ ↦ ω.eq_zero_of_dysonSeriesLeft_apply_eq_self hLm hHm2 hxm (hndm xm hxmper hxm hxmK))
      hR hw hwper hwKm hwFm
      (eventually_eventually_norm_sub_le_and_integral_floerEnergyDensity_le_neck_of_Iio hHm hHmper
        hWm hJm hJmper hK hKWm hJmt hLm hndm hxper hx hxK hu hv hux₀ hAux hAvx hR hw hwper hwKm
        hwFm hwu hdwu hwv hdwv)
      (eventually_eventually_forall_norm_sub_le_and_integral_floerEnergyDensity_le_negEnd_of_Iio
        hHm hHmper hWm hJm hJmper hK hKWm hJmt hLm hndm hxmper hxm hxmK hu hum₀ hAum hR hw hwper
        hwKm hwFm hAwm hwu hdwu)
  obtain ⟨C₂, κ₂, hκ₂, ρ₂, -, hP⟩ :=
    exists_pos_eventually_norm_sub_add_norm_fderiv_sub_smulRight_le_of_tendsto_Ioi hHp hHpper hWp
      hJp hJpper hK hKWp hJpt hLp hndp hxp hxpper hxpK hv hvxp₀ hAvxp hw hwper hwKp hwFp hAwp hwv
      hdwv
  -- One constant, rate and threshold for the three bounds.
  have hC : 0 ≤ max (max C₁ C₂) 0 := le_max_right _ _
  have hρ₁' := le_max_left ρ₁ ρ₂
  have hρ₂' := le_max_right ρ₁ ρ₂
  refine ⟨max (max C₁ C₂) 0, min κ₁ κ₂, lt_min hκ₁ hκ₂, max ρ₁ ρ₂, hρ₁.trans hρ₁', ?_, ?_, ?_⟩
  · filter_upwards [hN] with k hk s hs t ht
    exact (hk s (by linarith) t ht).trans (mul_exp_neg_mul_le_mul_exp_neg_mul
      ((le_max_left _ _).trans (le_max_left _ _)) hC (min_le_left _ _) (by linarith))
  · filter_upwards [hM] with k hk s hs t ht
    have h := mul_exp_neg_mul_le_mul_exp_neg_mul (D := -(s + R k))
      ((le_max_left C₁ C₂).trans (le_max_left _ 0)) hC (min_le_left κ₁ κ₂) (by linarith)
    simp only [mul_neg, neg_neg] at h
    exact (hk s (by linarith) t ht).trans h
  · filter_upwards [hP] with k hk s hs t ht
    exact (hk s (by linarith) t ht).trans (mul_exp_neg_mul_le_mul_exp_neg_mul
      ((le_max_right _ _).trans (le_max_left _ _)) hC (min_le_right _ _) (by linarith))

end TauCeti.SymplecticForm
