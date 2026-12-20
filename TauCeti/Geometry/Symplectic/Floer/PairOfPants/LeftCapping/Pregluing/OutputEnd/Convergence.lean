/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Exchange.Pregluing.Convergence
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.LeftCapping.Cutoff
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence.Congr

/-!
# Near a capped surface broken at its recentred output end, the jets of `w_k - w_{R_k}` tend to zero

The left unit of the pair-of-pants product is compared with continuation maps along the
input-exchange family capped at `0`, on the capped surface `ℂ ∖ {1}`
(`TauCeti.Floer.cappedDomain`), in the real coordinates `ℝ × ℝ ≃ ℂ`, with the cylindrical weight
`ρ_c` of the capped surface (`TauCeti.Floer.cappedCylindricalWeight`). Its one-dimensional moduli
spaces break off Floer cylinders at the output end recentred at `c`, `0 ≤ c ≤ 1`, read in the chart
`ψ(ζ) = φ'_∞(ζ) + (c, 0)`. There a broken configuration, a map `u` on the capped surface converging
to a loop `x` along the recentred output end and a cylinder `v` breaking off there, is pre-glued by
`w_R = preglueAffineEnd c 1 ∞ x u v R` (`TauCeti.Floer.preglueAffineEnd`). Surjectivity of gluing
at that end (in the namespace `TauCeti.SymplecticForm`,
`exists_pos_eventually_exists_rightInverse_ae_eq_orthonormalJet_sub_preglueAffineEnd_of_`
`cappedDomain`)
takes as a hypothesis that the orthonormal jets of `w_k - w_{R_k}` lie in
`Lᵖ(ℂ ∖ {1}, ρ_c ds dt)`, with norms tending to zero. This file derives that hypothesis from
convergence to the broken configuration and exponential bounds: the counterpart on the capped
surface of the statement for the input-exchange family on the pair of pants
(`TauCeti.Floer.eventually_memLp_and_tendsto_eLpNorm_orthonormalJet_sub_preglueAffineEnd`).

Let `w_k` be maps `C¹` on the capped surface and `R_k → ∞` gluing parameters such that
`w_k → u` in `C¹` locally uniformly on the capped surface, the translates `w_k(ψ(s + 2R_k, t))`
converge to `v` in `C¹` locally uniformly, and, with constants independent of `k`, `w_k` read in
`ψ` is exponentially close to the stationary cylinders over `x` on the neck and over the end loop
`x₊` of `v` far out, and read in the positive end chart `φ'_1` of the input end, to that over the
end loop `y` of `u`. Then for `1 ≤ p < ∞` the orthonormal jets of `w_k - w_{R_k}` eventually lie in
`Lᵖ(ℂ ∖ {1}, ρ_c ds dt)`, and their norms tend to zero (in the namespace `TauCeti.Floer`,
`eventually_memLp_and_tendsto_eLpNorm_orthonormalJet_sub_preglueAffineEnd_of_cappedDomain`).

The proof splits the capped surface at the circle `‖w‖ = 1/2`, as at the input end in
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.LeftCapping.Pregluing.InputEnd.Convergence`.

* **The disc around the capped point.** On the compact disc `‖w‖ ≤ 1/2`
  (`TauCeti.Floer.cappedDisc`) the recentred longitudinal coordinate is bounded, so the pre-glued
  map is eventually `u` near each point of it, and the `Lᵖ` norms of the orthonormal jets over it
  tend to zero (`TauCeti.ConformalSobolev.IsWeight.tendsto_eLpNorm_indicator_orthonormalJet_sub`).
* **Off the disc.** Cut `u` and the `w_k` off near the capped point by the smooth function
  `TauCeti.Floer.cappedCutoff`, equal to `1` off the disc. The pre-glued map at the recentred output
  end only depends on the germ of `u`
  (`TauCeti.Floer.preglueAffineEnd_inf_eventuallyEq_of_eventuallyEq`), so off the disc the cut-off
  configuration pre-glues to the same map, and there the weight of the capped surface is that of
  the pair of pants (`TauCeti.Floer.eLpNorm_indicator_compl_cappedDisc_orthonormalJet_le`). The
  recentred output end lies off the disc beyond the height `0`, so the cut-off maps read in `ψ` are
  the maps themselves; read in the chart of the end at `0` of the pair of pants they vanish far out.
  So the cut-off configuration satisfies the hypotheses of the theorem for the input-exchange
  family, which bounds the jets of `w_k - w_{R_k}` off the disc.

The exponential bounds are assumed here; for Floer solutions they are the decay estimates of
half-cylinders of small energy near a nondegenerate orbit. The target is a normed space `V`.

## Main results

* `TauCeti.Floer.`
  `eventually_memLp_and_tendsto_eLpNorm_orthonormalJet_sub_preglueAffineEnd_of_cappedDomain`:
  the orthonormal jets of `w_k - w_{R_k}` at the recentred output end eventually lie in
  `Lᵖ(ℂ ∖ {1}, ρ_c ds dt)`, and their norms tend to zero.

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS
  Colloquium Publications 52 (2012), Chapter 10, on the a priori estimates behind the gluing
  theorem.
* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, on the
  unit of the pair-of-pants product.
-/

public section

open Filter Set Topology Function ContinuousLinearMap MeasureTheory Real
open TauCeti.ThricePuncturedSphere TauCeti.ThricePuncturedSphere.Puncture
open TauCeti.ConformalSobolev (orthonormalJet areaMeasure)
open scoped ENNReal

namespace TauCeti.Floer

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-! ### The cut-off configuration -/

/-- Beyond the height `0` of the output end recentred at `c`, `|c| ≤ 1`, points lie off the open
disc `‖w‖ < 1/2`. -/
private theorem half_le_norm_positiveEndChart_inf_add {c : ℝ} (hc : |c| ≤ 1) {ζ : ℝ × ℝ}
    (hζ : 0 ≤ ζ.1) :
    1 / 2 ≤ ‖Complex.equivRealProdCLM.symm (positiveEndChart inf ζ + (c, 0))‖ := by
  rw [TauCeti.Complex.equivRealProdCLM_symm_add_prodMk_zero]
  have h₁ := two_le_norm_equivRealProdCLM_symm_positiveEndChart_inf hζ
  have h₂ := norm_sub_norm_le (Complex.equivRealProdCLM.symm (positiveEndChart inf ζ)) (-(c : ℂ))
  rw [sub_neg_eq_add, norm_neg, Complex.norm_real, Real.norm_eq_abs] at h₂
  linarith

/-- Read in the chart `ψ(ζ) = φ'_∞(ζ) + (c, 0)` of the recentred output end, `|c| ≤ 1`, a map cut
off at the capped point agrees with the map near every point beyond the height `0`. -/
private theorem cappedCutoff_smul_positiveEndChart_inf_add_eventuallyEq {c : ℝ} (hc : |c| ≤ 1)
    (f : ℝ × ℝ → V) {ζ : ℝ × ℝ} (hζ : 0 < ζ.1) :
    (fun ζ ↦ cappedCutoff (positiveEndChart inf ζ + (c, 0)) • f (positiveEndChart inf ζ + (c, 0)))
      =ᶠ[𝓝 ζ] fun ζ ↦ f (positiveEndChart inf ζ + (c, 0)) := by
  filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds hζ] with ζ' hζ'
  rw [cappedCutoff_of_half_le (half_le_norm_positiveEndChart_inf_add hc (le_of_lt hζ')),
    one_smul]

/-- Beyond the height `0` of the recentred output end, the distance in `C¹` of the reading in `ψ` of
a map cut off at the capped point to a stationary cylinder is that of the map. -/
private theorem norm_cappedCutoff_smul_positiveEndChart_inf_add_sub {c : ℝ} (hc : |c| ≤ 1)
    (f : ℝ × ℝ → V) (y : ℝ → V) {s : ℝ} (hs : 0 < s) (t : ℝ) :
    ‖cappedCutoff (positiveEndChart inf (s, t) + (c, 0)) •
          f (positiveEndChart inf (s, t) + (c, 0)) - y t‖ +
        ‖fderiv ℝ (fun ζ ↦ cappedCutoff (positiveEndChart inf ζ + (c, 0)) •
            f (positiveEndChart inf ζ + (c, 0))) (s, t) - (snd ℝ ℝ ℝ).smulRight (deriv y t)‖ =
      ‖f (positiveEndChart inf (s, t) + (c, 0)) - y t‖ +
        ‖fderiv ℝ (fun ζ ↦ f (positiveEndChart inf ζ + (c, 0))) (s, t) -
          (snd ℝ ℝ ℝ).smulRight (deriv y t)‖ := by
  have h := cappedCutoff_smul_positiveEndChart_inf_add_eventuallyEq hc f (ζ := (s, t)) hs
  rw [h.eq_of_nhds, h.fderiv_eq]

/-- The loops of the cut-off configuration at the ends of the pair of pants other than the output
end: the constant loop `0` at the end at `0`, and `y` at the input end at `1`. The value at the
output end is not used. -/
private def cutEndLoop (y : ℝ → V) : Puncture → ℝ → V
  | Puncture.zero => fun _ ↦ 0
  | Puncture.one => y
  | Puncture.inf => y

/-- **The ends of the cut-off map other than the output end.** If, read in `φ'_1`, a map `f` is
within `C e^{-κ s}` of the stationary cylinder over `y` for `s ≥ T`, then on every end `r` other
than the output end, the cut-off map is within `max C 0 e^{-κ s}` of the stationary cylinder over
the loop `cutEndLoop y r` for `s ≥ max T 2`. -/
private theorem cappedCutoff_smul_bound_of_ne_inf {f : ℝ × ℝ → V} {y : ℝ → V} {C κ T : ℝ}
    (hf : ∀ s, T ≤ s → ∀ t ∈ Icc (0 : ℝ) 1, ‖(f ∘ positiveEndChart one) (s, t) - y t‖ +
      ‖fderiv ℝ (f ∘ positiveEndChart one) (s, t) - (snd ℝ ℝ ℝ).smulRight (deriv y t)‖ ≤
        C * exp (-(κ * s)))
    (r : Puncture) (hr : r ≠ inf) : ∀ s, max T 2 ≤ s → ∀ t ∈ Icc (0 : ℝ) 1,
      ‖((fun z ↦ cappedCutoff z • f z) ∘ positiveEndChart r) (s, t) - cutEndLoop y r t‖ +
        ‖fderiv ℝ ((fun z ↦ cappedCutoff z • f z) ∘ positiveEndChart r) (s, t) -
          (snd ℝ ℝ ℝ).smulRight (deriv (cutEndLoop y r) t)‖ ≤ max C 0 * exp (-(κ * s)) := by
  intro s hs t ht
  have hT := le_max_left T 2
  have h2 := le_max_right T 2
  cases r with
  | zero =>
    rw [cutEndLoop, norm_cappedCutoff_smul_comp_positiveEndChart_zero f (by linarith) t]
    exact mul_nonneg (le_max_right _ _) (exp_pos _).le
  | one =>
    rw [cutEndLoop,
      norm_cappedCutoff_smul_comp_positiveEndChart_sub (q := one) (by decide) f y (by linarith) t]
    exact (hf s (hT.trans hs) t ht).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (exp_pos _).le)
  | inf => exact absurd rfl hr

/-- **The cut-off configuration satisfies the hypotheses of the theorem for the input-exchange
family.** Under the hypotheses of `TauCeti.Floer.`
`eventually_memLp_and_tendsto_eLpNorm_orthonormalJet_sub_preglueAffineEnd_of_cappedDomain`,
the jets of the maps `w_k` cut off at the capped point minus the maps pre-glued from the cut-off
`u` at the recentred output end tend to zero in `Lᵖ(S, ρ ds dt)`. -/
private theorem tendsto_eLpNorm_orthonormalJet_cappedCutoff_smul_sub_preglueAffineEnd
    {ι : Type*} {l : Filter ι} {c : ℝ} (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1) {x xp y : ℝ → V}
    {u v : ℝ × ℝ → V} {w : ι → ℝ × ℝ → V} {R : ι → ℝ} {C κ T₁ : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ∞) (hκ : 0 < κ) (hR : Tendsto R l atTop) (hx : ContDiff ℝ 1 x)
    (hxp : Periodic x 1) (hu : ContDiffOn ℝ 1 u cappedDomain) (hv : ContDiff ℝ 1 v)
    (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1) (hw : ∀ k, ContDiffOn ℝ 1 (w k) cappedDomain)
    (hwu : TendstoLocallyUniformlyOn w u l cappedDomain)
    (hdwu : TendstoLocallyUniformlyOn (fun k ↦ fderiv ℝ (w k)) (fderiv ℝ u) l cappedDomain)
    (hwv : TendstoLocallyUniformly
      (fun k z ↦ w k (positiveEndChart inf (z + (2 * R k, 0)) + (c, 0))) v l)
    (hdwv : TendstoLocallyUniformly (fun k z ↦
      fderiv ℝ (fun ζ ↦ w k (positiveEndChart inf ζ + (c, 0))) (z + (2 * R k, 0))) (fderiv ℝ v) l)
    (hux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1, ‖u (positiveEndChart inf (s, t) + (c, 0)) - x t‖ +
      ‖fderiv ℝ (fun ζ ↦ u (positiveEndChart inf ζ + (c, 0))) (s, t) -
        (snd ℝ ℝ ℝ).smulRight (deriv x t)‖ ≤ C * exp (-(κ * s)))
    (huy : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1, ‖(u ∘ positiveEndChart one) (s, t) - y t‖ +
      ‖fderiv ℝ (u ∘ positiveEndChart one) (s, t) - (snd ℝ ℝ ℝ).smulRight (deriv y t)‖ ≤
        C * exp (-(κ * s)))
    (hvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ +
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight (deriv x t)‖ ≤ C * exp (κ * s))
    (hvxp : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - xp t‖ +
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight (deriv xp t)‖ ≤ C * exp (-(κ * s)))
    (hwx : ∀ᶠ k in l, ∀ s, |s - R k| ≤ R k - T₁ → ∀ t ∈ Icc (0 : ℝ) 1,
      ‖w k (positiveEndChart inf (s, t) + (c, 0)) - x t‖ +
        ‖fderiv ℝ (fun ζ ↦ w k (positiveEndChart inf ζ + (c, 0))) (s, t) -
          (snd ℝ ℝ ℝ).smulRight (deriv x t)‖ ≤ C * exp (-(κ * (R k - |s - R k|))))
    (hwxp : ∀ᶠ k in l, ∀ s, 2 * R k + T₁ ≤ s → ∀ t ∈ Icc (0 : ℝ) 1,
      ‖w k (positiveEndChart inf (s, t) + (c, 0)) - xp t‖ +
        ‖fderiv ℝ (fun ζ ↦ w k (positiveEndChart inf ζ + (c, 0))) (s, t) -
          (snd ℝ ℝ ℝ).smulRight (deriv xp t)‖ ≤ C * exp (-(κ * (s - 2 * R k))))
    (hwy : ∀ᶠ k in l, ∀ s, T₁ ≤ s → ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(w k ∘ positiveEndChart one) (s, t) - y t‖ +
        ‖fderiv ℝ (w k ∘ positiveEndChart one) (s, t) - (snd ℝ ℝ ℝ).smulRight (deriv y t)‖ ≤
          C * exp (-(κ * s))) :
    Tendsto (fun k ↦ eLpNorm (orthonormalJet cylindricalWeight
      ((fun z ↦ cappedCutoff z • w k z) -
        preglueAffineEnd c 1 inf x (fun z ↦ cappedCutoff z • u z) v (R k))) p
      (areaMeasure thricePuncturedSphereReal cylindricalWeight)) l (𝓝 0) := by
  have hS := thricePuncturedSphereReal_subset_cappedDomain
  have hc : |c| ≤ 1 := (abs_of_nonneg hc₀).trans_le hc₁
  have hC (e : ℝ) : C * exp e ≤ max C 0 * exp e :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) (exp_pos _).le
  have hT₁ := le_max_left T₁ 2
  have hT₂ := le_max_right T₁ 2
  obtain ⟨hwu', hdwu'⟩ := tendstoLocallyUniformlyOn_cappedCutoff_smul (hu.mono hS)
    (fun k ↦ (hw k).mono hS) (hwu.mono hS) (hdwu.mono hS)
  obtain ⟨T, hT⟩ := eventually_atTop.1 huy
  -- Far out on the recentred output end the cut-off maps are the maps themselves.
  have hend {f : ℝ × ℝ → V} {z : ℝ × ℝ} {a : ℝ} (hz : -a < z.1) :
      (fun ζ ↦ cappedCutoff (positiveEndChart inf ζ + (c, 0)) •
        f (positiveEndChart inf ζ + (c, 0))) =ᶠ[𝓝 (z + (a, 0))]
        fun ζ ↦ f (positiveEndChart inf ζ + (c, 0)) :=
    cappedCutoff_smul_positiveEndChart_inf_add_eventuallyEq hc f
      (by simp only [Prod.fst_add]; linarith)
  refine (eventually_memLp_and_tendsto_eLpNorm_orthonormalJet_sub_preglueAffineEnd
    (y := cutEndLoop y) (C := max C 0) (T₁ := max T₁ 2) (u := fun z ↦ cappedCutoff z • u z)
    (w := fun k z ↦ cappedCutoff z • w k z) hc₀ hc₁ hp hκ hR hx hxp
    (contDiff_cappedCutoff.contDiffOn.smul (hu.mono hS)) hv hvp
    (fun k ↦ contDiff_cappedCutoff.contDiffOn.smul ((hw k).mono hS)) hwu' hdwu'
    (hwv.congr_of_tendsto_atTop continuous_fst (hR.const_mul_atTop two_pos)
      fun k z hz ↦ (hend hz).eq_of_nhds.symm)
    (hdwv.congr_of_tendsto_atTop continuous_fst (hR.const_mul_atTop two_pos)
      fun k z hz ↦ (hend hz).fderiv_eq.symm) ?_
    (fun r hr ↦ eventually_atTop.2 ⟨_, fun s hs ↦ cappedCutoff_smul_bound_of_ne_inf hT r hr s hs⟩)
    (hvx.mono fun s hs t ht ↦ (hs t ht).trans (hC _))
    (hvxp.mono fun s hs t ht ↦ (hs t ht).trans (hC _)) ?_ ?_
    fun r hr ↦ hwy.mono fun k hk ↦ cappedCutoff_smul_bound_of_ne_inf hk r hr).2
  · filter_upwards [hux, eventually_gt_atTop 0] with s hs hs₀ t ht
    rw [norm_cappedCutoff_smul_positiveEndChart_inf_add_sub hc u x hs₀ t]
    exact (hs t ht).trans (hC _)
  · filter_upwards [hwx] with k hk s hs t ht
    rw [norm_cappedCutoff_smul_positiveEndChart_inf_add_sub hc (w k) x
      (by linarith [(abs_le.1 hs).1]) t]
    exact (hk s (hs.trans (by linarith)) t ht).trans (hC _)
  · filter_upwards [hwxp, hR.eventually (eventually_ge_atTop 0)] with k hk hRk s hs t ht
    rw [norm_cappedCutoff_smul_positiveEndChart_inf_add_sub hc (w k) xp (by linarith) t]
    exact (hk s (by linarith) t ht).trans (hC _)

/-! ### The orthonormal jets near a capped surface broken at its recentred output end -/

/-- **Near a capped surface broken at its recentred output end, the orthonormal jets of
`w_k - w_{R_k}` tend to zero in `Lᵖ(ℂ ∖ {1}, ρ_c ds dt)`.** Let `0 ≤ c ≤ 1` and read the output end
recentred at `c` in the chart `ψ(ζ) = φ'_∞(ζ) + (c, 0)`. Let `u` be a map `C¹` on the capped
surface `ℂ ∖ {1}`, converging exponentially in `C¹`, read in `ψ`, to the loop `x`, and read in the
positive end chart `φ'_1` of the input end, to a loop `y`. Let `v` be a `C¹` cylinder of period one
in `t`, converging exponentially to `x` as `s → -∞` and to a loop `x₊` as `s → ∞`. Let `w_k` be
maps `C¹` on the capped surface and `R_k → ∞` gluing parameters such that

* **the levels converge**: `w_k → u` in `C¹` locally uniformly on the capped surface, and read in
  `ψ`, the translates `w_k(ψ(s + 2R_k, t))` converge to `v` in `C¹` locally uniformly;
* **the neck is exponentially thin**: read in `ψ`, `w_k` is within `C e^{-κ (R_k - |s - R_k|)}` of
  the stationary cylinder over `x` for `|s - R_k| ≤ R_k - T₁`;
* **the ends are exponentially thin**: read in `ψ`, `w_k` is within `C e^{-κ (s - 2R_k)}` of the
  stationary cylinder over `x₊` for `s ≥ 2R_k + T₁`, and read in `φ'_1`, within `C e^{-κ s}` of
  that over `y` for `s ≥ T₁`,

all in `C¹` and with constants independent of `k`. Then for `1 ≤ p < ∞` the orthonormal jets of
`w_k - w_{R_k}`, for the maps `w_{R_k} = preglueAffineEnd c 1 ∞ x u v R_k` pre-glued at the
recentred output end, for the cylindrical weight `ρ_c` of the capped surface, eventually lie in
`Lᵖ(ℂ ∖ {1}, ρ_c ds dt)`, and their `Lᵖ` norms tend to zero. All bounds are only required for
`t ∈ [0, 1]`. -/
theorem eventually_memLp_and_tendsto_eLpNorm_orthonormalJet_sub_preglueAffineEnd_of_cappedDomain
    {ι : Type*} {l : Filter ι} {c : ℝ} (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1) {x xp y : ℝ → V}
    {u v : ℝ × ℝ → V} {w : ι → ℝ × ℝ → V} {R : ι → ℝ} {C κ T₁ : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ∞) (hκ : 0 < κ) (hR : Tendsto R l atTop) (hx : ContDiff ℝ 1 x)
    (hxp : Periodic x 1) (hu : ContDiffOn ℝ 1 u cappedDomain) (hv : ContDiff ℝ 1 v)
    (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1) (hw : ∀ k, ContDiffOn ℝ 1 (w k) cappedDomain)
    (hwu : TendstoLocallyUniformlyOn w u l cappedDomain)
    (hdwu : TendstoLocallyUniformlyOn (fun k ↦ fderiv ℝ (w k)) (fderiv ℝ u) l cappedDomain)
    (hwv : TendstoLocallyUniformly
      (fun k z ↦ w k (positiveEndChart inf (z + (2 * R k, 0)) + (c, 0))) v l)
    (hdwv : TendstoLocallyUniformly (fun k z ↦
      fderiv ℝ (fun ζ ↦ w k (positiveEndChart inf ζ + (c, 0))) (z + (2 * R k, 0))) (fderiv ℝ v) l)
    (hux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1, ‖u (positiveEndChart inf (s, t) + (c, 0)) - x t‖ +
      ‖fderiv ℝ (fun ζ ↦ u (positiveEndChart inf ζ + (c, 0))) (s, t) -
        (snd ℝ ℝ ℝ).smulRight (deriv x t)‖ ≤ C * exp (-(κ * s)))
    (huy : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1, ‖(u ∘ positiveEndChart one) (s, t) - y t‖ +
      ‖fderiv ℝ (u ∘ positiveEndChart one) (s, t) - (snd ℝ ℝ ℝ).smulRight (deriv y t)‖ ≤
        C * exp (-(κ * s)))
    (hvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ +
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight (deriv x t)‖ ≤ C * exp (κ * s))
    (hvxp : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - xp t‖ +
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight (deriv xp t)‖ ≤ C * exp (-(κ * s)))
    (hwx : ∀ᶠ k in l, ∀ s, |s - R k| ≤ R k - T₁ → ∀ t ∈ Icc (0 : ℝ) 1,
      ‖w k (positiveEndChart inf (s, t) + (c, 0)) - x t‖ +
        ‖fderiv ℝ (fun ζ ↦ w k (positiveEndChart inf ζ + (c, 0))) (s, t) -
          (snd ℝ ℝ ℝ).smulRight (deriv x t)‖ ≤ C * exp (-(κ * (R k - |s - R k|))))
    (hwxp : ∀ᶠ k in l, ∀ s, 2 * R k + T₁ ≤ s → ∀ t ∈ Icc (0 : ℝ) 1,
      ‖w k (positiveEndChart inf (s, t) + (c, 0)) - xp t‖ +
        ‖fderiv ℝ (fun ζ ↦ w k (positiveEndChart inf ζ + (c, 0))) (s, t) -
          (snd ℝ ℝ ℝ).smulRight (deriv xp t)‖ ≤ C * exp (-(κ * (s - 2 * R k))))
    (hwy : ∀ᶠ k in l, ∀ s, T₁ ≤ s → ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(w k ∘ positiveEndChart one) (s, t) - y t‖ +
        ‖fderiv ℝ (w k ∘ positiveEndChart one) (s, t) - (snd ℝ ℝ ℝ).smulRight (deriv y t)‖ ≤
          C * exp (-(κ * s))) :
    (∀ᶠ k in l, MemLp
        (orthonormalJet cappedCylindricalWeight (w k - preglueAffineEnd c 1 inf x u v (R k))) p
        (areaMeasure cappedDomain cappedCylindricalWeight)) ∧
      Tendsto (fun k ↦ eLpNorm
        (orthonormalJet cappedCylindricalWeight (w k - preglueAffineEnd c 1 inf x u v (R k))) p
        (areaMeasure cappedDomain cappedCylindricalWeight)) l (𝓝 0) := by
  have hp₀ : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  set μ := areaMeasure cappedDomain cappedCylindricalWeight
  set F : ι → ℝ × ℝ → V × V × V :=
    fun k ↦ orthonormalJet cappedCylindricalWeight (w k - preglueAffineEnd c 1 inf x u v (R k))
  -- Once `R_k ≥ 1`, the differences are `C¹` on the capped surface.
  have hFm : ∀ᶠ k in l, AEStronglyMeasurable (F k) μ :=
    (hR.eventually (eventually_ge_atTop 1)).mono fun k hk ↦
      ((ConformalSobolev.continuousOn_orthonormalJet
        hasBoundedGeometry_cappedCylindricalWeight.isWeight ((hw k).sub
          (contDiffOn_preglueAffineEnd_inf one_ne_zero hx hxp hv hvp hk isOpen_cappedDomain
            hu))).aestronglyMeasurable isOpen_cappedDomain.measurableSet).mono_ac
        ConformalSobolev.areaMeasure_absolutelyContinuous
  -- On the disc the recentred coordinate is at most `N`, so the pre-glued map is `u` once
  -- `R_k > max N 0 + 2`.
  have hdisc : Tendsto (fun k ↦ eLpNorm (cappedDisc.indicator (F k)) p μ) l (𝓝 0) := by
    obtain ⟨N, hN⟩ := exists_forall_fst_positiveEndCoord_inf_sub_le (c := c) isCompact_cappedDisc
    refine ConformalSobolev.IsWeight.tendsto_eLpNorm_indicator_orthonormalJet_sub
      hasBoundedGeometry_cappedCylindricalWeight.isWeight isCompact_cappedDisc
      cappedDisc_subset_cappedDomain p hu hw hFm hwu hdwu ?_
    filter_upwards [hR.eventually (eventually_gt_atTop (max N 0 + 2))] with k hk z hz
    exact preglueAffineEnd_eventuallyEq_of_fst_positiveEndCoord_sub_lt
      (by linarith [le_max_right N 0]) ((hN z hz).trans_lt (by linarith [le_max_left N 0]))
  -- Off the disc the jets are bounded by those of the cut-off configuration.
  have hend : Tendsto (fun k ↦ eLpNorm ((cappedDiscᶜ ∩ cappedDomain).indicator (F k)) p μ) l
      (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_eLpNorm_orthonormalJet_cappedCutoff_smul_sub_preglueAffineEnd hc₀ hc₁ hp hκ hR hx
        hxp hu hv hvp hw hwu hdwu hwv hdwv hux huy hvx hvxp hwx hwxp hwy)
      (.of_forall fun _ ↦ bot_le) ?_
    filter_upwards [hR.eventually (eventually_ge_atTop 1)] with k hk
    exact eLpNorm_indicator_compl_cappedDisc_orthonormalJet_le p fun z hz ↦
      (cappedCutoff_smul_eventuallyEq (w k) (mem_compl_cappedDisc.1 hz.1)).sub
        (preglueAffineEnd_inf_eventuallyEq_of_eventuallyEq one_ne_zero hk
          (cappedCutoff_smul_eventuallyEq u (mem_compl_cappedDisc.1 hz.1)))
  have htend : Tendsto (fun k ↦ eLpNorm (F k) p μ) l (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun _ ↦ bot_le)
      fun k ↦ eLpNorm_le_indicator_cappedDisc_add_indicator_compl (F k)
    simpa using hdisc.add hend
  refine ⟨?_, htend⟩
  filter_upwards [htend.eventually (gt_mem_nhds zero_lt_one)] with k hk
  exact (memLp_iff_eLpNorm_of_ne_zero hp₀).2 (hk.trans ENNReal.one_lt_top)

end TauCeti.Floer
