/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.LeftCapping.Pregluing.InputEnd
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Pregluing.Convergence
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Calculus.FDeriv.UniformConvergence
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence.Congr

/-!
# Near a capped surface broken at its input end, the jets of `w_k - w_{R_k}` tend to zero

The left unit of the pair-of-pants product is compared with continuation maps along the
input-exchange family capped at `0`, on the capped surface `ℂ ∖ {1}`
(`TauCeti.Floer.cappedDomain`), in the real coordinates `ℝ × ℝ ≃ ℂ`, with the cylindrical weight
`ρ_c` of the capped surface (`TauCeti.Floer.cappedCylindricalWeight`). Its one-dimensional moduli
spaces break off Floer cylinders at the input end at `1`. There a broken configuration, a map `u`
on the capped surface converging to a loop `x` along the input end and a cylinder `v` breaking
off there, is pre-glued by the pre-glued pair of pants `w_R = preglueEnd 1 x u v R`
(`TauCeti.Floer.preglueEnd`). Gluing describes the solutions within an `R`-independent distance
of `w_R` in `W^{1,p}_0(ℂ ∖ {1})`, normed by the `Lᵖ(ℂ ∖ {1}, ρ_c ds dt)` norm of the orthonormal
jet, as glued solutions. This file proves the analytic core of the a priori estimate placing a
sequence of maps converging to the broken configuration within that distance: the counterpart on
the capped surface of the statement for pairs of pants (in the namespace `TauCeti.Floer`,
`eventually_memLp_and_tendsto_eLpNorm_orthonormalJet_sub_preglueEnd`).

Let `w_k` be maps `C¹` on the capped surface and `R_k → ∞` gluing parameters such that
`w_k → u` in `C¹` locally uniformly on the capped surface, the translates `w_k(φ'_1(s + 2R_k, t))`
converge to `v` in `C¹` locally uniformly, and, with constants independent of `k`, `w_k` is
exponentially close to the stationary cylinders over `x` on the neck, over the end loop `x₊` of `v`
far out on the input end, and over the end loop `y` of `u` on the output end, read in the positive
end chart `φ'_∞`. Then for `1 ≤ p < ∞` the orthonormal jets of `w_k - w_{R_k}` eventually lie in
`Lᵖ(ℂ ∖ {1}, ρ_c ds dt)`, and their norms tend to zero (in the namespace `TauCeti.Floer`,
`eventually_memLp_and_tendsto_eLpNorm_orthonormalJet_sub_preglueEnd_of_cappedDomain`).

The proof splits the capped surface at the circle `‖w‖ = 1/2`.

* **The disc around the capped point.** The disc `‖w‖ ≤ 1/2` is a compact subset of the capped
  surface, on which the pre-glued map is eventually `u`. So on it `w_k - w_{R_k}` converges to zero
  in `C¹` uniformly, and the `Lᵖ` norms of the orthonormal jets over it tend to zero
  (`TauCeti.ConformalSobolev.tendsto_eLpNorm_indicator_orthonormalJet_of_tendstoUniformlyOn`).
* **The two ends.** Off the disc the weight `ρ_c` is the cylindrical weight `ρ` of the pair of pants
  (`TauCeti.Floer.cappedCylindricalWeight_eq_cylindricalWeight`), so there the area measures of the
  two surfaces agree (`TauCeti.ConformalSobolev.restrict_areaMeasure_congr`). Cut `u` and the `w_k`
  off near the capped point `0` by a smooth function equal to `1` off the disc. The cut-off maps
  agree with `u` and `w_k` off the disc, and, read in the chart of the end at `0` of the pair of
  pants, they vanish far out, so they converge exponentially to the constant loop `0` there. So the
  cut-off configuration satisfies the hypotheses of the theorem for pairs of pants, which bounds the
  jets of `w_k - w_{R_k}` off the disc.

The exponential bounds are assumed here; for Floer solutions they are the decay estimates of
half-cylinders of small energy near a nondegenerate orbit. The target is a normed space `V`.

## Main results

* `TauCeti.Floer.`
  `eventually_memLp_and_tendsto_eLpNorm_orthonormalJet_sub_preglueEnd_of_cappedDomain`:
  the orthonormal jets of `w_k - w_{R_k}` eventually lie in `Lᵖ(ℂ ∖ {1}, ρ_c ds dt)`, and their
  norms tend to zero.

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
open TauCeti.ConformalSobolev (orthonormalJet orthonormalJet_apply areaMeasure)
open scoped ENNReal

namespace TauCeti.Floer

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-! ### A cutoff at the capped point -/

/-- A smooth cutoff `β(8 ‖w‖² - 1)` at the capped point `0`, for the smooth transition function
`β`: it vanishes on the disc `‖w‖ < 1/4` and is `1` off the disc `‖w‖ < 1/2`. -/
private noncomputable def capCutoff (z : ℝ × ℝ) : ℝ :=
  Real.smoothTransition (8 * ‖Complex.equivRealProdCLM.symm z‖ ^ 2 - 1)

private theorem contDiff_capCutoff {n : ℕ∞} : ContDiff ℝ n capCutoff :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.mul
    ((contDiff_norm_sq ℝ).comp Complex.equivRealProdCLM.symm.contDiff)).sub contDiff_const)

private theorem capCutoff_of_half_le {z : ℝ × ℝ}
    (hz : 1 / 2 ≤ ‖Complex.equivRealProdCLM.symm z‖) : capCutoff z = 1 :=
  Real.smoothTransition.one_of_one_le (by nlinarith)

private theorem capCutoff_of_lt_quarter {z : ℝ × ℝ}
    (hz : ‖Complex.equivRealProdCLM.symm z‖ < 1 / 4) : capCutoff z = 0 :=
  Real.smoothTransition.zero_of_nonpos
    (by nlinarith [norm_nonneg (Complex.equivRealProdCLM.symm z)])

/-- Read in the positive end chart of the input end at `1` or of the output end, a map cut off at
the capped point agrees with the map near every point beyond the height `0`. -/
private theorem capCutoff_smul_comp_positiveEndChart_eventuallyEq {q : Puncture} (hq : q ≠ zero)
    (f : ℝ × ℝ → V) {ζ : ℝ × ℝ} (hζ : 0 < ζ.1) :
    (fun z ↦ capCutoff z • f z) ∘ positiveEndChart q =ᶠ[𝓝 ζ] f ∘ positiveEndChart q := by
  filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds hζ] with ζ' hζ'
  simp only [comp_apply, capCutoff_of_half_le (half_le_norm_positiveEndChart hq hζ'), one_smul]

/-- Read in the positive end chart of the end at `0`, a map cut off at the capped point vanishes
near every point beyond the height `1`. -/
private theorem capCutoff_smul_comp_positiveEndChart_zero_eventuallyEq (f : ℝ × ℝ → V)
    {ζ : ℝ × ℝ} (hζ : 1 < ζ.1) :
    (fun z ↦ capCutoff z • f z) ∘ positiveEndChart zero =ᶠ[𝓝 ζ] fun _ ↦ 0 := by
  filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds hζ] with ζ' hζ'
  have h : ‖Complex.equivRealProdCLM.symm (positiveEndChart zero ζ')‖ < 1 / 4 :=
    norm_lt_of_one_lt_fst_positiveEndCoord_zero (by
      rw [fst_positiveEndCoord_positiveEndChart]
      exact hζ')
  simp only [comp_apply, capCutoff_of_lt_quarter h, zero_smul]

/-- Beyond the height `0` of the input end at `1` or of the output end, the distance in `C¹` of the
reading of a map cut off at the capped point to a stationary cylinder is that of the map. -/
private theorem norm_capCutoff_smul_comp_positiveEndChart_sub {q : Puncture} (hq : q ≠ zero)
    (f : ℝ × ℝ → V) (y : ℝ → V) {s : ℝ} (hs : 0 < s) (t : ℝ) :
    ‖((fun z ↦ capCutoff z • f z) ∘ positiveEndChart q) (s, t) - y t‖ +
        ‖fderiv ℝ ((fun z ↦ capCutoff z • f z) ∘ positiveEndChart q) (s, t) -
          (snd ℝ ℝ ℝ).smulRight (deriv y t)‖ =
      ‖(f ∘ positiveEndChart q) (s, t) - y t‖ +
        ‖fderiv ℝ (f ∘ positiveEndChart q) (s, t) - (snd ℝ ℝ ℝ).smulRight (deriv y t)‖ := by
  have h := capCutoff_smul_comp_positiveEndChart_eventuallyEq hq f (ζ := (s, t)) hs
  rw [h.eq_of_nhds, h.fderiv_eq]

/-- Beyond the height `1` of the end at `0`, the reading of a map cut off at the capped point is
the stationary cylinder over the constant loop `0`. -/
private theorem norm_capCutoff_smul_comp_positiveEndChart_zero (f : ℝ × ℝ → V) {s : ℝ}
    (hs : 1 < s) (t : ℝ) :
    ‖((fun z ↦ capCutoff z • f z) ∘ positiveEndChart zero) (s, t) - (fun _ ↦ (0 : V)) t‖ +
        ‖fderiv ℝ ((fun z ↦ capCutoff z • f z) ∘ positiveEndChart zero) (s, t) -
          (snd ℝ ℝ ℝ).smulRight (deriv (fun _ ↦ (0 : V)) t)‖ = 0 := by
  have h := capCutoff_smul_comp_positiveEndChart_zero_eventuallyEq f (ζ := (s, t)) hs
  rw [h.eq_of_nhds, h.fderiv_eq]
  simp

/-- Cutting off at the capped point preserves locally uniform convergence in `C¹` on the pair of
pants. -/
private theorem tendstoLocallyUniformlyOn_capCutoff_smul {ι : Type*} {l : Filter ι}
    {u : ℝ × ℝ → V} {w : ι → ℝ × ℝ → V} (hu : ContDiffOn ℝ 1 u thricePuncturedSphereReal)
    (hw : ∀ k, ContDiffOn ℝ 1 (w k) thricePuncturedSphereReal)
    (hwu : TendstoLocallyUniformlyOn w u l thricePuncturedSphereReal)
    (hdwu : TendstoLocallyUniformlyOn (fun k ↦ fderiv ℝ (w k)) (fderiv ℝ u) l
      thricePuncturedSphereReal) :
    TendstoLocallyUniformlyOn (fun k z ↦ capCutoff z • w k z) (fun z ↦ capCutoff z • u z) l
        thricePuncturedSphereReal ∧
      TendstoLocallyUniformlyOn (fun k ↦ fderiv ℝ fun z ↦ capCutoff z • w k z)
        (fderiv ℝ fun z ↦ capCutoff z • u z) l thricePuncturedSphereReal := by
  have hS := isOpen_thricePuncturedSphereReal
  have hχ : ContDiff ℝ 1 capCutoff := contDiff_capCutoff
  have hd {f : ℝ × ℝ → V} (hf : ContDiffOn ℝ 1 f thricePuncturedSphereReal) {z : ℝ × ℝ}
      (hz : z ∈ thricePuncturedSphereReal) : DifferentiableAt ℝ f z :=
    (hf.contDiffAt (hS.mem_nhds hz)).differentiableAt one_ne_zero
  refine ⟨(tendstoLocallyUniformly_const capCutoff).tendstoLocallyUniformlyOn.smul₀ hwu
    hχ.continuous.continuousOn hu.continuousOn, ?_⟩
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact hS] at hwu hdwu ⊢
  intro K hKS hK
  obtain ⟨B₀, hB₀⟩ := hK.exists_bound_of_continuousOn hχ.continuous.continuousOn
  obtain ⟨B₁, hB₁⟩ :=
    hK.exists_bound_of_continuousOn (hχ.continuous_fderiv one_ne_zero).continuousOn
  exact (hwu K hKS hK).fderiv_smul (hdwu K hKS hK) (fun z _ ↦ hχ.differentiable one_ne_zero z)
    (fun z hz ↦ hd hu (hKS hz)) (.of_forall fun k z hz ↦ hd (hw k) (hKS hz)) (B := max B₀ B₁)
    fun z hz ↦ ⟨(hB₀ z hz).trans (le_max_left _ _), (hB₁ z hz).trans (le_max_right _ _)⟩

/-- A family converging locally uniformly on the plane converges to the same limit after it is
changed on the half-planes `s ≤ -c_k`, for offsets `c_k → ∞`. -/
private theorem tendstoLocallyUniformly_congr_of_tendsto_atTop {E ι : Type*} [UniformSpace E]
    {l : Filter ι} {F G : ι → ℝ × ℝ → E} {f : ℝ × ℝ → E} {c : ι → ℝ}
    (hF : TendstoLocallyUniformly F f l) (hc : Tendsto c l atTop)
    (hFG : ∀ k z, 0 < z.1 + c k → F k z = G k z) : TendstoLocallyUniformly G f l := by
  rw [← tendstoLocallyUniformlyOn_univ] at hF ⊢
  refine hF.congr_eventually_eqOn fun x _ ↦ ⟨{z | x.1 - 1 < z.1}, ?_, ?_⟩
  · rw [nhdsWithin_univ]
    exact (isOpen_lt continuous_const continuous_fst).mem_nhds (by simp)
  · filter_upwards [hc.eventually (eventually_gt_atTop (1 - x.1))] with k hk z hz
    have hz' : x.1 - 1 < z.1 := hz
    exact hFG k z (by linarith)

/-- The loops of the cut-off configuration at the ends of the pair of pants: the constant loop `0`
at the end at `0`, `x` at the input end at `1` and `y` at the output end. -/
private def capEndLoop (x y : ℝ → V) : Puncture → ℝ → V
  | Puncture.zero => fun _ ↦ 0
  | Puncture.one => x
  | Puncture.inf => y

/-- **The ends of the cut-off map other than the input end.** If, read in `φ'_∞`, a map `f` is
within `C e^{-κ s}` of the stationary cylinder over `y` for `s ≥ T`, then on every end `r` other
than the input end at `1`, the cut-off map is within `max C 0 e^{-κ s}` of the stationary cylinder
over the loop `capEndLoop x y r` for `s ≥ max T 2`. -/
private theorem capCutoff_smul_bound_of_ne_one {f : ℝ × ℝ → V} {x y : ℝ → V} {C κ T : ℝ}
    (hf : ∀ s, T ≤ s → ∀ t ∈ Icc (0 : ℝ) 1, ‖(f ∘ positiveEndChart inf) (s, t) - y t‖ +
      ‖fderiv ℝ (f ∘ positiveEndChart inf) (s, t) - (snd ℝ ℝ ℝ).smulRight (deriv y t)‖ ≤
        C * exp (-(κ * s)))
    (r : Puncture) (hr : r ≠ one) : ∀ s, max T 2 ≤ s → ∀ t ∈ Icc (0 : ℝ) 1,
      ‖((fun z ↦ capCutoff z • f z) ∘ positiveEndChart r) (s, t) - capEndLoop x y r t‖ +
        ‖fderiv ℝ ((fun z ↦ capCutoff z • f z) ∘ positiveEndChart r) (s, t) -
          (snd ℝ ℝ ℝ).smulRight (deriv (capEndLoop x y r) t)‖ ≤ max C 0 * exp (-(κ * s)) := by
  intro s hs t ht
  have hT := le_max_left T 2
  have h2 := le_max_right T 2
  cases r with
  | zero =>
    rw [capEndLoop, norm_capCutoff_smul_comp_positiveEndChart_zero f (by linarith) t]
    exact mul_nonneg (le_max_right _ _) (exp_pos _).le
  | one => exact absurd rfl hr
  | inf =>
    rw [capEndLoop,
      norm_capCutoff_smul_comp_positiveEndChart_sub (q := inf) (by decide) f y (by linarith) t]
    exact (hf s (hT.trans hs) t ht).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (exp_pos _).le)

/-- **The cut-off configuration satisfies the hypotheses of the theorem for pairs of pants.** Under
the hypotheses of
`TauCeti.Floer.eventually_memLp_and_tendsto_eLpNorm_orthonormalJet_sub_preglueEnd_of_cappedDomain`,
the jets of the maps `w_k` cut off at the capped point minus the pre-glued maps of the cut-off `u`
tend to zero in `Lᵖ(S, ρ ds dt)`. -/
private theorem tendsto_eLpNorm_orthonormalJet_capCutoff_smul_sub_preglueEnd
    {ι : Type*} {l : Filter ι} {x xp y : ℝ → V} {u v : ℝ × ℝ → V} {w : ι → ℝ × ℝ → V}
    {R : ι → ℝ} {C κ T₁ : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) (hκ : 0 < κ)
    (hR : Tendsto R l atTop) (hx : ContDiff ℝ 1 x) (hxp : Periodic x 1)
    (hu : ContDiffOn ℝ 1 u cappedDomain) (hv : ContDiff ℝ 1 v)
    (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1) (hw : ∀ k, ContDiffOn ℝ 1 (w k) cappedDomain)
    (hwu : TendstoLocallyUniformlyOn w u l cappedDomain)
    (hdwu : TendstoLocallyUniformlyOn (fun k ↦ fderiv ℝ (w k)) (fderiv ℝ u) l cappedDomain)
    (hwv : TendstoLocallyUniformly
      (fun k z ↦ (w k ∘ positiveEndChart one) (z + (2 * R k, 0))) v l)
    (hdwv : TendstoLocallyUniformly
      (fun k z ↦ fderiv ℝ (w k ∘ positiveEndChart one) (z + (2 * R k, 0))) (fderiv ℝ v) l)
    (hux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1, ‖(u ∘ positiveEndChart one) (s, t) - x t‖ +
      ‖fderiv ℝ (u ∘ positiveEndChart one) (s, t) - (snd ℝ ℝ ℝ).smulRight (deriv x t)‖ ≤
        C * exp (-(κ * s)))
    (huy : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1, ‖(u ∘ positiveEndChart inf) (s, t) - y t‖ +
      ‖fderiv ℝ (u ∘ positiveEndChart inf) (s, t) - (snd ℝ ℝ ℝ).smulRight (deriv y t)‖ ≤
        C * exp (-(κ * s)))
    (hvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ +
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight (deriv x t)‖ ≤ C * exp (κ * s))
    (hvxp : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - xp t‖ +
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight (deriv xp t)‖ ≤ C * exp (-(κ * s)))
    (hwx : ∀ᶠ k in l, ∀ s, |s - R k| ≤ R k - T₁ → ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(w k ∘ positiveEndChart one) (s, t) - x t‖ +
        ‖fderiv ℝ (w k ∘ positiveEndChart one) (s, t) - (snd ℝ ℝ ℝ).smulRight (deriv x t)‖ ≤
          C * exp (-(κ * (R k - |s - R k|))))
    (hwxp : ∀ᶠ k in l, ∀ s, 2 * R k + T₁ ≤ s → ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(w k ∘ positiveEndChart one) (s, t) - xp t‖ +
        ‖fderiv ℝ (w k ∘ positiveEndChart one) (s, t) - (snd ℝ ℝ ℝ).smulRight (deriv xp t)‖ ≤
          C * exp (-(κ * (s - 2 * R k))))
    (hwy : ∀ᶠ k in l, ∀ s, T₁ ≤ s → ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(w k ∘ positiveEndChart inf) (s, t) - y t‖ +
        ‖fderiv ℝ (w k ∘ positiveEndChart inf) (s, t) - (snd ℝ ℝ ℝ).smulRight (deriv y t)‖ ≤
          C * exp (-(κ * s))) :
    Tendsto (fun k ↦ eLpNorm (orthonormalJet cylindricalWeight
      ((fun z ↦ capCutoff z • w k z) - preglueEnd one x (fun z ↦ capCutoff z • u z) v (R k))) p
      (areaMeasure thricePuncturedSphereReal cylindricalWeight)) l (𝓝 0) := by
  have hS := thricePuncturedSphereReal_subset_cappedDomain
  have hC (e : ℝ) : C * exp e ≤ max C 0 * exp e :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) (exp_pos _).le
  have hT₁ := le_max_left T₁ 2
  have hT₂ := le_max_right T₁ 2
  obtain ⟨hwu', hdwu'⟩ := tendstoLocallyUniformlyOn_capCutoff_smul (hu.mono hS)
    (fun k ↦ (hw k).mono hS) (hwu.mono hS) (hdwu.mono hS)
  obtain ⟨T, hT⟩ := eventually_atTop.1 huy
  -- Far out on the input end the cut-off maps are the maps themselves.
  have hend {f : ℝ × ℝ → V} {z : ℝ × ℝ} {c : ℝ} (hz : 0 < z.1 + c) :
      (fun z ↦ capCutoff z • f z) ∘ positiveEndChart one =ᶠ[𝓝 (z + (c, 0))]
        f ∘ positiveEndChart one :=
    capCutoff_smul_comp_positiveEndChart_eventuallyEq (by decide) f (by simpa using hz)
  refine (eventually_memLp_and_tendsto_eLpNorm_orthonormalJet_sub_preglueEnd (q := one)
    (y := capEndLoop x y) (C := max C 0) (T₁ := max T₁ 2) (u := fun z ↦ capCutoff z • u z)
    (w := fun k z ↦ capCutoff z • w k z) hp hκ hR hx hxp
    (contDiff_capCutoff.contDiffOn.smul (hu.mono hS)) hv hvp
    (fun k ↦ contDiff_capCutoff.contDiffOn.smul ((hw k).mono hS)) hwu' hdwu'
    (tendstoLocallyUniformly_congr_of_tendsto_atTop hwv (hR.const_mul_atTop two_pos)
      fun k z hz ↦ (hend hz).eq_of_nhds.symm)
    (tendstoLocallyUniformly_congr_of_tendsto_atTop hdwv (hR.const_mul_atTop two_pos)
      fun k z hz ↦ (hend hz).fderiv_eq.symm) ?_
    (fun r hr ↦ eventually_atTop.2 ⟨_, fun s hs ↦ capCutoff_smul_bound_of_ne_one hT r hr s hs⟩)
    (hvx.mono fun s hs t ht ↦ (hs t ht).trans (hC _))
    (hvxp.mono fun s hs t ht ↦ (hs t ht).trans (hC _)) ?_ ?_
    fun r hr ↦ hwy.mono fun k hk ↦ capCutoff_smul_bound_of_ne_one hk r hr).2
  · filter_upwards [hux, eventually_gt_atTop 0] with s hs hs₀ t ht
    rw [norm_capCutoff_smul_comp_positiveEndChart_sub (q := one) (by decide) u x hs₀ t]
    exact (hs t ht).trans (hC _)
  · filter_upwards [hwx] with k hk s hs t ht
    rw [norm_capCutoff_smul_comp_positiveEndChart_sub (q := one) (by decide) (w k) x
      (by linarith [(abs_le.1 hs).1]) t]
    exact (hk s (hs.trans (by linarith)) t ht).trans (hC _)
  · filter_upwards [hwxp, hR.eventually (eventually_ge_atTop 0)] with k hk hRk s hs t ht
    rw [norm_capCutoff_smul_comp_positiveEndChart_sub (q := one) (by decide) (w k) xp
      (by linarith) t]
    exact (hk s (by linarith) t ht).trans (hC _)

/-! ### The disc around the capped point -/

/-- The closed disc `‖w‖ ≤ 1/2` around the capped point `0`. -/
private def capDisc : Set (ℝ × ℝ) := {z | ‖Complex.equivRealProdCLM.symm z‖ ≤ 1 / 2}

private theorem isCompact_capDisc : IsCompact capDisc := by
  have h := Complex.equivRealProdCLM.symm.toHomeomorph.isCompact_preimage.2
    (isCompact_closedBall (0 : ℂ) (1 / 2))
  convert h using 1
  ext z
  simp [capDisc]

private theorem capDisc_subset_cappedDomain : capDisc ⊆ cappedDomain := fun z hz ↦
  mem_cappedDomain.2 fun h1 ↦ by
    have hz' : ‖Complex.equivRealProdCLM.symm z‖ ≤ 1 / 2 := hz
    rw [h1, norm_one] at hz'
    norm_num at hz'

private theorem isWeight_cappedCylindricalWeight_cappedDomain :
    ConformalSobolev.IsWeight cappedDomain cappedCylindricalWeight :=
  cappedDomain_def ▸ isWeight_cappedCylindricalWeight

/-- **On the disc around the capped point the jets of `w_k - w_{R_k}` tend to zero.** There the
pre-glued map is eventually `u`, and `w_k - u` tends to zero in `C¹` uniformly on the disc. -/
private theorem tendsto_eLpNorm_indicator_capDisc_orthonormalJet_sub_preglueEnd {ι : Type*}
    {l : Filter ι} {x : ℝ → V} {u v : ℝ × ℝ → V} {w : ι → ℝ × ℝ → V} {R : ι → ℝ}
    (p : ℝ≥0∞) (hR : Tendsto R l atTop) (hu : ContDiffOn ℝ 1 u cappedDomain)
    (hw : ∀ k, ContDiffOn ℝ 1 (w k) cappedDomain)
    (hm : ∀ᶠ k in l, AEStronglyMeasurable
      (orthonormalJet cappedCylindricalWeight (w k - preglueEnd one x u v (R k)))
      (areaMeasure cappedDomain cappedCylindricalWeight))
    (hwu : TendstoLocallyUniformlyOn w u l cappedDomain)
    (hdwu : TendstoLocallyUniformlyOn (fun k ↦ fderiv ℝ (w k)) (fderiv ℝ u) l cappedDomain) :
    Tendsto (fun k ↦ eLpNorm (capDisc.indicator
      (orthonormalJet cappedCylindricalWeight (w k - preglueEnd one x u v (R k)))) p
      (areaMeasure cappedDomain cappedCylindricalWeight)) l (𝓝 0) := by
  have hD := isCompact_capDisc
  have hDU := capDisc_subset_cappedDomain
  have hd {f : ℝ × ℝ → V} (hf : ContDiffOn ℝ 1 f cappedDomain) {z : ℝ × ℝ} (hz : z ∈ capDisc) :
      DifferentiableAt ℝ f z :=
    (hf.contDiffAt (isOpen_cappedDomain.mem_nhds (hDU hz))).differentiableAt one_ne_zero
  obtain ⟨N, hN⟩ := exists_forall_cappedEndCoord_le (c := 0) hD hDU true
  have hev : ∀ᶠ k in l, ∀ z ∈ capDisc, w k - preglueEnd one x u v (R k) =ᶠ[𝓝 z] w k - u :=
    (hR.eventually (eventually_gt_atTop (N + 1))).mono fun k hk z hz ↦
      (EventuallyEq.refl _ (w k)).sub (preglueEnd_eventuallyEq_of_lt
        (ne_endCenter_one_of_mem_cappedDomain (hDU hz))
        (by have := hN z hz; rw [cappedEndCoord_true] at this; linarith))
  refine ConformalSobolev.tendsto_eLpNorm_indicator_orthonormalJet_of_tendstoUniformlyOn
    isWeight_cappedCylindricalWeight_cappedDomain hD hDU p hm
    (Metric.tendstoUniformlyOn_iff.2 fun ε hε ↦ ?_) (Metric.tendstoUniformlyOn_iff.2 fun ε hε ↦ ?_)
  · filter_upwards [hwu.eventually_forall_dist_lt hD hDU hε, hev] with k hk hk' z hz
    rw [Pi.zero_apply, (hk' z hz).eq_of_nhds, dist_zero_left, Pi.sub_apply, ← dist_eq_norm]
    exact hk z hz
  · filter_upwards [hdwu.eventually_forall_dist_lt hD hDU hε, hev] with k hk hk' z hz
    rw [Pi.zero_apply, (hk' z hz).fderiv_eq, fderiv_sub (hd (hw k) hz) (hd hu hz),
      dist_zero_left, ← dist_eq_norm]
    exact hk z hz

/-- **Off the disc around the capped point the jets are those of the cut-off configuration.** Off
the disc `‖w‖ ≤ 1/2` the cut-off maps agree with the maps and the weight of the capped surface is
the cylindrical weight of the pair of pants, so the `Lᵖ(ℂ ∖ {1}, ρ_c ds dt)` norm there of the
orthonormal jet of `w - w_R` is at most the `Lᵖ(S, ρ ds dt)` norm of that of the cut-off
configuration. -/
private theorem eLpNorm_indicator_compl_capDisc_orthonormalJet_le {x : ℝ → V}
    {u v w : ℝ × ℝ → V} {R : ℝ} (p : ℝ≥0∞) :
    eLpNorm ((capDiscᶜ ∩ cappedDomain).indicator
        (orthonormalJet cappedCylindricalWeight (w - preglueEnd one x u v R))) p
        (areaMeasure cappedDomain cappedCylindricalWeight) ≤
      eLpNorm (orthonormalJet cylindricalWeight
        ((fun z ↦ capCutoff z • w z) - preglueEnd one x (fun z ↦ capCutoff z • u z) v R)) p
        (areaMeasure thricePuncturedSphereReal cylindricalWeight) := by
  have hEm : MeasurableSet (capDiscᶜ ∩ cappedDomain) :=
    isCompact_capDisc.isClosed.measurableSet.compl.inter isOpen_cappedDomain.measurableSet
  have hDc {z : ℝ × ℝ} (hz : z ∈ capDiscᶜ) : 1 / 2 < ‖Complex.equivRealProdCLM.symm z‖ :=
    not_le.1 hz
  have hcut (f : ℝ × ℝ → V) {z : ℝ × ℝ} (hz : z ∈ capDiscᶜ) :
      (fun z ↦ capCutoff z • f z) =ᶠ[𝓝 z] f := by
    filter_upwards [(isOpen_lt continuous_const (continuous_norm.comp
      Complex.equivRealProdCLM.symm.continuous)).mem_nhds (hDc hz)] with z' hz'
    rw [capCutoff_of_half_le (le_of_lt hz'), one_smul]
  have hjet : EqOn (orthonormalJet cappedCylindricalWeight (w - preglueEnd one x u v R))
      (orthonormalJet cylindricalWeight ((fun z ↦ capCutoff z • w z) -
        preglueEnd one x (fun z ↦ capCutoff z • u z) v R)) (capDiscᶜ ∩ cappedDomain) :=
    fun z hz ↦ by
      have he : (fun z ↦ capCutoff z • w z) -
          preglueEnd one x (fun z ↦ capCutoff z • u z) v R =ᶠ[𝓝 z] w - preglueEnd one x u v R :=
        (hcut w hz.1).sub (preglueEnd_eventuallyEq_of_eventuallyEq
          (ne_endCenter_one_of_mem_cappedDomain hz.2) (hcut u hz.1))
      rw [orthonormalJet_apply, orthonormalJet_apply, he.eq_of_nhds, he.fderiv_eq,
        cappedCylindricalWeight_eq_cylindricalWeight (hDc hz.1).le]
  -- Off the disc the area measures of the two weights agree.
  have hμ : (areaMeasure cappedDomain cappedCylindricalWeight).restrict (capDiscᶜ ∩ cappedDomain) =
      (areaMeasure thricePuncturedSphereReal cylindricalWeight).restrict
        (capDiscᶜ ∩ cappedDomain) :=
    ConformalSobolev.restrict_areaMeasure_congr hEm
      (ae_restrict_of_forall_mem hEm fun z hz ↦ hz.2)
      (ae_restrict_of_ae ae_mem_thricePuncturedSphereReal)
      fun z hz ↦ cappedCylindricalWeight_eq_cylindricalWeight (hDc hz.1).le
  rw [indicator_congr hjet, eLpNorm_indicator_eq_eLpNorm_restrict hEm.nullMeasurableSet, hμ]
  exact eLpNorm_mono_measure _ Measure.restrict_le_self

/-! ### The orthonormal jets near a capped surface broken at its input end -/


/-- **Near a capped surface broken at its input end, the orthonormal jets of `w_k - w_{R_k}` tend
to zero in `Lᵖ(ℂ ∖ {1}, ρ_c ds dt)`.** Let `u` be a map `C¹` on the capped surface `ℂ ∖ {1}`,
converging exponentially in `C¹` along the input end at `1`, read in its positive end chart `φ'_1`,
to the loop `x`, and along the output end, read in `φ'_∞`, to a loop `y`. Let `v` be a `C¹`
cylinder of period one in `t`, converging exponentially to `x` as `s → -∞` and to a loop `x₊` as
`s → ∞`. Let `w_k` be maps `C¹` on the capped surface and `R_k → ∞` gluing parameters such that

* **the levels converge**: `w_k → u` in `C¹` locally uniformly on the capped surface, and read in
  `φ'_1`, the translates `w_k(φ'_1(s + 2R_k, t))` converge to `v` in `C¹` locally uniformly;
* **the neck is exponentially thin**: read in `φ'_1`, `w_k` is within
  `C e^{-κ (R_k - |s - R_k|)}` of the stationary cylinder over `x` for `|s - R_k| ≤ R_k - T₁`;
* **the ends are exponentially thin**: read in `φ'_1`, `w_k` is within `C e^{-κ (s - 2R_k)}` of
  the stationary cylinder over `x₊` for `s ≥ 2R_k + T₁`, and read in `φ'_∞`, within `C e^{-κ s}` of
  that over `y` for `s ≥ T₁`,

all in `C¹` and with constants independent of `k`. Then for `1 ≤ p < ∞` the orthonormal jets of
`w_k - w_{R_k}`, for the maps `w_{R_k} = preglueEnd 1 x u v R_k` pre-glued at the input end, for
the cylindrical weight `ρ_c` of the capped surface, eventually lie in `Lᵖ(ℂ ∖ {1}, ρ_c ds dt)`, and
their `Lᵖ` norms tend to zero. All bounds are only required for `t ∈ [0, 1]`. -/
theorem eventually_memLp_and_tendsto_eLpNorm_orthonormalJet_sub_preglueEnd_of_cappedDomain
    {ι : Type*} {l : Filter ι} {x xp y : ℝ → V} {u v : ℝ × ℝ → V} {w : ι → ℝ × ℝ → V}
    {R : ι → ℝ} {C κ T₁ : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) (hκ : 0 < κ)
    (hR : Tendsto R l atTop) (hx : ContDiff ℝ 1 x) (hxp : Periodic x 1)
    (hu : ContDiffOn ℝ 1 u cappedDomain) (hv : ContDiff ℝ 1 v)
    (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1) (hw : ∀ k, ContDiffOn ℝ 1 (w k) cappedDomain)
    (hwu : TendstoLocallyUniformlyOn w u l cappedDomain)
    (hdwu : TendstoLocallyUniformlyOn (fun k ↦ fderiv ℝ (w k)) (fderiv ℝ u) l cappedDomain)
    (hwv : TendstoLocallyUniformly
      (fun k z ↦ (w k ∘ positiveEndChart one) (z + (2 * R k, 0))) v l)
    (hdwv : TendstoLocallyUniformly
      (fun k z ↦ fderiv ℝ (w k ∘ positiveEndChart one) (z + (2 * R k, 0))) (fderiv ℝ v) l)
    (hux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1, ‖(u ∘ positiveEndChart one) (s, t) - x t‖ +
      ‖fderiv ℝ (u ∘ positiveEndChart one) (s, t) - (snd ℝ ℝ ℝ).smulRight (deriv x t)‖ ≤
        C * exp (-(κ * s)))
    (huy : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1, ‖(u ∘ positiveEndChart inf) (s, t) - y t‖ +
      ‖fderiv ℝ (u ∘ positiveEndChart inf) (s, t) - (snd ℝ ℝ ℝ).smulRight (deriv y t)‖ ≤
        C * exp (-(κ * s)))
    (hvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ +
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight (deriv x t)‖ ≤ C * exp (κ * s))
    (hvxp : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - xp t‖ +
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight (deriv xp t)‖ ≤ C * exp (-(κ * s)))
    (hwx : ∀ᶠ k in l, ∀ s, |s - R k| ≤ R k - T₁ → ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(w k ∘ positiveEndChart one) (s, t) - x t‖ +
        ‖fderiv ℝ (w k ∘ positiveEndChart one) (s, t) - (snd ℝ ℝ ℝ).smulRight (deriv x t)‖ ≤
          C * exp (-(κ * (R k - |s - R k|))))
    (hwxp : ∀ᶠ k in l, ∀ s, 2 * R k + T₁ ≤ s → ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(w k ∘ positiveEndChart one) (s, t) - xp t‖ +
        ‖fderiv ℝ (w k ∘ positiveEndChart one) (s, t) - (snd ℝ ℝ ℝ).smulRight (deriv xp t)‖ ≤
          C * exp (-(κ * (s - 2 * R k))))
    (hwy : ∀ᶠ k in l, ∀ s, T₁ ≤ s → ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(w k ∘ positiveEndChart inf) (s, t) - y t‖ +
        ‖fderiv ℝ (w k ∘ positiveEndChart inf) (s, t) - (snd ℝ ℝ ℝ).smulRight (deriv y t)‖ ≤
          C * exp (-(κ * s))) :
    (∀ᶠ k in l, MemLp (orthonormalJet cappedCylindricalWeight (w k - preglueEnd one x u v (R k)))
        p (areaMeasure cappedDomain cappedCylindricalWeight)) ∧
      Tendsto (fun k ↦ eLpNorm
        (orthonormalJet cappedCylindricalWeight (w k - preglueEnd one x u v (R k))) p
        (areaMeasure cappedDomain cappedCylindricalWeight)) l (𝓝 0) := by
  have hp₀ : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  set μ := areaMeasure cappedDomain cappedCylindricalWeight
  set F : ι → ℝ × ℝ → V × V × V :=
    fun k ↦ orthonormalJet cappedCylindricalWeight (w k - preglueEnd one x u v (R k))
  -- Once `R_k ≥ 1`, the differences are `C¹` on the capped surface.
  have hFm : ∀ᶠ k in l, AEStronglyMeasurable (F k) μ :=
    (hR.eventually (eventually_ge_atTop 1)).mono fun k hk ↦
      ((ConformalSobolev.continuousOn_orthonormalJet
        isWeight_cappedCylindricalWeight_cappedDomain ((hw k).sub
          (contDiffOn_preglueEnd_one_cappedDomain hx hxp hv hvp hk hu))).aestronglyMeasurable
        isOpen_cappedDomain.measurableSet).mono_ac
        ConformalSobolev.areaMeasure_absolutelyContinuous
  -- Off the disc the jets are bounded by those of the cut-off configuration.
  have hend : Tendsto (fun k ↦ eLpNorm ((capDiscᶜ ∩ cappedDomain).indicator (F k)) p μ) l
      (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_eLpNorm_orthonormalJet_capCutoff_smul_sub_preglueEnd hp hκ hR hx hxp hu hv hvp hw
        hwu hdwu hwv hdwv hux huy hvx hvxp hwx hwxp hwy) (fun _ ↦ bot_le)
      fun k ↦ eLpNorm_indicator_compl_capDisc_orthonormalJet_le p
  -- The disc and its complement in the capped surface cover the capped surface.
  have hsplit (k : ι) : eLpNorm (F k) p μ ≤
      eLpNorm (capDisc.indicator (F k)) p μ +
        eLpNorm ((capDiscᶜ ∩ cappedDomain).indicator (F k)) p μ := by
    have hae : F k =ᵐ[μ] capDisc.indicator (F k) + (capDiscᶜ ∩ cappedDomain).indicator (F k) := by
      filter_upwards [ConformalSobolev.ae_areaMeasure_mem isOpen_cappedDomain.measurableSet]
        with z hz
      by_cases hzD : z ∈ capDisc
      · rw [Pi.add_apply, indicator_of_mem hzD,
          indicator_of_notMem fun h : z ∈ capDiscᶜ ∩ cappedDomain ↦ h.1 hzD, add_zero]
      · rw [Pi.add_apply, indicator_of_notMem hzD,
          indicator_of_mem (⟨hzD, hz⟩ : z ∈ capDiscᶜ ∩ cappedDomain), zero_add]
    rw [eLpNorm_congr_ae hae]
    exact eLpNorm_add_le Fact.out
  have htend : Tendsto (fun k ↦ eLpNorm (F k) p μ) l (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun _ ↦ bot_le) hsplit
    simpa using (tendsto_eLpNorm_indicator_capDisc_orthonormalJet_sub_preglueEnd p hR hu hw hFm
      hwu hdwu).add hend
  refine ⟨?_, htend⟩
  filter_upwards [htend.eventually (gt_mem_nhds zero_lt_one)] with k hk
  exact (memLp_iff_eLpNorm_of_ne_zero hp₀).2 (hk.trans ENNReal.one_lt_top)

end TauCeti.Floer
