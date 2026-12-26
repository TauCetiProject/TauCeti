/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Contact.Reeb
public import TauCeti.Geometry.Contact.Symplectization.Energy.Stokes
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Homotopy
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Path.Convergence
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Path.IntegralCurve
import TauCeti.MeasureTheory.Integral.Lebesgue.Strip

/-!
# The end energy and the actions at the ends of a cylinder

Let `u = (a, f)` be a map from the strip `ℝ × [0, 1]`, equal on its two sides, into the cylinder
`ℝ × V` over a manifold with a one-form `α`, and suppose that `da ∧ f^*α ≥ 0`, as for holomorphic
maps (`TauCeti.SmoothForm.endEnergyDensity_nonneg`). Let `A₁` and `A₂` be the limits of the actions
`∫₀¹ f(s, ·)^*α` as `s → -∞` and as `s → ∞`. This file computes, or bounds, the end energy
`E_λ(u) = sup_φ ∫ φ(a) da ∧ f^*α` (`TauCeti.SmoothForm.endEnergy`) in terms of `A₁` and `A₂`.

Write a test function as `φ = Φ'`, where `Φ` increases from `0` to `1`. The weighted Stokes formula
(`TauCeti.SmoothForm.setIntegral_deriv_mul_endEnergyDensity_add`) expresses `∫ φ(a) da ∧ f^*α`
through the integrals of `Φ(a) f^*α` over the loops at the two ends and `∫ Φ(a) f^*dα`. At an end
where `a → ∞` the weight `Φ(a)` is eventually `1`, and the limit is the limit of the action; where
`a → -∞` it is eventually `0`, and so is the limit. Translating `φ` towards `∞` or `-∞` makes
`Φ(a)` converge to `0` or `1` at every point, and gives lower bounds for the supremum.

* **Action bounds.** For a cylinder with a negative end (`a → -∞` as `s → -∞`) and a positive end
  (`a → ∞` as `s → ∞`) and with `f^*dα` integrable, `A₁` and `A₂` are nonnegative and at most
  `E_λ(u)` (`TauCeti.SmoothForm.ofReal_max_le_endEnergy`). Conversely, if `|f^*dα| ≤ C f^*ω`, then
  `E_λ(u) ≤ min A₁ A₂ + C E_ω(u)` (`TauCeti.SmoothForm.endEnergy_le_ofReal_min_add`). So a bound on
  `E_ω + E_λ` bounds the actions at both ends, which a bound on `E_ω` alone does not: trivial
  cylinders have `E_ω = 0` (`TauCeti.SmoothForm.omegaEnergy_trivialCylinder`).
* **Contact case.** If also `f^*dα ≥ 0`, as for holomorphic maps when `ω = dα`, and the cylinder
  has a negative end, then every action is nonnegative
  (`TauCeti.SmoothForm.pathIntegral_nonneg_of_tendsto_atBot`). If it also has a positive end, then
  `E_λ(u) = A₂` (`TauCeti.SmoothForm.endEnergy_eq_ofReal_of_tendsto_atBot_atTop`). If instead both
  ends are positive, then `E_λ(u) = A₂ - A₁`, the sum of the two actions for the boundary
  orientation (`TauCeti.SmoothForm.endEnergy_eq_ofReal_sub_of_tendsto_atTop`). For a plane, in polar
  coordinates, `A₁ = 0` (`TauCeti.tendsto_pathIntegral_zero_of_tendsto_norm`) and
  `E_λ(u) = A₂` (`TauCeti.SmoothForm.endEnergy_eq_ofReal_of_tendsto_abs`), which is also `E_ω(u)`.
* **Levi-flat case.** If `α` is closed, then `E_λ(u)` is the action of any of the loops `f(s, ·)`
  (`TauCeti.SmoothForm.endEnergy_eq_of_isClosed`).
* **Asymptotic orbits.** If the loops `f(s, ·)` converge in `C¹` to `t ↦ γ (T t)`, for an integral
  curve `γ` of a vector field `R` with `α(R) = 1` along `γ`, such as the characteristic vector field
  of a stable Hamiltonian structure, the actions converge to `T`
  (`TauCeti.IsSmoothForm.tendsto_pathIntegral_of_isMIntegralCurve`). So the periods of the
  asymptotic orbits are at most the end energy
  (`TauCeti.SmoothForm.ofReal_max_le_endEnergy_of_asymptotic`),
  and a holomorphic cylinder in the symplectization of a contact form from an orbit of period `T₁`
  to one of period `T₂` has `E_ω = T₂ - T₁` and `E_λ = T₂`
  (`TauCeti.SmoothForm.IsContactForm.energies_eq_of_asymptotic`).

## References

* F. Bourgeois, Y. Eliashberg, H. Hofer, K. Wysocki, E. Zehnder, *Compactness results in
  symplectic field theory*, Geom. Topol. 7 (2003), 799–888, arXiv:math/0308183, §5.3 (the
  energies `E_ω` and `E_λ` of holomorphic curves in the cylinder over a stable Hamiltonian
  structure).
* H. Hofer, *Pseudoholomorphic curves in symplectizations with applications to the Weinstein
  conjecture in dimension three*, Invent. Math. 114 (1993), 515–563.
-/

public section

noncomputable section

open MeasureTheory Set Filter
open scoped Manifold ENNReal NNReal Topology

namespace TauCeti

/-! ### Primitives of test functions -/

/-- A `C¹` function `Φ : ℝ → [0, 1]` which is `0` near `-∞` and `1` near `∞`. -/
private structure IsStep (Φ : ℝ → ℝ) : Prop where
  contDiff : ContDiff ℝ 1 Φ
  mem_Icc : ∀ r, Φ r ∈ Icc (0 : ℝ) 1
  eventually_zero : ∀ᶠ r in atBot, Φ r = 0
  eventually_one : ∀ᶠ r in atTop, Φ r = 1

private theorem IsStep.comp_add_const {Φ : ℝ → ℝ} (h : IsStep Φ) (c : ℝ) :
    IsStep fun r ↦ Φ (r + c) where
  contDiff := h.contDiff.comp (contDiff_id.add contDiff_const)
  mem_Icc _ := h.mem_Icc _
  eventually_zero := (tendsto_atBot_add_const_right _ c tendsto_id).eventually h.eventually_zero
  eventually_one := (tendsto_atTop_add_const_right _ c tendsto_id).eventually h.eventually_one

private theorem IsStep.norm_mul_le {Φ : ℝ → ℝ} (h : IsStep Φ) (r x : ℝ) : ‖Φ r * x‖ ≤ ‖x‖ := by
  rw [norm_mul, Real.norm_of_nonneg (h.mem_Icc _).1]
  exact mul_le_of_le_one_left (norm_nonneg _) (h.mem_Icc _).2

/-- Every test function of the end energy is the derivative of a step function, its primitive
`r ↦ ∫_{-∞}^r φ`. -/
private theorem exists_isStep_deriv_eq {φ : ℝ → ℝ} (hφ : φ ∈ endEnergyTestFunctions) :
    ∃ Φ, IsStep Φ ∧ deriv Φ = φ := by
  obtain ⟨hs, h0, hc, h1⟩ := mem_endEnergyTestFunctions.1 hφ
  have hi : Integrable φ := hs.continuous.integrable_of_hasCompactSupport hc
  have hsplit (r : ℝ) : (∫ x in Iic r, φ x) + ∫ x in Ioi r, φ x = 1 := by
    rw [← h1, ← compl_Iic, integral_add_compl measurableSet_Iic hi]
  have hd (r : ℝ) : HasDerivAt (fun r ↦ ∫ x in Iic r, φ x) (φ r) r := by
    have h := (intervalIntegral.integral_hasDerivAt_right (hi.intervalIntegrable (a := 0) (b := r))
      hs.continuous.stronglyMeasurable.stronglyMeasurableAtFilter
      hs.continuous.continuousAt).const_add (∫ x in Iic 0, φ x)
    refine h.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ ?_)
    linarith [intervalIntegral.integral_Iic_sub_Iic (μ := volume) hi.integrableOn hi.integrableOn
      (a := 0) (b := x)]
  have hderiv : deriv (fun r ↦ ∫ x in Iic r, φ x) = φ := funext fun r ↦ (hd r).deriv
  obtain ⟨R, hR⟩ := hc.isCompact.isBounded.subset_closedBall 0
  have hout (x : ℝ) (hx : R < |x|) : φ x = 0 := by
    by_contra h
    have := hR (subset_tsupport φ h)
    rw [mem_closedBall_zero_iff, Real.norm_eq_abs] at this
    linarith
  refine ⟨_, ⟨contDiff_one_iff_deriv.2 ⟨fun r ↦ (hd r).differentiableAt, by
    rw [hderiv]; exact hs.continuous⟩,
    fun r ↦ ⟨integral_nonneg h0, ?_⟩, ?_, ?_⟩, hderiv⟩
  · linarith [hsplit r, setIntegral_nonneg (μ := volume) (measurableSet_Ioi (a := r))
      fun x _ ↦ h0 x]
  · filter_upwards [eventually_lt_atBot (-R)] with r hr
    refine setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ hout x ?_
    exact lt_of_lt_of_le (by linarith [mem_Iic.1 hx]) (neg_le_abs x)
  · filter_upwards [eventually_gt_atTop R] with r hr
    have h := hsplit r
    rw [setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦
      hout x ((hr.trans (mem_Ioi.1 hx)).trans_le (le_abs_self x)), add_zero] at h
    exact h

/-! ### From rectangles to the strip

The passage to the limit only uses the Stokes identity on rectangles. In this section `e` and `d`
stand for the densities of `da ∧ f^*α` and `f^*dα`, and `q` for `f^*α(∂_t)`. -/

section Strip

variable {a e d q : ℝ × ℝ → ℝ} {Φ : ℝ → ℝ} {B₁ B₂ : ℝ}

private theorem integrableOn_comp_mul (ha : Continuous a) (hd : IntegrableOn d (univ ×ˢ Icc 0 1))
    (hΦ : IsStep Φ) : IntegrableOn (fun z ↦ Φ (a z) * d z) (univ ×ˢ Icc 0 1) := by
  refine Integrable.mono hd ((hΦ.contDiff.continuous.comp ha).aestronglyMeasurable.mul hd.1)
    (Eventually.of_forall fun z ↦ hΦ.norm_mul_le _ _)

/-- The end-energy integral over the strip for the test function `Φ'`: it is
`B₂ - B₁ - ∫ Φ(a) d`, which is nonnegative. -/
private theorem setLIntegral_deriv_mul_eq (ha : Continuous a) (he : Continuous e)
    (hd : Continuous d) (he0 : ∀ z ∈ univ ×ˢ Icc (0 : ℝ) 1, 0 ≤ e z)
    (hdi : IntegrableOn d (univ ×ˢ Icc 0 1)) (hΦ : IsStep Φ) (hΦ0 : ∀ r, 0 ≤ deriv Φ r)
    (hrect : ∀ s₀ s₁, s₀ ≤ s₁ →
      ∫ z in Icc s₀ s₁ ×ˢ Icc (0 : ℝ) 1, (deriv Φ (a z) * e z + Φ (a z) * d z) =
        (∫ t in 0..1, Φ (a (s₁, t)) * q (s₁, t)) - ∫ t in 0..1, Φ (a (s₀, t)) * q (s₀, t))
    (hbot : Tendsto (fun s ↦ ∫ t in 0..1, Φ (a (s, t)) * q (s, t)) atBot (𝓝 B₁))
    (htop : Tendsto (fun s ↦ ∫ t in 0..1, Φ (a (s, t)) * q (s, t)) atTop (𝓝 B₂)) :
    0 ≤ B₂ - B₁ - ∫ z in univ ×ˢ Icc (0 : ℝ) 1, Φ (a z) * d z ∧
      ∫⁻ z in univ ×ˢ Icc (0 : ℝ) 1, ENNReal.ofReal (deriv Φ (a z) * e z) =
        ENNReal.ofReal (B₂ - B₁ - ∫ z in univ ×ˢ Icc (0 : ℝ) 1, Φ (a z) * d z) := by
  set F : ℝ → ℝ := fun s ↦ ∫ t in 0..1, Φ (a (s, t)) * q (s, t)
  have hK (n : ℕ) : IsCompact (Icc (-(n : ℝ)) n ×ˢ Icc (0 : ℝ) 1) :=
    isCompact_Icc.prod isCompact_Icc
  have hi₁ (n : ℕ) : IntegrableOn (fun z ↦ deriv Φ (a z) * e z)
      (Icc (-(n : ℝ)) n ×ˢ Icc (0 : ℝ) 1) :=
    (((hΦ.contDiff.continuous_deriv le_rfl).comp ha).mul he).continuousOn.integrableOn_compact
      (hK n)
  have hi₂ (n : ℕ) : IntegrableOn (fun z ↦ Φ (a z) * d z) (Icc (-(n : ℝ)) n ×ˢ Icc (0 : ℝ) 1) :=
    ((hΦ.contDiff.continuous.comp ha).mul hd).continuousOn.integrableOn_compact (hK n)
  have hdΦ := integrableOn_comp_mul ha hdi hΦ
  have hval (n : ℕ) : ∫ z in Icc (-(n : ℝ)) n ×ˢ Icc (0 : ℝ) 1, deriv Φ (a z) * e z =
      F n - F (-n) - ∫ z in Icc (-(n : ℝ)) n ×ˢ Icc (0 : ℝ) 1, Φ (a z) * d z := by
    rw [← hrect _ _ (neg_le_self n.cast_nonneg), integral_add (hi₁ n) (hi₂ n),
      add_sub_cancel_right]
  have hnn (n : ℕ) (z : ℝ × ℝ) (hz : z ∈ Icc (-(n : ℝ)) n ×ˢ Icc (0 : ℝ) 1) :
      0 ≤ deriv Φ (a z) * e z := mul_nonneg (hΦ0 _) (he0 z ⟨mem_univ _, hz.2⟩)
  refine ⟨ge_of_tendsto' (((htop.comp tendsto_natCast_atTop_atTop).sub
    (hbot.comp (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop))).sub
      (tendsto_setIntegral_Icc_neg_prod measurableSet_Icc hdΦ)) fun n ↦ ?_,
    setLIntegral_univ_prod_eq_ofReal_of_tendsto_sub_integral measurableSet_Icc hdΦ (fun n ↦ ?_)
      hbot htop⟩
  · exact (setIntegral_nonneg (hK n).measurableSet (hnn n)).trans_eq (hval n)
  · rw [← hval, ofReal_integral_eq_lintegral_ofReal (hi₁ n)]
    filter_upwards [ae_restrict_mem (hK n).measurableSet] with z hz using hnn n z hz

/-- Pushing a step function off to `∞` or `-∞` through translations makes `∫ Φ(a) d` converge. -/
private theorem tendsto_setIntegral_comp_add_mul (ha : Continuous a)
    (hdi : IntegrableOn d (univ ×ˢ Icc 0 1)) (hΦ : IsStep Φ) {c : ℕ → ℝ} {k : ℝ}
    (hk : ∀ r, Tendsto (fun n ↦ Φ (r + c n)) atTop (𝓝 k)) :
    Tendsto (fun n ↦ ∫ z in univ ×ˢ Icc (0 : ℝ) 1, Φ (a z + c n) * d z) atTop
      (𝓝 (k * ∫ z in univ ×ˢ Icc (0 : ℝ) 1, d z)) := by
  rw [← integral_const_mul]
  refine tendsto_integral_of_dominated_convergence (fun z ↦ ‖d z‖)
    (fun n ↦ (integrableOn_comp_mul ha hdi (hΦ.comp_add_const (c n))).1) hdi.norm
    (fun n ↦ Eventually.of_forall fun z ↦ hΦ.norm_mul_le _ _)
    (Eventually.of_forall fun z ↦ (hk (a z)).mul_const _)

/-- Where `a → ∞`, the integrals of `Φ(a) q` over the loops have the same limit as those of
`q`. -/
private theorem tendsto_integral_comp_mul_of_tendsto_atTop {l : Filter ℝ} (hΦ : IsStep Φ)
    (ha : Tendsto a (l ×ˢ 𝓟 (Icc 0 1)) atTop) {L : ℝ}
    (hq : Tendsto (fun s ↦ ∫ t in 0..1, q (s, t)) l (𝓝 L)) :
    Tendsto (fun s ↦ ∫ t in 0..1, Φ (a (s, t)) * q (s, t)) l (𝓝 L) := by
  refine hq.congr' ?_
  filter_upwards [eventually_prod_principal_iff.1 (ha.eventually hΦ.eventually_one)] with s hs
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [uIcc_of_le zero_le_one] at ht
  simp only [hs t ht, one_mul]

/-- Where `a → -∞`, the integrals of `Φ(a) q` over the loops tend to zero. -/
private theorem tendsto_integral_comp_mul_of_tendsto_atBot {l : Filter ℝ} (hΦ : IsStep Φ)
    (ha : Tendsto a (l ×ˢ 𝓟 (Icc 0 1)) atBot) :
    Tendsto (fun s ↦ ∫ t in 0..1, Φ (a (s, t)) * q (s, t)) l (𝓝 0) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_prod_principal_iff.1 (ha.eventually hΦ.eventually_zero)] with s hs
  refine (intervalIntegral.integral_zero_ae (Eventually.of_forall fun t ht ↦ ?_)).symm
  rw [uIoc_of_le zero_le_one] at ht
  simp only [hs t (Ioc_subset_Icc_self ht), zero_mul]

/-- Where the integrals of `|q|` over the loops tend to zero, so do those of `Φ(a) q`. -/
private theorem tendsto_integral_comp_mul_of_tendsto_abs {l : Filter ℝ} (hΦ : IsStep Φ)
    (hqc : Continuous q) (hq : Tendsto (fun s ↦ ∫ t in 0..1, |q (s, t)|) l (𝓝 0)) :
    Tendsto (fun s ↦ ∫ t in 0..1, Φ (a (s, t)) * q (s, t)) l (𝓝 0) := by
  refine squeeze_zero_norm (fun s ↦ ?_) hq
  exact intervalIntegral.norm_integral_le_of_norm_le zero_le_one
    (Eventually.of_forall fun t _ ↦ hΦ.norm_mul_le _ _)
    ((hqc.comp (Continuous.prodMk_right s)).abs.intervalIntegrable _ _)

end Strip

namespace SmoothForm

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  {α : SmoothForm I M ℝ 1} {ω : SmoothForm I M ℝ 2} {a : ℝ × ℝ → ℝ} {f : ℝ × ℝ → M}

/-! ### The end energy and the actions at the ends -/

section Cylinder

variable {A₁ A₂ : ℝ}

/-- The general form of the end-energy computations. If, for every step function `Φ`, the integrals
of `Φ(a) f^*α` over the loops tend to `B₁` as `s → -∞` and to `B₂` as `s → ∞`, then the integral of
the end-energy density against `Φ'` is `B₂ - B₁ - ∫ Φ(a) f^*dα`, a nonnegative number. -/
private theorem setLIntegral_deriv_mul_endEnergyDensity_eq (ha : ContDiff ℝ 1 a)
    (hf : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 f) (hpa : ∀ s, a (s, 1) = a (s, 0))
    (hpf : ∀ s, f (s, 1) = f (s, 0))
    (he0 : ∀ z ∈ univ ×ˢ Icc (0 : ℝ) 1, 0 ≤ α.endEnergyDensity f (cylinderMapDeriv I a f) z)
    (hd : IntegrableOn ((mextDerivₗ I 1 α).omegaEnergyDensity f (cylinderMapDeriv I a f))
      (univ ×ˢ Icc 0 1)) {B₁ B₂ : ℝ} {Φ : ℝ → ℝ} (hΦ : IsStep Φ) (hΦ0 : ∀ r, 0 ≤ deriv Φ r)
    (hbot : Tendsto (fun s ↦ ∫ t in 0..1, Φ (a (s, t)) *
      α.val (f (s, t)) ![Manifold.curveVelocity I (fun t ↦ f (s, t)) t]) atBot (𝓝 B₁))
    (htop : Tendsto (fun s ↦ ∫ t in 0..1, Φ (a (s, t)) *
      α.val (f (s, t)) ![Manifold.curveVelocity I (fun t ↦ f (s, t)) t]) atTop (𝓝 B₂)) :
    0 ≤ B₂ - B₁ - ∫ z in univ ×ˢ Icc (0 : ℝ) 1,
        Φ (a z) * (mextDerivₗ I 1 α).omegaEnergyDensity f (cylinderMapDeriv I a f) z ∧
      ∫⁻ z in univ ×ˢ Icc (0 : ℝ) 1,
          ENNReal.ofReal (deriv Φ (a z) * α.endEnergyDensity f (cylinderMapDeriv I a f) z) =
        ENNReal.ofReal (B₂ - B₁ - ∫ z in univ ×ˢ Icc (0 : ℝ) 1,
          Φ (a z) * (mextDerivₗ I 1 α).omegaEnergyDensity f (cylinderMapDeriv I a f) z) :=
  setLIntegral_deriv_mul_eq (q := fun z ↦
      α.val (f z) ![Manifold.curveVelocity I (fun t ↦ f (z.1, t)) z.2]) ha.continuous
    (continuous_endEnergyDensity_cylinderMapDeriv α ha (hf.of_le one_le_two))
    (continuous_omegaEnergyDensity_cylinderMapDeriv _ a (hf.of_le one_le_two))
    he0 hd hΦ hΦ0
    (fun _ _ hs ↦ setIntegral_deriv_mul_endEnergyDensity_add α hΦ.contDiff ha hf hpa hpf hs)
    hbot htop

section Bounds

variable {B₁ B₂ : ℝ}

/-- The lower bound for the end energy obtained by translating a test function by `c n`, when the
translated step functions converge to the constant `k`. -/
private theorem ofReal_le_endEnergy_of_tendsto_step (ha : ContDiff ℝ 1 a)
    (hf : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 f) (hpa : ∀ s, a (s, 1) = a (s, 0))
    (hpf : ∀ s, f (s, 1) = f (s, 0))
    (he0 : ∀ z ∈ univ ×ˢ Icc (0 : ℝ) 1, 0 ≤ α.endEnergyDensity f (cylinderMapDeriv I a f) z)
    (hd : IntegrableOn ((mextDerivₗ I 1 α).omegaEnergyDensity f (cylinderMapDeriv I a f))
      (univ ×ˢ Icc 0 1))
    (hbot : ∀ Φ, IsStep Φ → Tendsto (fun s ↦ ∫ t in 0..1, Φ (a (s, t)) *
      α.val (f (s, t)) ![Manifold.curveVelocity I (fun t ↦ f (s, t)) t]) atBot (𝓝 B₁))
    (htop : ∀ Φ, IsStep Φ → Tendsto (fun s ↦ ∫ t in 0..1, Φ (a (s, t)) *
      α.val (f (s, t)) ![Manifold.curveVelocity I (fun t ↦ f (s, t)) t]) atTop (𝓝 B₂))
    {c : ℕ → ℝ} {k : ℝ}
    (hk : ∀ Φ, IsStep Φ → ∀ r, Tendsto (fun n ↦ Φ (r + c n)) atTop (𝓝 k)) :
    0 ≤ B₂ - B₁ - k * ∫ z in univ ×ˢ Icc (0 : ℝ) 1,
        (mextDerivₗ I 1 α).omegaEnergyDensity f (cylinderMapDeriv I a f) z ∧
      ENNReal.ofReal (B₂ - B₁ - k * ∫ z in univ ×ˢ Icc (0 : ℝ) 1,
          (mextDerivₗ I 1 α).omegaEnergyDensity f (cylinderMapDeriv I a f) z) ≤
        α.endEnergy f (cylinderMapDeriv I a f) a (volume.restrict (univ ×ˢ Icc 0 1)) := by
  obtain ⟨φ, hφ⟩ := endEnergyTestFunctions_nonempty
  obtain ⟨Φ, hΦ, rfl⟩ := exists_isStep_deriv_eq hφ
  have hderiv (n : ℕ) : deriv (fun r ↦ Φ (r + c n)) = fun r ↦ deriv Φ (r + c n) :=
    funext fun r ↦ deriv_comp_add_const Φ (c n) r
  have hmem (n : ℕ) := comp_add_const_mem_endEnergyTestFunctions hφ (c n)
  have key (n : ℕ) := setLIntegral_deriv_mul_endEnergyDensity_eq ha hf hpa hpf he0 hd
    (hΦ.comp_add_const (c n)) (fun r ↦ by
      rw [hderiv]; exact (mem_endEnergyTestFunctions.1 (hmem n)).2.1 r)
    (hbot _ (hΦ.comp_add_const _)) (htop _ (hΦ.comp_add_const _))
  have hlim := (tendsto_setIntegral_comp_add_mul ha.continuous hd hΦ (hk Φ hΦ)).const_sub (B₂ - B₁)
  refine ⟨ge_of_tendsto' hlim fun n ↦ (key n).1,
    le_of_tendsto' ((ENNReal.continuous_ofReal.tendsto _).comp hlim) fun n ↦ ?_⟩
  rw [Function.comp_apply, ← (key n).2, endEnergy_def, hderiv]
  exact le_iSup₂_of_le (fun r ↦ deriv Φ (r + c n)) (hmem n) le_rfl

/-- **The lower bounds for the end energy.** Pushing the test functions off to `∞` and to `-∞`
gives the two bounds. -/
private theorem ofReal_le_endEnergy (ha : ContDiff ℝ 1 a)
    (hf : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 f) (hpa : ∀ s, a (s, 1) = a (s, 0))
    (hpf : ∀ s, f (s, 1) = f (s, 0))
    (he0 : ∀ z ∈ univ ×ˢ Icc (0 : ℝ) 1, 0 ≤ α.endEnergyDensity f (cylinderMapDeriv I a f) z)
    (hd : IntegrableOn ((mextDerivₗ I 1 α).omegaEnergyDensity f (cylinderMapDeriv I a f))
      (univ ×ˢ Icc 0 1))
    (hbot : ∀ Φ, IsStep Φ → Tendsto (fun s ↦ ∫ t in 0..1, Φ (a (s, t)) *
      α.val (f (s, t)) ![Manifold.curveVelocity I (fun t ↦ f (s, t)) t]) atBot (𝓝 B₁))
    (htop : ∀ Φ, IsStep Φ → Tendsto (fun s ↦ ∫ t in 0..1, Φ (a (s, t)) *
      α.val (f (s, t)) ![Manifold.curveVelocity I (fun t ↦ f (s, t)) t]) atTop (𝓝 B₂)) :
    (0 ≤ B₂ - B₁ ∧ ENNReal.ofReal (B₂ - B₁) ≤
        α.endEnergy f (cylinderMapDeriv I a f) a (volume.restrict (univ ×ˢ Icc 0 1))) ∧
      0 ≤ B₂ - B₁ - ∫ z in univ ×ˢ Icc (0 : ℝ) 1,
        (mextDerivₗ I 1 α).omegaEnergyDensity f (cylinderMapDeriv I a f) z ∧
      ENNReal.ofReal (B₂ - B₁ - ∫ z in univ ×ˢ Icc (0 : ℝ) 1,
          (mextDerivₗ I 1 α).omegaEnergyDensity f (cylinderMapDeriv I a f) z) ≤
        α.endEnergy f (cylinderMapDeriv I a f) a (volume.restrict (univ ×ˢ Icc 0 1)) := by
  have h₀ := ofReal_le_endEnergy_of_tendsto_step ha hf hpa hpf he0 hd hbot htop
    (c := fun n ↦ -(n : ℝ)) (k := 0) fun Φ hΦ r ↦ tendsto_const_nhds.congr'
      (((tendsto_atBot_add_const_left _ r (tendsto_neg_atTop_atBot.comp
        tendsto_natCast_atTop_atTop)).eventually hΦ.eventually_zero).mono fun _ hn ↦ hn.symm)
  have h₁ := ofReal_le_endEnergy_of_tendsto_step ha hf hpa hpf he0 hd hbot htop
    (c := fun n ↦ (n : ℝ)) (k := 1) fun Φ hΦ r ↦ tendsto_const_nhds.congr'
      (((tendsto_atTop_add_const_left _ r
        tendsto_natCast_atTop_atTop).eventually hΦ.eventually_one).mono fun _ hn ↦ hn.symm)
  rw [zero_mul, sub_zero] at h₀
  rw [one_mul] at h₁
  exact ⟨h₀, h₁⟩

/-- An upper bound for the end energy, from an upper bound for all the numbers
`B₂ - B₁ - ∫ Φ(a) f^*dα`. -/
private theorem endEnergy_le_of_forall_step (ha : ContDiff ℝ 1 a)
    (hf : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 f) (hpa : ∀ s, a (s, 1) = a (s, 0))
    (hpf : ∀ s, f (s, 1) = f (s, 0))
    (he0 : ∀ z ∈ univ ×ˢ Icc (0 : ℝ) 1, 0 ≤ α.endEnergyDensity f (cylinderMapDeriv I a f) z)
    (hd : IntegrableOn ((mextDerivₗ I 1 α).omegaEnergyDensity f (cylinderMapDeriv I a f))
      (univ ×ˢ Icc 0 1))
    (hbot : ∀ Φ, IsStep Φ → Tendsto (fun s ↦ ∫ t in 0..1, Φ (a (s, t)) *
      α.val (f (s, t)) ![Manifold.curveVelocity I (fun t ↦ f (s, t)) t]) atBot (𝓝 B₁))
    (htop : ∀ Φ, IsStep Φ → Tendsto (fun s ↦ ∫ t in 0..1, Φ (a (s, t)) *
      α.val (f (s, t)) ![Manifold.curveVelocity I (fun t ↦ f (s, t)) t]) atTop (𝓝 B₂))
    {B : ℝ} (hB : ∀ Φ, IsStep Φ → B₂ - B₁ - ∫ z in univ ×ˢ Icc (0 : ℝ) 1,
      Φ (a z) * (mextDerivₗ I 1 α).omegaEnergyDensity f (cylinderMapDeriv I a f) z ≤ B) :
    α.endEnergy f (cylinderMapDeriv I a f) a (volume.restrict (univ ×ˢ Icc 0 1)) ≤
      ENNReal.ofReal B := by
  rw [endEnergy_def]
  refine iSup₂_le fun φ hφ ↦ ?_
  obtain ⟨Φ, hΦ, rfl⟩ := exists_isStep_deriv_eq hφ
  rw [(setLIntegral_deriv_mul_endEnergyDensity_eq ha hf hpa hpf he0 hd hΦ
    (mem_endEnergyTestFunctions.1 hφ).2.1 (hbot Φ hΦ) (htop Φ hΦ)).2]
  exact ENNReal.ofReal_le_ofReal (hB Φ hΦ)

/-- When `f^*dα ≥ 0` on the strip, the end energy is `B₂ - B₁`. -/
private theorem endEnergy_eq_of_nonneg (ha : ContDiff ℝ 1 a)
    (hf : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 f) (hpa : ∀ s, a (s, 1) = a (s, 0))
    (hpf : ∀ s, f (s, 1) = f (s, 0))
    (he0 : ∀ z ∈ univ ×ˢ Icc (0 : ℝ) 1, 0 ≤ α.endEnergyDensity f (cylinderMapDeriv I a f) z)
    (hd0 : ∀ z ∈ univ ×ˢ Icc (0 : ℝ) 1,
      0 ≤ (mextDerivₗ I 1 α).omegaEnergyDensity f (cylinderMapDeriv I a f) z)
    (hd : IntegrableOn ((mextDerivₗ I 1 α).omegaEnergyDensity f (cylinderMapDeriv I a f))
      (univ ×ˢ Icc 0 1))
    (hbot : ∀ Φ, IsStep Φ → Tendsto (fun s ↦ ∫ t in 0..1, Φ (a (s, t)) *
      α.val (f (s, t)) ![Manifold.curveVelocity I (fun t ↦ f (s, t)) t]) atBot (𝓝 B₁))
    (htop : ∀ Φ, IsStep Φ → Tendsto (fun s ↦ ∫ t in 0..1, Φ (a (s, t)) *
      α.val (f (s, t)) ![Manifold.curveVelocity I (fun t ↦ f (s, t)) t]) atTop (𝓝 B₂)) :
    α.endEnergy f (cylinderMapDeriv I a f) a (volume.restrict (univ ×ˢ Icc 0 1)) =
      ENNReal.ofReal (B₂ - B₁) := by
  refine (endEnergy_le_of_forall_step ha hf hpa hpf he0 hd hbot htop fun Φ hΦ ↦ ?_).antisymm
    (ofReal_le_endEnergy ha hf hpa hpf he0 hd hbot htop).1.2
  exact sub_le_self _ (setIntegral_nonneg (MeasurableSet.univ.prod measurableSet_Icc) fun z hz ↦
    mul_nonneg (hΦ.mem_Icc _).1 (hd0 z hz))

end Bounds

/-- The weighted integrals over the loops at an end where `a → ∞`. -/
private theorem tendsto_weighted_atTop {l : Filter ℝ} {A : ℝ}
    (ha : Tendsto a (l ×ˢ 𝓟 (Icc 0 1)) atTop)
    (hA : Tendsto (fun s ↦ pathIntegral α.val (fun t ↦ f (s, t)) 0 1) l (𝓝 A)) (Φ : ℝ → ℝ)
    (hΦ : IsStep Φ) :
    Tendsto (fun s ↦ ∫ t in 0..1, Φ (a (s, t)) *
      α.val (f (s, t)) ![Manifold.curveVelocity I (fun t ↦ f (s, t)) t]) l (𝓝 A) :=
  tendsto_integral_comp_mul_of_tendsto_atTop (q := fun z ↦
    α.val (f z) ![Manifold.curveVelocity I (fun t ↦ f (z.1, t)) z.2]) hΦ ha
    (by simpa only [pathIntegral_def, Matrix.vec_single_eq_const] using hA)

/-- The weighted integrals over the loops at an end where `a → -∞`. -/
private theorem tendsto_weighted_atBot {l : Filter ℝ}
    (ha : Tendsto a (l ×ˢ 𝓟 (Icc 0 1)) atBot) (Φ : ℝ → ℝ) (hΦ : IsStep Φ) :
    Tendsto (fun s ↦ ∫ t in 0..1, Φ (a (s, t)) *
      α.val (f (s, t)) ![Manifold.curveVelocity I (fun t ↦ f (s, t)) t]) l (𝓝 0) :=
  tendsto_integral_comp_mul_of_tendsto_atBot (q := fun z ↦
    α.val (f z) ![Manifold.curveVelocity I (fun t ↦ f (z.1, t)) z.2]) hΦ ha

/-- **The end energy bounds the actions at the two ends.** Let `(a, f)` be a cylinder in `ℝ × M`
with a negative end, `a → -∞` as `s → -∞`, and a positive end, `a → ∞` as `s → ∞`, both uniformly
in `t`. Suppose that `da ∧ f^*α ≥ 0`, as for a holomorphic map, that `f^*dα` is integrable, and that
the actions of the loops `f(s, ·)` tend to `A₁` as `s → -∞` and to `A₂` as `s → ∞`. Then `A₁` and
`A₂` are nonnegative and at most the end energy of the cylinder. -/
theorem ofReal_max_le_endEnergy (ha : ContDiff ℝ 1 a)
    (hf : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 f) (hpa : ∀ s, a (s, 1) = a (s, 0))
    (hpf : ∀ s, f (s, 1) = f (s, 0))
    (he0 : ∀ z ∈ univ ×ˢ Icc (0 : ℝ) 1, 0 ≤ α.endEnergyDensity f (cylinderMapDeriv I a f) z)
    (hd : IntegrableOn ((mextDerivₗ I 1 α).omegaEnergyDensity f (cylinderMapDeriv I a f))
      (univ ×ˢ Icc 0 1))
    (habot : Tendsto a (atBot ×ˢ 𝓟 (Icc 0 1)) atBot)
    (hatop : Tendsto a (atTop ×ˢ 𝓟 (Icc 0 1)) atTop)
    (hA₁ : Tendsto (fun s ↦ pathIntegral α.val (fun t ↦ f (s, t)) 0 1) atBot (𝓝 A₁))
    (hA₂ : Tendsto (fun s ↦ pathIntegral α.val (fun t ↦ f (s, t)) 0 1) atTop (𝓝 A₂)) :
    0 ≤ min A₁ A₂ ∧ ENNReal.ofReal (max A₁ A₂) ≤
      α.endEnergy f (cylinderMapDeriv I a f) a (volume.restrict (univ ×ˢ Icc 0 1)) := by
  have h := ofReal_le_endEnergy ha hf hpa hpf he0 hd (tendsto_weighted_atBot habot)
    (tendsto_weighted_atTop hatop hA₂)
  rw [setIntegral_univ_prod_omegaEnergyDensity_mextDerivₗ hf hpf hd hA₁ hA₂, sub_zero,
    sub_sub_cancel] at h
  rw [ENNReal.ofReal_max]
  exact ⟨le_min h.2.1 h.1.1, max_le h.2.2 h.1.2⟩

/-- **The end energy is at most the action plus the ω-energy.** For a cylinder `(a, f)` with a
negative end as `s → -∞` and a positive end as `s → ∞`, with `da ∧ f^*α ≥ 0` and
`|f^*dα| ≤ C f^*ω` on the strip, the end energy is at most the smaller of
the limits `A₁` and `A₂` of the actions plus `C` times the ω-energy. -/
theorem endEnergy_le_ofReal_min_add (ha : ContDiff ℝ 1 a)
    (hf : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 f) (hpa : ∀ s, a (s, 1) = a (s, 0))
    (hpf : ∀ s, f (s, 1) = f (s, 0))
    (he0 : ∀ z ∈ univ ×ˢ Icc (0 : ℝ) 1, 0 ≤ α.endEnergyDensity f (cylinderMapDeriv I a f) z)
    {C : ℝ≥0} (hC : ∀ z ∈ univ ×ˢ Icc (0 : ℝ) 1,
      |(mextDerivₗ I 1 α).omegaEnergyDensity f (cylinderMapDeriv I a f) z| ≤
        C * ω.omegaEnergyDensity f (cylinderMapDeriv I a f) z)
    (habot : Tendsto a (atBot ×ˢ 𝓟 (Icc 0 1)) atBot)
    (hatop : Tendsto a (atTop ×ˢ 𝓟 (Icc 0 1)) atTop)
    (hA₁ : Tendsto (fun s ↦ pathIntegral α.val (fun t ↦ f (s, t)) 0 1) atBot (𝓝 A₁))
    (hA₂ : Tendsto (fun s ↦ pathIntegral α.val (fun t ↦ f (s, t)) 0 1) atTop (𝓝 A₂)) :
    α.endEnergy f (cylinderMapDeriv I a f) a (volume.restrict (univ ×ˢ Icc 0 1)) ≤
      ENNReal.ofReal (min A₁ A₂) +
        C * ω.omegaEnergy f (cylinderMapDeriv I a f) (volume.restrict (univ ×ˢ Icc 0 1)) := by
  have hS : MeasurableSet ((univ : Set ℝ) ×ˢ Icc (0 : ℝ) 1) :=
    MeasurableSet.univ.prod measurableSet_Icc
  set d := (mextDerivₗ I 1 α).omegaEnergyDensity f (cylinderMapDeriv I a f)
  by_cases hE : C * ω.omegaEnergy f (cylinderMapDeriv I a f) (volume.restrict (univ ×ˢ Icc 0 1)) = ∞
  · simp [hE]
  have hd : IntegrableOn d (univ ×ˢ Icc 0 1) :=
    integrableOn_omegaEnergyDensity_cylinderMapDeriv_of_abs_le hS (hf.of_le one_le_two) hC hE
  have hK := setIntegral_univ_prod_omegaEnergyDensity_mextDerivₗ hf hpf hd hA₁ hA₂
  have hmin := (ofReal_max_le_endEnergy ha hf hpa hpf he0 hd habot hatop hA₁ hA₂).1
  have habs : ENNReal.ofReal (∫ z in univ ×ˢ Icc (0 : ℝ) 1, |d z|) ≤
      C * ω.omegaEnergy f (cylinderMapDeriv I a f) (volume.restrict (univ ×ˢ Icc 0 1)) := by
    refine le_trans (le_of_eq ?_) (setLIntegral_eNorm_omegaEnergyDensity_le hS hC)
    exact ofReal_integral_norm_eq_lintegral_eNorm hd
  refine le_trans ?_ (add_le_add_right habs _)
  rw [← ENNReal.ofReal_add hmin (integral_nonneg fun _ ↦ abs_nonneg _)]
  refine endEnergy_le_of_forall_step ha hf hpa hpf he0 hd (tendsto_weighted_atBot habot)
    (tendsto_weighted_atTop hatop hA₂) fun Φ hΦ ↦ ?_
  have hi := integrableOn_comp_mul ha.continuous hd hΦ
  -- Compare `-Φ(a) d` and `(1 - Φ(a)) d` with `|d|`.
  have h₁ : -∫ z in univ ×ˢ Icc (0 : ℝ) 1, Φ (a z) * d z ≤
      ∫ z in univ ×ˢ Icc (0 : ℝ) 1, |d z| := by
    rw [← integral_neg]
    refine integral_mono hi.neg hd.abs fun z ↦ ?_
    nlinarith [neg_abs_le (d z), abs_nonneg (d z), (hΦ.mem_Icc (a z)).1, (hΦ.mem_Icc (a z)).2]
  have h₂ : (∫ z in univ ×ˢ Icc (0 : ℝ) 1, d z) - ∫ z in univ ×ˢ Icc (0 : ℝ) 1, Φ (a z) * d z ≤
      ∫ z in univ ×ˢ Icc (0 : ℝ) 1, |d z| := by
    rw [← integral_sub hd hi]
    refine integral_mono (hd.sub hi) hd.abs fun z ↦ ?_
    nlinarith [le_abs_self (d z), abs_nonneg (d z), (hΦ.mem_Icc (a z)).1, (hΦ.mem_Icc (a z)).2]
  rw [hK] at h₂
  rw [← min_add_add_right]
  exact le_min (by linarith) (by linarith)

/-- **The actions of a cylinder with a negative end are nonnegative.** For a cylinder `(a, f)` with
`a → -∞` as `s → -∞`, uniformly in `t`, and with `da ∧ f^*α ≥ 0` and `f^*dα ≥ 0` on the strip, the
actions of the loops `f(s, ·)` are nonnegative. Indeed, for a step function `Φ` with `Φ(a) = 1` on
the loop at `s`, the weighted Stokes formula writes the action there as the integral of a
nonnegative function. -/
theorem pathIntegral_nonneg_of_tendsto_atBot (ha : ContDiff ℝ 1 a)
    (hf : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 f) (hpa : ∀ s, a (s, 1) = a (s, 0))
    (hpf : ∀ s, f (s, 1) = f (s, 0))
    (he0 : ∀ z ∈ univ ×ˢ Icc (0 : ℝ) 1, 0 ≤ α.endEnergyDensity f (cylinderMapDeriv I a f) z)
    (hd0 : ∀ z ∈ univ ×ˢ Icc (0 : ℝ) 1,
      0 ≤ (mextDerivₗ I 1 α).omegaEnergyDensity f (cylinderMapDeriv I a f) z)
    (habot : Tendsto a (atBot ×ˢ 𝓟 (Icc 0 1)) atBot) (s : ℝ) :
    0 ≤ pathIntegral α.val (fun t ↦ f (s, t)) 0 1 := by
  obtain ⟨φ, hφ⟩ := endEnergyTestFunctions_nonempty
  obtain ⟨Φ, hΦ, rfl⟩ := exists_isStep_deriv_eq hφ
  obtain ⟨r, hr⟩ := eventually_atTop.1 hΦ.eventually_one
  -- Translate `Φ` so that it is `1` on the values of `a` on the loop at `s`.
  obtain ⟨m, hm⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).bddBelow_image
    (ha.continuous.comp (Continuous.prodMk_right s)).continuousOn
  have hΨ := hΦ.comp_add_const (r - m)
  have hone (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : Φ (a (s, t) + (r - m)) = 1 := by
    have hmt : m ≤ a (s, t) := hm (mem_image_of_mem _ ht)
    exact hr _ (by linarith)
  have hact : ∫ t in 0..1, Φ (a (s, t) + (r - m)) *
      α.val (f (s, t)) ![Manifold.curveVelocity I (fun t ↦ f (s, t)) t] =
        pathIntegral α.val (fun t ↦ f (s, t)) 0 1 := by
    rw [pathIntegral_def]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le zero_le_one] at ht
    simp only [hone t ht, one_mul, Matrix.vec_single_eq_const]
  refine le_of_tendsto (tendsto_weighted_atBot (α := α) (f := f) habot _ hΨ) ?_
  filter_upwards [eventually_le_atBot s] with s₀ hs₀
  rw [← hact, ← sub_nonneg,
    ← setIntegral_deriv_mul_endEnergyDensity_add α hΨ.contDiff ha hf hpa hpf hs₀]
  refine setIntegral_nonneg (measurableSet_Icc.prod measurableSet_Icc) fun z hz ↦ ?_
  have hz' : z ∈ univ ×ˢ Icc (0 : ℝ) 1 := ⟨mem_univ _, hz.2⟩
  rw [deriv_comp_add_const]
  exact add_nonneg (mul_nonneg ((mem_endEnergyTestFunctions.1 hφ).2.1 _) (he0 z hz'))
    (mul_nonneg (hΨ.mem_Icc _).1 (hd0 z hz'))

/-- **The end energy of a cylinder in a symplectization is the action at its positive end.** Let
`(a, f)` be a cylinder in `ℝ × M` with a negative end, `a → -∞` as `s → -∞`, and a positive end,
`a → ∞` as `s → ∞`, both uniformly in `t`, with `da ∧ f^*α ≥ 0` and `f^*dα ≥ 0` on the strip, as for
a holomorphic map into the symplectization of a contact form. If the actions of the loops `f(s, ·)`
tend to `A₂` as `s → ∞`, then the end energy is `A₂`. The actions are nonnegative and increase with
`s`, so they also converge as `s → -∞`, but their limit there does not enter. -/
theorem endEnergy_eq_ofReal_of_tendsto_atBot_atTop (ha : ContDiff ℝ 1 a)
    (hf : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 f) (hpa : ∀ s, a (s, 1) = a (s, 0))
    (hpf : ∀ s, f (s, 1) = f (s, 0))
    (he0 : ∀ z ∈ univ ×ˢ Icc (0 : ℝ) 1, 0 ≤ α.endEnergyDensity f (cylinderMapDeriv I a f) z)
    (hd0 : ∀ z ∈ univ ×ˢ Icc (0 : ℝ) 1,
      0 ≤ (mextDerivₗ I 1 α).omegaEnergyDensity f (cylinderMapDeriv I a f) z)
    (habot : Tendsto a (atBot ×ˢ 𝓟 (Icc 0 1)) atBot)
    (hatop : Tendsto a (atTop ×ˢ 𝓟 (Icc 0 1)) atTop)
    (hA₂ : Tendsto (fun s ↦ pathIntegral α.val (fun t ↦ f (s, t)) 0 1) atTop (𝓝 A₂)) :
    α.endEnergy f (cylinderMapDeriv I a f) a (volume.restrict (univ ×ˢ Icc 0 1)) =
      ENNReal.ofReal A₂ := by
  have hA₁ := tendsto_atBot_ciInf
    (monotone_pathIntegral_of_omegaEnergyDensity_nonneg hf hpf hd0)
    ⟨0, forall_mem_range.2 (pathIntegral_nonneg_of_tendsto_atBot ha hf hpa hpf he0 hd0 habot)⟩
  rw [endEnergy_eq_of_nonneg ha hf hpa hpf he0 hd0
    (integrableOn_omegaEnergyDensity_mextDerivₗ_of_nonneg hf hpf hd0 hA₁ hA₂)
    (tendsto_weighted_atBot habot) (tendsto_weighted_atTop hatop hA₂), sub_zero]

/-- **The energies of a cylinder with two positive ends.** Let `(a, f)` be a cylinder in `ℝ × M`
with `a → ∞` as `s → ±∞`, uniformly in `t`, and with `da ∧ f^*α ≥ 0` and `f^*dα ≥ 0` on the strip.
If the actions of the loops `f(s, ·)` tend to `A₁` as `s → -∞` and to `A₂` as `s → ∞`, then the end
energy is `A₂ - A₁`. As the loops `f(s, ·)` run against the boundary orientation at the end
`s → -∞`, this is the sum of the actions `-A₁` and `A₂` of the two ends. By
`TauCeti.SmoothForm.omegaEnergy_mextDerivₗ_eq_ofReal_sub` it is also the ω-energy for `ω = dα`. -/
theorem endEnergy_eq_ofReal_sub_of_tendsto_atTop (ha : ContDiff ℝ 1 a)
    (hf : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 f) (hpa : ∀ s, a (s, 1) = a (s, 0))
    (hpf : ∀ s, f (s, 1) = f (s, 0))
    (he0 : ∀ z ∈ univ ×ˢ Icc (0 : ℝ) 1, 0 ≤ α.endEnergyDensity f (cylinderMapDeriv I a f) z)
    (hd0 : ∀ z ∈ univ ×ˢ Icc (0 : ℝ) 1,
      0 ≤ (mextDerivₗ I 1 α).omegaEnergyDensity f (cylinderMapDeriv I a f) z)
    (habot : Tendsto a (atBot ×ˢ 𝓟 (Icc 0 1)) atTop)
    (hatop : Tendsto a (atTop ×ˢ 𝓟 (Icc 0 1)) atTop)
    (hA₁ : Tendsto (fun s ↦ pathIntegral α.val (fun t ↦ f (s, t)) 0 1) atBot (𝓝 A₁))
    (hA₂ : Tendsto (fun s ↦ pathIntegral α.val (fun t ↦ f (s, t)) 0 1) atTop (𝓝 A₂)) :
    α.endEnergy f (cylinderMapDeriv I a f) a (volume.restrict (univ ×ˢ Icc 0 1)) =
      ENNReal.ofReal (A₂ - A₁) :=
  endEnergy_eq_of_nonneg ha hf hpa hpf he0 hd0
    (integrableOn_omegaEnergyDensity_mextDerivₗ_of_nonneg hf hpf hd0 hA₁ hA₂)
    (tendsto_weighted_atTop habot hA₁) (tendsto_weighted_atTop hatop hA₂)

/-- **The end energy of a plane is its action.** Let `(a, f)` be a map into `ℝ × M` with a positive
end, `a → ∞` as `s → ∞` uniformly in `t`, for which the integrals of `|α(∂_t f)|` over the loops
`f(s, ·)` tend to zero as `s → -∞`. This is the situation of a plane `ℂ → ℝ × M` in the coordinates
`exp (2π (s + i t))`, whose loops shrink to the image of the origin. If `da ∧ f^*α ≥ 0` and
`f^*dα ≥ 0` on the strip and the actions of the loops `f(s, ·)` tend to `A₂` as `s → ∞`, then the
end energy is `A₂`. By `TauCeti.SmoothForm.omegaEnergy_mextDerivₗ_eq_ofReal_sub` with `A₁ = 0`
(`TauCeti.tendsto_pathIntegral_zero_of_tendsto_norm`) this is also the ω-energy for
`ω = dα`. -/
theorem endEnergy_eq_ofReal_of_tendsto_abs (ha : ContDiff ℝ 1 a)
    (hf : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 f) (hpa : ∀ s, a (s, 1) = a (s, 0))
    (hpf : ∀ s, f (s, 1) = f (s, 0))
    (he0 : ∀ z ∈ univ ×ˢ Icc (0 : ℝ) 1, 0 ≤ α.endEnergyDensity f (cylinderMapDeriv I a f) z)
    (hd0 : ∀ z ∈ univ ×ˢ Icc (0 : ℝ) 1,
      0 ≤ (mextDerivₗ I 1 α).omegaEnergyDensity f (cylinderMapDeriv I a f) z)
    (hbot : Tendsto (fun s ↦ ∫ t in 0..1,
      |α.val (f (s, t)) ![Manifold.curveVelocity I (fun t ↦ f (s, t)) t]|) atBot (𝓝 0))
    (hatop : Tendsto a (atTop ×ˢ 𝓟 (Icc 0 1)) atTop)
    (hA₂ : Tendsto (fun s ↦ pathIntegral α.val (fun t ↦ f (s, t)) 0 1) atTop (𝓝 A₂)) :
    α.endEnergy f (cylinderMapDeriv I a f) a (volume.restrict (univ ×ˢ Icc 0 1)) =
      ENNReal.ofReal A₂ := by
  have hq : Continuous fun z : ℝ × ℝ ↦
      α.val (f z) ![Manifold.curveVelocity I (fun t ↦ f (z.1, t)) z.2] := by
    refine ((α.isSmoothForm.of_le (by simp)).contDiff_apply_mfderiv (m := 0)
      (hf.of_le (by norm_num)) (0, 1)).continuous.congr fun z ↦ ?_
    rw [Manifold.curveVelocity_eq_mfderiv_snd (f := fun s t ↦ f (s, t))
      ((hf (z.1, z.2)).mdifferentiableAt two_ne_zero)]
  rw [endEnergy_eq_of_nonneg ha hf hpa hpf he0 hd0
    (integrableOn_omegaEnergyDensity_mextDerivₗ_of_nonneg hf hpf hd0
      (tendsto_pathIntegral_zero_of_tendsto_norm
        (by simpa only [Matrix.vec_single_eq_const, ← Real.norm_eq_abs] using hbot)) hA₂)
    (fun Φ hΦ ↦ tendsto_integral_comp_mul_of_tendsto_abs (q := fun z ↦
      α.val (f z) ![Manifold.curveVelocity I (fun t ↦ f (z.1, t)) z.2]) hΦ hq hbot)
    (tendsto_weighted_atTop hatop hA₂), sub_zero]

end Cylinder

/-! ### The Levi-flat case -/

/-- **The end energy in the Levi-flat case.** If `α` is closed and `(a, f)` is a cylinder in `ℝ × M`
with `da ∧ f^*α ≥ 0`, with a negative end as `s → -∞` and a positive end as `s → ∞`, then its end
energy is the action of any of the loops `f(s, ·)`. No bound on the ω-energy enters. -/
theorem endEnergy_eq_of_isClosed (hα : α.IsClosed) (ha : ContDiff ℝ 1 a)
    (hf : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 f) (hpa : ∀ s, a (s, 1) = a (s, 0))
    (hpf : ∀ s, f (s, 1) = f (s, 0))
    (he0 : ∀ z ∈ univ ×ˢ Icc (0 : ℝ) 1, 0 ≤ α.endEnergyDensity f (cylinderMapDeriv I a f) z)
    (habot : Tendsto a (atBot ×ˢ 𝓟 (Icc 0 1)) atBot)
    (hatop : Tendsto a (atTop ×ˢ 𝓟 (Icc 0 1)) atTop) (s : ℝ) :
    α.endEnergy f (cylinderMapDeriv I a f) a (volume.restrict (univ ×ˢ Icc 0 1)) =
      ENNReal.ofReal (pathIntegral α.val (fun t ↦ f (s, t)) 0 1) := by
  have hA (l : Filter ℝ) : Tendsto (fun s ↦ pathIntegral α.val (fun t ↦ f (s, t)) 0 1) l
      (𝓝 (pathIntegral α.val (fun t ↦ f (s, t)) 0 1)) :=
    tendsto_const_nhds.congr fun s' ↦ pathIntegral_eq_of_mextDeriv_eq_zero
      (α.isSmoothForm.of_le (by simp)) ((isClosed_def α).1 hα) hf hpf s s'
  refine endEnergy_eq_ofReal_of_tendsto_atBot_atTop ha hf hpa hpf he0
    (fun z _ ↦ (omegaEnergyDensity_mextDerivₗ_eq_zero_of_isClosed hα z).ge) habot hatop (hA _)

/-! ### Cylinders asymptotic to orbits of the characteristic vector field -/

section Asymptotic

/-- The actions of the loops `f(s, ·)`, converging in `C¹` to `t ↦ γ (T t)`, tend to `T`: the case
of `TauCeti.IsSmoothForm.tendsto_pathIntegral_of_isMIntegralCurve` used here. -/
private theorem tendsto_pathIntegral_loop (hf : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 f) {γ : ℝ → M}
    {R : (x : M) → TangentSpace I x} (hγ : IsMIntegralCurve γ R)
    (hR : ∀ t, α.val (γ t) ![R (γ t)] = 1) {T : ℝ} {l : Filter ℝ} [l.IsCountablyGenerated]
    (hlim : ∀ t ∈ Icc (0 : ℝ) 1, Tendsto (fun z : ℝ × ℝ ↦
      (⟨f z, Manifold.curveVelocity I (fun τ ↦ f (z.1, τ)) z.2⟩ : TangentBundle I M))
      (l ×ˢ 𝓝[Icc 0 1] t)
      (𝓝 ⟨γ (T * t), Manifold.curveVelocity I (fun τ ↦ γ (T * τ)) t⟩)) :
    Tendsto (fun s ↦ pathIntegral α.val (fun t ↦ f (s, t)) 0 1) l (𝓝 T) := by
  rw [← uIcc_of_le zero_le_one] at hlim
  simpa only [sub_zero, mul_one] using
    (α.isSmoothForm.of_le (by simp)).tendsto_pathIntegral_of_isMIntegralCurve hγ hR
      (c := fun s t ↦ f (s, t)) (Eventually.of_forall fun s ↦ (hf.of_le one_le_two).comp
        (contMDiff_iff_contDiff.2 (contDiff_const.prodMk contDiff_id))) hlim

/-- **The end energy bounds the periods of the asymptotic orbits.** Let `(a, f)` be a cylinder in
`ℝ × M` with `da ∧ f^*α ≥ 0` and `f^*dα` integrable over the strip. Suppose that, uniformly in `t`,
`a → -∞` as `s → -∞` and `a → ∞` as `s → ∞`, and that the loops `f(s, ·)` converge in `C¹` to
`t ↦ γ₁ (T₁ t)` as `s → -∞` and to `t ↦ γ₂ (T₂ t)` as `s → ∞`, for integral curves `γ₁` and `γ₂`
of vector fields `R₁` and `R₂` with `α(R₁) = 1` along `γ₁` and `α(R₂) = 1` along `γ₂`, such as the
characteristic vector field of a stable Hamiltonian structure. Then `T₁` and `T₂` are nonnegative
and at most the end energy. -/
theorem ofReal_max_le_endEnergy_of_asymptotic
    (ha : ContDiff ℝ 1 a) (hf : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 f) (hpa : ∀ s, a (s, 1) = a (s, 0))
    (hpf : ∀ s, f (s, 1) = f (s, 0))
    (he0 : ∀ z ∈ univ ×ˢ Icc (0 : ℝ) 1, 0 ≤ α.endEnergyDensity f (cylinderMapDeriv I a f) z)
    (hd : IntegrableOn ((mextDerivₗ I 1 α).omegaEnergyDensity f (cylinderMapDeriv I a f))
      (univ ×ˢ Icc 0 1))
    (habot : Tendsto a (atBot ×ˢ 𝓟 (Icc 0 1)) atBot)
    (hatop : Tendsto a (atTop ×ˢ 𝓟 (Icc 0 1)) atTop) {γ₁ γ₂ : ℝ → M} {T₁ T₂ : ℝ}
    {R₁ R₂ : (x : M) → TangentSpace I x}
    (hγ₁ : IsMIntegralCurve γ₁ R₁) (hR₁ : ∀ t, α.val (γ₁ t) ![R₁ (γ₁ t)] = 1)
    (hγ₂ : IsMIntegralCurve γ₂ R₂) (hR₂ : ∀ t, α.val (γ₂ t) ![R₂ (γ₂ t)] = 1)
    (hlim₁ : ∀ t ∈ Icc (0 : ℝ) 1, Tendsto (fun z : ℝ × ℝ ↦
      (⟨f z, Manifold.curveVelocity I (fun τ ↦ f (z.1, τ)) z.2⟩ : TangentBundle I M))
      (atBot ×ˢ 𝓝[Icc 0 1] t)
      (𝓝 ⟨γ₁ (T₁ * t), Manifold.curveVelocity I (fun τ ↦ γ₁ (T₁ * τ)) t⟩))
    (hlim₂ : ∀ t ∈ Icc (0 : ℝ) 1, Tendsto (fun z : ℝ × ℝ ↦
      (⟨f z, Manifold.curveVelocity I (fun τ ↦ f (z.1, τ)) z.2⟩ : TangentBundle I M))
      (atTop ×ˢ 𝓝[Icc 0 1] t)
      (𝓝 ⟨γ₂ (T₂ * t), Manifold.curveVelocity I (fun τ ↦ γ₂ (T₂ * τ)) t⟩)) :
    0 ≤ min T₁ T₂ ∧ ENNReal.ofReal (max T₁ T₂) ≤
      α.endEnergy f (cylinderMapDeriv I a f) a (volume.restrict (univ ×ˢ Icc 0 1)) :=
  ofReal_max_le_endEnergy ha hf hpa hpf he0 hd habot hatop
    (tendsto_pathIntegral_loop hf hγ₁ hR₁ hlim₁)
    (tendsto_pathIntegral_loop hf hγ₂ hR₂ hlim₂)

variable [FiniteDimensional ℝ E] in
/-- **The energies of a holomorphic cylinder in a symplectization.** Let `α` be a contact form and
`(a, f)` a cylinder in `ℝ × M`, holomorphic for cylindrical complex structures `J z` on the tangent
spaces `ℝ × T_{f z} M`. Suppose that, uniformly in `t`, `a → -∞` as `s → -∞` and `a → ∞` as `s → ∞`,
and that the loops `f(s, ·)` converge in `C¹` to `t ↦ γ₁ (T₁ t)` as `s → -∞` and to `t ↦ γ₂ (T₂ t)`
as `s → ∞`, for integral curves `γ₁` and `γ₂` of the Reeb vector field. Then `0 ≤ T₁ ≤ T₂`, the
ω-energy for `ω = dα` is `T₂ - T₁`, and the end energy is `T₂`. -/
theorem IsContactForm.energies_eq_of_asymptotic (hα : α.IsContactForm)
    (ha : ContDiff ℝ 1 a) (hf : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 f) (hpa : ∀ s, a (s, 1) = a (s, 0))
    (hpf : ∀ s, f (s, 1) = f (s, 0)) {J : ∀ z, AlmostComplexStructure (ℝ × TangentSpace I (f z))}
    (hJ : ∀ z ∈ univ ×ˢ Icc (0 : ℝ) 1, Module.Dual.IsCylindricalComplexStructure
      (degreeOneEquiv α (f z) : TangentSpace I (f z) →ₗ[ℝ] ℝ)
      ((mextDerivₗ I 1 α).bilinFormAt (f z)) (J z))
    (hhol : ∀ z ∈ univ ×ˢ Icc (0 : ℝ) 1, cylinderMapDeriv I a f z stdComplexLineImag =
      J z (cylinderMapDeriv I a f z stdComplexLineReal))
    (habot : Tendsto a (atBot ×ˢ 𝓟 (Icc 0 1)) atBot)
    (hatop : Tendsto a (atTop ×ˢ 𝓟 (Icc 0 1)) atTop) {γ₁ γ₂ : ℝ → M} {T₁ T₂ : ℝ}
    (hγ₁ : IsMIntegralCurve γ₁ α.reebVectorField) (hγ₂ : IsMIntegralCurve γ₂ α.reebVectorField)
    (hlim₁ : ∀ t ∈ Icc (0 : ℝ) 1, Tendsto (fun z : ℝ × ℝ ↦
      (⟨f z, Manifold.curveVelocity I (fun τ ↦ f (z.1, τ)) z.2⟩ : TangentBundle I M))
      (atBot ×ˢ 𝓝[Icc 0 1] t)
      (𝓝 ⟨γ₁ (T₁ * t), Manifold.curveVelocity I (fun τ ↦ γ₁ (T₁ * τ)) t⟩))
    (hlim₂ : ∀ t ∈ Icc (0 : ℝ) 1, Tendsto (fun z : ℝ × ℝ ↦
      (⟨f z, Manifold.curveVelocity I (fun τ ↦ f (z.1, τ)) z.2⟩ : TangentBundle I M))
      (atTop ×ˢ 𝓝[Icc 0 1] t)
      (𝓝 ⟨γ₂ (T₂ * t), Manifold.curveVelocity I (fun τ ↦ γ₂ (T₂ * τ)) t⟩)) :
    0 ≤ T₁ ∧ T₁ ≤ T₂ ∧
      (mextDerivₗ I 1 α).omegaEnergy f (cylinderMapDeriv I a f)
        (volume.restrict (univ ×ˢ Icc 0 1)) = ENNReal.ofReal (T₂ - T₁) ∧
      α.endEnergy f (cylinderMapDeriv I a f) a (volume.restrict (univ ×ˢ Icc 0 1)) =
        ENNReal.ofReal T₂ := by
  have h := hα.isStableHamiltonian
  rw [← characteristicVectorField_mextDerivₗ] at hγ₁ hγ₂
  have hR (x : M) := apply_characteristicVectorField (h.isContact x)
  have hT₁ := tendsto_pathIntegral_loop hf hγ₁ (fun _ ↦ hR _)
    hlim₁
  have hT₂ := tendsto_pathIntegral_loop hf hγ₂ (fun _ ↦ hR _)
    hlim₂
  have he0 (z : ℝ × ℝ) (hz : z ∈ univ ×ˢ Icc (0 : ℝ) 1) :=
    endEnergyDensity_nonneg (h.isContact _) (hJ z hz) (hhol z hz)
  have hd0 (z : ℝ × ℝ) (hz : z ∈ univ ×ˢ Icc (0 : ℝ) 1) :=
    omegaEnergyDensity_nonneg (h.isContact _) (hJ z hz) (hhol z hz)
  have hmono := monotone_pathIntegral_of_omegaEnergyDensity_nonneg hf hpf hd0
  exact ⟨(le_min_iff.1 (ofReal_max_le_endEnergy ha hf hpa hpf he0
      (integrableOn_omegaEnergyDensity_mextDerivₗ_of_nonneg hf hpf hd0 hT₁ hT₂)
      habot hatop hT₁ hT₂).1).1,
    (hmono.le_of_tendsto hT₁ 0).trans (hmono.ge_of_tendsto hT₂ 0),
    omegaEnergy_mextDerivₗ_eq_ofReal_sub hf hpf hd0 hT₁ hT₂,
    endEnergy_eq_ofReal_of_tendsto_atBot_atTop ha hf hpa hpf he0 hd0 habot hatop hT₂⟩

end Asymptotic

end SmoothForm

end TauCeti
