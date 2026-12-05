/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Incompressible.StrongSolution
public import TauCeti.Analysis.PDE.Incompressible.WeakSolution
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import TauCeti.Analysis.ODE.Gronwall.Integrable
import TauCeti.Analysis.PDE.Incompressible.Convective.ProdiSerrin
import TauCeti.Analysis.Sobolev.WeakDeriv.Bilinear.Pairing
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval
import TauCeti.MeasureTheory.Function.Holder
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.MeasureTheory.Measure.OpenPos

/-!
# Weak–strong uniqueness for the Navier–Stokes equations

Let `E` have dimension `d ∈ {2, 3, 4}`, let `d < r ≤ ∞` and `2 / q + d / r = 1`, so that
`L^q(a, b; Lʳ)` is a Prodi–Serrin class. Let `u` be a Leray–Hopf solution of the Navier–Stokes
equations with viscosity `ν > 0`, force `f ∈ L¹(a, b; L²)` and initial value `u₀`, and let `v` be a
weak solution with the same force and initial value `v₀` that lies in the Prodi–Serrin class. Then

`‖u(t) - v(t)‖₂² ≤ ‖u₀ - v₀‖₂² exp (C ν^{1 - q} ∫ₐᵗ ‖v‖_r^q)`

for almost every `t ∈ (a, b)`, with a constant `C` that depends only on `d`, `r` and `q`
(`TauCeti.exists_ae_norm_sub_sq_le_mul_exp_of_memLp`). In particular a Leray–Hopf solution with the
same data as a weak solution in the Prodi–Serrin class agrees with it
(`TauCeti.IsLerayHopfSolution.ae_eq_of_memLp`): weak–strong uniqueness. It suffices that the weak
solution lies in `L^q(a, b'; Lʳ)` for every `b' < b`
(`TauCeti.IsLerayHopfSolution.ae_eq_of_forall_lt_memLp`). A strong solution in dimension three lies
in the class `(q, r) = (4, 6)`, so it is the only Leray–Hopf solution with its data
(`TauCeti.IsNavierStokesStrongSolution.ae_eq_of_isLerayHopfSolution`).

## Proof

Write `z = u - v`. The weak solution `v` satisfies the energy equality
(`TauCeti.IsNavierStokesWeakSolution.norm_sq_add_two_mul_integral_eq_of_memLp`) and `u` the energy
inequality, and `‖z‖² = ‖u‖² - ‖v‖² - 2 ⟪z, v⟫`. The cross term `⟪z, v⟫` is where the classes of `u`
and `v` meet: the time derivative of `z` is `-ν A z + B(v, v) - B(u, u)`, and the convective term
`B(u, u)` of the Leray–Hopf solution lies only in `L^{4/d}((H¹_σ)*)`. Paired with `v`, however, it
is controlled through the `Lʳ` norm of `v`,

`|B(u, u) v| = |b(u, v, u)| ≤ C ‖v‖_r ‖u‖₂^{1 - d/r} ‖∇u‖₂^{1 + d/r}`,

and the right side is integrable in time by Hölder's inequality, since `‖∇u‖₂^{1 + d/r}` lies in
`L^{2/(1 + d/r)}` and `‖v‖_r` in its dual exponent `L^q`. The weak product rule in the Gelfand
triple with a rough derivative (`TauCeti.HasWeakLineDerivOn.inner_of_gelfandDual_of_le_mul`),
applied with the subspace of pairs `(φ, ψ) ∈ H¹_σ × Lʳ` that are the same field, gives the
derivative of `⟪z, v⟫`; its initial value comes from the strong attainment of the initial values
(`TauCeti.IsLerayHopfSolution.tendsto_norm_sub`). After the forces and the symmetric terms cancel,

`‖z(t)‖² ≤ ‖u₀ - v₀‖² + ∫ₐᵗ (-2ν ‖∇z‖² - 2 b(z, v, z))`,

and the absorbed Prodi–Serrin bound
(`TauCeti.exists_norm_convectiveForm_apply_le_add_of_isSolenoidalOn`)
`|b(z, v, z)| ≤ ν ‖∇z‖² + C ν^{1-q} ‖v‖_r^q ‖z‖²` and Grönwall's inequality
(`TauCeti.le_mul_exp_integral_of_le_add_integral_mul`) finish the proof.

## References

* G. Prodi, *Un teorema di unicità per le equazioni di Navier–Stokes*, Ann. Mat. Pura Appl. 48
  (1959), 173–182.
* J. Serrin, *The initial value problem for the Navier–Stokes equations*, in Nonlinear Problems,
  University of Wisconsin Press, 1963, 69–98.
* G. P. Galdi, *An introduction to the Navier–Stokes initial-boundary value problem*, in
  Fundamental Directions in Mathematical Fluid Mechanics, Birkhäuser, 2000, 1–70: Theorem 4.2(i).
* J. Bedrossian, V. Vicol, *The Mathematical Analysis of the Incompressible Euler and
  Navier–Stokes Equations: An Introduction*, Graduate Studies in Mathematics 225, American
  Mathematical Society, 2022: Theorem 4.8.
-/

public section

noncomputable section

namespace TauCeti

open MeasureTheory Module Set Filter Topology TopologicalSpace ContinuousLinearMap SolenoidalW1p
open scoped ENNReal NNReal InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-! ### Fields in `H¹_σ` that also lie in `Lʳ` -/

section SameField

variable (E) in
/-- The pairs of a field in `H¹_σ(E)` and a class in `Lʳ(E; E)` that are the same field. -/
private def sameField (r : ℝ≥0∞) :
    Submodule ℝ (SolenoidalW1p E 2 (volume : Measure E) × Lp E r (volume : Measure E)) where
  carrier := {z | ⇑(toLpL E 2 volume z.1 : Lp E 2 (volume : Measure E)) =ᵐ[volume] ⇑z.2}
  add_mem' {z z'} hz hz' := by
    simp only [Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add, map_add,
      Submodule.coe_add] at hz hz' ⊢
    filter_upwards [Lp.coeFn_add (toLpL E 2 volume z.1 : Lp E 2 (volume : Measure E))
      (toLpL E 2 volume z'.1 : Lp E 2 (volume : Measure E)), Lp.coeFn_add z.2 z'.2, hz, hz']
      with x h₁ h₂ h₃ h₄
    rw [h₁, h₂, Pi.add_apply, Pi.add_apply, h₃, h₄]
  zero_mem' := by
    simp only [Set.mem_ofPred_eq, Prod.fst_zero, Prod.snd_zero, map_zero, Submodule.coe_zero]
    filter_upwards [Lp.coeFn_zero E 2 (volume : Measure E), Lp.coeFn_zero E r (volume : Measure E)]
      with x h₁ h₂
    rw [h₁, h₂]
  smul_mem' c z hz := by
    simp only [Set.mem_ofPred_eq, Prod.smul_fst, Prod.smul_snd, map_smul,
      Submodule.coe_smul] at hz ⊢
    filter_upwards [Lp.coeFn_smul c (toLpL E 2 volume z.1 : Lp E 2 (volume : Measure E)),
      Lp.coeFn_smul c z.2, hz] with x h₁ h₂ h₃
    rw [h₁, h₂, Pi.smul_apply, Pi.smul_apply, h₃]

end SameField

/-! ### The convective term against a field in `Lʳ` -/

section Bounds

/-- The Prodi–Serrin exponents: if `d < r` and `2 / q + d / r = 1`, then `0 ≤ d / r < 1` and
`2 ≤ q`. -/
private theorem prodiSerrin_exponents {d : ℕ} {r : ℝ≥0∞} {q : ℝ≥0} (hd : 2 ≤ d)
    (hr : (d : ℝ≥0∞) < r) (hqr : 2 / (q : ℝ) + d / r.toReal = 1) :
    0 ≤ (d : ℝ) / r.toReal ∧ (d : ℝ) / r.toReal < 1 ∧ (2 : ℝ) ≤ q := by
  have hθ1 : (d : ℝ) / r.toReal < 1 := by
    rcases eq_or_ne r ∞ with rfl | hr'
    · simp
    · have hd0 : (0 : ℝ) < d := by exact_mod_cast zero_lt_two.trans_le hd
      refine (div_lt_one (hd0.trans ?_)).2 ?_ <;>
        simpa using (ENNReal.toReal_lt_toReal (ENNReal.natCast_ne_top _) hr').2 hr
  have hq : (q : ℝ) ≠ 0 := by
    rintro h
    rw [h, div_zero, zero_add] at hqr
    exact hθ1.ne hqr
  have hq0 : 0 < (q : ℝ) := lt_of_le_of_ne q.coe_nonneg (Ne.symm hq)
  have hθ0 : 0 ≤ (d : ℝ) / r.toReal := by positivity
  exact ⟨hθ0, hθ1, (div_le_one hq0).1 (by linarith)⟩

variable {r : ℝ≥0∞} [Fact (1 ≤ r)] {q : ℝ≥0}

omit [Fact (1 ≤ r)] in
/-- `B(u, u) φ` is controlled by the `Lʳ` norm of `φ`: with `θ = d / r`,
`|B(u, u) φ| = |b(u, φ, u)| ≤ K ‖u‖₂^{1 - θ} ‖∇u‖₂^{1 + θ} ‖φ‖_r`. -/
private theorem exists_norm_convectiveFormL_apply_le (hd : finrank ℝ E ∈ Icc 2 4)
    (hr : (finrank ℝ E : ℝ≥0∞) < r) :
    ∃ K : ℝ, ∀ (u φ : SolenoidalW1p E 2 (volume : Measure E)) (ψ : Lp E r (volume : Measure E)),
      ⇑(toLpL E 2 volume φ : Lp E 2 (volume : Measure E)) =ᵐ[volume] ⇑ψ →
      ‖convectiveFormL hd u u φ‖ ≤ K * ‖toLpL E 2 volume u‖ ^ (1 - finrank ℝ E / r.toReal) *
        ‖weakFDerivL E 2 volume u‖ ^ (1 + finrank ℝ E / r.toReal) * ‖ψ‖ := by
  obtain ⟨K, hK⟩ := exists_norm_convectiveForm_apply_le_of_isSolenoidalOn hd hr.le
    ((Nat.ofNat_le_cast.2 hd.1).trans_lt hr)
  refine ⟨K, fun u φ ψ hφ ↦ ?_⟩
  have hφr : MemLp (⇑(WeakDerivStep.prev _ (subtypeₗᵢ E 2 volume φ))) r := by
    rw [coeFn_prev_subtypeₗᵢ]
    exact (Lp.memLp ψ).ae_eq hφ.symm
  have h := hK u.isSolenoidalOn hφr
  rw [coeFn_prev_subtypeₗᵢ, eLpNorm_congr_ae hφ, ← Lp.norm_def, norm_prev_subtypeₗᵢ,
    norm_weakFDeriv_subtypeₗᵢ] at h
  rw [convectiveFormL_apply_apply_eq_neg, norm_neg, convectiveFormL_apply_apply,
    ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap]
  exact h.trans_eq (by ring)

/-- The absorbed Prodi–Serrin bound on `H¹_σ`: for `z, v ∈ H¹_σ(E)` with `v ∈ Lʳ` and every
`ν > 0`, `|b(z, v, z)| ≤ ν ‖∇z‖² + C ν^{1-q} ‖v‖_r^q ‖z‖₂²`, with `‖∇z‖²` the gradient form. -/
private theorem exists_norm_convectiveFormL_apply_le_add (hd : finrank ℝ E ∈ Icc 2 4)
    (hr : (finrank ℝ E : ℝ≥0∞) < r) (hqr : 2 / (q : ℝ) + finrank ℝ E / r.toReal = 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {ν : ℝ}, 0 < ν → ∀ (z v : SolenoidalW1p E 2 (volume : Measure E))
      (W : Lp E r (volume : Measure E)),
      ⇑(toLpL E 2 volume v : Lp E 2 (volume : Measure E)) =ᵐ[volume] ⇑W →
      ‖convectiveFormL hd z v z‖ ≤ ν * gradientForm volume z z +
        C * ν ^ (1 - (q : ℝ)) * ‖W‖ ^ (q : ℝ) * ‖toLpL E 2 volume z‖ ^ 2 := by
  obtain ⟨C, hC⟩ := exists_norm_convectiveForm_apply_le_add_of_isSolenoidalOn hd hr hqr
  refine ⟨max C 0, le_max_right _ _, fun {ν} hν z v W hvW ↦ ?_⟩
  have hvr : MemLp (⇑(WeakDerivStep.prev _ (subtypeₗᵢ E 2 volume v))) r := by
    rw [coeFn_prev_subtypeₗᵢ]
    exact (Lp.memLp W).ae_eq hvW.symm
  have h := hC hν z.isSolenoidalOn hvr
  rw [coeFn_prev_subtypeₗᵢ, eLpNorm_congr_ae hvW, ← Lp.norm_def, norm_prev_subtypeₗᵢ,
    norm_weakFDeriv_subtypeₗᵢ] at h
  rw [convectiveFormL_apply_apply, ContinuousLinearMap.comp_apply,
    LinearIsometry.coe_toContinuousLinearMap]
  refine h.trans (add_le_add (mul_le_mul_of_nonneg_left
    (norm_weakFDerivL_sq_le_gradientForm (μ := volume) z) hν.le) ?_)
  gcongr
  exact le_max_left _ _

/-- With `θ = d / r`, the function `K ‖u‖₂^{1 - θ} ‖∇u‖₂^{1 + θ}` of time lies in
`L^{2 / (1 + θ)}` for `u` in the energy class. -/
private theorem memLp_mul_rpow_mul_rpow {μ : Measure ℝ}
    {u : ℝ → SolenoidalW1p E 2 (volume : Measure E)} (hu : MemLp u 2 μ)
    (hu2 : MemLp (fun t ↦ (toLpL E 2 volume (u t) : Lp E 2 (volume : Measure E))) ∞ μ) (K : ℝ)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    MemLp (fun t ↦ K * ‖toLpL E 2 volume (u t)‖ ^ (1 - θ) *
      ‖weakFDerivL E 2 volume (u t)‖ ^ (1 + θ)) (2 / ENNReal.ofReal (1 + θ)) μ := by
  have hg := ((weakFDerivL E 2 (volume : Measure E)).comp_memLp' hu).norm_rpow_div
    (ENNReal.ofReal (1 + θ))
  rw [ENNReal.toReal_ofReal (by linarith)] at hg
  refine hg.of_le_mul (c := |K| * lpNorm (fun t ↦ (toLpL E 2 volume (u t) :
      Lp E 2 (volume : Measure E))) ∞ μ ^ (1 - θ)) ?_ ?_
  · exact ((continuous_const.mul ((toLpL E 2 (volume : Measure E)).continuous.norm.rpow_const
      fun _ ↦ .inr (by linarith))).mul
      ((weakFDerivL E 2 (volume : Measure E)).continuous.norm.rpow_const
      fun _ ↦ .inr (by linarith))).comp_aestronglyMeasurable hu.aestronglyMeasurable
  · filter_upwards [ae_le_lpNorm_exponent_top hu2] with t hM
    rw [Submodule.norm_coe] at hM
    simp only [Function.comp_apply, norm_mul, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (norm_nonneg _) hM (by linarith)) (abs_nonneg K)) (by positivity)

/-- For `q ≠ 0` and `0 ≤ θ` with `2 / q + θ = 1`, the exponents `2 / (1 + θ)` and `q` are Hölder
conjugate: `(1 + θ) / 2 + 1 / q = 1`. -/
private theorem holderTriple_two_div_one_add {θ : ℝ} (hq : q ≠ 0) (hθ : 0 ≤ θ)
    (h : 2 / (q : ℝ) + θ = 1) : ENNReal.HolderTriple (2 / ENNReal.ofReal (1 + θ)) q 1 := by
  have h' : (1 + θ) / 2 + (q : ℝ)⁻¹ = 1 := by linear_combination h / 2
  constructor
  rw [ENNReal.inv_div (.inr ENNReal.ofNat_ne_top) (.inr two_ne_zero), inv_one,
    ← ENNReal.toReal_eq_toReal_iff' (by simp [hq]) ENNReal.one_ne_top]
  simpa [ENNReal.toReal_add, hq, ENNReal.toReal_ofReal (by linarith : 0 ≤ 1 + θ)] using h'

end Bounds

/-! ### The cross term -/

section Cross

variable {ν a b : ℝ} {f : ℝ → Lp E 2 (volume : Measure E)}
  {u₀ v₀ : (solenoidalLp E 2 (volume : Measure E)).toSubmodule}
  {u v : ℝ → SolenoidalW1p E 2 (volume : Measure E)}
  {r : ℝ≥0∞} [Fact (1 ≤ r)] {q : ℝ≥0} {w : ℝ → Lp E r (volume : Measure E)}

/-- The time derivative of the cross term `⟪u - v, v⟫` at fields `U`, `V` and force `F`:
`(-ν A (U - V) + B(V, V) - B(U, U)) V + (-ν A V - B(V, V)) (U - V) + ⟪ℙF, U - V⟫`. -/
private def crossDeriv (hd : finrank ℝ E ∈ Icc 2 4) (ν : ℝ)
    (U V : SolenoidalW1p E 2 (volume : Measure E)) (F : Lp E 2 (volume : Measure E)) : ℝ :=
  (-(ν • gradientForm volume) (U - V) + convectiveFormL hd V V + -convectiveFormL hd U U) V +
    ((-(ν • gradientForm volume) V - convectiveFormL hd V V) (U - V) +
      ⟪solenoidalProjection volume F, toLpL E 2 volume (U - V)⟫_ℝ)

/-- **The derivative of the cross term.** For weak solutions `u` and `v` with the same force,
`v` in the Prodi–Serrin class, the function `⟪u - v, v⟫` has the weak derivative
`TauCeti.crossDeriv`, which is integrable on `(a, b)`. -/
private theorem hasWeakLineDerivOn_inner_sub (hd : finrank ℝ E ∈ Icc 2 4)
    (hr : (finrank ℝ E : ℝ≥0∞) < r) (hqr : 2 / (q : ℝ) + finrank ℝ E / r.toReal = 1)
    (hu : IsNavierStokesWeakSolution ν f u₀ a b u) (hv : IsNavierStokesWeakSolution ν f v₀ a b v)
    (hf : IntegrableOn f (Ioo a b)) (hw : MemLp w q (volume.restrict (Ioo a b)))
    (hvw : ∀ᵐ t ∂volume.restrict (Ioo a b),
      ⇑(toLpL E 2 volume (v t) : Lp E 2 (volume : Measure E)) =ᵐ[volume] w t) :
    HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩
        (fun t ↦ ⟪toLpL E 2 volume (u t - v t), toLpL E 2 volume (v t)⟫_ℝ)
        (fun t ↦ crossDeriv hd ν (u t) (v t) (f t)) 1 ∧
      IntegrableOn (fun t ↦ crossDeriv hd ν (u t) (v t) (f t)) (Ioo a b) := by
  obtain ⟨hθ0, hθ1, hq2⟩ := prodiSerrin_exponents hd.1 hr hqr
  set θ : ℝ := finrank ℝ E / r.toReal
  have hq : q ≠ 0 := by
    rintro rfl
    norm_num at hq2
  have := holderTriple_two_div_one_add hq hθ0 hqr
  obtain ⟨K, hK⟩ := exists_norm_convectiveFormL_apply_le hd hr
  -- The weak derivative of `u - v` in the dual of `H¹_σ`: the forces cancel.
  have hz : HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩
      (fun t ↦ (toLpL E 2 volume).gelfandDual (toLpL E 2 volume (u t - v t)))
      (fun t ↦ -(ν • gradientForm volume) (u t - v t) + convectiveFormL hd (v t) (v t) +
        -convectiveFormL hd (u t) (u t)) 1 := by
    refine (((hu.hasWeakLineDerivOn_gelfandDual hd hf).sub
      (hv.hasWeakLineDerivOn_gelfandDual hd hf)).congr_ae (.of_forall fun t ↦ ?_)).congr_ae_deriv
      (.of_forall fun t ↦ ?_) <;>
    simp only [Pi.sub_apply, map_sub]
    abel
  have hzL : MemLp (fun t ↦ u t - v t) 2 (volume.restrict (Ioo a b)) := hu.memLp.sub hv.memLp
  have hιz : MemLp (fun t ↦ toLpL E 2 volume (u t - v t)) ∞ (volume.restrict (Ioo a b)) :=
    (hu.memLp_top.sub hv.memLp_top).of_le
      ((toLpL E 2 volume).continuous.comp_aestronglyMeasurable hzL.aestronglyMeasurable)
      (.of_forall fun t ↦ le_of_eq (by
        simp only [Pi.sub_apply, map_sub, ← Submodule.coe_sub, Submodule.norm_coe]))
  have hBv := hv.memLp_convectiveFormL_two_of_memLp hd hr hqr hw hvw
  have hd₁ := ((ν • gradientForm (volume : Measure E)).comp_memLp' hzL).neg.add hBv
  have hd₂ := ((ν • gradientForm (volume : Measure E)).comp_memLp' hv.memLp).neg.sub hBv
  have hg := (solenoidalProjection (volume : Measure E)).integrable_comp hf
  have hκ := memLp_mul_rpow_mul_rpow hu.memLp hu.memLp_top K hθ0 hθ1.le
  have hvw' : ∀ᵐ t ∂volume.restrict (Ioo a b), (v t, w t) ∈ sameField E r := hvw
  have hk : ∀ᵐ t ∂volume.restrict (Ioo a b), ∀ z ∈ sameField E r,
      ‖(-convectiveFormL hd (u t) (u t)) z.1‖ ≤ K * ‖toLpL E 2 volume (u t)‖ ^ (1 - θ) *
        ‖weakFDerivL E 2 volume (u t)‖ ^ (1 + θ) * ‖z.2‖ :=
    .of_forall fun t z hz ↦ by
      rw [neg_apply, norm_neg]
      exact hK (u t) z.1 z.2 hz
  exact ⟨HasWeakLineDerivOn.inner_of_gelfandDual_of_le_mul ENNReal.coe_ne_top hz
      (hv.hasWeakLineDerivOn_gelfandDual hd hf) hzL hιz hv.memLp hd₁ hd₂ hg hw hκ hvw' hk,
    integrableOn_apply_add_of_le_mul hz hzL hιz hv.memLp hd₁ hd₂ hg hw hκ hvw' hk⟩

/-- **The cross term from the initial values.** For a Leray–Hopf solution `u` and a weak solution
`v` in the Prodi–Serrin class with the same force, for almost every `t ∈ (a, b)`,
`⟪u t - v t, v t⟫ = ⟪u₀ - v₀, v₀⟫ + ∫ₐᵗ TauCeti.crossDeriv`. -/
private theorem ae_inner_sub_eq_add_integral (hd : finrank ℝ E ∈ Icc 2 4)
    (hr : (finrank ℝ E : ℝ≥0∞) < r) (hqr : 2 / (q : ℝ) + finrank ℝ E / r.toReal = 1)
    (hab : a < b) (hu : IsLerayHopfSolution ν f u₀ a b u)
    (hv : IsNavierStokesWeakSolution ν f v₀ a b v) (hf : IntegrableOn f (Ioo a b))
    (hw : MemLp w q (volume.restrict (Ioo a b)))
    (hvw : ∀ᵐ t ∂volume.restrict (Ioo a b),
      ⇑(toLpL E 2 volume (v t) : Lp E 2 (volume : Measure E)) =ᵐ[volume] w t) :
    ∀ᵐ t ∂volume.restrict (Ioo a b),
      ⟪toLpL E 2 volume (u t - v t), toLpL E 2 volume (v t)⟫_ℝ =
        ⟪u₀ - v₀, v₀⟫_ℝ + ∫ s in a..t, crossDeriv hd ν (u s) (v s) (f s) := by
  obtain ⟨hP, hP'⟩ :=
    hasWeakLineDerivOn_inner_sub hd hr hqr hu.toIsNavierStokesWeakSolution hv hf hw hvw
  obtain ⟨c, hc⟩ := hP.exists_ae_eq_add_intervalIntegral_left hP'
  suffices hc₀ : c = ⟪u₀ - v₀, v₀⟫_ℝ by rwa [← hc₀]
  -- Both sides have limits along `t → a⁺` outside a null set.
  have : (𝓝[>] a ⊓ ae volume).NeBot :=
    isOpen_Ioi.neBot_nhdsWithin_inf_ae (by rw [closure_Ioi]; exact mem_Ici.2 le_rfl)
  have hU := tendsto_iff_norm_sub_tendsto_zero.2 (hu.tendsto_norm_sub hab hf)
  have hV := tendsto_iff_norm_sub_tendsto_zero.2
    ((hv.isLerayHopfSolution_of_memLp hd hf hr hqr hw hvw).tendsto_norm_sub hab hf)
  have hlim₁ : Tendsto (fun t ↦ ⟪toLpL E 2 volume (u t - v t), toLpL E 2 volume (v t)⟫_ℝ)
      (𝓝[>] a ⊓ ae volume) (𝓝 ⟪u₀ - v₀, v₀⟫_ℝ) := by
    simp only [Submodule.coe_inner, map_sub, Submodule.coe_sub]
    exact (hU.sub hV).inner hV
  have hcont : ContinuousWithinAt (fun t ↦ ∫ s in a..t, crossDeriv hd ν (u s) (v s) (f s))
      (Icc a b) a := by
    have h := intervalIntegral.continuousOn_primitive_interval (μ := volume) (a := a) (b := b)
      (f := fun s ↦ crossDeriv hd ν (u s) (v s) (f s))
      (by rw [uIcc_of_le hab.le, integrableOn_Icc_iff_integrableOn_Ioo]; exact hP')
    rw [uIcc_of_le hab.le] at h
    exact h a (left_mem_Icc.2 hab.le)
  have hlim₂ : Tendsto (fun t ↦ c + ∫ s in a..t, crossDeriv hd ν (u s) (v s) (f s))
      (𝓝[>] a ⊓ ae volume) (𝓝 c) := by
    have h := ((hcont.tendsto.mono_left (nhdsWithin_le_of_mem (Icc_mem_nhdsGT hab))).mono_left
      (inf_le_left : 𝓝[>] a ⊓ ae volume ≤ 𝓝[>] a))
    rw [intervalIntegral.integral_same] at h
    simpa using tendsto_const_nhds.add h
  have hev : (fun t ↦ ⟪toLpL E 2 volume (u t - v t), toLpL E 2 volume (v t)⟫_ℝ)
      =ᶠ[𝓝[>] a ⊓ ae volume] fun t ↦ c + ∫ s in a..t, crossDeriv hd ν (u s) (v s) (f s) := by
    filter_upwards [mem_inf_of_left (Ioo_mem_nhdsGT hab),
      mem_inf_of_right ((ae_restrict_iff' measurableSet_Ioo).1 hc)] with t ht h
    exact h ht
  exact (tendsto_nhds_unique (hlim₁.congr' hev) hlim₂).symm

/-! ### The energy estimate for the difference -/

omit [Fact (1 ≤ r)] in
/-- The pointwise estimate in the energy balance of `U - V`: the integrand
`2 ⟪F, U⟫ - 2ν ‖∇U‖² - (2 ⟪F, V⟫ - 2ν ‖∇V‖²) - 2 TauCeti.crossDeriv` equals
`-2ν ‖∇(U - V)‖² - 2 b(U - V, V, U - V)`, which is at most `2C ν^{1-q} ‖W‖^q ‖U - V‖²` by the
absorbed Prodi–Serrin bound. -/
private theorem two_mul_inner_sub_crossDeriv_le (hd : finrank ℝ E ∈ Icc 2 4) {C : ℝ}
    (hC : ∀ (z v : SolenoidalW1p E 2 (volume : Measure E)) (W : Lp E r (volume : Measure E)),
      ⇑(toLpL E 2 volume v : Lp E 2 (volume : Measure E)) =ᵐ[volume] ⇑W →
      ‖convectiveFormL hd z v z‖ ≤ ν * gradientForm volume z z +
        C * ν ^ (1 - (q : ℝ)) * ‖W‖ ^ (q : ℝ) * ‖toLpL E 2 volume z‖ ^ 2)
    (U V : SolenoidalW1p E 2 (volume : Measure E)) (F : Lp E 2 (volume : Measure E))
    (W : Lp E r (volume : Measure E))
    (hVW : ⇑(toLpL E 2 volume V : Lp E 2 (volume : Measure E)) =ᵐ[volume] ⇑W) :
    2 * ⟪F, (toLpL E 2 volume U : Lp E 2 (volume : Measure E))⟫_ℝ -
        2 * ν * gradientForm volume U U -
        (2 * ⟪F, (toLpL E 2 volume V : Lp E 2 (volume : Measure E))⟫_ℝ -
          2 * ν * gradientForm volume V V) - 2 * crossDeriv hd ν U V F ≤
      2 * C * ν ^ (1 - (q : ℝ)) * ‖W‖ ^ (q : ℝ) *
        ‖toLpL E 2 volume U - toLpL E 2 volume V‖ ^ 2 := by
  obtain ⟨z, rfl⟩ : ∃ z, U = z + V := ⟨U - V, (sub_add_cancel U V).symm⟩
  -- The force pairs with `z` only through its Leray projection.
  have hP : ⟪solenoidalProjection volume F, toLpL E 2 volume z⟫_ℝ =
      ⟪F, (toLpL E 2 volume z : Lp E 2 (volume : Measure E))⟫_ℝ := by
    rw [solenoidalProjection_def, Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right]
  have hF : ⟪F, (toLpL E 2 volume (z + V) : Lp E 2 (volume : Measure E))⟫_ℝ =
      ⟪F, (toLpL E 2 volume z : Lp E 2 (volume : Measure E))⟫_ℝ +
        ⟪F, (toLpL E 2 volume V : Lp E 2 (volume : Measure E))⟫_ℝ := by
    rw [map_add, Submodule.coe_add, inner_add_right]
  have hA : gradientForm volume (z + V) (z + V) = gradientForm volume z z +
      2 * gradientForm volume z V + gradientForm volume V V := by
    simp only [map_add, add_apply, gradientForm_comm V z]
    ring
  -- `B(z + V, z + V) V = B(z, z) V + B(V, z) V = -B(z, V) z - B(V, V) z`.
  have hB : convectiveFormL hd (z + V) (z + V) V =
      -convectiveFormL hd z V z - convectiveFormL hd V V z := by
    simp only [map_add, add_apply, convectiveFormL_apply_apply_self, add_zero]
    rw [convectiveFormL_apply_apply_eq_neg hd z z V, convectiveFormL_apply_apply_eq_neg hd V z V]
    ring
  have hX : crossDeriv hd ν (z + V) V F = -(2 * ν * gradientForm volume z V) +
      convectiveFormL hd z V z + ⟪F, (toLpL E 2 volume z : Lp E 2 (volume : Measure E))⟫_ℝ := by
    simp only [crossDeriv, add_sub_cancel_right, add_apply, neg_apply, sub_apply, smul_apply,
      smul_eq_mul, hB, hP, convectiveFormL_apply_apply_self, gradientForm_comm V z]
    ring
  have hz : toLpL E 2 volume (z + V) - toLpL E 2 volume V = toLpL E 2 volume z := by
    rw [← map_sub, add_sub_cancel_right]
  have hb := hC z V W hVW
  rw [Real.norm_eq_abs] at hb
  rw [hF, hA, hX, hz]
  linarith [neg_abs_le (convectiveFormL hd z V z)]

/-- **The energy equality of `v`** at almost every `t ∈ (a, b)`, for a weak solution in the
Prodi–Serrin class: `TauCeti.IsNavierStokesWeakSolution.norm_sq_add_two_mul_integral_eq_of_memLp`
along the continuous representative, which agrees with `v` almost everywhere and equals `v₀` at
`a`. -/
private theorem ae_norm_sq_add_two_mul_integral_eq (hd : finrank ℝ E ∈ Icc 2 4)
    (hr : (finrank ℝ E : ℝ≥0∞) < r) (hqr : 2 / (q : ℝ) + finrank ℝ E / r.toReal = 1)
    (hv : IsNavierStokesWeakSolution ν f v₀ a b v) (hf : IntegrableOn f (Ioo a b))
    (hw : MemLp w q (volume.restrict (Ioo a b)))
    (hvw : ∀ᵐ t ∂volume.restrict (Ioo a b),
      ⇑(toLpL E 2 volume (v t) : Lp E 2 (volume : Measure E)) =ᵐ[volume] w t) :
    ∀ᵐ t ∂volume.restrict (Ioo a b), ‖toLpL E 2 volume (v t)‖ ^ 2 +
      2 * ν * ∫ s in a..t, gradientForm volume (v s) (v s) = ‖v₀‖ ^ 2 +
        2 * ∫ s in a..t, ⟪f s, (toLpL E 2 volume (v s) : Lp E 2 (volume : Measure E))⟫_ℝ := by
  obtain ⟨wv, hwv, hvwv, hwva⟩ := hv.exists_continuousOn_ae_eq_of_memLp hd hf hr hqr hw hvw
  filter_upwards [ae_restrict_mem measurableSet_Ioo, hvwv] with t ht hvt
  have hEv := hv.norm_sq_add_two_mul_integral_eq_of_memLp hd hf hr hqr hw hvw hwv hvwv
    (left_mem_Icc.2 (ht.1.trans ht.2).le) (Ioo_subset_Icc_self ht)
  have hfv : ∫ s in a..t, ⟪f s, (wv s : Lp E 2 (volume : Measure E))⟫_ℝ =
      ∫ s in a..t, ⟪f s, (toLpL E 2 volume (v s) : Lp E 2 (volume : Measure E))⟫_ℝ := by
    refine intervalIntegral.integral_congr_ae ?_
    rw [uIoc_of_le ht.1.le]
    filter_upwards [(ae_restrict_iff' measurableSet_Ioo).1 hvwv] with s hs hsI
    rw [hs (Ioc_subset_Ioo_right ht.2 hsI)]
  rwa [hwva, ← hvt, hfv] at hEv

/-- **The integrated pointwise estimate.** For weak solutions `u` and `v` with the same force, `v`
in the Prodi–Serrin class, and `t ∈ (a, b)`: the integral over `(a, t)` of the estimate
`TauCeti.two_mul_inner_sub_crossDeriv_le`, with the left side split into the terms of the energy
balances of `u`, `v` and `⟪u - v, v⟫`. -/
private theorem integral_two_mul_inner_sub_crossDeriv_le (hd : finrank ℝ E ∈ Icc 2 4)
    (hr : (finrank ℝ E : ℝ≥0∞) < r) (hqr : 2 / (q : ℝ) + finrank ℝ E / r.toReal = 1) {C : ℝ}
    (hC : ∀ (z v : SolenoidalW1p E 2 (volume : Measure E)) (W : Lp E r (volume : Measure E)),
      ⇑(toLpL E 2 volume v : Lp E 2 (volume : Measure E)) =ᵐ[volume] ⇑W →
      ‖convectiveFormL hd z v z‖ ≤ ν * gradientForm volume z z +
        C * ν ^ (1 - (q : ℝ)) * ‖W‖ ^ (q : ℝ) * ‖toLpL E 2 volume z‖ ^ 2)
    (hu : IsNavierStokesWeakSolution ν f u₀ a b u) (hv : IsNavierStokesWeakSolution ν f v₀ a b v)
    (hf : IntegrableOn f (Ioo a b)) (hw : MemLp w q (volume.restrict (Ioo a b)))
    (hvw : ∀ᵐ t ∂volume.restrict (Ioo a b),
      ⇑(toLpL E 2 volume (v t) : Lp E 2 (volume : Measure E)) =ᵐ[volume] w t)
    (hβy : IntegrableOn (fun s ↦ 2 * C * ν ^ (1 - (q : ℝ)) * ‖w s‖ ^ (q : ℝ) *
      ‖toLpL E 2 volume (u s) - toLpL E 2 volume (v s)‖ ^ 2) (Ioo a b)) {t : ℝ}
    (ht : t ∈ Ioo a b) :
    2 * (∫ s in a..t, ⟪f s, (toLpL E 2 volume (u s) : Lp E 2 (volume : Measure E))⟫_ℝ) -
        2 * ν * (∫ s in a..t, gradientForm volume (u s) (u s)) -
        (2 * (∫ s in a..t, ⟪f s, (toLpL E 2 volume (v s) : Lp E 2 (volume : Measure E))⟫_ℝ) -
          2 * ν * (∫ s in a..t, gradientForm volume (v s) (v s))) -
        2 * (∫ s in a..t, crossDeriv hd ν (u s) (v s) (f s)) ≤
      ∫ s in a..t, 2 * C * ν ^ (1 - (q : ℝ)) * ‖w s‖ ^ (q : ℝ) *
        ‖toLpL E 2 volume (u s) - toLpL E 2 volume (v s)‖ ^ 2 := by
  obtain ⟨-, hP'⟩ := hasWeakLineDerivOn_inner_sub hd hr hqr hu hv hf hw hvw
  have hat : a ∈ Icc a b := left_mem_Icc.2 (ht.1.trans ht.2).le
  have htI : t ∈ Icc a b := Ioo_subset_Icc_self ht
  -- The terms of the energy balances are integrable.
  have h₁ : IntegrableOn
      (fun s ↦ ⟪f s, (toLpL E 2 volume (u s) : Lp E 2 (volume : Measure E))⟫_ℝ) (Ioo a b) :=
    memLp_one_iff_integrable.1 ((innerSL ℝ).memLp_of_bilin 1 (memLp_one_iff_integrable.2 hf)
      hu.memLp_top)
  have h₂ : IntegrableOn (fun s ↦ gradientForm volume (u s) (u s)) (Ioo a b) :=
    ((gradientForm volume).comp_memLp' hu.memLp).integrable_apply hu.memLp
  have h₃ : IntegrableOn
      (fun s ↦ ⟪f s, (toLpL E 2 volume (v s) : Lp E 2 (volume : Measure E))⟫_ℝ) (Ioo a b) :=
    memLp_one_iff_integrable.1 ((innerSL ℝ).memLp_of_bilin 1 (memLp_one_iff_integrable.2 hf)
      hv.memLp_top)
  have h₄ : IntegrableOn (fun s ↦ gradientForm volume (v s) (v s)) (Ioo a b) :=
    ((gradientForm volume).comp_memLp' hv.memLp).integrable_apply hv.memLp
  have i₁ := h₁.intervalIntegrable_of_mem_Icc hat htI
  have i₂ := h₂.intervalIntegrable_of_mem_Icc hat htI
  have i₃ := h₃.intervalIntegrable_of_mem_Icc hat htI
  have i₄ := h₄.intervalIntegrable_of_mem_Icc hat htI
  have i₅ := hP'.intervalIntegrable_of_mem_Icc hat htI
  -- Split the integral of the combined integrand, then integrate the pointwise estimate.
  have k₁ := intervalIntegral.integral_sub (i₁.const_mul 2) (i₂.const_mul (2 * ν))
  have k₂ := intervalIntegral.integral_sub (i₃.const_mul 2) (i₄.const_mul (2 * ν))
  have k₃ := intervalIntegral.integral_sub ((i₁.const_mul 2).sub (i₂.const_mul (2 * ν)))
    ((i₃.const_mul 2).sub (i₄.const_mul (2 * ν)))
  have k₄ := intervalIntegral.integral_sub (((i₁.const_mul 2).sub (i₂.const_mul (2 * ν))).sub
    ((i₃.const_mul 2).sub (i₄.const_mul (2 * ν)))) (i₅.const_mul 2)
  simp only [intervalIntegral.integral_const_mul] at k₁ k₂ k₃ k₄
  refine le_trans (le_of_eq ?_) (intervalIntegral.integral_mono_ae_restrict ht.1.le
    ((((i₁.const_mul 2).sub (i₂.const_mul (2 * ν))).sub ((i₃.const_mul 2).sub
      (i₄.const_mul (2 * ν)))).sub (i₅.const_mul 2)) (hβy.intervalIntegrable_of_mem_Icc hat htI) ?_)
  · linarith
  rw [Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
  filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right ht.2.le) hvw]
    with s hs
  exact two_mul_inner_sub_crossDeriv_le hd hC (u s) (v s) (f s) (w s) hs

/-- **The energy inequality for the difference.** For a Leray–Hopf solution `u` and a weak solution
`v` in the Prodi–Serrin class with the same force, for almost every `t ∈ (a, b)`,
`‖u t - v t‖² ≤ ‖u₀ - v₀‖² + ∫ₐᵗ 2C ν^{1-q} ‖w‖^q ‖u - v‖²`: the energy inequality of `u`, the
energy equality of `v` and the identity for the cross term, combined with the integrated pointwise
estimate `TauCeti.integral_two_mul_inner_sub_crossDeriv_le`. -/
private theorem ae_norm_sub_sq_le_add_integral (hd : finrank ℝ E ∈ Icc 2 4)
    (hr : (finrank ℝ E : ℝ≥0∞) < r) (hqr : 2 / (q : ℝ) + finrank ℝ E / r.toReal = 1) {C : ℝ}
    (hC : ∀ (z v : SolenoidalW1p E 2 (volume : Measure E)) (W : Lp E r (volume : Measure E)),
      ⇑(toLpL E 2 volume v : Lp E 2 (volume : Measure E)) =ᵐ[volume] ⇑W →
      ‖convectiveFormL hd z v z‖ ≤ ν * gradientForm volume z z +
        C * ν ^ (1 - (q : ℝ)) * ‖W‖ ^ (q : ℝ) * ‖toLpL E 2 volume z‖ ^ 2)
    (hab : a < b) (hu : IsLerayHopfSolution ν f u₀ a b u)
    (hv : IsNavierStokesWeakSolution ν f v₀ a b v) (hf : IntegrableOn f (Ioo a b))
    (hw : MemLp w q (volume.restrict (Ioo a b)))
    (hvw : ∀ᵐ t ∂volume.restrict (Ioo a b),
      ⇑(toLpL E 2 volume (v t) : Lp E 2 (volume : Measure E)) =ᵐ[volume] w t)
    (hβy : IntegrableOn (fun s ↦ 2 * C * ν ^ (1 - (q : ℝ)) * ‖w s‖ ^ (q : ℝ) *
      ‖toLpL E 2 volume (u s) - toLpL E 2 volume (v s)‖ ^ 2) (Ioo a b)) :
    ∀ᵐ t ∂volume.restrict (Ioo a b), ‖toLpL E 2 volume (u t) - toLpL E 2 volume (v t)‖ ^ 2 ≤
      ‖u₀ - v₀‖ ^ 2 + ∫ s in a..t, 2 * C * ν ^ (1 - (q : ℝ)) * ‖w s‖ ^ (q : ℝ) *
        ‖toLpL E 2 volume (u s) - toLpL E 2 volume (v s)‖ ^ 2 := by
  filter_upwards [ae_restrict_mem measurableSet_Ioo, hu.energy_le,
    ae_inner_sub_eq_add_integral hd hr hqr hab hu hv hf hw hvw,
    ae_norm_sq_add_two_mul_integral_eq hd hr hqr hv hf hw hvw] with t ht hEu hPt hEv
  have hint := integral_two_mul_inner_sub_crossDeriv_le hd hr hqr hC
    hu.toIsNavierStokesWeakSolution hv hf hw hvw hβy ht
  -- `‖u - v‖² = ‖u‖² - ‖v‖² - 2 ⟪u - v, v⟫`, at `t` and at `a`.
  have hy := norm_add_sq_real (toLpL E 2 volume (u t) - toLpL E 2 volume (v t))
    (toLpL E 2 volume (v t))
  have h₀ := norm_add_sq_real (u₀ - v₀) v₀
  rw [sub_add_cancel] at hy h₀
  rw [map_sub] at hPt
  linarith

end Cross

/-! ### Weak–strong uniqueness -/

section Uniqueness

variable {ν a b : ℝ} {f : ℝ → Lp E 2 (volume : Measure E)}
  {u₀ v₀ : (solenoidalLp E 2 (volume : Measure E)).toSubmodule}
  {u v : ℝ → SolenoidalW1p E 2 (volume : Measure E)}
  {r : ℝ≥0∞} [Fact (1 ≤ r)] {q : ℝ≥0} {w : ℝ → Lp E r (volume : Measure E)}

/-- **Weak–strong stability for the Navier–Stokes equations.** In dimension `d ∈ {2, 3, 4}`, let
`d < r ≤ ∞` and `2 / q + d / r = 1`. There is a constant `C ≥ 0`, depending only on `E`, `r` and
`q`, such that the following holds. Let `u` be a Leray–Hopf solution and `v` a weak solution with
viscosity `ν > 0`, the same force `f ∈ L¹(a, b; L²)` and initial values `u₀` and `v₀`, and let `v`
agree almost everywhere on `(a, b)` with a function `w ∈ L^q(a, b; Lʳ)`. Then for almost every
`t ∈ (a, b)`,
`‖u t - v t‖² ≤ ‖u₀ - v₀‖² exp (C ν^{1-q} ∫ₐᵗ ‖w‖_r^q)`
in `L²`. -/
theorem exists_ae_norm_sub_sq_le_mul_exp_of_memLp (hd : finrank ℝ E ∈ Icc 2 4)
    (hr : (finrank ℝ E : ℝ≥0∞) < r) (hqr : 2 / (q : ℝ) + finrank ℝ E / r.toReal = 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {ν a b : ℝ} {f : ℝ → Lp E 2 (volume : Measure E)}
      {u₀ v₀ : (solenoidalLp E 2 (volume : Measure E)).toSubmodule}
      {u v : ℝ → SolenoidalW1p E 2 (volume : Measure E)} {w : ℝ → Lp E r (volume : Measure E)},
      0 < ν → IsLerayHopfSolution ν f u₀ a b u → IsNavierStokesWeakSolution ν f v₀ a b v →
      IntegrableOn f (Ioo a b) → MemLp w q (volume.restrict (Ioo a b)) →
      (∀ᵐ t ∂volume.restrict (Ioo a b),
        ⇑(toLpL E 2 volume (v t) : Lp E 2 (volume : Measure E)) =ᵐ[volume] w t) →
      ∀ᵐ t ∂volume.restrict (Ioo a b), ‖toLpL E 2 volume (u t) - toLpL E 2 volume (v t)‖ ^ 2 ≤
        ‖u₀ - v₀‖ ^ 2 * Real.exp (C * ν ^ (1 - (q : ℝ)) * ∫ s in a..t, ‖w s‖ ^ (q : ℝ)) := by
  obtain ⟨C, hC₀, hC⟩ := exists_norm_convectiveFormL_apply_le_add hd hr hqr
  refine ⟨2 * C, mul_nonneg zero_le_two hC₀, fun {ν a b f u₀ v₀ u v w} hν hu hv hf hw hvw ↦ ?_⟩
  rcases le_or_gt b a with hba | hab
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact absurd (ht.1.trans ht.2) (not_lt.2 hba)
  obtain ⟨-, -, hq2⟩ := prodiSerrin_exponents hd.1 hr hqr
  have hq : (q : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.2 fun h ↦ by norm_num [h] at hq2
  -- The rate `β = 2C ν^{1-q} ‖w‖^q` is integrable, and `‖u - v‖²` is essentially bounded.
  have hβ : IntegrableOn (fun s ↦ 2 * C * ν ^ (1 - (q : ℝ)) * ‖w s‖ ^ (q : ℝ)) (Icc a b) := by
    rw [integrableOn_Icc_iff_integrableOn_Ioo]
    exact
      (hw.integrable_norm_rpow hq ENNReal.coe_ne_top).const_mul (2 * C * ν ^ (1 - (q : ℝ)))
  have hιz : MemLp (fun t ↦ toLpL E 2 volume (u t) - toLpL E 2 volume (v t)) ∞
      (volume.restrict (Ioo a b)) :=
    (hu.memLp_top.sub hv.memLp_top).of_le
      (((toLpL E 2 volume).continuous.comp_aestronglyMeasurable hu.memLp.aestronglyMeasurable).sub
        ((toLpL E 2 volume).continuous.comp_aestronglyMeasurable hv.memLp.aestronglyMeasurable))
      (.of_forall fun t ↦ le_of_eq (by
        simp only [Pi.sub_apply, ← Submodule.coe_sub, Submodule.norm_coe]))
  have hβy : IntegrableOn (fun s ↦ 2 * C * ν ^ (1 - (q : ℝ)) * ‖w s‖ ^ (q : ℝ) *
      ‖toLpL E 2 volume (u s) - toLpL E 2 volume (v s)‖ ^ 2) (Ioo a b) := by
    refine (hβ.mono_set Ioo_subset_Icc_self).mul_bdd
      (hιz.aestronglyMeasurable.norm.pow 2)
      (c := lpNorm (fun t ↦ toLpL E 2 volume (u t) - toLpL E 2 volume (v t)) ∞
        (volume.restrict (Ioo a b)) ^ 2) ?_
    filter_upwards [ae_le_lpNorm_exponent_top hιz] with s hs
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) hs 2
  have hgr := ae_norm_sub_sq_le_add_integral hd hr hqr (fun z v W h ↦ hC hν z v W h) hab hu hv
    hf hw hvw hβy
  filter_upwards [ae_restrict_mem measurableSet_Ioo, hgr] with t ht h
  have hG := le_mul_exp_integral_of_le_add_integral_mul
    (u := fun s ↦ ‖toLpL E 2 volume (u s) - toLpL E 2 volume (v s)‖ ^ 2) hβ
    (ae_restrict_of_forall_mem measurableSet_Icc fun s _ ↦ mul_nonneg (mul_nonneg
      (mul_nonneg zero_le_two hC₀) (Real.rpow_nonneg hν.le _)) (Real.rpow_nonneg (norm_nonneg _) _))
    (by rw [integrableOn_Icc_iff_integrableOn_Ioo]; exact hβy)
    (by rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]; exact hgr) (Ioo_subset_Icc_self ht) h
  rwa [intervalIntegral.integral_const_mul] at hG

/-- **Weak–strong uniqueness for the Navier–Stokes equations.** In dimension `d ∈ {2, 3, 4}`, let
`d < r ≤ ∞` and `2 / q + d / r = 1`. A Leray–Hopf solution and a weak solution with viscosity
`ν > 0`, the same force `f ∈ L¹(a, b; L²)` and the same initial value agree almost everywhere on
`(a, b)` if the weak solution agrees almost everywhere on `(a, b)` with a function
`w ∈ L^q(a, b; Lʳ)`. -/
theorem IsLerayHopfSolution.ae_eq_of_memLp (hd : finrank ℝ E ∈ Icc 2 4) (hν : 0 < ν)
    (hu : IsLerayHopfSolution ν f u₀ a b u) (hv : IsNavierStokesWeakSolution ν f u₀ a b v)
    (hf : IntegrableOn f (Ioo a b)) (hr : (finrank ℝ E : ℝ≥0∞) < r)
    (hqr : 2 / (q : ℝ) + finrank ℝ E / r.toReal = 1) (hw : MemLp w q (volume.restrict (Ioo a b)))
    (hvw : ∀ᵐ t ∂volume.restrict (Ioo a b),
      ⇑(toLpL E 2 volume (v t) : Lp E 2 (volume : Measure E)) =ᵐ[volume] w t) :
    u =ᵐ[volume.restrict (Ioo a b)] v := by
  obtain ⟨C, -, hC⟩ := exists_ae_norm_sub_sq_le_mul_exp_of_memLp hd hr hqr
  filter_upwards [hC hν hu hv hf hw hvw] with t ht
  rw [sub_self, norm_zero, zero_pow two_ne_zero, zero_mul] at ht
  exact toLpL_injective (sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1
    (le_antisymm ht (sq_nonneg _)))))

/-- **Weak–strong uniqueness on a half-open interval.** In dimension `d ∈ {2, 3, 4}`, let
`d < r ≤ ∞` and `2 / q + d / r = 1`. Let `u` be a Leray–Hopf solution and `v` a weak solution on
`(a, b)` with viscosity `ν > 0`, the same force and the same initial value, where the force lies in
`L¹(a, b'; L²)` for every `b' < b`. If `v` agrees almost everywhere on `(a, b)` with a function
`w` that lies in `L^q(a, b'; Lʳ)` for every `b' < b`, then `u` and `v` agree almost everywhere on
`(a, b)`. -/
theorem IsLerayHopfSolution.ae_eq_of_forall_lt_memLp (hd : finrank ℝ E ∈ Icc 2 4) (hν : 0 < ν)
    (hu : IsLerayHopfSolution ν f u₀ a b u) (hv : IsNavierStokesWeakSolution ν f u₀ a b v)
    (hf : ∀ b' < b, IntegrableOn f (Ioo a b')) (hr : (finrank ℝ E : ℝ≥0∞) < r)
    (hqr : 2 / (q : ℝ) + finrank ℝ E / r.toReal = 1)
    (hw : ∀ b' < b, MemLp w q (volume.restrict (Ioo a b')))
    (hvw : ∀ᵐ t ∂volume.restrict (Ioo a b),
      ⇑(toLpL E 2 volume (v t) : Lp E 2 (volume : Measure E)) =ᵐ[volume] w t) :
    u =ᵐ[volume.restrict (Ioo a b)] v := by
  -- Uniqueness on each `(a, b - 1 / (n + 1))`.
  have h : ∀ n : ℕ, ∀ᵐ t ∂volume.restrict (Ioo a b), t < b - 1 / ((n : ℝ) + 1) → u t = v t := by
    intro n
    have hlt : b - 1 / ((n : ℝ) + 1) < b := sub_lt_self _ (by positivity)
    have he := (hu.mono hlt.le).ae_eq_of_memLp hd hν (hv.mono hlt.le) (hf _ hlt) hr hqr
      (hw _ hlt) (ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right hlt.le) hvw)
    rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioo] at he
    filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_restrict_of_ae he] with t ht h htb
    exact h ⟨ht.1, htb⟩
  filter_upwards [ae_all_iff.2 h, ae_restrict_mem measurableSet_Ioo] with t h ht
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 ht.2)
  exact h n (by linarith)

/-- **Strong solutions in dimension three are unique among Leray–Hopf solutions.** In dimension
three a strong solution with viscosity `ν > 0` and force `f ∈ L¹(a, b; L²)` agrees almost
everywhere on `(a, b)` with every Leray–Hopf solution with the same force and initial value: it
lies in the Prodi–Serrin class `(q, r) = (4, 6)`
(`TauCeti.IsNavierStokesStrongSolution.exists_memLp_four_six`). -/
theorem IsNavierStokesStrongSolution.ae_eq_of_isLerayHopfSolution (hd : finrank ℝ E = 3)
    (hν : 0 < ν) (hv : IsNavierStokesStrongSolution ν f u₀ a b v)
    (hu : IsLerayHopfSolution ν f u₀ a b u) (hf : IntegrableOn f (Ioo a b)) :
    u =ᵐ[volume.restrict (Ioo a b)] v := by
  obtain ⟨w, hw, hvw⟩ := hv.exists_memLp_four_six hd
  exact hu.ae_eq_of_memLp (r := 6) (q := 4) (by rw [hd]; norm_num) hν
    hv.toIsNavierStokesWeakSolution hf (by rw [hd]; norm_num) (by rw [hd]; norm_num)
    (by simpa using hw) hvw

end Uniqueness

end TauCeti
