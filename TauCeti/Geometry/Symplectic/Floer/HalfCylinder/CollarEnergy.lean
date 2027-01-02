/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Tameness
import TauCeti.Analysis.Calculus.IntervalIntegral.Slice
import TauCeti.Analysis.Calculus.PowerGrowth
import TauCeti.Geometry.Symplectic.Floer.CylinderAction
import TauCeti.Geometry.Symplectic.Floer.Manifold.Integral
import TauCeti.Geometry.Symplectic.Floer.Tameness.Chart
import TauCeti.Geometry.Symplectic.Floer.Tameness.Curve
import TauCeti.MeasureTheory.Integral.Rectangle

/-!
# Energy of Floer half-cylinders near their boundary

Let `ω = dα` be a nondegenerate exact two-form on a manifold `M`, let `H_t` be a time-dependent
Hamiltonian and `J_t` almost complex structures tamed by `ω` at the points of a compact set `Q`.
This file studies solutions `u : [a, b] × (ℝ ⧸ ℤ) → Q` of the Floer equation
`∂_s u + J_t (∂_t u - X_{H_t}(u)) = 0` whose boundary loop `u(b, ·)` lies in the set where the
covector `α` vanishes. The example to have in mind is the Liouville form of a cotangent bundle,
which vanishes along the zero section.

Let `ρ ≥ 0` be the energy density of `u`. Then

`∫_{[a, b] × [0, 1]} ρ ≤ C (b - a) (1 + ∫₀¹ ρ(a, t) dt)`

for a constant `C` depending only on `ω`, `α`, `H`, `J` and `Q`. Here `H` is `C¹`, the structures
`J_t`, read in the charts at the points of `Q`, are jointly continuous in `(t, y)` for `t ∈ [0, 1]`,
and `u` is the restriction of a `C²` map of the plane which is `1`-periodic in `t`. As `α` vanishes
along `u(b, ·)`, the energy identity reads

`∫_{[a, b] × [0, 1]} ρ = -∫₀¹ α(∂_t u(a, t)) dt + ∫₀¹ (H_t(u(b, t)) - H_t(u(a, t))) dt`.

Since `α` vanishes at `u(b, t)`, its size at `u(a, t)` is at most a multiple of the length of the
curve `u(·, t)`, and the square of this length is at most a multiple of `(b - a) ∫ ρ(s, t) ds`. So
`|α(∂_t u(a, t))|` is at most `∫ ρ(s, t) ds / 8` plus a multiple of `(b - a) (1 + ρ(a, t))`. The
Hamiltonian term is estimated in the same way, and the multiples of `∫ ρ` are absorbed on the left.

For the energy `E(h)` of the collar `[b - h, b] × [0, 1]` this is the differential inequality
`E(h) ≤ C h (1 + E'(h))`. For a solution on the collar of width `1` it integrates to
`E(h) ≤ h ^ μ (2 + E(1))` for `0 < h ≤ 1`, with `μ > 0` depending only on `C`. So the energy of a
family of such half-cylinders with bounded energy does not concentrate along the boundary.
No bound on the derivatives of `u` is assumed.

## Main results

* `TauCeti.SmoothTwoForm.IsNondegenerate.exists_forall_setIntegral_floerEnergyDensity_le_mul`: the
  collar inequality.
* `TauCeti.SmoothTwoForm.IsNondegenerate.exists_forall_setIntegral_floerEnergyDensity_le_rpow_mul`:
  the power decay of the energy of collars of width `0 < h ≤ 1`.

## References

* D. McDuff, D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS Colloquium
  Publications **52**, 2012, Sections 4.4 and 4.5, for the isoperimetric argument on discs and
  annuli, of which the argument here is the analogue for a collar.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, Section 4, for the half-cylinders in a
  cotangent bundle.
-/

public section

open Bundle Filter Function MeasureTheory Metric Set Topology
open scoped Interval Manifold

namespace TauCeti.SmoothTwoForm

variable {E HM M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace HM] {I : ModelWithCorners ℝ E HM} [TopologicalSpace M]
  [ChartedSpace HM M] [IsManifold I (⊤ : ℕ∞) M] {ω : SmoothTwoForm I M}
  {P : Type*} [TopologicalSpace P] {J : P → (x : M) → AlmostComplexStructure (TangentSpace I x)}
  {D : Set P} {Q : Set M}

section Collar

variable {α : SmoothForm I M ℝ 1} {H : ℝ → M → ℝ}
  {J : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {u : ℝ × ℝ → M} {a b t C₁ C₂ : ℝ}

/-- The bound on `α(∂_t u)` at a point `(a, t)`, from a bound on `α` and on `dH_t` at `u(a, t)` in
terms of the energy form. -/
private theorem IsNondegenerate.abs_apply_curveVelocity_le (hω : ω.IsNondegenerate)
    (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 u) {R : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hR : 0 ≤ R)
    (hJt : (hω.symplecticFormAt (u (a, t))).Tames (J t (u (a, t))))
    (hfl : mfderiv 𝓘(ℝ, ℝ × ℝ) I u (a, t) stdComplexLineReal +
      J t (u (a, t)) (mfderiv 𝓘(ℝ, ℝ × ℝ) I u (a, t) stdComplexLineImag -
        ω.hamiltonianVectorField (H t) (u (a, t))) = 0)
    (hα : ∀ v : TangentSpace I (u (a, t)), (α.val (u (a, t)) fun _ ↦ v) ^ 2 ≤
      C₁ * R * hω.symplecticFormAt (u (a, t)) v (J t (u (a, t)) v))
    (hH : ∀ v : TangentSpace I (u (a, t)), mvfderiv I (H t) (u (a, t)) v ^ 2 ≤
      C₂ * hω.symplecticFormAt (u (a, t)) v (J t (u (a, t)) v)) :
    |α.val (u (a, t)) fun _ ↦ Manifold.curveVelocity I (fun t ↦ u (a, t)) t| ≤
      R / 8 + 4 * C₁ *
        (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u (a, t) + C₂) := by
  have hv := Manifold.curveVelocity_eq_mfderiv_snd (f := fun s t ↦ u (s, t))
    ((hu (a, t)).mdifferentiableAt one_ne_zero)
  rw [← stdComplexLineImag_eq] at hv
  rw [hv]
  -- Split `∂_t u = η + X` with `X = X_{H_t}(u)`; the energy density is the energy form of `η`.
  set X := ω.hamiltonianVectorField (H t) (u (a, t))
  have hη := hα (mfderiv 𝓘(ℝ, ℝ × ℝ) I u (a, t) stdComplexLineImag - X)
  have hρ := hω.floerEnergyDensity_zero_left_nonneg (Kt := fun w ↦ H w.2) hJt hfl
  rw [← hω.floerEnergyDensity_zero_left_eq_symplecticFormAt (Kt := fun w ↦ H w.2) hfl] at hη
  have hX := (hα X).trans <| mul_le_mul_of_nonneg_left
    (hω.symplecticFormAt_hamiltonianVectorField_le hC₂ hH) (mul_nonneg hC₁ hR)
  have e1 := two_mul_le_add_of_sq_le_mul (a := R / 8) (div_nonneg hR (by norm_num))
    (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 8) hC₁) hρ)
    ((sq_abs _).trans_le (hη.trans_eq (by ring)))
  have e2 := two_mul_le_add_of_sq_le_mul (a := R / 8) (div_nonneg hR (by norm_num))
    (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 8) hC₁) hC₂)
    ((sq_abs _).trans_le (hX.trans_eq (by ring)))
  have hadd := map_add (RoughForm.evalL α.val (u (a, t)))
    (mfderiv 𝓘(ℝ, ℝ × ℝ) I u (a, t) stdComplexLineImag - X) X
  simp only [RoughForm.evalL_apply, Matrix.vec_single_eq_const, sub_add_cancel] at hadd
  rw [hadd]
  refine (abs_add_le _ _).trans ?_
  linarith

/-- The energy identity over a collar whose boundary loop lies in the zero set of `α`, as an
integral over `t`. -/
private theorem IsNondegenerate.setIntegral_floerEnergyDensity_eq_integral_of_apply_eq_zero
    (hω : ω.IsNondegenerate) (hα : mextDeriv α.val = ω.val)
    (hH : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry H)) (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 u)
    (hper : ∀ z : ℝ × ℝ, u (z.1, z.2 + 1) = u z) (hab : a ≤ b)
    (hb : ∀ t ∈ Icc (0 : ℝ) 1, α.val (u (b, t)) = 0) :
    IntervalIntegrable (fun t ↦
        -(α.val (u (a, t)) fun _ ↦ Manifold.curveVelocity I (fun t ↦ u (a, t)) t) +
          (H t (u (b, t)) - H t (u (a, t)))) volume 0 1 ∧
      ∫ z in Icc a b ×ˢ Icc 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z =
        ∫ t in 0..1, (-(α.val (u (a, t)) fun _ ↦ Manifold.curveVelocity I (fun t ↦ u (a, t)) t) +
          (H t (u (b, t)) - H t (u (a, t)))) := by
  -- The boundary loop contributes nothing, as `α` vanishes along it.
  have hb0 : pathIntegral α.val (fun t ↦ u (b, t)) 0 1 = 0 :=
    (pathIntegral_congr (ψ := 0) fun t ht ↦ hb t (by rwa [uIcc_of_le zero_le_one] at ht)).trans
      (pathIntegral_zero _ _ _)
  set A : ℝ → ℝ := fun t ↦ α.val (u (a, t)) fun _ ↦ Manifold.curveVelocity I (fun t ↦ u (a, t)) t
  have hA : IntervalIntegrable A volume 0 1 :=
    ((α.isSmoothForm.of_le (by simp)).continuous_apply_curveVelocity
      ((hu.of_le one_le_two).comp (contDiff_const.prodMk contDiff_id).contMDiff)).intervalIntegrable
      _ _
  have hHi (s : ℝ) : IntervalIntegrable (fun t ↦ H t (u (s, t))) volume 0 1 :=
    (hH.continuous.comp
      (continuous_id.prodMk (hu.continuous.comp (by fun_prop)))).intervalIntegrable _ _
  have hsum : ∫ t in 0..1, (-A t + (H t (u (b, t)) - H t (u (a, t)))) =
      (∫ t in 0..1, -A t) + ∫ t in 0..1, (H t (u (b, t)) - H t (u (a, t))) :=
    intervalIntegral.integral_add hA.neg ((hHi b).sub (hHi a))
  have hsub : ∫ t in 0..1, (H t (u (b, t)) - H t (u (a, t))) =
      (∫ t in 0..1, H t (u (b, t))) - ∫ t in 0..1, H t (u (a, t)) :=
    intervalIntegral.integral_sub (hHi b) (hHi a)
  have hE := hω.integral_floerEnergyDensity_eq_sub_of_mextDeriv_eq hα hH hu hper hab
  rw [hb0, pathIntegral_def] at hE
  refine ⟨hA.neg.add ((hHi b).sub (hHi a)), ?_⟩
  rw [hE, hsum, hsub, intervalIntegral.integral_neg]
  ring

/-- The collar inequality for one map `u`, from the pointwise bounds on `α` and on `dH_t`. -/
private theorem IsNondegenerate.setIntegral_floerEnergyDensity_le_mul
    (hω : ω.IsNondegenerate) (hα : mextDeriv α.val = ω.val)
    (hH : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry H)) (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 u)
    (hper : ∀ z : ℝ × ℝ, u (z.1, z.2 + 1) = u z) (hab : a ≤ b)
    (hb : ∀ t ∈ Icc (0 : ℝ) 1, α.val (u (b, t)) = 0) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hρ0 : ∀ z ∈ Icc a b ×ˢ Icc 0 1,
      0 ≤ ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z)
    (hle : ∀ t ∈ Icc (0 : ℝ) 1,
      |α.val (u (a, t)) fun _ ↦ Manifold.curveVelocity I (fun t ↦ u (a, t)) t| +
          |H t (u (b, t)) - H t (u (a, t))| ≤
        (∫ s in a..b, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u (s, t)) / 4 +
          (b - a) * (4 * C₁ * ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u (a, t) +
            (4 * C₁ * C₂ + 2 * C₂))) :
    ∫ z in Icc a b ×ˢ Icc 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z ≤
      2 * (4 * C₁ * (1 + C₂) + 2 * C₂) * (b - a) *
        (1 + ∫ t in 0..1, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u (a, t)) := by
  obtain ⟨hint, hE⟩ :=
    hω.setIntegral_floerEnergyDensity_eq_integral_of_apply_eq_zero hα hH hu hper hab hb
  have hρ : Continuous (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u) :=
    hω.continuous_floerEnergyDensity_zero_left (Floer.contMDiff_uncurry_comp_snd hH)
      (hu.of_le one_le_two)
  have hE0 := setIntegral_nonneg (μ := volume) (measurableSet_Icc.prod measurableSet_Icc) hρ0
  have hE' := setIntegral_Icc_prod_eq_intervalIntegral_intervalIntegral_swap
    hρ.integrableOn_Icc_prod_Icc hab zero_le_one
  set ρ := ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u
  set R : ℝ → ℝ := fun t ↦ ∫ s in a..b, ρ (s, t)
  have hRc : Continuous R :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun t s ↦ ρ (s, t)) (hρ.comp continuous_swap) a b
  have hRi : IntervalIntegrable (fun t ↦ R t / 4) volume 0 1 :=
    (hRc.div_const 4).intervalIntegrable _ _
  have hρa : IntervalIntegrable (fun t ↦ 4 * C₁ * ρ (a, t)) volume 0 1 :=
    ((hρ.comp (by fun_prop : Continuous fun t : ℝ ↦ (a, t))).const_mul _).intervalIntegrable _ _
  have hGi : IntervalIntegrable (fun t ↦ (b - a) * (4 * C₁ * ρ (a, t) + (4 * C₁ * C₂ + 2 * C₂)))
      volume 0 1 := (hρa.add intervalIntegrable_const).const_mul _
  -- Integrate the pointwise bound in `t`.
  have hmono := intervalIntegral.integral_mono_on zero_le_one hint (hRi.add hGi) fun t ht ↦
    (add_le_add (neg_le_abs _) (le_abs_self _)).trans (hle t ht)
  have hsum : ∫ t in 0..1, (R t / 4 + (b - a) * (4 * C₁ * ρ (a, t) + (4 * C₁ * C₂ + 2 * C₂))) =
      (∫ t in 0..1, R t / 4) +
        ∫ t in 0..1, (b - a) * (4 * C₁ * ρ (a, t) + (4 * C₁ * C₂ + 2 * C₂)) :=
    intervalIntegral.integral_add hRi hGi
  have hG : ∫ t in 0..1, (4 * C₁ * ρ (a, t) + (4 * C₁ * C₂ + 2 * C₂)) =
      (∫ t in 0..1, 4 * C₁ * ρ (a, t)) + ∫ _ in (0 : ℝ)..1, (4 * C₁ * C₂ + 2 * C₂) :=
    intervalIntegral.integral_add hρa intervalIntegrable_const
  rw [← hE, hsum] at hmono
  simp only [intervalIntegral.integral_div, intervalIntegral.integral_const_mul, hG,
    intervalIntegral.integral_const, sub_zero, one_smul] at hmono
  rw [← hE'] at hmono
  have hI : 0 ≤ ∫ t in (0 : ℝ)..1, ρ (a, t) :=
    intervalIntegral.integral_nonneg zero_le_one fun t ht ↦ hρ0 _ ⟨left_mem_Icc.2 hab, ht⟩
  set i := ∫ t in (0 : ℝ)..1, ρ (a, t)
  -- The terms that are missing on the left are nonnegative.
  have h1 : 4 * C₁ * i + (4 * C₁ * C₂ + 2 * C₂) ≤ (4 * C₁ * (1 + C₂) + 2 * C₂) * (1 + i) := by
    have : 0 ≤ C₁ * C₂ * i := by positivity
    have : 0 ≤ C₂ * i := by positivity
    linarith
  have h2 := mul_le_mul_of_nonneg_left h1 (sub_nonneg.2 hab)
  have h3 : 0 ≤ (b - a) * (4 * C₁ * i + (4 * C₁ * C₂ + 2 * C₂)) :=
    mul_nonneg (sub_nonneg.2 hab) (by positivity)
  linarith [h2, h3]

/-- **The collar inequality for Floer half-cylinders.** Let `ω = dα` be a nondegenerate exact
two-form on `M`, `H` a `C¹` time-dependent Hamiltonian, `Q ⊆ M` compact, and `J_t` almost complex
structures tamed by `ω` at the points of `Q` and, read in the charts at the points of `Q`,
continuous in `(t, y)` for `t ∈ [0, 1]`. There is a constant `C` such that,
for every `C²` map `u`, `1`-periodic in `t`, which takes values in `Q` on `[a, b] × [0, 1]`, solves
the Floer equation `∂_s u + J_t (∂_t u - X_{H_t}(u)) = 0` there, and has its boundary loop
`u(b, ·)` in the set where the covector `α` vanishes, the energy density `ρ` of `u` satisfies

`∫_{[a, b] × [0, 1]} ρ ≤ C (b - a) (1 + ∫₀¹ ρ(a, t) dt)`. -/
theorem IsNondegenerate.exists_forall_setIntegral_floerEnergyDensity_le_mul [T2Space M]
    (hω : ω.IsNondegenerate) (hα : mextDeriv α.val = ω.val) (hQ : IsCompact Q)
    (hH : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry H))
    (hJ : ∀ x ∈ Q, ContinuousOn (Floer.almostComplexInChartAt I x J)
      (Icc 0 1 ×ˢ (extChartAt I x).target))
    (hJt : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ Q, (hω.symplecticFormAt x).Tames (J t x)) :
    ∃ C ≥ 0, ∀ ⦃u : ℝ × ℝ → M⦄ ⦃a b : ℝ⦄, a ≤ b → ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 u →
      (∀ z : ℝ × ℝ, u (z.1, z.2 + 1) = u z) → (∀ z ∈ Icc a b ×ˢ Icc 0 1, u z ∈ Q) →
      (∀ z ∈ Icc a b ×ˢ Icc 0 1, mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal +
        J z.2 (u z) (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag -
          ω.hamiltonianVectorField (H z.2) (u z)) = 0) →
      (∀ t ∈ Icc (0 : ℝ) 1, α.val (u (b, t)) = 0) →
      ∫ z in Icc a b ×ˢ Icc 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z ≤
        C * (b - a) *
          (1 + ∫ t in 0..1, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u (a, t)) := by
  have hX (x : M) (_ : x ∈ Q) : ContinuousOn (ω.hamiltonianVectorFieldInChartAt x H)
      (Icc 0 1 ×ˢ (extChartAt I x).target) :=
    (hω.contDiffOn_hamiltonianVectorFieldInChartAt (n := 0) (fun z _ x ↦ by simpa using hH (z, x))
      x).continuousOn
  obtain ⟨C₁, hC₁, h₁⟩ := hω.exists_forall_sq_apply_le_mul_integral isCompact_Icc hQ hJ hJt α
  obtain ⟨C₂, hC₂, h₂⟩ := hω.exists_forall_sq_mvfderiv_le isCompact_Icc hQ hJ hJt hX
  refine ⟨2 * (4 * C₁ * (1 + C₂) + 2 * C₂), by positivity,
    fun u a b hab hu hper huQ hfl hb ↦ ?_⟩
  have hu1 := hu.of_le one_le_two
  have hρ0 (z : ℝ × ℝ) (hz : z ∈ Icc a b ×ˢ Icc 0 1) :=
    hω.floerEnergyDensity_zero_left_nonneg (Kt := fun w ↦ H w.2) (hJt _ hz.2 _ (huQ z hz))
      (hfl z hz)
  refine hω.setIntegral_floerEnergyDensity_le_mul hα hH hu hper hab hb hC₁ hC₂ hρ0 fun t ht ↦ ?_
  have ha : ((a, t) : ℝ × ℝ) ∈ Icc a b ×ˢ Icc 0 1 := ⟨left_mem_Icc.2 hab, ht⟩
  have hρ : Continuous (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u) :=
    hω.continuous_floerEnergyDensity_zero_left (Floer.contMDiff_uncurry_comp_snd hH) hu1
  have hR := intervalIntegral.integral_nonneg (μ := volume) hab fun s hs ↦ hρ0 (s, t) ⟨hs, ht⟩
  have hp := h₁ t ht (γ := fun s ↦ u (s, t))
    (g := fun s ↦ ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u (s, t)) hab
    (hu1.comp (contDiff_id.prodMk contDiff_const).contMDiff)
    (fun s hs ↦ huQ (s, t) ⟨hs, ht⟩)
    ((hρ.comp (by fun_prop : Continuous fun s : ℝ ↦ (s, t))).intervalIntegrable _ _)
    (fun s hs ↦ (hω.symplecticFormAt_curveVelocity_eq_floerEnergyDensity (Kt := fun w ↦ H w.2)
      ((hu1 _).mdifferentiableAt one_ne_zero) (hfl (s, t) ⟨hs, ht⟩)).le) (hb t ht)
  have e1 := hω.abs_apply_curveVelocity_le (C₁ := C₁ * (b - a)) hu1
    (mul_nonneg hC₁ (sub_nonneg.2 hab)) hC₂ hR (hJt t ht _ (huQ _ ha)) (hfl _ ha)
    (fun v ↦ (hp v).trans_eq (by rw [← mul_assoc])) (h₂ t ht _ (huQ _ ha))
  have e2 := two_mul_le_add_of_sq_le_mul (b := 4 * C₂ * (b - a))
    (div_nonneg hR (by norm_num : (0 : ℝ) ≤ 4))
    (mul_nonneg (mul_nonneg (by norm_num) hC₂) (sub_nonneg.2 hab)) ((sq_abs _).trans_le
      ((hω.sq_sub_le_mul_integral_floerEnergyDensity hH hu1 hab (J := fun s ↦ J t (u (s, t)))
        (fun s hs ↦ hfl (s, t) ⟨hs, ht⟩)
        fun s hs ↦ h₂ t ht _ (huQ (s, t) ⟨hs, ht⟩)).trans_eq (by ring)))
  linarith

/-- **Energy does not concentrate at the boundary of Floer half-cylinders.** In the setting of
`TauCeti.SmoothTwoForm.IsNondegenerate.exists_forall_setIntegral_floerEnergyDensity_le_mul`, there
is an exponent `μ > 0`, depending only on `ω`, `α`, `H`, `J` and the compact set `Q`, such that the
energy `E(h)` over the collar `[b - h, b] × [0, 1]` of every solution `u` on `[b - 1, b] × [0, 1]`
with values in `Q` and boundary loop in the zero set of the covector `α` satisfies
`E(h) ≤ h ^ μ (2 + E(1))` for `0 < h ≤ 1`. -/
theorem IsNondegenerate.exists_forall_setIntegral_floerEnergyDensity_le_rpow_mul [T2Space M]
    (hω : ω.IsNondegenerate) (hα : mextDeriv α.val = ω.val) (hQ : IsCompact Q)
    (hH : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry H))
    (hJ : ∀ x ∈ Q, ContinuousOn (Floer.almostComplexInChartAt I x J)
      (Icc 0 1 ×ˢ (extChartAt I x).target))
    (hJt : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ Q, (hω.symplecticFormAt x).Tames (J t x)) :
    ∃ μ : ℝ, 0 < μ ∧ ∀ ⦃u : ℝ × ℝ → M⦄ ⦃b : ℝ⦄, ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 u →
      (∀ z : ℝ × ℝ, u (z.1, z.2 + 1) = u z) → (∀ z ∈ Icc (b - 1) b ×ˢ Icc 0 1, u z ∈ Q) →
      (∀ z ∈ Icc (b - 1) b ×ˢ Icc 0 1, mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal +
        J z.2 (u z) (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag -
          ω.hamiltonianVectorField (H z.2) (u z)) = 0) →
      (∀ t ∈ Icc (0 : ℝ) 1, α.val (u (b, t)) = 0) → ∀ ⦃h : ℝ⦄, h ∈ Ioc 0 1 →
      ∫ z in Icc (b - h) b ×ˢ Icc 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z ≤
        h ^ μ * (2 + ∫ z in Icc (b - 1) b ×ˢ Icc 0 1,
          ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z) := by
  obtain ⟨C₀, hC₀, h₀⟩ :=
    hω.exists_forall_setIntegral_floerEnergyDensity_le_mul hα hQ hH hJ hJt
  refine ⟨(C₀ + 2)⁻¹, by positivity, fun u b hu hper huQ hfl hb h hh ↦ ?_⟩
  have hρ : Continuous (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u) :=
    hω.continuous_floerEnergyDensity_zero_left (Floer.contMDiff_uncurry_comp_snd hH)
      (hu.of_le one_le_two)
  have hcollar (r : ℝ) (hr : r ∈ Icc h 1) := h₀ (sub_le_self b (hh.1.le.trans hr.1)) hu hper
    (fun z hz ↦ huQ z ⟨⟨(sub_le_sub_left hr.2 b).trans hz.1.1, hz.1.2⟩, hz.2⟩)
    (fun z hz ↦ hfl z ⟨⟨(sub_le_sub_left hr.2 b).trans hz.1.1, hz.1.2⟩, hz.2⟩) hb
  have hI0 (r : ℝ) (hr : r ∈ Icc h 1) := intervalIntegral.integral_nonneg (μ := volume) zero_le_one
    fun t ht ↦
      have hz : ((b - r, t) : ℝ × ℝ) ∈ Icc (b - 1) b ×ˢ Icc 0 1 :=
        ⟨⟨sub_le_sub_left hr.2 b, sub_le_self b (hh.1.le.trans hr.1)⟩, ht⟩
      hω.floerEnergyDensity_zero_left_nonneg (Kt := fun w ↦ H w.2) (hJt t ht _ (huQ _ hz))
        (hfl _ hz)
  set ρ := ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u
  -- The energy `∫_{b - r}^b g` of the collar of width `r` has derivative `g (b - r)`.
  set g : ℝ → ℝ := fun s ↦ ∫ t in 0..1, ρ (s, t)
  have hg : Continuous g := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun s t ↦ ρ (s, t)) hρ 0 1
  have hd (r : ℝ) : HasDerivAt (fun r ↦ (∫ s in b - r..b, g s) + 2 * r) (g (b - r) + 2) r := by
    have h1 := (intervalIntegral.integral_hasDerivAt_left (hg.intervalIntegrable (b - r) b)
      (hg.stronglyMeasurableAtFilter _ _) hg.continuousAt).comp r ((hasDerivAt_id r).const_sub b)
    exact (h1.add ((hasDerivAt_id r).const_mul 2)).congr_deriv (by simp)
  have hmono := monotoneOn_div_rpow_of_mul_le_mul_deriv (α := (C₀ + 2)⁻¹) (convex_Icc h 1)
    (fun r hr ↦ hh.1.trans_le hr.1) (fun r _ ↦ (hd r).continuousAt.continuousWithinAt)
    (fun r _ ↦ hd r) fun r hr ↦ by
      have hr' := interior_subset hr
      have hr0 : 0 ≤ r := hh.1.le.trans hr'.1
      have h1 : (∫ s in b - r..b, g s) ≤ C₀ * r * (1 + g (b - r)) := by
        have h := hcollar r hr'
        rwa [setIntegral_Icc_prod_eq_intervalIntegral_intervalIntegral hρ.integrableOn_Icc_prod_Icc
          (sub_le_self b hr0) zero_le_one, sub_sub_cancel] at h
      have h2 : 0 ≤ r * g (b - r) := mul_nonneg hr0 (hI0 r hr')
      rw [inv_mul_le_iff₀ (by positivity)]
      nlinarith [mul_nonneg hC₀ hr0]
  have h1 := hmono (left_mem_Icc.2 hh.2) (right_mem_Icc.2 hh.2) hh.2
  simp only [Real.one_rpow, div_one, mul_one] at h1
  rw [div_le_iff₀ (Real.rpow_pos_of_pos hh.1 _), mul_comm] at h1
  rw [setIntegral_Icc_prod_eq_intervalIntegral_intervalIntegral hρ.integrableOn_Icc_prod_Icc
      (sub_le_self b hh.1.le) zero_le_one,
    setIntegral_Icc_prod_eq_intervalIntegral_intervalIntegral hρ.integrableOn_Icc_prod_Icc
      (sub_le_self b zero_le_one) zero_le_one]
  linarith [hh.1]

end Collar

end TauCeti.SmoothTwoForm
