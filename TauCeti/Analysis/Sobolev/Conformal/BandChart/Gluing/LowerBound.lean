/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Conformal.BandChart.Gluing
public import TauCeti.Analysis.Sobolev.Conformal.BandChart.W1p
public import TauCeti.Analysis.Sobolev.Cylinder.W1p
import TauCeti.Analysis.Sobolev.Conformal.BandChart.Restriction
import TauCeti.Analysis.SpecialFunctions.SmoothTransition.SlowCutoff
import TauCeti.MeasureTheory.Function.Holder
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.LpSeminorm.Comp

/-!
# The lower bound of a glued operator with a constraint, and its approximate kernel

Let `Φ` be a conformal band chart of an end of an open set `U ⊆ ℝ × ℝ`, for a conformal metric
`ρ (ds² + dt²)` of bounded geometry: `Φ.chart` maps the strip `ℝ × [0, 1]` onto `U` up to a null
set, and its height `s → ∞` goes out along the end. Let `M` be a coefficient field on `U` and `N`
one on the strip, whose operators `D_M` and `D_N` act on `W^{1,p}_0(U)` and on `W^{1,p}` of the
cylinder, `2 < p < ∞`, and suppose that `M` along the end and `N` at `-∞` have the same limit.
For `R` large, a field `M'` is *glued* from the two if it is close to `M` below the height `R` of
the end and, read in the chart, close to the translate of `N` by `2 R` above it. This is what
linearizing a nonlinear equation along a map pre-glued at height `R` gives, and
`TauCeti.Analysis.Sobolev.Conformal.BandChart.Gluing` splices right inverses of `D_M` and `D_N`
to right inverses of `D_{M'}` bounded independently of `R`.

This file proves the two complementary facts about the kernel of `D_{M'}`, when `D_M` is injective
and `D_N` is not.

* **The lower bound**
  (`TauCeti.ConformalBandChart.exists_forall_ge_norm_add_norm_le_coprod_jetOperator_endGluing`).
  Suppose that `‖x‖ ≤ A₁ ‖D_M x‖`, and that on the cylinder `‖y‖ ≤ A₂ (‖D_N y‖ + ‖L (y z₀)‖)` for
  the evaluation at a point `z₀` followed by a linear map `L`, so `L (y z₀)` detects the kernel of
  `D_N`. Then `‖x‖ ≤ C (‖D_{M'} x‖ + ‖L (x (Φ.chart (z₀ + (2 R, 0))))‖)` for every glued field
  `M'`, with `C` independent of `R`: the translated constraint detects the kernel of `D_{M'}`. The
  operators on `U` may be stabilized by a linear map `ι : S → Lᵖ(U)` whose values vanish far out on
  the end: if `‖x‖ + ‖σ‖ ≤ A₁ ‖D_M x + ι σ‖`, then the same bound holds for `‖x‖ + ‖σ‖` and
  `D_{M'} x + ι σ`. For a family of equations `ι` is the derivative in the parameters.
* **The approximate kernel**
  (`TauCeti.ConformalBandChart.exists_forall_ge_norm_jetOperator_areaTransfer_translateLp_le`).
  Translating a kernel element of `D_N` by `2 R` and transferring it to `U` gives an element that
  `D_{M'}` maps to an element of norm at most `ε`, for `R` large.

For the lower bound, `x` is cut along the neck by the slowly varying cutoff
`TauCeti.slowCutoff R`, whose derivative is `O(1 / R)`. The part above the neck lives on the
cylinder and obeys the estimate of `D_N`, and what is left lies below the height `R` and obeys that
of `D_M`; the errors are at most half of `‖x‖` once `R` is large. The constraint is a value at a
point rather than an integral, which is why `p > 2`.

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS
  Colloquium Publications 52 (2012), Chapter 10, on the gluing theorem.
* S. K. Donaldson, *Floer Homology Groups in Yang-Mills Theory*, Cambridge Tracts in Mathematics
  147 (2002), Chapter 3, on gluing operators over long necks.
-/

public section

noncomputable section

open Set Function Filter MeasureTheory TauCeti.StripSobolev TauCeti.ConformalSobolev
open scoped ENNReal Topology

namespace TauCeti

namespace ConformalBandChart

variable {U : Set (ℝ × ℝ)} (Φ : ConformalBandChart U) {ρ β : ℝ × ℝ → ℝ}
  {V W E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {b τ : ℝ}

/-! ### Cutting a section along the neck -/

section Cut

/-- **The end part of a section.** Cut a test section `ξ` of `U` by the slowly varying cutoff of
the height of the end, read it on the cylinder and transfer it back: the result differs from the
jet of `ξ` times the cutoff by at most the derivative of the cutoff times the jet of `ξ`. Below the
height `b`, where the transfer is not the change of coordinates, the cutoff vanishes. -/
private theorem ae_norm_areaTransfer_sub_slowCutoff_smul_le (hρ : IsWeight U ρ) (hpt : p ≠ ∞)
    (hc : ∀ ζ : ℝ × ℝ, b ≤ ζ.1 → 1 ≤ Φ.scale ζ * √(ρ (Φ.chart ζ)))
    (hΛ : MemLp (Φ.areaTransferCoeff (V := V) p ρ β) ∞ stripMeasure)
    (hτ : ∀ᵐ ζ ∂stripMeasure, ‖Φ.areaTransferCoeff (V := V) p ρ β ζ‖ ≤ τ)
    (hΛ₁ : ∀ ζ : ℝ × ℝ, b ≤ ζ.1 → Φ.areaTransferCoeff (V := V) p ρ β ζ =
      Φ.areaTransferCoeff p ρ (fun _ ↦ 1) ζ)
    {R : ℝ} (hR : 0 < R) (hRb : 2 * b ≤ R) (ξ : ConformalSobolev.testSection V U)
    (y : CylinderSobolev.testSection V)
    (hy : (y : ℝ × ℝ → V) = fun ζ ↦ slowCutoff R ζ.1 • (ξ : ℝ × ℝ → V) (Φ.chart ζ)) :
    ∀ᵐ z ∂areaMeasure U ρ,
      ‖Φ.areaTransfer hρ hpt β (jetLp p (CylinderSobolev.testSection V) y) z -
        slowCutoff R (Φ.bandCoord z).1 • ConformalSobolev.jetLp p hρ ξ z‖ ≤
          |deriv (slowCutoff R) (Φ.bandCoord z).1| * τ * ‖ConformalSobolev.jetLp p hρ ξ z‖ := by
  have ha := Φ.isLpScale_areaScale hρ (zero_lt_one.trans_le Fact.out).ne' hpt
  have hξd := (ConformalSobolev.mem_testSection_iff.1 ξ.property).1.differentiable
    two_ne_zero
  filter_upwards [Φ.coeFn_areaTransfer hρ hpt hΛ (jetLp p (CylinderSobolev.testSection V) y),
    ha.quasiMeasurePreserving_bandCoord.ae (coeFn_jetLp p y),
    ConformalSobolev.coeFn_jetLp p hρ ξ, ha.ae_ne_center,
    ae_areaMeasure_mem hρ.isOpen.measurableSet,
    ha.quasiMeasurePreserving_bandCoord.ae hτ] with z h₁ h₂ h₃ hzc hzU h₄
  set ζ := Φ.bandCoord z
  have hφ : Φ.chart ζ = z := Φ.chart_bandCoord hzc
  have hξφ : DifferentiableAt ℝ ((ξ : ℝ × ℝ → V) ∘ Φ.chart) ζ :=
    (hξd _).comp ζ (Φ.differentiable_chart ζ)
  have hj : jet (y : ℝ × ℝ → V) ζ = slowCutoff R ζ.1 • jet ((ξ : ℝ × ℝ → V) ∘ Φ.chart) ζ +
      (0, deriv (slowCutoff R) ζ.1 • (ξ : ℝ × ℝ → V) z, 0) := by
    rw [hy, ← hφ]
    exact jet_smul_fst (((contDiff_slowCutoff R).differentiable two_ne_zero _).hasDerivAt) hξφ
  rw [h₁, h₂, h₃, hj]
  rcases lt_or_ge ζ.1 b with hb | hb
  · have h0 : slowCutoff R ζ.1 = 0 := slowCutoff_eq_zero hR (by linarith)
    simp [h0, deriv_slowCutoff_eq_zero_of_eq_zero h0, ← Prod.zero_eq_mk]
  have ha1 : 1 ≤ Φ.areaScale p ρ ζ := by
    rw [areaScale_def]
    exact Real.one_le_rpow (hc ζ hb) (by positivity)
  have hoj : orthonormalJet ρ (ξ : ℝ × ℝ → V) z = (Φ.areaScale p ρ ζ)⁻¹ •
      Φ.areaTransferCoeff p ρ β ζ (jet ((ξ : ℝ × ℝ → V) ∘ Φ.chart) ζ) := by
    rw [hΛ₁ ζ hb, ← Φ.orthonormalJet_chart p (hξd _) (by rw [hφ]; exact hρ.pos z hzU), hφ]
  rw [map_add, map_smul, smul_add, smul_comm _ (slowCutoff R ζ.1), ← hoj, add_sub_cancel_left,
    norm_smul, norm_inv, Real.norm_of_nonneg (by linarith)]
  have hv : ‖((0 : V), deriv (slowCutoff R) ζ.1 • (ξ : ℝ × ℝ → V) z, (0 : V))‖ ≤
      |deriv (slowCutoff R) ζ.1| * ‖orthonormalJet ρ (ξ : ℝ × ℝ → V) z‖ := by
    have h0 : 0 ≤ |deriv (slowCutoff R) ζ.1| * ‖orthonormalJet ρ (ξ : ℝ × ℝ → V) z‖ := by
      positivity
    refine norm_prod_le_iff.2 ⟨by simpa using h0, norm_prod_le_iff.2 ⟨?_, by simpa using h0⟩⟩
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (norm_le_norm_orthonormalJet ρ _ z) (abs_nonneg _)
  refine (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ ha1)).trans ?_
  refine ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul h₄ hv (norm_nonneg _)
    ((norm_nonneg _).trans h₄))).trans_eq (by ring)

end Cut

/-! ### The lower bound -/

section LowerBound

variable {N M M' : ℝ × ℝ → V × V × V →L[ℝ] W}

/-- Pointwise bounds for the two parts of a jet `v` cut along the neck. The first part `e` is within
`ε ‖v‖` of a fraction `χ • v`; it is bounded through `A'`, and the rest `v - e` through a map `A`
close to `A'`. A source `g` that vanishes unless `χ = 0` goes with the rest. -/
private theorem norm_apply_sub_le_and_norm_apply_le {A A' : V × V × V →L[ℝ] W} {v e : V × V × V}
    {g : W} {χ ε δ B : ℝ} (hχ0 : 0 ≤ χ) (hχ1 : χ ≤ 1) (hg : χ ≠ 0 → g = 0)
    (he : ‖e - χ • v‖ ≤ ε * ‖v‖) (hA' : ‖A'‖ ≤ B) :
    ‖A' e‖ ≤ ‖A' v + g‖ + B * ε * ‖v‖ ∧
      (‖A' - A‖ ≤ δ → ‖A (v - e) + g‖ ≤ ‖A' v + g‖ + (B * ε + δ * (1 + ε)) * ‖v‖) := by
  have h₁ : ‖A' (e - χ • v)‖ ≤ B * (ε * ‖v‖) := A'.le_of_opNorm_le_of_le hA' he
  have hχg : χ • g = 0 := by
    by_cases h : χ = 0
    · rw [h, zero_smul]
    · rw [hg h, smul_zero]
  have hscal (c : ℝ) (h0 : 0 ≤ c) (h1 : c ≤ 1) : ‖c • (A' v + g)‖ ≤ ‖A' v + g‖ := by
    rw [norm_smul, Real.norm_of_nonneg h0]
    exact mul_le_of_le_one_left (norm_nonneg _) h1
  refine ⟨?_, fun hδ ↦ ?_⟩
  · have h : A' e = A' (e - χ • v) + χ • (A' v + g) := by
      rw [smul_add, hχg, add_zero, ← map_smul, ← map_add, sub_add_cancel]
    rw [h]
    linarith [norm_add_le (A' (e - χ • v)) (χ • (A' v + g)), hscal χ hχ0 hχ1]
  · have hve : ‖v - e‖ ≤ (1 + ε) * ‖v‖ := by
      have h : v - e = (1 - χ) • v - (e - χ • v) := by module
      rw [h]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_smul, Real.norm_of_nonneg (by linarith)]
      nlinarith [norm_nonneg v]
    have h : A (v - e) + g =
        (1 - χ) • (A' v + g) - A' (e - χ • v) - (A' - A) (v - e) := by
      have hg' : (1 - χ) • g = g := by rw [sub_smul, hχg, one_smul, sub_zero]
      rw [sub_apply, smul_add, hg', ← map_smul, add_sub_right_comm, ← map_sub,
        show (1 - χ) • v - (e - χ • v) = v - e by module]
      abel
    have h₂ := (A' - A).le_of_opNorm_le_of_le hδ hve
    rw [h]
    linarith [norm_sub_le ((1 - χ) • (A' v + g) - A' (e - χ • v)) ((A' - A) (v - e)),
      norm_sub_le ((1 - χ) • (A' v + g)) (A' (e - χ • v)),
      hscal (1 - χ) (by linarith) (by linarith)]

/-- The operator of `N` on the translate by `2 R` of an element `f` supported where the slow cutoff
does not vanish: it is that of `M'` on the transfer of `f`, up to the distance `θ` between the two
fields there. -/
private theorem norm_jetOperator_translate_le (hρ : IsWeight U ρ) (hpt : p ≠ ∞)
    (hΛ : MemLp (Φ.areaTransferCoeff (V := V) p ρ β) ∞ stripMeasure)
    (hM' : MemLp M' ∞ (areaMeasure U ρ)) (hN : MemLp N ∞ stripMeasure) {R θ : ℝ} (hθ : 0 ≤ θ)
    {f : Lp (V × V × V) p stripMeasure}
    (hf : ∀ᵐ ζ ∂stripMeasure, slowCutoff R ζ.1 = 0 → f ζ = 0)
    (hneck : ∀ᵐ ζ ∂stripMeasure, slowCutoff R ζ.1 ≠ 0 →
      ‖(M' (Φ.chart ζ)).comp (Φ.areaTransferCoeff p ρ β ζ) - N (ζ + (-(2 * R), 0))‖ ≤ θ) :
    ‖jetOperator p stripMeasure N (translateLp (2 * R) f)‖ ≤
      ‖jetOperator p (areaMeasure U ρ) M' (Φ.areaTransfer hρ hpt β f)‖ + θ * ‖f‖ := by
  have hNt : MemLp (fun ζ ↦ N (ζ + (-(2 * R), 0))) ∞ stripMeasure :=
    hN.comp_measurePreserving (measurePreserving_add_strip _)
  have hMφ : MemLp (fun ζ ↦ (M' (Φ.chart ζ)).comp (Φ.areaTransferCoeff p ρ β ζ)) ∞
      stripMeasure :=
    (hM'.comp_quasiMeasurePreserving_top
      (Φ.quasiMeasurePreserving_chart_areaMeasure hρ)).clm_comp ∞ hΛ
  have ht : jetOperator p stripMeasure N (translateLp (2 * R) f) =
      translateLp (2 * R) (jetOperator p stripMeasure (fun ζ ↦ N (ζ + (-(2 * R), 0))) f) := by
    rw [translateLp_jetOperator]
    have h (z : ℝ × ℝ) : z + (2 * R, 0) + (-(2 * R), 0) = z := by ext <;> simp
    simp only [h]
  rw [ht, LinearIsometryEquiv.norm_map, Φ.jetOperator_areaTransfer hρ hpt hΛ hM',
    LinearIsometryEquiv.norm_map]
  refine (Lp.norm_le_add_of_ae_norm_le (a := 1) (b := θ) zero_le_one hθ ?_).trans_eq
    (by rw [one_mul])
  filter_upwards [coeFn_jetOperator hNt f, coeFn_jetOperator hMφ f, hf, hneck] with ζ h₁ h₂ h₃ h₄
  rw [h₁, h₂, one_mul]
  by_cases hζ : slowCutoff R ζ.1 = 0
  · simp [h₃ hζ]
  · have h := ((M' (Φ.chart ζ)).comp (Φ.areaTransferCoeff p ρ β ζ) -
      N (ζ + (-(2 * R), 0))).le_of_opNorm_le (h₄ hζ) (f ζ)
    rw [sub_apply] at h
    linarith [norm_sub_norm_le (N (ζ + (-(2 * R), 0)) (f ζ))
      ((M' (Φ.chart ζ)).comp (Φ.areaTransferCoeff p ρ β ζ) (f ζ)),
      norm_sub_rev (N (ζ + (-(2 * R), 0)) (f ζ))
      ((M' (Φ.chart ζ)).comp (Φ.areaTransferCoeff p ρ β ζ) (f ζ))]

/-- Where the slow cutoff vanishes, so does the jet of a section cut off by it. -/
private theorem jet_slowCutoff_smul_eq_zero {ξ : ℝ × ℝ → V} (hξ : ξ ∈ testSection V U) {R : ℝ}
    {ζ : ℝ × ℝ} (h0 : slowCutoff R ζ.1 = 0) :
    StripSobolev.jet (fun ζ : ℝ × ℝ ↦ slowCutoff R ζ.1 • ξ (Φ.chart ζ)) ζ = 0 := by
  have hξφ : DifferentiableAt ℝ (ξ ∘ Φ.chart) ζ :=
    ((ConformalSobolev.mem_testSection_iff.1 hξ).1.differentiable two_ne_zero _).comp ζ
      (Φ.differentiable_chart ζ)
  refine (jet_smul_fst
    (((contDiff_slowCutoff R).differentiable two_ne_zero _).hasDerivAt) hξφ).trans ?_
  simp [h0, deriv_slowCutoff_eq_zero_of_eq_zero h0, ← Prod.zero_eq_mk]

/-- The operator of `M'` on the part `y` of `x` above the neck: it exceeds that on `x` by at most
the derivative of the cutoff. A source `g` that vanishes where the cutoff does not can be added to
the latter. -/
private theorem norm_jetOperator_le {x y : Lp (V × V × V) p (areaMeasure U ρ)}
    {g : Lp W p (areaMeasure U ρ)} {R B ε : ℝ}
    (hB : 0 ≤ B) (hε : 0 ≤ ε) (hβ : ∀ s, |deriv (slowCutoff R) s| * τ ≤ ε)
    (hM' : MemLp M' ∞ (areaMeasure U ρ)) (hMB : ∀ᵐ z ∂areaMeasure U ρ, ‖M' z‖ ≤ B)
    (hg : ∀ᵐ z ∂areaMeasure U ρ, slowCutoff R (Φ.bandCoord z).1 ≠ 0 → g z = 0)
    (hcut : ∀ᵐ z ∂areaMeasure U ρ, ‖y z - slowCutoff R (Φ.bandCoord z).1 • x z‖ ≤
      |deriv (slowCutoff R) (Φ.bandCoord z).1| * τ * ‖x z‖) :
    ‖jetOperator p (areaMeasure U ρ) M' y‖ ≤
      ‖jetOperator p (areaMeasure U ρ) M' x + g‖ + B * ε * ‖x‖ := by
  refine (Lp.norm_le_add_of_ae_norm_le (a := 1) zero_le_one (mul_nonneg hB hε) ?_).trans_eq
    (by rw [one_mul])
  filter_upwards [coeFn_jetOperator hM' x, coeFn_jetOperator hM' y, hMB, hcut, hg,
    Lp.coeFn_add (jetOperator p (areaMeasure U ρ) M' x) g] with z h₁ h₂ h₃ h₄ h₅ h₆
  rw [h₆, Pi.add_apply, h₁, h₂, one_mul]
  exact (norm_apply_sub_le_and_norm_apply_le (A := 0) (δ := 0) (slowCutoff_nonneg _ _)
    (slowCutoff_le_one _ _) h₅ (h₄.trans (mul_le_mul_of_nonneg_right (hβ _) (norm_nonneg _))) h₃).1

/-- The operator of `M` on what is left of `x` below the neck: there `M` is within `δ` of `M'`, and
above the height `R` nothing is left. A source `g` that vanishes where the cutoff does not stays
below the neck. -/
private theorem norm_jetOperator_sub_le {x y : ConformalSobolev.W1p V U ρ p}
    {g : Lp W p (areaMeasure U ρ)} {R B δ ε : ℝ}
    (hR : 0 < R) (hB : 0 ≤ B) (hδ : 0 ≤ δ) (hε : 0 ≤ ε)
    (hβ : ∀ s, |deriv (slowCutoff R) s| * τ ≤ ε)
    (hM : MemLp M ∞ (areaMeasure U ρ)) (hM' : MemLp M' ∞ (areaMeasure U ρ))
    (hMB : ∀ᵐ z ∂areaMeasure U ρ, ‖M' z‖ ≤ B)
    (hcore : ∀ᵐ z ∂areaMeasure U ρ, (Φ.bandCoord z).1 < R → ‖M' z - M z‖ ≤ δ)
    (hg : ∀ᵐ z ∂areaMeasure U ρ, slowCutoff R (Φ.bandCoord z).1 ≠ 0 → g z = 0)
    (hcut : ∀ᵐ z ∂areaMeasure U ρ, ‖(y : Lp (V × V × V) p (areaMeasure U ρ)) z -
      slowCutoff R (Φ.bandCoord z).1 • (x : Lp (V × V × V) p (areaMeasure U ρ)) z‖ ≤
        |deriv (slowCutoff R) (Φ.bandCoord z).1| * τ *
          ‖(x : Lp (V × V × V) p (areaMeasure U ρ)) z‖) :
    ‖jetOperator p (areaMeasure U ρ) M
        ((x - y : ConformalSobolev.W1p V U ρ p) : Lp (V × V × V) p (areaMeasure U ρ)) + g‖ ≤
      ‖jetOperator p (areaMeasure U ρ) M' (x : Lp (V × V × V) p (areaMeasure U ρ)) + g‖ +
        (B * ε + δ * (1 + ε)) * ‖x‖ := by
  rw [Submodule.coe_sub, ← Submodule.norm_coe x]
  refine (Lp.norm_le_add_of_ae_norm_le (a := 1) (b := B * ε + δ * (1 + ε)) zero_le_one
    (by positivity) ?_).trans_eq
    (by rw [one_mul])
  filter_upwards [coeFn_jetOperator hM' (x : Lp (V × V × V) p (areaMeasure U ρ)),
    coeFn_jetOperator hM ((x : Lp (V × V × V) p (areaMeasure U ρ)) -
      (y : Lp (V × V × V) p (areaMeasure U ρ))),
    Lp.coeFn_sub (x : Lp (V × V × V) p (areaMeasure U ρ))
      (y : Lp (V × V × V) p (areaMeasure U ρ)), hMB, hcut, hcore, hg,
    Lp.coeFn_add (jetOperator p (areaMeasure U ρ) M' (x : Lp (V × V × V) p (areaMeasure U ρ))) g,
    Lp.coeFn_add (jetOperator p (areaMeasure U ρ) M ((x : Lp (V × V × V) p (areaMeasure U ρ)) -
      (y : Lp (V × V × V) p (areaMeasure U ρ)))) g]
    with z h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉
  rw [h₈, h₉, Pi.add_apply, Pi.add_apply, h₁, h₂, h₃, Pi.sub_apply, one_mul]
  rcases lt_or_ge (Φ.bandCoord z).1 R with hz | hz
  · exact (norm_apply_sub_le_and_norm_apply_le (slowCutoff_nonneg _ _) (slowCutoff_le_one _ _) h₇
      (h₅.trans (mul_le_mul_of_nonneg_right (hβ _) (norm_nonneg _))) h₄).2 (h₆ hz)
  · -- From the height `R` on the end part is the whole section.
    have h1 := slowCutoff_eq_one hR.le hz
    rw [h1, deriv_slowCutoff_eq_zero_of_eq_one h1, abs_zero, zero_mul, zero_mul, one_smul,
      norm_le_zero_iff, sub_eq_zero] at h₅
    rw [h₅, sub_self, map_zero, h₇ (h1.trans_ne one_ne_zero), add_zero, add_zero, norm_zero]
    positivity

/-- The two estimates added up: `x` is the norm of the section, `y` that of its cylinder part, `t`
that of its transfer, `d` that of the rest, and `m`, `k` are the norms of the image under `D_{M'}`
and of the constraint. The number `s` is the norm of a stabilizing parameter. -/
private theorem lower_bound_arith {A₁ A₂ τ θ a c d m n m' k y t x s : ℝ} (hA₂ : 0 ≤ A₂)
    (hτ : 0 ≤ τ) (hy : 0 ≤ y) (h₁ : d + s ≤ A₁ * (m + a * x)) (h₂ : m' ≤ m + c * x)
    (h₃ : y ≤ A₂ * (n + k)) (h₄ : n ≤ m' + θ * y) (h₅ : t ≤ τ * y) (h₆ : x ≤ d + t)
    (hθ : A₂ * θ ≤ 1 / 2) :
    x + s ≤ (A₁ + 2 * τ * A₂) * m + (A₁ * a + 2 * τ * A₂ * c) * x + 2 * τ * A₂ * k := by
  have h₇ : y ≤ 2 * (A₂ * (m + c * x + k)) := by
    have := mul_le_mul_of_nonneg_left (by linarith : n + k ≤ m + c * x + θ * y + k) hA₂
    nlinarith
  nlinarith [mul_le_mul_of_nonneg_left h₇ hτ]

/-- The lower bound for a test section, with explicit constants: the term in `‖ξ‖` on the right has
a small coefficient when the errors `δ`, `ε` of the gluing are small. The estimate on `U` is used
for one source `g`, which vanishes where the cutoff does not, with a number `s` on the left. -/
private theorem norm_toW1p_le_of_cut [CompleteSpace V] (hρ : HasBoundedGeometry U ρ)
    (hp : 2 < p) (hpt : p ≠ ∞) (hφ : ContDiff ℝ 2 Φ.chart)
    (hφK : ∀ K ⊆ U, IsCompact K → ∃ N, ∀ ζ : ℝ × ℝ, N ≤ ζ.1 → Φ.chart ζ ∉ K)
    {Tr : CylinderSobolev.W1p V p →L[ℝ] ConformalSobolev.W1p V U ρ p}
    (hTr : ∀ y, (Tr y : Lp (V × V × V) p (areaMeasure U ρ)) =
      Φ.areaTransfer hρ.isWeight hpt β (y : Lp (V × V × V) p stripMeasure))
    (hc : ∀ ζ : ℝ × ℝ, b ≤ ζ.1 → 1 ≤ Φ.scale ζ * √(ρ (Φ.chart ζ)))
    (hΛ : MemLp (Φ.areaTransferCoeff (V := V) p ρ β) ∞ stripMeasure)
    (hτ : ∀ᵐ ζ ∂stripMeasure, ‖Φ.areaTransferCoeff (V := V) p ρ β ζ‖ ≤ τ)
    (hΛ₁ : ∀ ζ : ℝ × ℝ, b ≤ ζ.1 → Φ.areaTransferCoeff (V := V) p ρ β ζ =
      Φ.areaTransferCoeff p ρ (fun _ ↦ 1) ζ)
    (hM : MemLp M ∞ (areaMeasure U ρ)) (hM' : MemLp M' ∞ (areaMeasure U ρ))
    (hN : MemLp N ∞ stripMeasure) {A₁ A₂ B δ ε θ R s : ℝ} (hA₁ : 0 ≤ A₁) (hA₂ : 0 ≤ A₂)
    {g : Lp W p (areaMeasure U ρ)}
    (hg : ∀ᵐ z ∂areaMeasure U ρ, slowCutoff R (Φ.bandCoord z).1 ≠ 0 → g z = 0)
    (h₁ : ∀ x : ConformalSobolev.W1p V U ρ p, ‖x‖ + s ≤
      A₁ * ‖jetOperator p (areaMeasure U ρ) M (x : Lp (V × V × V) p (areaMeasure U ρ)) + g‖)
    {L : V →L[ℝ] E} {z₀ : ℝ × ℝ}
    (h₂ : ∀ y : CylinderSobolev.W1p V p,
      ‖y‖ ≤ A₂ * (‖jetOperator p stripMeasure N (y : Lp (V × V × V) p stripMeasure)‖ +
        ‖L (CylinderSobolev.continuousValue p y z₀)‖))
    (hR : 0 < R) (hRb : 2 * b ≤ R) (hRz : R ≤ z₀.1 + 2 * R)
    (hδ : 0 ≤ δ) (hθ : 0 ≤ θ) (hβ : ∀ s, |deriv (slowCutoff R) s| * τ ≤ ε)
    (hMB : ∀ᵐ z ∂areaMeasure U ρ, ‖M' z‖ ≤ B)
    (hcore : ∀ᵐ z ∂areaMeasure U ρ, (Φ.bandCoord z).1 < R → ‖M' z - M z‖ ≤ δ)
    (hneck : ∀ᵐ ζ ∂stripMeasure, slowCutoff R ζ.1 ≠ 0 →
      ‖(M' (Φ.chart ζ)).comp (Φ.areaTransferCoeff p ρ β ζ) - N (ζ + (-(2 * R), 0))‖ ≤ θ)
    (hθA : A₂ * θ ≤ 1 / 2) (ξ : ConformalSobolev.testSection V U) :
    ‖ConformalSobolev.toW1p p hρ.isWeight ξ‖ + s ≤
      (A₁ + 2 * τ * A₂) * ‖jetOperator p (areaMeasure U ρ) M' (ConformalSobolev.toW1p p hρ.isWeight
        ξ : Lp (V × V × V) p (areaMeasure U ρ)) + g‖ +
      (A₁ * (B * ε + δ * (1 + ε)) + 2 * τ * A₂ * (B * ε)) *
        ‖ConformalSobolev.toW1p p hρ.isWeight ξ‖ +
      2 * τ * A₂ * ‖L (ConformalSobolev.continuousValue p hρ
        (ConformalSobolev.toW1p p hρ.isWeight ξ) (Φ.chart (z₀ + (2 * R, 0))))‖ := by
  have hτ0 : 0 ≤ τ := nonneg_of_ae_norm_le_stripMeasure hτ
  have hB : 0 ≤ B := nonneg_of_ae_norm_le_stripMeasure
    ((Φ.quasiMeasurePreserving_chart_areaMeasure hρ.isWeight).ae hMB)
  have hε : 0 ≤ ε := (mul_nonneg (abs_nonneg _) hτ0).trans (hβ 0)
  -- The part `y` of `ξ` along the neck and beyond, as a test section of the cylinder.
  let y : CylinderSobolev.testSection V :=
    ⟨_, Φ.smul_comp_chart_mem_testSection hφ (contDiff_slowCutoff R)
      (Φ.exists_forall_eq_zero_or_chart_notMem
        (fun s hs ↦ slowCutoff_eq_zero hR (by linarith)) hφK) ξ.property⟩
  have hy : (y : ℝ × ℝ → V) = fun ζ ↦ slowCutoff R ζ.1 • (ξ : ℝ × ℝ → V) (Φ.chart ζ) := rfl
  obtain ⟨x, hx⟩ : ∃ x, x = ConformalSobolev.toW1p p hρ.isWeight ξ := ⟨_, rfl⟩
  obtain ⟨y', hy'⟩ : ∃ y', y' = CylinderSobolev.toW1p p y := ⟨_, rfl⟩
  have hcut : ∀ᵐ z ∂areaMeasure U ρ, ‖(Tr y' : Lp (V × V × V) p (areaMeasure U ρ)) z -
      slowCutoff R (Φ.bandCoord z).1 • (x : Lp (V × V × V) p (areaMeasure U ρ)) z‖ ≤
        |deriv (slowCutoff R) (Φ.bandCoord z).1| * τ *
          ‖(x : Lp (V × V × V) p (areaMeasure U ρ)) z‖ := by
    rw [hTr, hx, hy', coe_toJetClosure, ConformalSobolev.coe_toW1p]
    exact Φ.ae_norm_areaTransfer_sub_slowCutoff_smul_le hρ.isWeight hpt hc hΛ hτ hΛ₁ hR hRb ξ y hy
  -- What is left of `ξ` lies below the height `R`, where `M'` is close to `M`.
  have hP₁ := (h₁ (x - Tr y')).trans (mul_le_mul_of_nonneg_left
    (Φ.norm_jetOperator_sub_le (M := M) hR hB hδ hε hβ hM hM' hMB hcore hg hcut) hA₁)
  have hP₂ := Φ.norm_jetOperator_le hB hε hβ hM' hMB hg hcut
  -- On the cylinder, the translate of `y` obeys the estimate of the cylinder operator.
  have hyval : CylinderSobolev.continuousValue p
      (translate p (CylinderSobolev.testSection V) (2 * R) y') z₀ =
        ConformalSobolev.continuousValue p hρ x (Φ.chart (z₀ + (2 * R, 0))) := by
    rw [CylinderSobolev.continuousValue_translate hp hpt, hy',
      CylinderSobolev.coe_continuousValue_toW1p hp hpt, hy, hx,
      ConformalSobolev.coe_continuousValue_toW1p hρ hp hpt]
    simp only [Prod.fst_add]
    rw [slowCutoff_eq_one hR.le hRz, one_smul]
  have hy0 : ∀ᵐ ζ ∂stripMeasure, slowCutoff R ζ.1 = 0 →
      (y' : Lp (V × V × V) p stripMeasure) ζ = 0 := by
    rw [hy', coe_toJetClosure]
    filter_upwards [coeFn_jetLp p y] with ζ hζ h0
    rw [hζ, hy]
    exact Φ.jet_slowCutoff_smul_eq_zero ξ.property h0
  have hP₃ := h₂ (translate p (CylinderSobolev.testSection V) (2 * R) y')
  rw [LinearIsometryEquiv.norm_map, hyval, coe_translate] at hP₃
  have hP₄ := Φ.norm_jetOperator_translate_le hρ.isWeight hpt hΛ hM' hN hθ hy0 hneck
  rw [← hTr] at hP₄
  have hP₅ : ‖Tr y'‖ ≤ τ * ‖y'‖ := by
    rw [← Submodule.norm_coe, hTr, ← Submodule.norm_coe y']
    exact Φ.norm_areaTransfer_apply_le hρ.isWeight hpt hτ _
  rw [← hx]
  exact lower_bound_arith hA₂ hτ0 (norm_nonneg y') hP₁ hP₂ hP₃ hP₄ hP₅
    ((norm_add_le _ _).trans' (by rw [sub_add_cancel])) hθA

/-- The choice of the errors `δ`, `ε₀` of the gluing and of the neck length `R` that makes the
coefficients of `‖y‖` and of `‖x‖` in the lower bound at most `1 / 2`. Here `S / R` bounds the
derivative of the cutoff. -/
private theorem lower_bound_const_arith {a₁ a₂ τ S B D δ ε₀ R : ℝ} (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂)
    (hτ : 0 ≤ τ) (hD : D = a₁ + 2 * τ * a₂)
    (hδ : δ = 1 / (8 * (a₁ + (τ + 1) * a₂ + 1))) (hε₀ : ε₀ = 1 / (8 * (a₂ + 1))) (hR : 0 < R)
    (hRτ : 2 * S * τ ≤ R) (hRB : 16 * S * τ * D * B ≤ R) :
    a₂ * (δ * (τ + 1) + 2 * ε₀) ≤ 1 / 2 ∧
      a₁ * (B * (2 / R * S * τ) + δ * (1 + 2 / R * S * τ)) + 2 * τ * a₂ * (B * (2 / R * S * τ)) ≤
        1 / 2 := by
  have hδ1 : δ * (a₁ + (τ + 1) * a₂ + 1) = 1 / 8 := by rw [hδ]; field_simp
  have hε1 : ε₀ * (a₂ + 1) = 1 / 8 := by rw [hε₀]; field_simp
  have hδ0 : 0 ≤ δ := hδ ▸ by positivity
  have hε0 : 0 ≤ ε₀ := hε₀ ▸ by positivity
  obtain ⟨ε, hε⟩ : ∃ ε, ε = 2 / R * S * τ := ⟨_, rfl⟩
  have hε1' : ε ≤ 1 := by
    rw [hε, div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_one hR]
    exact hRτ
  have hεB : D * B * ε ≤ 1 / 8 := by
    have h : D * B * ε = (16 * S * τ * D * B) / R / 8 := by rw [hε]; ring
    have h' := (div_le_one hR).2 hRB
    linarith
  rw [← hε]
  constructor
  · nlinarith [mul_nonneg hδ0 ha₁]
  · have h : a₁ * δ ≤ 1 / 8 := by
      nlinarith [mul_nonneg hδ0 (mul_nonneg (by linarith : 0 ≤ τ + 1) ha₂)]
    have h' : a₁ * δ * ε ≤ 1 / 8 :=
      (mul_le_of_le_one_right (mul_nonneg ha₁ hδ0) hε1').trans h
    have e : a₁ * (B * ε + δ * (1 + ε)) + 2 * τ * a₂ * (B * ε) =
        D * B * ε + a₁ * δ + a₁ * δ * ε := by rw [hD]; ring
    rw [e]
    linarith

/-- **The lower bound of a stabilized glued operator with a constraint.** Let `2 < p < ∞`, let
`ι : S → Lᵖ(U)` be a stabilizer whose values vanish above some height of the end, let `M` be a
coefficient field on `U` with `‖x‖ + ‖σ‖ ≤ A₁ ‖D_M x + ι σ‖` on `W^{1,p}_0(U) × S`, and let `N` be
one on the cylinder with `‖y‖ ≤ A₂ (‖D_N y‖ + ‖L (y z₀)‖)` on `W^{1,p}`. Suppose that `M` along the
end, through the jet coefficient of the transfer, and `N` at `-∞` converge to the same limit `G`.
Then there are `δ > 0` and `C` such that for every large `R`, every field `M'` bounded by `B`,
within `δ` of `M` below the height `R` of the end and within `δ` of the translate of `N` by `2 R`
above it satisfies

`‖x‖ + ‖σ‖ ≤ C (‖D_{M'} x + ι σ‖ + ‖L (x (Φ.chart (z₀ + (2 R, 0))))‖)`

for all `x ∈ W^{1,p}_0(U)` and `σ ∈ S`. For `ι = 0` on the zero space this is a lower bound for
`D_{M'}` itself. The map `Tr` is the transfer of `W^{1,p}` of the cylinder to `W^{1,p}_0(U)` with
cutoff `β`, which from the height `b` on is the change of coordinates (`hΛ₁`). -/
theorem exists_forall_ge_norm_add_norm_le_coprod_jetOperator_endGluing [CompleteSpace V]
    {S : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S] (hρ : HasBoundedGeometry U ρ)
    (hp : 2 < p) (hpt : p ≠ ∞) (hφ : ContDiff ℝ 2 Φ.chart)
    (hφK : ∀ K ⊆ U, IsCompact K → ∃ N, ∀ ζ : ℝ × ℝ, N ≤ ζ.1 → Φ.chart ζ ∉ K)
    {Tr : CylinderSobolev.W1p V p →L[ℝ] ConformalSobolev.W1p V U ρ p}
    (hTr : ∀ y, (Tr y : Lp (V × V × V) p (areaMeasure U ρ)) =
      Φ.areaTransfer hρ.isWeight hpt β (y : Lp (V × V × V) p stripMeasure))
    (hc : ∀ ζ : ℝ × ℝ, b ≤ ζ.1 → 1 ≤ Φ.scale ζ * √(ρ (Φ.chart ζ)))
    (hΛ : MemLp (Φ.areaTransferCoeff (V := V) p ρ β) ∞ stripMeasure)
    (hΛ₁ : ∀ ζ : ℝ × ℝ, b ≤ ζ.1 → Φ.areaTransferCoeff (V := V) p ρ β ζ =
      Φ.areaTransferCoeff p ρ (fun _ ↦ 1) ζ)
    (hM : MemLp M ∞ (areaMeasure U ρ)) (hN : MemLp N ∞ stripMeasure)
    {G : ℝ → V × V × V →L[ℝ] W}
    (hMG : TendstoUniformlyOn (fun s t ↦ (M (Φ.chart (s, t))).comp
      (Φ.areaTransferCoeff p ρ (fun _ ↦ 1) (s, t))) G atTop (Icc 0 1))
    (hNG : TendstoUniformlyOn (Function.curry N) G atBot (Icc 0 1))
    {ι : S →L[ℝ] Lp W p (areaMeasure U ρ)} {T : ℝ}
    (hι : ∀ σ, ∀ᵐ z ∂areaMeasure U ρ, T ≤ (Φ.bandCoord z).1 → ι σ z = 0) {A₁ A₂ : ℝ}
    (h₁ : ∀ (x : ConformalSobolev.W1p V U ρ p) (σ : S), ‖x‖ + ‖σ‖ ≤
      A₁ * ‖jetOperator p (areaMeasure U ρ) M (x : Lp (V × V × V) p (areaMeasure U ρ)) + ι σ‖)
    {L : V →L[ℝ] E} {z₀ : ℝ × ℝ}
    (h₂ : ∀ y : CylinderSobolev.W1p V p,
      ‖y‖ ≤ A₂ * (‖jetOperator p stripMeasure N (y : Lp (V × V × V) p stripMeasure)‖ +
        ‖L (CylinderSobolev.continuousValue p y z₀)‖)) (B : ℝ) :
    ∃ δ > 0, ∃ R₀ C : ℝ, ∀ R ≥ R₀, ∀ M' : ℝ × ℝ → V × V × V →L[ℝ] W,
      MemLp M' ∞ (areaMeasure U ρ) →
      (∀ᵐ z ∂areaMeasure U ρ, ‖M' z‖ ≤ B) →
      (∀ᵐ z ∂areaMeasure U ρ, (Φ.bandCoord z).1 < R → ‖M' z - M z‖ ≤ δ) →
      (∀ᵐ ζ ∂stripMeasure, R ≤ ζ.1 →
        ‖(M' (Φ.chart ζ)).comp (Φ.areaTransferCoeff p ρ (fun _ ↦ 1) ζ) -
          N (ζ.1 - 2 * R, ζ.2)‖ ≤ δ) →
      ∀ (x : ConformalSobolev.W1p V U ρ p) (σ : S),
        ‖x‖ + ‖σ‖ ≤ C * (‖jetOperator p (areaMeasure U ρ) M'
          (x : Lp (V × V × V) p (areaMeasure U ρ)) + ι σ‖ +
            ‖L (ConformalSobolev.continuousValue p hρ x (Φ.chart (z₀ + (2 * R, 0))))‖) := by
  obtain ⟨K, hK⟩ := Real.smoothTransition.exists_forall_norm_deriv_le
  obtain ⟨τ, hτ0, hτ⟩ : ∃ τ : ℝ, 0 ≤ τ ∧
      ∀ᵐ ζ ∂stripMeasure, ‖Φ.areaTransferCoeff (V := V) p ρ β ζ‖ ≤ τ :=
    ⟨_, lpNorm_nonneg, ae_le_lpNorm_exponent_top hΛ⟩
  obtain ⟨a₁, ha₁⟩ : ∃ a, a = |A₁| := ⟨_, rfl⟩
  obtain ⟨a₂, ha₂⟩ : ∃ a, a = |A₂| := ⟨_, rfl⟩
  obtain ⟨B', hB'⟩ : ∃ B', B' = |B| := ⟨_, rfl⟩
  obtain ⟨ha₁0, ha₂0⟩ : 0 ≤ a₁ ∧ 0 ≤ a₂ := ⟨ha₁ ▸ abs_nonneg _, ha₂ ▸ abs_nonneg _⟩
  obtain ⟨D, hD⟩ : ∃ D, D = a₁ + 2 * τ * a₂ := ⟨_, rfl⟩
  have hD0 : 0 ≤ D := hD ▸ by positivity
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = 1 / (8 * (a₁ + (τ + 1) * a₂ + 1)) := ⟨_, rfl⟩
  obtain ⟨ε₀, hε₀⟩ : ∃ ε : ℝ, ε = 1 / (8 * (a₂ + 1)) := ⟨_, rfl⟩
  have hδ0 : 0 < δ := hδ ▸ by positivity
  have hε₀0 : 0 < ε₀ := hε₀ ▸ by positivity
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.1 (Metric.tendstoUniformlyOn_iff.1 hMG ε₀ hε₀0)
  obtain ⟨T₂, hT₂⟩ := eventually_atBot.1 (Metric.tendstoUniformlyOn_iff.1 hNG ε₀ hε₀0)
  refine ⟨δ, hδ0, max (max (max 1 (2 * b)) (max (2 * T₁) (-T₂)))
    (max (max (-z₀.1) (2 * T)) (max (2 * K * τ) (16 * K * τ * D * B'))), 4 * D,
    fun R hR M' hM' hMB hcore hend x σ ↦ ?_⟩
  simp only [ge_iff_le, max_le_iff] at hR
  obtain ⟨⟨⟨hR1, hRb⟩, hRT₁, hRT₂⟩, ⟨hRz, hRT⟩, hRτ, hRB⟩ := hR
  have hR0 : 0 < R := by linarith
  have hβ (s : ℝ) : |deriv (slowCutoff R) s| * τ ≤ 2 / R * K * τ :=
    mul_le_mul_of_nonneg_right (abs_deriv_slowCutoff_le hR0 hK s) hτ0
  have hneck := Φ.ae_norm_comp_sub_le (Φ.quasiMeasurePreserving_chart_areaMeasure hρ.isWeight) hΛ₁
    hτ (M := M) hR0 hRb hRT₁ hRT₂ hδ0.le hT₁ hT₂ hcore hend
  obtain ⟨hθ, hsmall⟩ := lower_bound_const_arith ha₁0 ha₂0 hτ0 hD hδ hε₀ hR0 hRτ hRB
  -- The values of the stabilizer vanish where the cutoff does not.
  have hσ : ∀ᵐ z ∂areaMeasure U ρ, slowCutoff R (Φ.bandCoord z).1 ≠ 0 → ι σ z = 0 :=
    (hι σ).mono fun z hz h ↦ hz (by
      have := lt_of_not_ge fun h' ↦ h (slowCutoff_eq_zero hR0 h')
      linarith)
  refine ConformalSobolev.W1p_induction p hρ.isWeight (isClosed_le (by fun_prop)
    (continuous_const.mul (Continuous.add (by fun_prop) (L.continuous.comp
      ((BoundedContinuousFunction.evalCLM ℝ _).continuous.comp
        (ConformalSobolev.continuousValue p hρ).continuous)).norm))) (fun ξ ↦ ?_) x
  have key := Φ.norm_toW1p_le_of_cut hρ hp hpt hφ hφK hTr hc hΛ hτ hΛ₁ hM hM' hN ha₁0 ha₂0 hσ
    (fun x ↦ (h₁ x σ).trans (mul_le_mul_of_nonneg_right (ha₁ ▸ le_abs_self _) (norm_nonneg _)))
    (fun y ↦ (h₂ y).trans (mul_le_mul_of_nonneg_right (ha₂ ▸ le_abs_self _) (by positivity)))
    hR0 hRb (by linarith) hδ0.le (by positivity) hβ
    (hMB.mono fun z hz ↦ hz.trans (hB' ▸ le_abs_self _)) hcore hneck hθ ξ
  have hx := mul_le_mul_of_nonneg_right hsmall (norm_nonneg
    (ConformalSobolev.toW1p p hρ.isWeight ξ))
  rw [← hD] at key
  have hLn := norm_nonneg (L (ConformalSobolev.continuousValue p hρ
    (ConformalSobolev.toW1p p hρ.isWeight ξ) (Φ.chart (z₀ + (2 * R, 0)))))
  have h2 : 2 * τ * a₂ ≤ D := by linarith
  have hm := mul_nonneg hD0 (norm_nonneg (jetOperator p (areaMeasure U ρ) M'
    (ConformalSobolev.toW1p p hρ.isWeight ξ : Lp (V × V × V) p (areaMeasure U ρ)) + ι σ))
  linarith [mul_le_mul_of_nonneg_right h2 hLn, mul_nonneg hD0 hLn, norm_nonneg σ]

/-- The operator of `M'` on the transfer of an element `g` of the kernel of the translate of `N` by
`2 R`: where the slow cutoff does not vanish the two fields differ by at most `θ`, and elsewhere
only the part of `g` below the height `R` contributes. -/
private theorem norm_jetOperator_areaTransfer_le_of_jetOperator_eq_zero (hρ : IsWeight U ρ)
    (hpt : p ≠ ∞) (hΛ : MemLp (Φ.areaTransferCoeff (V := V) p ρ β) ∞ stripMeasure)
    (hτ : ∀ᵐ ζ ∂stripMeasure, ‖Φ.areaTransferCoeff (V := V) p ρ β ζ‖ ≤ τ)
    (hM' : MemLp M' ∞ (areaMeasure U ρ)) (hN : MemLp N ∞ stripMeasure) {B R θ : ℝ} (hR : 0 < R)
    (hθ : 0 ≤ θ) (hMB : ∀ᵐ z ∂areaMeasure U ρ, ‖M' z‖ ≤ B)
    (hneck : ∀ᵐ ζ ∂stripMeasure, slowCutoff R ζ.1 ≠ 0 →
      ‖(M' (Φ.chart ζ)).comp (Φ.areaTransferCoeff p ρ β ζ) - N (ζ + (-(2 * R), 0))‖ ≤ θ)
    {g : Lp (V × V × V) p stripMeasure}
    (hg : jetOperator p stripMeasure (fun ζ ↦ N (ζ + (-(2 * R), 0))) g = 0) :
    ‖jetOperator p (areaMeasure U ρ) M' (Φ.areaTransfer hρ hpt β g)‖ ≤
      θ * ‖g‖ + |B| * τ * ‖Lp.indicatorMultiplication ℝ p
        (measurableSet_le measurable_fst measurable_const :
          MeasurableSet {z : ℝ × ℝ | z.1 ≤ R}) g‖ := by
  have hτ0 : 0 ≤ τ := nonneg_of_ae_norm_le_stripMeasure hτ
  have hφ := Φ.quasiMeasurePreserving_chart_areaMeasure hρ
  have hNt : MemLp (fun ζ ↦ N (ζ + (-(2 * R), 0))) ∞ stripMeasure :=
    hN.comp_measurePreserving (measurePreserving_add_strip _)
  rw [Φ.jetOperator_areaTransfer hρ hpt hΛ hM', LinearIsometryEquiv.norm_map]
  refine Lp.norm_le_add_of_ae_norm_le hθ (by positivity) ?_
  filter_upwards [coeFn_jetOperator ((hM'.comp_quasiMeasurePreserving_top hφ).clm_comp ∞ hΛ) g,
    coeFn_jetOperator hNt g, hg ▸ Lp.coeFn_zero W p stripMeasure, hneck, hφ.ae hMB,
    Lp.indicatorMultiplication_ae (𝕜 := ℝ) (measurableSet_le measurable_fst measurable_const :
      MeasurableSet {z : ℝ × ℝ | z.1 ≤ R}) g, hτ] with ζ h₁ h₂ h₃ h₄ h₅ h₆ h₇
  refine (congrArg norm h₁).le.trans ?_
  rw [h₆, Function.comp_apply]
  by_cases hζ : slowCutoff R ζ.1 = 0
  · have hζR : ζ.1 ≤ R := le_of_not_gt fun h ↦ by
      rw [slowCutoff_eq_one hR.le h.le] at hζ
      exact one_ne_zero hζ
    rw [indicator_of_mem (by exact hζR)]
    refine (((M' (Φ.chart ζ)).comp (Φ.areaTransferCoeff p ρ β ζ)).le_of_opNorm_le
      ((ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul (h₅.trans (le_abs_self B))
        h₇ (norm_nonneg _) (abs_nonneg _))) _).trans (le_add_of_nonneg_left (by positivity))
  · rw [h₂] at h₃
    have h := ((M' (Φ.chart ζ)).comp (Φ.areaTransferCoeff p ρ β ζ) -
      N (ζ + (-(2 * R), 0))).le_of_opNorm_le (h₄ hζ) (g ζ)
    rw [sub_apply, h₃, Pi.zero_apply, sub_zero] at h
    exact h.trans (le_add_of_nonneg_right (by positivity))

/-- **The approximate kernel of a glued operator.** Let `f` lie in the kernel of the operator of a
coefficient field `N` on the cylinder, and let `M` be a coefficient field on `U` that along the end,
through the jet coefficient of the transfer, has the same limit `G` as `N` at `-∞`. For every
`ε > 0` there is `δ > 0` such that for every large `R`, every field `M'` bounded by `B`, within `δ`
of `M` below the height `R` of the end and within `δ` of the translate of `N` by `2 R` above it
maps the transfer to `U` of the translate of `f` by `2 R` to an element of norm at most `ε`. -/
theorem exists_forall_ge_norm_jetOperator_areaTransfer_translateLp_le (hρ : IsWeight U ρ)
    (hpt : p ≠ ∞) (hΛ : MemLp (Φ.areaTransferCoeff (V := V) p ρ β) ∞ stripMeasure)
    (hΛ₁ : ∀ ζ : ℝ × ℝ, b ≤ ζ.1 → Φ.areaTransferCoeff (V := V) p ρ β ζ =
      Φ.areaTransferCoeff p ρ (fun _ ↦ 1) ζ)
    (hN : MemLp N ∞ stripMeasure) {G : ℝ → V × V × V →L[ℝ] W}
    (hMG : TendstoUniformlyOn (fun s t ↦ (M (Φ.chart (s, t))).comp
      (Φ.areaTransferCoeff p ρ (fun _ ↦ 1) (s, t))) G atTop (Icc 0 1))
    (hNG : TendstoUniformlyOn (Function.curry N) G atBot (Icc 0 1))
    {f : Lp (V × V × V) p stripMeasure} (hf : jetOperator p stripMeasure N f = 0) (B : ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∃ R₀ : ℝ, ∀ R ≥ R₀, ∀ M' : ℝ × ℝ → V × V × V →L[ℝ] W,
      MemLp M' ∞ (areaMeasure U ρ) →
      (∀ᵐ z ∂areaMeasure U ρ, ‖M' z‖ ≤ B) →
      (∀ᵐ z ∂areaMeasure U ρ, (Φ.bandCoord z).1 < R → ‖M' z - M z‖ ≤ δ) →
      (∀ᵐ ζ ∂stripMeasure, R ≤ ζ.1 →
        ‖(M' (Φ.chart ζ)).comp (Φ.areaTransferCoeff p ρ (fun _ ↦ 1) ζ) -
          N (ζ.1 - 2 * R, ζ.2)‖ ≤ δ) →
      ‖jetOperator p (areaMeasure U ρ) M'
        (Φ.areaTransfer hρ hpt β (translateLp (-(2 * R)) f))‖ ≤ ε := by
  obtain ⟨τ, hτ0, hτ⟩ : ∃ τ : ℝ, 0 ≤ τ ∧
      ∀ᵐ ζ ∂stripMeasure, ‖Φ.areaTransferCoeff (V := V) p ρ β ζ‖ ≤ τ :=
    ⟨_, lpNorm_nonneg, ae_le_lpNorm_exponent_top hΛ⟩
  obtain ⟨ε₀, hε₀⟩ : ∃ ε₀, ε₀ = ε / (6 * (‖f‖ + 1)) := ⟨_, rfl⟩
  obtain ⟨η, hη⟩ : ∃ η, η = ε / (2 * (|B| * τ * ‖f‖ + 1)) := ⟨_, rfl⟩
  have hε₀0 : 0 < ε₀ := hε₀ ▸ by positivity
  have hη0 : 0 < η := hη ▸ by positivity
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.1 (Metric.tendstoUniformlyOn_iff.1 hMG ε₀ hε₀0)
  obtain ⟨T₂, hT₂⟩ := eventually_atBot.1 (Metric.tendstoUniformlyOn_iff.1 hNG ε₀ hε₀0)
  obtain ⟨T₃, hT₃⟩ := eventually_atTop.1
    (eventually_forall_norm_indicatorMultiplication_le hpt (Submodule.span ℝ {f}) hη0).2
  refine ⟨ε₀ / (τ + 1), by positivity, max (max 1 (2 * b)) (max (max (2 * T₁) (-T₂)) T₃),
    fun R hR M' hM' hMB hcore hend ↦ ?_⟩
  simp only [ge_iff_le, max_le_iff] at hR
  obtain ⟨⟨hR1, hRb⟩, ⟨hRT₁, hRT₂⟩, hRT₃⟩ := hR
  have hR0 : 0 < R := by linarith
  have hneck := Φ.ae_norm_comp_sub_le (Φ.quasiMeasurePreserving_chart_areaMeasure hρ) hΛ₁
    hτ (M := M) hR0 hRb hRT₁ hRT₂ (by positivity) hT₁ hT₂
    hcore hend
  rw [div_mul_cancel₀ _ (by positivity)] at hneck
  -- The translate of `f` is a kernel element of the translated field, with a small tail.
  have h0 := translateLp_jetOperator (M := N) (-(2 * R)) f
  rw [hf, map_zero] at h0
  have htail := translateLp_indicatorMultiplication (p := p)
    (measurableSet_le measurable_fst measurable_const : MeasurableSet {z : ℝ × ℝ | z.1 ≤ -R})
    (measurableSet_le measurable_fst measurable_const : MeasurableSet {z : ℝ × ℝ | z.1 ≤ R})
    (-(2 * R)) (fun z ↦ by
      simp only [mem_ofPred_eq, Prod.fst_add]
      constructor <;> intro h <;> linarith) f
  have hsmall := hT₃ R hRT₃ f (Submodule.mem_span_singleton_self f)
  rw [← LinearIsometryEquiv.norm_map (translateLp (-(2 * R))), htail] at hsmall
  set g := translateLp (-(2 * R)) f
  have hg : ‖g‖ = ‖f‖ := LinearIsometryEquiv.norm_map _ f
  refine (Φ.norm_jetOperator_areaTransfer_le_of_jetOperator_eq_zero hρ hpt hΛ hτ hM' hN hR0
    (by positivity) hMB hneck h0.symm).trans ?_
  rw [hg]
  have e₁ : ε₀ * (‖f‖ + 1) = ε / 6 := by rw [hε₀]; field_simp
  have e₂ : η * (|B| * τ * ‖f‖ + 1) = ε / 2 := by rw [hη]; field_simp
  have := mul_le_mul_of_nonneg_left hsmall (by positivity : 0 ≤ |B| * τ)
  nlinarith

end LowerBound

end ConformalBandChart

end TauCeti
