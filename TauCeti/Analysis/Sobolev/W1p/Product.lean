/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.W1p.Basic
import TauCeti.Analysis.Sobolev.WeakDeriv.Bilinear.Holder
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Products of bounded functions in `W^{1,p}(Ω)`

Let `Ω` be an open subset of a finite-dimensional real inner product space `E` with an additive
Haar measure, and let `1 < p ≤ ∞`. If `u, v ∈ W^{1,p}(Ω)` are bounded, `|u| ≤ R` and `|v| ≤ S`
almost everywhere on `Ω`, then their product is again in `W^{1,p}(Ω)`, with the Leibniz rule

`∇(u v) = u ∇v + v ∇u`,

and with the product estimate

`‖u v‖_{W^{1,p}} ≤ R ‖v‖_{W^{1,p}} + ‖u‖_{W^{1,p}} S`.

The constant is `1`, for the graph norm `‖(u, ∇u)‖_{Lᵖ}` of `W^{1,p}(Ω)` with the Euclidean norm on
the jet `(u, ∇u) ∈ ℝ × E`. Neither `Ω` nor its boundary is restricted.

This is the first-order case of the tame product estimate
`‖f g‖_{Hˢ} ≤ C (‖f‖_∞ ‖g‖_{Hˢ} + ‖f‖_{Hˢ} ‖g‖_∞)` on the Bessel-potential spaces
(`TemperedDistribution.exists_norm_toBesselPotentialSpace_smul_le`), and of the Moser estimate in
`W^{k,p}(E)` (`TauCeti.Wkp.exists_value_ae_eq_mul_and_norm_le_of_ae_bound`), both of which come
with unspecified constants: at `s = 1`, in the norm of `W^{1,2}`, which is equivalent to that of
`H¹`, the estimate holds with constant `1`.

## Main declarations

* `TauCeti.W1p.hasWeakFDerivOn_mul_of_ae_bound`: the weak Leibniz rule for bounded elements of
  `W^{1,p}(Ω)`.
* `TauCeti.W1p.exists_value_gradient_ae_eq_mul_and_norm_le_of_ae_bound`: the product lies in
  `W^{1,p}(Ω)`, with weak gradient `u ∇v + v ∇u` and the product estimate with constant `1`.

## The argument

The Leibniz rule is `TauCeti.HasWeakFDerivOn.bilin_of_memLp`, which needs the factors and their
derivatives only in Hölder-dual exponents on compact subsets of `Ω`: the gradients lie in `L^r`
there for `r = min p 2 > 1`, and the bounded values in every finite exponent. For the estimate,
pointwise

`(u v, u ∇v + v ∇u) = u (v, ∇v) + v (0, ∇u)`,

so the jet of `u v` is at most `|u|` times the jet of `v` plus `|v|` times the jet of `u`, and
Hölder's inequality with exponents `∞` and `p` integrates this bound.

## References

* L. C. Evans, *Partial Differential Equations*, 2nd ed., §5.2.3 (the product rule in `W^{1,p}`).
-/

public section

namespace TauCeti

open MeasureTheory TopologicalSpace
open scoped ENNReal InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]
  {Omega : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The jet of a product: `‖(a b, a g_b + b g_a)‖ ≤ |a| ‖(b, g_b)‖ + |b| ‖(a, g_a)‖` in the
Euclidean norm of `ℝ × E`. -/
private theorem norm_toLp_mul_le (a b : ℝ) (ga gb : E) :
    ‖WithLp.toLp 2 (a * b, a • gb + b • ga)‖ ≤
      ‖a‖ * ‖WithLp.toLp 2 (b, gb)‖ + ‖b‖ * ‖WithLp.toLp 2 (a, ga)‖ := by
  have hsplit : WithLp.toLp 2 (a * b, a • gb + b • ga) =
      a • WithLp.toLp 2 (b, gb) + b • WithLp.toLp 2 ((0 : ℝ), ga) := by
    rw [← WithLp.toLp_smul, ← WithLp.toLp_smul, ← WithLp.toLp_add]
    simp [smul_eq_mul]
  have hzero : ‖WithLp.toLp 2 ((0 : ℝ), ga)‖ ≤ ‖WithLp.toLp 2 (a, ga)‖ := by
    rw [WithLp.prod_norm_eq_of_L2, WithLp.prod_norm_eq_of_L2]
    exact Real.sqrt_le_sqrt (by simpa using sq_nonneg a)
  rw [hsplit]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul]
  gcongr

/-- **The weak Leibniz rule for bounded elements of `W^{1,p}(Ω)`.** Let `1 < p ≤ ∞` and let
`u, v ∈ W^{1,p}(Ω)` be essentially bounded on `Ω`. Then `u v` has the weak derivative
`⟪u ∇v + v ∇u, ·⟫` on `Ω`. -/
theorem W1p.hasWeakFDerivOn_mul_of_ae_bound (hp : 1 < p) (u v : W1p mu Omega p) {R S : ℝ}
    (hu : ∀ᵐ x ∂mu.restrict Omega, ‖W1p.value u x‖ ≤ R)
    (hv : ∀ᵐ x ∂mu.restrict Omega, ‖W1p.value v x‖ ≤ S) :
    HasWeakFDerivOn mu Omega (fun x ↦ W1p.value u x * W1p.value v x)
      (fun x ↦
        innerSL ℝ (W1p.value u x • W1p.gradient v x + W1p.value v x • W1p.gradient u x)) := by
  -- Local exponents: the gradients in `L^r` with `r = min p 2`, the bounded values in the
  -- conjugate exponent `s ≥ 2`.
  set r : ℝ≥0∞ := min p 2
  set s : ℝ≥0∞ := r.conjExponent
  have hr1 : 1 < r := lt_min hp ENNReal.one_lt_two
  have hr2 : r ≤ 2 := min_le_right _ _
  have hr : r ≠ ∞ := (hr2.trans_lt ENNReal.ofNat_lt_top).ne
  let _ : Fact (1 ≤ r) := ⟨hr1.le⟩
  have hs : s ≠ ∞ := (ENNReal.HolderConjugate.ne_top_iff_ne_one s r).2 hr1.ne'
  let _ : Fact (1 ≤ s) := ⟨ENNReal.HolderConjugate.one_le s r⟩
  have hsr : s⁻¹ + r⁻¹ = 1 := ENNReal.HolderConjugate.inv_add_inv_eq_one s r
  have hss : s⁻¹ + s⁻¹ ≤ 1 := by
    have hsr' : s⁻¹ ≤ r⁻¹ := by
      rw [← ENNReal.HolderConjugate.one_sub_inv r s, tsub_le_iff_right]
      calc (1 : ℝ≥0∞) = 2⁻¹ + 2⁻¹ := ENNReal.inv_two_add_inv_two.symm
        _ ≤ r⁻¹ + r⁻¹ := add_le_add (ENNReal.inv_le_inv.2 hr2) (ENNReal.inv_le_inv.2 hr2)
    exact (add_le_add le_rfl hsr').trans hsr.le
  -- The local integrability that the weak Leibniz rule needs.
  have hloc : ∀ (f : W1p mu Omega p) {M : ℝ}, (∀ᵐ x ∂mu.restrict Omega, ‖W1p.value f x‖ ≤ M) →
      (∀ K, IsCompact K → K ⊆ Omega → MemLp (W1p.value f) s (mu.restrict K)) ∧
      ∀ K, IsCompact K → K ⊆ Omega →
        MemLp (fun x ↦ innerSL ℝ (W1p.gradient f x)) r (mu.restrict K) := by
    intro f M hf
    refine ⟨fun K hK hKΩ ↦ ?_, fun K hK hKΩ ↦ ?_⟩ <;>
      have : IsFiniteMeasure (mu.restrict K) := isFiniteMeasure_restrict.2 hK.measure_lt_top.ne
    · exact MemLp.of_bound ((Lp.aestronglyMeasurable _).mono_measure
        (Measure.restrict_mono hKΩ le_rfl)) M (ae_restrict_of_ae_restrict_of_subset hKΩ hf)
    · exact ((innerSL ℝ).comp_memLp' (Lp.memLp (W1p.gradient f))).mono_measure
        (Measure.restrict_mono hKΩ le_rfl) |>.mono_exponent (min_le_left _ _)
  obtain ⟨hup, hDup⟩ := hloc u hu
  obtain ⟨hvq, hDvq⟩ := hloc v hv
  have hweak := (W1p.hasWeakFDerivOn u).bilin_of_memLp (ContinuousLinearMap.mul ℝ ℝ) hs hr hs hr
    hss ((add_comm _ _).trans hsr).le hsr.le (W1p.hasWeakFDerivOn v) hup hDup hvq hDvq
  simp only [ContinuousLinearMap.mul_apply'] at hweak
  refine hweak.congr_ae_deriv (Filter.Eventually.of_forall fun x ↦ ?_)
  ext y
  simp only [ContinuousLinearMap.precompR_apply, ContinuousLinearMap.compL_apply, add_apply,
    ContinuousLinearMap.precompL_apply, coe_innerSL_apply, ContinuousLinearMap.mul_apply',
    ContinuousLinearMap.comp_apply, map_add, map_smul, smul_apply, smul_eq_mul]
  ring

omit [FiniteDimensional ℝ E] in
/-- If the jet of `w` is pointwise at most `|u|` times the jet of `v` plus `|v|` times the jet of
`u`, and `|u| ≤ R`, `|v| ≤ S`, then `‖w‖ ≤ R ‖v‖ + ‖u‖ S`. -/
private theorem W1p.norm_le_of_ae_norm_le {u v w : W1p mu Omega p} {R S : ℝ}
    (hu : ∀ᵐ x ∂mu.restrict Omega, ‖W1p.value u x‖ ≤ R)
    (hv : ∀ᵐ x ∂mu.restrict Omega, ‖W1p.value v x‖ ≤ S)
    (hjet : ∀ᵐ x ∂mu.restrict Omega, ‖(w : Sobolev1JetLp mu Omega p) x‖ ≤
      ‖W1p.value u x‖ * ‖(v : Sobolev1JetLp mu Omega p) x‖ +
        ‖W1p.value v x‖ * ‖(u : Sobolev1JetLp mu Omega p) x‖) :
    ‖w‖ ≤ R * ‖v‖ + ‖u‖ * S := by
  rcases eq_or_ne (mu.restrict (Omega : Set E)) 0 with h0 | h0
  · -- On a null set every norm vanishes.
    have hnull : ∀ f : W1p mu Omega p, ‖f‖ = 0 := fun f ↦ by
      have h := Lp.norm_le_add_of_ae_norm_le le_rfl le_rfl
        (f := (f : Sobolev1JetLp mu Omega p)) (g := (f : Sobolev1JetLp mu Omega p))
        (h := (f : Sobolev1JetLp mu Omega p)) (by rw [ae_eq_bot.2 h0]; exact Filter.eventually_bot)
      simp only [zero_mul, add_zero] at h
      exact le_antisymm h (norm_nonneg _)
    simp [hnull]
  · have := ae_neBot.2 h0
    have hle : ∀ᵐ x ∂mu.restrict Omega, ‖(w : Sobolev1JetLp mu Omega p) x‖ ≤
        R * ‖(v : Sobolev1JetLp mu Omega p) x‖ + S * ‖(u : Sobolev1JetLp mu Omega p) x‖ := by
      filter_upwards [hjet, hu, hv] with x hx hux hvx
      exact hx.trans (by gcongr)
    simpa [mul_comm S] using Lp.norm_le_add_of_ae_norm_le
      ((norm_nonneg _).trans hu.exists.choose_spec) ((norm_nonneg _).trans hv.exists.choose_spec)
      hle

/-- **The product of two bounded elements of `W^{1,p}(Ω)`.** Let `1 < p ≤ ∞` and let
`u, v ∈ W^{1,p}(Ω)` with `|u| ≤ R` and `|v| ≤ S` almost everywhere on `Ω`. Then the product
`u v` is the value of some `w ∈ W^{1,p}(Ω)` with weak gradient `u ∇v + v ∇u`, and

`‖w‖ ≤ R ‖v‖ + ‖u‖ S`.

This is the product estimate of `W^{1,p}(Ω) ∩ L^∞(Ω)` with constant `1`. -/
theorem W1p.exists_value_gradient_ae_eq_mul_and_norm_le_of_ae_bound (hp : 1 < p)
    (u v : W1p mu Omega p) {R S : ℝ} (hu : ∀ᵐ x ∂mu.restrict Omega, ‖W1p.value u x‖ ≤ R)
    (hv : ∀ᵐ x ∂mu.restrict Omega, ‖W1p.value v x‖ ≤ S) :
    ∃ w : W1p mu Omega p,
      W1p.value w =ᵐ[mu.restrict Omega] (fun x ↦ W1p.value u x * W1p.value v x) ∧
      W1p.gradient w =ᵐ[mu.restrict Omega]
        (fun x ↦ W1p.value u x • W1p.gradient v x + W1p.value v x • W1p.gradient u x) ∧
      ‖w‖ ≤ R * ‖v‖ + ‖u‖ * S := by
  -- The value and the gradient of the product lie in `Lᵖ(Ω)`.
  have hval : MemLp (fun x ↦ W1p.value u x * W1p.value v x) p (mu.restrict Omega) := by
    refine MemLp.of_le ((Lp.memLp (W1p.value v)).norm.const_mul R)
      ((Lp.aestronglyMeasurable _).mul (Lp.aestronglyMeasurable _)) ?_
    filter_upwards [hu] with x hx
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_right hx (norm_nonneg _)).trans (le_abs_self _)
  set g : E → E := fun x ↦ W1p.value u x • W1p.gradient v x + W1p.value v x • W1p.gradient u x
  have hgrad : MemLp g p (mu.restrict Omega) := by
    refine MemLp.of_le (((Lp.memLp (W1p.gradient v)).norm.const_mul R).add
      ((Lp.memLp (W1p.gradient u)).norm.const_mul S))
      (((Lp.aestronglyMeasurable _).smul (Lp.aestronglyMeasurable _)).add
        ((Lp.aestronglyMeasurable _).smul (Lp.aestronglyMeasurable _))) ?_
    filter_upwards [hu, hv] with x hux hvx
    refine (norm_add_le _ _).trans (le_trans ?_ (le_abs_self _))
    rw [norm_smul, norm_smul]
    exact add_le_add (mul_le_mul_of_nonneg_right hux (norm_nonneg _))
      (mul_le_mul_of_nonneg_right hvx (norm_nonneg _))
  obtain ⟨w, hwv, hwg⟩ := W1p.exists_value_gradient_ae_eq_of_hasWeakFDerivOn hval
    ((innerSL ℝ).comp_memLp' hgrad) (W1p.hasWeakFDerivOn_mul_of_ae_bound hp u v hu hv)
  have hwg' : W1p.gradient w =ᵐ[mu.restrict Omega] g := hwg.mono fun x hx ↦ by
    rw [hx, LinearIsometryEquiv.symm_apply_eq]
    ext
    simp
  refine ⟨w, hwv, hwg', W1p.norm_le_of_ae_norm_le hu hv ?_⟩
  -- Pointwise, `(u v, u ∇v + v ∇u) = u (v, ∇v) + v (0, ∇u)`.
  filter_upwards [W1p.coe_ae_eq_toLp_value_gradient w, W1p.coe_ae_eq_toLp_value_gradient u,
    W1p.coe_ae_eq_toLp_value_gradient v, hwv, hwg'] with x hw hu' hv' hwvx hwgx
  rw [hw, hu', hv', hwvx, hwgx]
  exact norm_toLp_mul_le _ _ _ _

end TauCeti
