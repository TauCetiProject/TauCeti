/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Pregluing.DomainDependent.Basic
public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Section
import TauCeti.Analysis.Calculus.MeanValue

/-!
# Gluing Floer cylinders broken at an orbit

Let `(V, ω)` be a finite-dimensional symplectic vector space, `H_t` a Hamiltonian and `J_t(y)` a
family of endomorphisms, both of period one in `t`, and let `x` be a one-periodic orbit of
`X_{H_t}`. Let `u` and `v` be Floer cylinders of the datum `K = H_t dt`, with `u` converging to `x`
as `s → +∞` and `v` converging to `x` as `s → -∞`, exponentially in `C¹`, and suppose that the
Sobolev realizations `D_u`, `D_v : W^{1,q}(ℝ × S¹, V) → L^q(ℝ × S¹, V)` of their linearized
operators are onto, with bounded right inverses `Q_u` and `Q_v`, for an exponent `2 < q < ∞`.
This file proves that for every large gluing parameter `R` the pre-glued map
`w_R = TauCeti.Floer.preglue x u v R` is corrected to a weak solution `w_R + ξ_R` of the Floer
equation by a section `ξ_R ∈ W^{1,q}` of norm `O(e^{-κ R})`, which is unique in a ball of radius
independent of `R` in the range of a right inverse of `D_{w_R}`
(`TauCeti.SymplecticForm.exists_eventually_exists_mem_range_ae_floer_preglue_add`). The
constants depend on the right inverse only through a bound for its norm
(`TauCeti.SymplecticForm.exists_eventually_forall_exists_mem_range_ae_floer_preglue_add`), so the
solution can be normalized by any uniformly bounded choice of complements of the kernels.

The proof is the Newton iteration for the Floer section around `w_R`
(`TauCeti.SymplecticForm.exists_mem_range_norm_le_add_floerSection_eq_zero` and
`TauCeti.SymplecticForm.eq_of_add_floerSection_eq_zero`). Its three inputs are uniform in `R`:

* **the error**: the Floer operator of `w_R` has `L^q` norm `O(e^{-κ R})` (`TauCeti.SymplecticForm.`
  `exists_eventually_eLpNorm_floerOperator_preglue_le_of_floerOperator_eq_zero`);
* **the right inverse**: `D_{w_R}` has a right inverse of norm at most `8 (‖Q_u‖ + ‖Q_v‖)`
  (`TauCeti.SymplecticForm.eventually_exists_rightInverse_floerSobolevOperator_preglue`);
* **the quadratic estimate**: its constant `‖e‖ (2 K + M B + N)` involves the Sobolev embedding
  `e`, bounds `K` on `∂_y J` and `M` on its Lipschitz constant, the Lipschitz constant `N` of the
  derivative in `y` of the zeroth-order term `G = -J X_H`, and a bound `B` on `∂t w_R`. The first
  four do not depend on `R`, and `∂t w_R` is bounded independently of `R` when `∂t u` and `∂t v`
  are bounded, since in the `t`-direction the cutoff of the pre-gluing is constant
  (`TauCeti.SymplecticForm.exists_forall_norm_fderiv_preglue_apply_le`).

The quadratic estimate needs global bounds on `J`, on the derivatives of `J` and `G` in `y` and on
their Lipschitz constants; these are hypotheses on the data. Uniqueness holds in a ball whose
radius depends only on these constants and on `‖Q_u‖ + ‖Q_v‖`, so the correction, of norm
`O(e^{-κ R})`, eventually lies inside it.

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS
  Colloquium Publications 52 (2012), Chapter 10, on the gluing theorem.
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), on gluing Floer trajectories.
-/

public section

open Filter Set Function MeasureTheory Topology
open scoped ENNReal NNReal

namespace TauCeti.SymplecticForm

open Floer
open CylinderSobolev (W1p continuousValue fst_ae_eq_continuousValue)
open StripSobolev (stripMeasure)

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {J : ℝ → V → V →L[ℝ] V} {H : ℝ → V → ℝ} {x : ℝ → V}
  {u v : ℝ × ℝ → V}

/-- **The Newton correction of an approximate solution for the datum `K = H_t dt`.** Under the
bounds on `J`, `∂_y J` and `∂_y G` of
`TauCeti.SymplecticForm.exists_eventually_exists_mem_range_ae_floer_preglue_add`, let `w` be a
continuous map with `∂t w` bounded by `B'`, let `Q` be a right inverse of `D_w` on `W^{1,q}` of norm
at most `A`, and let `c ∈ L^q` represent `F(w)`, with `‖c‖ ≤ δ`. If `2 A² Λ δ < 1`, `A Λ r < 1` and
`2 A δ ≤ r`, where `Λ ≥ ‖e‖ (2 K + M B' + N)`, then there is a section `ξ` in the range of `Q`, of
norm at most `2 A δ`, which is the unique `η` in the range of `Q` with `‖η‖ ≤ r` for which
`w + η` is a weak solution of the Floer equation. -/
private theorem exists_mem_range_ae_floer_add_iff (ω : SymplecticForm V) {q : ℝ≥0∞}
    [Fact (1 ≤ q)] (hq : 2 < q) (hqt : q ≠ ∞) (hJ : ContDiff ℝ 1 (uncurry J))
    (hH : ContDiff ℝ 2 (uncurry H)) {C₀ : ℝ} {K L M N : ℝ≥0} (hJC : ∀ t y, ‖J t y‖ ≤ C₀)
    (hJ'K : ∀ t y, ‖fderiv ℝ (J t) y‖ ≤ K) (hJ'L : ∀ t, LipschitzWith M (fderiv ℝ (J t)))
    (hG'K : ∀ z y,
      ‖fderiv ℝ (ω.floerZerothOrder (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) z) y‖ ≤ L)
    (hG'L : ∀ z, LipschitzWith N
      (fderiv ℝ (ω.floerZerothOrder (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) z)))
    {w : ℝ × ℝ → V} (hw : Continuous w) {B' : ℝ} (hwB : ∀ z, ‖fderiv ℝ w z (0, 1)‖ ≤ B')
    {Q : Lp V q stripMeasure →L[ℝ] W1p V q}
    (hQ : (ω.floerSobolevOperator q (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) w).comp Q =
      ContinuousLinearMap.id ℝ _)
    {c : Lp V q stripMeasure}
    (hc : c =ᵐ[stripMeasure] ω.floerOperator (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) w)
    {A δ Λ r : ℝ} (hQA : ‖Q‖ ≤ A) (hcδ : ‖c‖ ≤ δ)
    (hΛ : ‖continuousValue (V := V) q‖ * (2 * K + M * B' + N) ≤ Λ) (hδ : 2 * A ^ 2 * Λ * δ < 1)
    (hr : A * Λ * r < 1) (hδr : 2 * A * δ ≤ r) :
    ∃ ξ ∈ range Q, ‖ξ‖ ≤ 2 * A * δ ∧ ∀ η ∈ range Q, ‖η‖ ≤ r → ((∀ᵐ z ∂stripMeasure,
      fderiv ℝ w z (1, 0) + ((η : Lp (V × V × V) q stripMeasure) z).2.1 +
        J z.2 (w z + continuousValue q η z) (fderiv ℝ w z (0, 1) +
          ((η : Lp (V × V × V) q stripMeasure) z).2.2 -
            ω.hamiltonianVectorField (H z.2) (w z + continuousValue q η z)) = 0) ↔ η = ξ) := by
  set G := ω.floerZerothOrder (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2)
  -- The coefficients of the Floer section are continuous, with jointly continuous `y`-derivatives.
  obtain ⟨hJd, hGd, ⟨hJc, hGc, hJ'c, hG'c⟩, hX⟩ := ω.floerData_of_contDiff hJ hH
  have hKt (z : ℝ × ℝ) : DifferentiableAt ℝ (ω.hamiltonianVectorField (H z.2)) (w z) :=
    (hX z (w z)).2
  have hA : 0 ≤ A := (norm_nonneg Q).trans hQA
  have hB' : 0 ≤ B' := (norm_nonneg _).trans (hwB 0)
  have hΛ0 : 0 ≤ Λ :=
    (by positivity : 0 ≤ ‖continuousValue (V := V) q‖ * (2 * K + M * B' + N)).trans hΛ
  have hr0 : 0 ≤ r :=
    (by positivity : 0 ≤ 2 * A * ‖c‖).trans ((by gcongr : 2 * A * ‖c‖ ≤ 2 * A * δ).trans hδr)
  -- The Newton iteration around `w` has a zero of norm at most `2 A δ`, unique in the `r`-ball.
  obtain ⟨ξ, hξQ, hξn, hξc⟩ := exists_mem_range_norm_le_add_floerSection_eq_zero
    (J' := fun z y ↦ fderiv ℝ (J z.2) y) (G' := fun z y ↦ fderiv ℝ (G z) y) hq hqt hJc
    hGc hJ'c hG'c hw.aestronglyMeasurable hwB (fun z y ↦ hJC z.2 y) hJd
    (fun z y ↦ hJ'K z.2 y) (fun z ↦ hJ'L z.2) hGd hG'K hG'L
    (fun _ ↦ by simp [hamiltonianVectorField_const]) hKt hQ (lt_of_le_of_lt (by gcongr) hδ)
  have hξ : ‖ξ‖ ≤ 2 * A * δ := hξn.trans (by gcongr)
  refine ⟨ξ, hξQ, hξ, fun η hηQ hηr ↦ ?_⟩
  -- The zeros of `c + S` are the weak solutions.
  have hiff := add_floerSection_eq_zero_iff (fst_ae_eq_continuousValue hq hqt) hJc
    hGc hw.aestronglyMeasurable hwB (fun z y ↦ hJC z.2 y)
    (fun z ↦ lipschitzWith_of_norm_hasFDerivAt_le (hJd z) (hJ'K z.2))
    (fun z ↦ lipschitzWith_of_norm_hasFDerivAt_le (hGd z) (hG'K z)) hc η
  simp only [hamiltonianVectorField_const, Pi.zero_apply, sub_zero] at hiff
  rw [← hiff]
  refine ⟨fun hη ↦ eq_of_add_floerSection_eq_zero (J' := fun z y ↦ fderiv ℝ (J z.2) y)
    (G' := fun z y ↦ fderiv ℝ (G z) y) hq hqt hJc hGc hJ'c hG'c
    hw.aestronglyMeasurable hwB (fun z y ↦ hJC z.2 y) hJd (fun z y ↦ hJ'K z.2 y)
    (fun z ↦ hJ'L z.2) hGd hG'K hG'L (fun _ ↦ by simp [hamiltonianVectorField_const]) hKt hQ
    (lt_of_le_of_lt (by gcongr) hr) hηr (hξ.trans hδr) hηQ hη hξQ hξc, ?_⟩
  rintro rfl
  exact hξc

/-- **The Newton correction at the pre-glued maps, for all right inverses of bounded norm.** Let
the data and the pieces `u`, `v` be as in
`TauCeti.SymplecticForm.exists_eventually_exists_mem_range_ae_floer_preglue_add`, but without the
surjectivity of `D_u` and `D_v`, the periodicity of the data or the convergence of the pieces
outside `t ∈ [0, 1]`, and let `A` be a bound. Then there are constants `C'` and `r > 0` such that
for every large gluing parameter `R` and *every* right inverse `Q` of `D_{w_R}` of norm at most
`A`, a section `ξ` in the range of `Q` with `‖ξ‖ ≤ C' e^{-κ R}` and `‖ξ‖ ≤ r` is the unique `η` in
the range of `Q` with `‖η‖ ≤ r` for which `w_R + η` solves the Floer equation almost everywhere on
the strip.

The range of `Q` is a complement of the kernel of `D_{w_R}`, the slice on which the solution is
normalized; the constants do not depend on the slice. -/
theorem exists_eventually_forall_exists_mem_range_ae_floer_preglue_add (ω : SymplecticForm V)
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq : 2 < q) (hqt : q ≠ ∞) (hJ : ContDiff ℝ 1 (uncurry J))
    (hH : ContDiff ℝ 2 (uncurry H)) {C₀ : ℝ}
    {K L M N : ℝ≥0} (hJC : ∀ t y, ‖J t y‖ ≤ C₀) (hJ'K : ∀ t y, ‖fderiv ℝ (J t) y‖ ≤ K)
    (hJ'L : ∀ t, LipschitzWith M (fderiv ℝ (J t)))
    (hG'K : ∀ z y,
      ‖fderiv ℝ (ω.floerZerothOrder (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) z) y‖ ≤ L)
    (hG'L : ∀ z, LipschitzWith N
      (fderiv ℝ (ω.floerZerothOrder (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) z)))
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t) (hxp : Periodic x 1)
    (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v) {B C κ : ℝ} (hκ : 0 < κ)
    (huB : ∀ z, ‖fderiv ℝ u z (0, 1)‖ ≤ B) (hvB : ∀ z, ‖fderiv ℝ v z (0, 1)‖ ≤ B)
    (hue : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1, ‖u (s, t) - x t‖ ≤ C * Real.exp (-(κ * s)))
    (hdue : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ u (s, t) - (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (H t) (x t))‖ ≤ C * Real.exp (-(κ * s)))
    (hve : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ ≤ C * Real.exp (κ * s))
    (hdve : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ v (s, t) - (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (H t) (x t))‖ ≤ C * Real.exp (κ * s))
    (huF : ∀ z ∈ univ ×ˢ Icc (0 : ℝ) 1,
      ω.floerOperator (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) u z = 0)
    (hvF : ∀ z ∈ univ ×ˢ Icc (0 : ℝ) 1,
      ω.floerOperator (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) v z = 0)
    (A : ℝ≥0) :
    ∃ C' r : ℝ, 0 < r ∧ ∀ᶠ R in atTop, ∀ Q : Lp V q stripMeasure →L[ℝ] W1p V q,
      (ω.floerSobolevOperator q (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2)
          (preglue x u v R)).comp Q = ContinuousLinearMap.id ℝ _ → ‖Q‖ ≤ A →
        ∃ ξ ∈ range Q, ‖ξ‖ ≤ C' * Real.exp (-(κ * R)) ∧ ‖ξ‖ ≤ r ∧
          ∀ η ∈ range Q, ‖η‖ ≤ r → ((∀ᵐ z ∂stripMeasure,
            fderiv ℝ (preglue x u v R) z (1, 0) + ((η : Lp (V × V × V) q stripMeasure) z).2.1 +
              J z.2 (preglue x u v R z + continuousValue q η z)
                (fderiv ℝ (preglue x u v R) z (0, 1) +
                    ((η : Lp (V × V × V) q stripMeasure) z).2.2 -
                  ω.hamiltonianVectorField (H z.2) (preglue x u v R z + continuousValue q η z)) =
              0) ↔ η = ξ) := by
  -- The uniform constants: the bound `B'` on `∂t w_R`, the error and the quadratic estimate.
  obtain ⟨B', hB'⟩ := ω.exists_forall_norm_fderiv_preglue_apply_le (hH.of_le one_le_two) hx hxp
    (hu.differentiable one_ne_zero) (hv.differentiable one_ne_zero) huB hvB
  obtain ⟨C'', hC''⟩ :=
    ω.exists_eventually_memLp_and_eLpNorm_floerOperator_preglue_le_of_floerOperator_eq_zero hH
      hJ.continuous hx hκ hu.continuous hv.continuous
      (Eventually.of_forall fun _ _ _ ↦ hu.differentiable one_ne_zero _) hue hdue
      (Eventually.of_forall fun _ _ _ ↦ hv.differentiable one_ne_zero _) hve hdve huF hvF
  set Λ := ‖continuousValue (V := V) q‖ * (2 * K + M * B' + N)
  have hB'0 : 0 ≤ B' := (norm_nonneg _).trans (hB' 0 0)
  set r := 1 / (A * Λ + 1) with hr
  have hr₁ : A * Λ * r < 1 := by
    rw [hr, mul_one_div, div_lt_one (by positivity)]
    linarith
  -- The error `C'' e^{-κ R}` eventually satisfies the smallness conditions of the Newton step.
  have hT : Tendsto (fun R ↦ Real.exp (-(κ * R))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hκ)
  have h₁ := hT.const_mul (2 * A ^ 2 * Λ * C'')
  have h₂ := hT.const_mul (2 * A * C'')
  rw [mul_zero] at h₁ h₂
  refine ⟨2 * A * C'', r, by positivity, ?_⟩
  filter_upwards [hC'', h₁.eventually (gt_mem_nhds one_pos),
    h₂.eventually (gt_mem_nhds (by positivity : 0 < r))] with R hF hR₁ hR₂ Q hQ hQn
  obtain ⟨hM, hMn⟩ := hF q Fact.out
  have hcn : ‖hM.toLp‖ ≤ C'' * Real.exp (-(κ * R)) := by rwa [Lp.norm_toLp]
  have hR₂' : 2 * A * (C'' * Real.exp (-(κ * R))) ≤ r := by
    simpa only [mul_assoc] using hR₂.le
  obtain ⟨ξ, hξQ, hξ, hξη⟩ := exists_mem_range_ae_floer_add_iff ω hq hqt hJ hH hJC hJ'K hJ'L hG'K
    hG'L (differentiable_preglue (fun t ↦ (hx t).differentiableAt) (hu.differentiable one_ne_zero)
      (hv.differentiable one_ne_zero)).continuous (hB' R) hQ hM.coeFn_toLp hQn hcn (Λ := Λ) le_rfl
    (by simpa only [mul_assoc] using hR₁) hr₁ hR₂'
  exact ⟨ξ, hξQ, by simpa only [mul_assoc] using hξ, hξ.trans hR₂', hξη⟩

/-- **Gluing two Floer cylinders broken at an orbit.** Let `2 < q < ∞`. Let `J` be a `C¹` family of
endomorphisms and `H` a `C²` Hamiltonian, both of period one in `t`, with `J`, its derivative
`∂_y J` and the derivative `∂_y G` of the zeroth-order term `G = -J X_H` of the Floer operator of
the datum `K = H_t dt` bounded, and `∂_y J` and `∂_y G` Lipschitz in `y`, uniformly in the other
variables. Let `x` be an orbit of `X_{H_t}` of period one, and let `u` and `v` be `C¹` solutions of
the Floer equation on `ℝ × [0, 1]` with bounded `t`-derivatives, converging to `x` in `C¹`
uniformly in `t`, as `s → +∞` and as `s → -∞` respectively, and exponentially at the rate `κ > 0`
on `t ∈ [0, 1]`. Suppose that the realizations of `D_u` and `D_v` on `W^{1,q}` of the cylinder have
bounded right inverses `Q_u` and `Q_v`.

Then there are constants `C'` and `r > 0` such that for every large gluing parameter `R` the
realization of `D_{w_R}` along the pre-glued map `w_R` has a right inverse `Q` of norm at most
`8 (‖Q_u‖ + ‖Q_v‖)`, and a section `ξ` in the range of `Q` with `‖ξ‖ ≤ C' e^{-κ R}` and `‖ξ‖ ≤ r`
is the unique `η` in the range of `Q` with `‖η‖ ≤ r` for which `w_R + η` solves the Floer equation
`∂s u + J_t(u) (∂t u - X_{H_t}(u)) = 0` almost everywhere on the strip, with `u = w_R + η` read
through the continuous representative of `η` and its derivatives `∂ w_R + η_s`, `∂ w_R + η_t`
through the weak derivatives of `η`. -/
theorem exists_eventually_exists_mem_range_ae_floer_preglue_add (ω : SymplecticForm V)
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq : 2 < q) (hqt : q ≠ ∞) (hJ : ContDiff ℝ 1 (uncurry J))
    (hH : ContDiff ℝ 2 (uncurry H)) (hJp : Periodic J 1) (hHp : Periodic H 1) {C₀ : ℝ}
    {K L M N : ℝ≥0} (hJC : ∀ t y, ‖J t y‖ ≤ C₀) (hJ'K : ∀ t y, ‖fderiv ℝ (J t) y‖ ≤ K)
    (hJ'L : ∀ t, LipschitzWith M (fderiv ℝ (J t)))
    (hG'K : ∀ z y,
      ‖fderiv ℝ (ω.floerZerothOrder (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) z) y‖ ≤ L)
    (hG'L : ∀ z, LipschitzWith N
      (fderiv ℝ (ω.floerZerothOrder (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) z)))
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t) (hxp : Periodic x 1)
    (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v) {B C κ : ℝ} (hκ : 0 < κ)
    (huB : ∀ z, ‖fderiv ℝ u z (0, 1)‖ ≤ B) (hvB : ∀ z, ‖fderiv ℝ v z (0, 1)‖ ≤ B)
    (hux : TendstoUniformly (fun s t ↦ u (s, t)) x atTop)
    (hdux : TendstoUniformly (fun s t ↦ fderiv ℝ u (s, t)) (fun t ↦
      (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))) atTop)
    (hvx : TendstoUniformly (fun s t ↦ v (s, t)) x atBot)
    (hdvx : TendstoUniformly (fun s t ↦ fderiv ℝ v (s, t)) (fun t ↦
      (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))) atBot)
    (hue : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1, ‖u (s, t) - x t‖ ≤ C * Real.exp (-(κ * s)))
    (hdue : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ u (s, t) - (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (H t) (x t))‖ ≤ C * Real.exp (-(κ * s)))
    (hve : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ ≤ C * Real.exp (κ * s))
    (hdve : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ v (s, t) - (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (H t) (x t))‖ ≤ C * Real.exp (κ * s))
    (huF : ∀ z ∈ univ ×ˢ Icc (0 : ℝ) 1,
      ω.floerOperator (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) u z = 0)
    (hvF : ∀ z ∈ univ ×ˢ Icc (0 : ℝ) 1,
      ω.floerOperator (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) v z = 0)
    {Qu Qv : Lp V q stripMeasure →L[ℝ] W1p V q}
    (hQu : (ω.floerSobolevOperator q (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) u).comp Qu =
      ContinuousLinearMap.id ℝ _)
    (hQv : (ω.floerSobolevOperator q (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) v).comp Qv =
      ContinuousLinearMap.id ℝ _) :
    ∃ C' r : ℝ, 0 < r ∧ ∀ᶠ R in atTop, ∃ Q : Lp V q stripMeasure →L[ℝ] W1p V q,
      (ω.floerSobolevOperator q (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2)
          (preglue x u v R)).comp Q = ContinuousLinearMap.id ℝ _ ∧
        ‖Q‖ ≤ 8 * (‖Qu‖ + ‖Qv‖) ∧
        ∃ ξ ∈ range Q, ‖ξ‖ ≤ C' * Real.exp (-(κ * R)) ∧ ‖ξ‖ ≤ r ∧
          ∀ η ∈ range Q, ‖η‖ ≤ r → ((∀ᵐ z ∂stripMeasure,
            fderiv ℝ (preglue x u v R) z (1, 0) + ((η : Lp (V × V × V) q stripMeasure) z).2.1 +
              J z.2 (preglue x u v R z + continuousValue q η z)
                (fderiv ℝ (preglue x u v R) z (0, 1) +
                    ((η : Lp (V × V × V) q stripMeasure) z).2.2 -
                  ω.hamiltonianVectorField (H z.2) (preglue x u v R z + continuousValue q η z)) =
              0) ↔ η = ξ) := by
  obtain ⟨C', r, hr, h⟩ := ω.exists_eventually_forall_exists_mem_range_ae_floer_preglue_add hq hqt
    hJ hH hJC hJ'K hJ'L hG'K hG'L hx hxp hu hv hκ huB hvB hue hdue hve hdve huF hvF
    ⟨8 * (‖Qu‖ + ‖Qv‖), by positivity⟩
  refine ⟨C', r, hr, ?_⟩
  filter_upwards [h, ω.eventually_exists_rightInverse_floerSobolevOperator_preglue hJ hH hJp hHp hx
    hxp hu hv hux hdux hvx hdvx hQu hQv] with R hR ⟨Q, hQ, hQn⟩
  exact ⟨Q, hQ, hQn, hR Q hQ hQn⟩

end TauCeti.SymplecticForm
