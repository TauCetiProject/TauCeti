/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.EnergyForm.Sobolev
public import TauCeti.Analysis.PDE.IntervalDomain
import TauCeti.Analysis.PDE.EnergyForm.Restriction
import TauCeti.Data.ENNReal.Inv
import TauCeti.MeasureTheory.Function.LpSeminorm.HolderOnWith

/-!
# Moving an `L^q` datum into the field on the Euclidean line

In dimension one a datum in `L^q` is the derivative of its primitive. Let `Ω` be a bounded open set
of the Euclidean line `EuclideanSpace ℝ (Fin 1)`, let `f ∈ L^q(Ω)` with `q ≥ 1`, and let
`Φ(x) = ∫_{-R}^{x} 1_Ω f`, regarded as a vector field on the line, where `Ω ⊆ (-R, R)`. Integration
by parts (`TauCeti.PDE.setIntegral_mul_eq_neg_setIntegral_inner_primitive`) gives
`∫_Ω f φ = -∫_Ω ⟨Φ, ∇φ⟩` for every test function `φ` on `Ω`, and by Hölder's inequality `Φ` is
`(1 - 1/q)`-Hölder on the whole line with constant `‖f‖_{L^q(Ω)}`.

So a weak solution of `-(a u')' = f - G'` also solves `-(a u')' = -(G - Φ)'`, with no scalar datum.
If `G` is `α`-Hölder on a set `T` of diameter at most `D`, then `G - Φ` is `β`-Hölder on `T` for
every `β ≤ min α (1 - 1/q)`, since Hölder exponents can be lowered on a bounded set at the cost of
the factors `D^{α-β}` and `D^{1-1/q-β}` (`HolderOnWith.of_le`). An `L^q` datum with `1 < q < 2` need
not be square integrable, so the energy comparison behind the divergence-form Schauder estimates
does not apply to it directly. This reduction carries those estimates to every `q > 1` on the line,
in the interior and up to the boundary.

## Main declarations

* `TauCeti.PDE.exists_holderWith_and_setIntegral_mul_eq_neg_setIntegral_inner`: on a bounded open
  set `Ω` of the line, a datum in `L^q(Ω)` is minus the divergence, in the weak sense, of a field
  that is `(1 - 1/q)`-Hölder on the line.
* `TauCeti.PDE.exists_holderOnWith_and_forall_energyFormH1_restrictL_eq`: the reduction of a weak
  equation to one with no scalar datum and a `β`-Hölder field.
* `TauCeti.PDE.exists_holderOnWith_ball_and_forall_energyFormH1_restrictL_eq`: its scale-invariant
  form on a ball, with bounds on the Hölder constants of the coefficient and of the field.
* `TauCeti.PDE.exists_holderOnWith_ball_and_setIntegral_norm_gradient_restrictL_sq_le`: the form
  used for the decay of the gradient, which also bounds the `L²` norm of `∇u` by the new data.
-/

public section

noncomputable section

open InnerProductSpace MeasureTheory Metric Set TopologicalSpace TauCeti.MeasureTheory
open scoped Distributions ENNReal Gradient InnerProductSpace NNReal

namespace TauCeti

namespace PDE

/-- The interval domain `(-R, R)` is the ball of radius `R` about the origin. -/
private theorem coe_intervalDomain_neg_eq_ball (R : ℝ) :
    (intervalDomain (-R) R : Set (EuclideanSpace ℝ (Fin 1))) = ball 0 R := by
  simpa using coe_intervalDomain_sub_add_eq_ball 0 R

/-- Restricting Lebesgue measure to `(-R, R)` and then to `Ω ⊆ (-R, R)` restricts it to `Ω`. -/
private theorem restrict_intervalDomain_neg_restrict {Ω : Opens (EuclideanSpace ℝ (Fin 1))} {R : ℝ}
    (hR : (Ω : Set (EuclideanSpace ℝ (Fin 1))) ⊆ ball 0 R) :
    (volume.restrict (intervalDomain (-R) R : Set (EuclideanSpace ℝ (Fin 1)))).restrict
      (Ω : Set (EuclideanSpace ℝ (Fin 1))) = volume.restrict Ω := by
  rw [Measure.restrict_restrict Ω.isOpen.measurableSet,
    inter_eq_left.2 (hR.trans (coe_intervalDomain_neg_eq_ball R).ge)]

/-- Let `Ω ⊆ (-R, R)` and `f ∈ L^q(Ω)`, `q ≥ 1`. The extension of `f` by zero is integrable on
`(-R, R)`, and its primitive from `-R` is `(1 - 1/q)`-Hölder there with constant
`‖f‖_{L^q(Ω)}`. -/
private theorem intervalIntegrable_and_holderOnWith_primitive_indicator
    {Ω : Opens (EuclideanSpace ℝ (Fin 1))} {q : ℝ≥0∞} (hq : 1 ≤ q)
    {f : EuclideanSpace ℝ (Fin 1) → ℝ} (hf : MemLp f q (volume.restrict Ω)) {R : ℝ} (hR0 : 0 < R)
    (hR : (Ω : Set (EuclideanSpace ℝ (Fin 1))) ⊆ ball 0 R) :
    IntervalIntegrable ((Ω : Set (EuclideanSpace ℝ (Fin 1))).indicator f ∘ lineEquiv) volume
        (-R) R ∧
      HolderOnWith (eLpNorm f q (volume.restrict Ω)).toNNReal (1 - 1 / q.toReal).toNNReal
        (fun x : EuclideanSpace ℝ (Fin 1) => lineEquiv (∫ t in -R..x 0,
          ((Ω : Set (EuclideanSpace ℝ (Fin 1))).indicator f ∘ lineEquiv) t)) (ball 0 R) := by
  have hΩm := Ω.isOpen.measurableSet
  have hf' : MemLp ((Ω : Set (EuclideanSpace ℝ (Fin 1))).indicator f) q
      (volume.restrict (intervalDomain (-R) R : Set (EuclideanSpace ℝ (Fin 1)))) := by
    rwa [memLp_indicator_iff_restrict hΩm.nullMeasurableSet,
      restrict_intervalDomain_neg_restrict hR]
  have hg := hf'.comp_measurePreserving measurePreserving_lineEquiv_restrict
  have : IsFiniteMeasure (volume.restrict (Ioo (-R) R)) := Real.isFiniteMeasure_restrict_Ioo _ _
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioo_of_le (by linarith)).2 (hg.integrable hq), ?_⟩
  have h := holderOnWith_lineEquiv_primitive (by linarith : -R < R) hq hg
  rwa [eLpNorm_comp_measurePreserving hf'.aestronglyMeasurable
      measurePreserving_lineEquiv_restrict,
    eLpNorm_indicator_eq_eLpNorm_restrict hΩm.nullMeasurableSet,
    restrict_intervalDomain_neg_restrict hR, coe_intervalDomain_neg_eq_ball] at h

/-- **An `L^q` datum on a bounded open set of the line is a divergence.** Let `Ω` be a bounded open
subset of the Euclidean line and let `f ∈ L^q(Ω)`, `q ≥ 1`. There is a field `Φ`, a primitive of `f`
extended by zero, that is `(1 - 1/q)`-Hölder on the line with constant `‖f‖_{L^q(Ω)}` and
satisfies `∫_Ω f φ = -∫_Ω ⟨Φ, ∇φ⟩` for every test function `φ` on `Ω`. -/
theorem exists_holderWith_and_setIntegral_mul_eq_neg_setIntegral_inner
    {Ω : Opens (EuclideanSpace ℝ (Fin 1))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 1)))) {q : ℝ≥0∞} (hq : 1 ≤ q)
    {f : EuclideanSpace ℝ (Fin 1) → ℝ} (hf : MemLp f q (volume.restrict Ω)) :
    ∃ Φ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1),
      HolderWith (eLpNorm f q (volume.restrict Ω)).toNNReal (1 - 1 / q.toReal).toNNReal Φ ∧
      ∀ φ : 𝓓(Ω, ℝ), ∫ x in Ω, f x * φ x =
        -∫ x in Ω, ⟪Φ x, ∇ (φ : EuclideanSpace ℝ (Fin 1) → ℝ) x⟫_ℝ := by
  set g : ℝ → ℝ := (Ω : Set (EuclideanSpace ℝ (Fin 1))).indicator f ∘ lineEquiv
  obtain ⟨R, hR0, hR⟩ := hΩ.subset_ball_lt 0 0
  refine ⟨fun x => lineEquiv (∫ t in -R..x 0, g t), fun x y => ?_, fun φ => ?_⟩
  · -- Primitives from `-R` and from `-R'` differ by a constant, for `R'` with `x, y ∈ (-R', R')`.
    set R' := max R (max ‖x‖ ‖y‖ + 1)
    have hRR' : R ≤ R' := le_max_left _ _
    have hxy : max ‖x‖ ‖y‖ < R' := (lt_add_one _).trans_le (le_max_right _ _)
    have hx : x ∈ ball (0 : EuclideanSpace ℝ (Fin 1)) R' :=
      mem_ball_zero_iff.2 ((le_max_left _ _).trans_lt hxy)
    have hy : y ∈ ball (0 : EuclideanSpace ℝ (Fin 1)) R' :=
      mem_ball_zero_iff.2 ((le_max_right _ _).trans_lt hxy)
    obtain ⟨hgi, hH⟩ := intervalIntegrable_and_holderOnWith_primitive_indicator hq hf
      (hR0.trans_le hRR') (hR.trans (ball_subset_ball hRR'))
    have hshift {z : EuclideanSpace ℝ (Fin 1)} (hz : z ∈ ball (0 : EuclideanSpace ℝ (Fin 1)) R') :
        lineEquiv (∫ t in -R..z 0, g t) =
          lineEquiv (∫ t in -R'..z 0, g t) - lineEquiv (∫ t in -R'..-R, g t) := by
      have hz0 : z 0 ∈ Icc (-R') R' := by
        rw [← coe_intervalDomain_neg_eq_ball] at hz
        exact Ioo_subset_Icc_self (mem_intervalDomain.1 hz)
      rw [← map_sub, intervalIntegral.integral_interval_sub_left
        (hgi.mono_set (uIcc_subset_uIcc_left (Icc_subset_uIcc hz0)))
        (hgi.mono_set (uIcc_subset_uIcc_left (Icc_subset_uIcc ⟨by linarith, by linarith⟩)))]
    simpa only [hshift hx, hshift hy, edist_sub_right] using hH x hx y hy
  · -- Integrate by parts on `(-R, R)`, where `φ` is also a test function.
    set ψ : 𝓓(intervalDomain (-R) R, ℝ) :=
      ⟨φ, φ.contDiff, φ.hasCompactSupport, φ.tsupport_subset.trans
        (hR.trans (coe_intervalDomain_neg_eq_ball R).ge)⟩
    have hψ := setIntegral_mul_eq_neg_setIntegral_inner_primitive (by linarith)
      (intervalIntegrable_and_holderOnWith_primitive_indicator hq hf hR0 hR).1 ψ
    rw [ψ.setIntegral_inner_gradient_eq_integral_inner_gradient _ ψ.tsupport_subset] at hψ
    rw [φ.setIntegral_inner_gradient_eq_integral_inner_gradient _ φ.tsupport_subset]
    refine Eq.trans ?_ hψ
    rw [← restrict_intervalDomain_neg_restrict hR, ← integral_indicator Ω.isOpen.measurableSet]
    exact integral_congr_ae (ae_of_all _ fun x => indicator_mul_left _ f φ)

/-- **The reduction to an equation with no scalar datum.** Let `0 < β ≤ α`, `1 ≤ q` and
`β ≤ 1 - 1/q`. Let `Ω` be an open set of the Euclidean line and let `u ∈ H¹(Ω)` solve
`-(a u')' = f - G'` weakly in `Ω`, that is `∫_Ω ⟨a ∇u, ∇φ⟩ = ∫_Ω ⟨G, ∇φ⟩ + ∫_Ω f φ` for every test
function `φ` on `Ω`. Let `W ⊆ Ω` be open, let `T ⊇ W` be a set of diameter at most `D`, let `G` be
`α`-Hölder on `T` with constant `K_G`, and let `f ∈ L^q(W)`. Then there is a field `G'`, equal to
`G` minus a primitive of `f`, that is `β`-Hölder on `T` with constant
`K_G D^{α-β} + ‖f‖_{L^q(W)} D^{1-1/q-β}`, such that the restriction of `u` to `W` solves
`-(a u')' = -(G')'` weakly, with zero datum. -/
theorem exists_holderOnWith_and_forall_energyFormH1_restrictL_eq
    {α β : ℝ≥0} (hβ : 0 < β) (hβα : β ≤ α) {q : ℝ≥0∞} (hq : 1 ≤ q)
    (hβq : (β : ℝ) ≤ 1 - 1 / q.toReal) {Ω W : Opens (EuclideanSpace ℝ (Fin 1))} (hW : W ≤ Ω)
    {T : Set (EuclideanSpace ℝ (Fin 1))} {D : ℝ≥0} (hD : ∀ x ∈ T, ∀ y ∈ T, edist x y ≤ D)
    (hWT : (W : Set (EuclideanSpace ℝ (Fin 1))) ⊆ T) {u : W1p volume Ω 2}
    {a : EuclideanSpace ℝ (Fin 1) → Matrix (Fin 1) (Fin 1) ℝ}
    {G : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)}
    {f : EuclideanSpace ℝ (Fin 1) → ℝ} {KG : ℝ≥0} (hG : HolderOnWith KG α G T)
    (hf : MemLp f q (volume.restrict W))
    (hu : ∀ φ : 𝓓(Ω, ℝ), energyFormH1 a 0 0 u (W1p.ofTestFunctionₗ volume Ω 2 φ) =
      (∫ x in Ω, ⟪G x, ∇ (φ : EuclideanSpace ℝ (Fin 1) → ℝ) x⟫_ℝ) + ∫ x in Ω, f x * φ x) :
    ∃ G' : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1),
      HolderOnWith (KG * D ^ ((α : ℝ) - β) +
        (eLpNorm f q (volume.restrict W)).toNNReal * D ^ (1 - 1 / q.toReal - β)) β G' T ∧
      ∀ φ : 𝓓(W, ℝ), energyFormH1 a 0 0 (W1p.restrictL hW u) (W1p.ofTestFunctionₗ volume W 2 φ) =
        (∫ x in W, ⟪G' x, ∇ (φ : EuclideanSpace ℝ (Fin 1) → ℝ) x⟫_ℝ) +
          ∫ x in W, (0 : EuclideanSpace ℝ (Fin 1) → ℝ) x * φ x := by
  have hT : Bornology.IsBounded T := Metric.isBounded_iff.2 ⟨D, fun x hx y hy => by
    simpa [edist_dist] using ENNReal.toReal_mono ENNReal.coe_ne_top (hD x hx y hy)⟩
  have hγ0 := ENNReal.one_sub_one_div_toReal_nonneg hq
  have hγ : β ≤ (1 - 1 / q.toReal).toNNReal := (Real.le_toNNReal_iff_coe_le hγ0).2 hβq
  -- A Hölder field on `T` is bounded on `W`, so it pairs integrably with `∇φ`.
  have hint {F : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)} {K δ : ℝ≥0} (hδ : 0 < δ)
      (hF : HolderOnWith K δ F T) (φ : 𝓓(W, ℝ)) :
      Integrable (fun x => ⟪F x, ∇ (φ : EuclideanSpace ℝ (Fin 1) → ℝ) x⟫_ℝ)
        (volume.restrict (W : Set (EuclideanSpace ℝ (Fin 1)))) :=
    integrable_inner_gradient_testFunction (p := ⊤)
      (hF.memLp_top hδ hT W.isOpen.measurableSet hWT) φ
  obtain ⟨Φ, hΦ, hΦf⟩ :=
    exists_holderWith_and_setIntegral_mul_eq_neg_setIntegral_inner (hT.subset hWT) hq hf
  have hΦT := hΦ.holderOnWith T
  refine ⟨G - Φ, ?_, fun φ => ?_⟩
  · simpa only [Real.coe_toNNReal _ hγ0] using (hG.of_le hD hβα).sub (hΦT.of_le hD hγ)
  · rw [energyFormH1_restrictL_ofTestFunctionₗ_eq_setIntegral_inner_add_setIntegral hW hu φ, hΦf φ,
      ← sub_eq_add_neg,
      ← integral_sub (hint (hβ.trans_le hβα) hG φ) (hint (hβ.trans_le hγ) hΦT φ)]
    simp only [Pi.sub_apply, inner_sub_left, Pi.zero_apply, zero_mul, integral_zero, add_zero]

/-- **The reduction on a ball, in scaled form.** Let `0 < β ≤ α`, `1 ≤ q` and `β ≤ 1 - 1/q`, let
`u ∈ H¹(Ω)` solve `-(a u')' = f - G'` weakly in an open set `Ω` of the Euclidean line, and let
`W ⊆ Ω ∩ B(x, R)` be open. Let `a` and `G` be `α`-Hölder on `B(x, R)` with constants `K_a` and
`K_G`, let `f ∈ L^q(W)`, and let `Q` bound both `R^{α-β} K_G` and `R^{1-1/q-β} ‖f‖_{L^q(W)}`. Then
the restriction of `u` to `W` solves `-(a u')' = -(G')'` weakly, with zero datum, for a field `G'`
that is `β`-Hölder on `B(x, R)` with constant `(2^{α-β} + 2^{1-1/q-β}) Q`, and `a` is `β`-Hölder on
`B(x, R)` with a constant `K_a'` such that `K_a' R^β = 2^{α-β} K_a R^α`. -/
theorem exists_holderOnWith_ball_and_forall_energyFormH1_restrictL_eq
    {α β : ℝ≥0} (hβ : 0 < β) (hβα : β ≤ α) {q : ℝ≥0∞} (hq : 1 ≤ q)
    (hβq : (β : ℝ) ≤ 1 - 1 / q.toReal) {Ω W : Opens (EuclideanSpace ℝ (Fin 1))} (hW : W ≤ Ω)
    {x : EuclideanSpace ℝ (Fin 1)} {R Q : ℝ} (hR : 0 < R)
    (hWT : (W : Set (EuclideanSpace ℝ (Fin 1))) ⊆ ball x R) {u : W1p volume Ω 2}
    {a : EuclideanSpace ℝ (Fin 1) → Matrix (Fin 1) (Fin 1) ℝ}
    {G : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)}
    {f : EuclideanSpace ℝ (Fin 1) → ℝ} {Ka KG : ℝ≥0}
    (ha : HolderOnWith Ka α (fun y => matrixBilinearForm (a y)) (ball x R))
    (hG : HolderOnWith KG α G (ball x R)) (hf : MemLp f q (volume.restrict W))
    (hGQ : R ^ ((α : ℝ) - β) * KG ≤ Q)
    (hfQ : R ^ (1 - 1 / q.toReal - β) * (eLpNorm f q (volume.restrict W)).toReal ≤ Q)
    (hu : ∀ φ : 𝓓(Ω, ℝ), energyFormH1 a 0 0 u (W1p.ofTestFunctionₗ volume Ω 2 φ) =
      (∫ x in Ω, ⟪G x, ∇ (φ : EuclideanSpace ℝ (Fin 1) → ℝ) x⟫_ℝ) + ∫ x in Ω, f x * φ x) :
    ∃ (G' : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)) (Ka' KG' : ℝ≥0),
      HolderOnWith Ka' β (fun y => matrixBilinearForm (a y)) (ball x R) ∧
      (Ka' : ℝ) * R ^ (β : ℝ) = 2 ^ ((α : ℝ) - β) * (Ka * R ^ (α : ℝ)) ∧
      HolderOnWith KG' β G' (ball x R) ∧
      (KG' : ℝ) ≤ (2 ^ ((α : ℝ) - β) + 2 ^ (1 - 1 / q.toReal - β)) * Q ∧
      ∀ φ : 𝓓(W, ℝ), energyFormH1 a 0 0 (W1p.restrictL hW u) (W1p.ofTestFunctionₗ volume W 2 φ) =
        (∫ x in W, ⟪G' x, ∇ (φ : EuclideanSpace ℝ (Fin 1) → ℝ) x⟫_ℝ) +
          ∫ x in W, (0 : EuclideanSpace ℝ (Fin 1) → ℝ) x * φ x := by
  lift R to ℝ≥0 using hR.le
  have hD : ∀ y ∈ ball x (R : ℝ), ∀ z ∈ ball x (R : ℝ), edist y z ≤ (2 * R : ℝ≥0) :=
    fun y hy z hz => (edist_le_coe.2 (by
      rw [← NNReal.coe_le_coe, coe_nnDist]
      push_cast
      linarith [dist_triangle_right y z x, mem_ball.1 hy, mem_ball.1 hz]))
  obtain ⟨G', hG', hu'⟩ :=
    exists_holderOnWith_and_forall_energyFormH1_restrictL_eq hβ hβα hq hβq hW hD hWT hG hf hu
  refine ⟨G', _, _, ha.of_le hD hβα, ?_, hG', ?_, hu'⟩
  · push_cast
    rw [Real.mul_rpow zero_le_two hR.le, ← sub_add_cancel (α : ℝ) β, Real.rpow_add hR,
      add_sub_cancel_right]
    ring
  · push_cast
    rw [Real.mul_rpow zero_le_two hR.le, Real.mul_rpow zero_le_two hR.le, add_mul]
    refine add_le_add ?_ ?_
    · calc _ = (2 : ℝ) ^ ((α : ℝ) - β) * ((R : ℝ) ^ ((α : ℝ) - β) * KG) := by ring
        _ ≤ _ := by gcongr
    · calc _ = (2 : ℝ) ^ (1 - 1 / q.toReal - β) * ((R : ℝ) ^ (1 - 1 / q.toReal - β) *
            (eLpNorm f q (volume.restrict W)).toReal) := by
            ring
        _ ≤ _ := by gcongr

/-- **The reduction for the decay of the gradient.** In the setting of
`TauCeti.PDE.exists_holderOnWith_ball_and_forall_energyFormH1_restrictL_eq`, let `B(x, R) ⊆ Ω`, let
the equation for `u` hold in an open set `V` with `W ⊆ V ⊆ Ω`, let `K_a R^α ≤ M` and let
`‖∇u‖_{L²(W)} ≤ R^{1/2+β} Q`. Put `k = 2^{α-β} + 2^{1-1/q-β}`. Then the restriction of `u` to
`B(x, R)` satisfies the same assumptions on `W` with exponent `β` in place of `α`, zero datum, and
`2^{α-β} M` and `k Q` in place of `M` and `Q`. -/
theorem exists_holderOnWith_ball_and_setIntegral_norm_gradient_restrictL_sq_le
    {α β : ℝ≥0} (hβ : 0 < β) (hβα : β ≤ α) {q : ℝ≥0∞} (hq : 1 ≤ q)
    (hβq : (β : ℝ) ≤ 1 - 1 / q.toReal) {Ω V W : Opens (EuclideanSpace ℝ (Fin 1))}
    {x : EuclideanSpace ℝ (Fin 1)} {R Q M : ℝ} (hR : 0 < R) (hV : V ≤ Ω) (hWV : W ≤ V)
    (hB : (⟨ball x R, isOpen_ball⟩ : Opens (EuclideanSpace ℝ (Fin 1))) ≤ Ω)
    (hW : W ≤ ⟨ball x R, isOpen_ball⟩) {u : W1p volume Ω 2}
    {a : EuclideanSpace ℝ (Fin 1) → Matrix (Fin 1) (Fin 1) ℝ}
    {G : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)}
    {f : EuclideanSpace ℝ (Fin 1) → ℝ} {Ka KG : ℝ≥0}
    (ha : HolderOnWith Ka α (fun y => matrixBilinearForm (a y)) (ball x R))
    (hG : HolderOnWith KG α G (ball x R)) (hf : MemLp f q (volume.restrict W))
    (hM : (Ka : ℝ) * R ^ (α : ℝ) ≤ M) (hGQ : R ^ ((α : ℝ) - β) * KG ≤ Q)
    (hfQ : R ^ (1 - 1 / q.toReal - β) * (eLpNorm f q (volume.restrict W)).toReal ≤ Q)
    (hΦ : ∫ y in W, ‖W1p.gradient u y‖ ^ 2 ≤ (R ^ (1 / 2 + (β : ℝ)) * Q) ^ 2)
    (hu : ∀ φ : 𝓓(V, ℝ), energyFormH1 a 0 0 (W1p.restrictL hV u)
        (W1p.ofTestFunctionₗ volume V 2 φ) =
      (∫ y in V, ⟪G y, ∇ (φ : EuclideanSpace ℝ (Fin 1) → ℝ) y⟫_ℝ) + ∫ y in V, f y * φ y) :
    ∃ (G' : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)) (Ka' KG' : ℝ≥0),
      HolderOnWith Ka' β (fun y => matrixBilinearForm (a y)) (ball x R) ∧
      (Ka' : ℝ) * R ^ (β : ℝ) ≤ 2 ^ ((α : ℝ) - β) * M ∧
      HolderOnWith KG' β G' (ball x R) ∧
      (KG' : ℝ) ≤ (2 ^ ((α : ℝ) - β) + 2 ^ (1 - 1 / q.toReal - β)) * Q ∧
      ∫ y in W, ‖W1p.gradient (W1p.restrictL hB u) y‖ ^ 2 ≤ (R ^ (1 / 2 + (β : ℝ)) *
        ((2 ^ ((α : ℝ) - β) + 2 ^ (1 - 1 / q.toReal - β)) * Q)) ^ 2 ∧
      ∀ φ : 𝓓(W, ℝ), energyFormH1 a 0 0 (W1p.restrictL hW (W1p.restrictL hB u))
          (W1p.ofTestFunctionₗ volume W 2 φ) =
        (∫ y in W, ⟪G' y, ∇ (φ : EuclideanSpace ℝ (Fin 1) → ℝ) y⟫_ℝ) +
          ∫ y in W, (0 : EuclideanSpace ℝ (Fin 1) → ℝ) y * φ y := by
  have hQ : 0 ≤ Q := le_trans (by positivity) hGQ
  have hk : (1 : ℝ) ≤ 2 ^ ((α : ℝ) - β) + 2 ^ (1 - 1 / q.toReal - β) :=
    (Real.one_le_rpow one_le_two (sub_nonneg.2 (by exact_mod_cast hβα))).trans
      (le_add_of_nonneg_right (by positivity))
  obtain ⟨G', Ka', KG', haK', hM', hGK', hKG', hu'⟩ :=
    exists_holderOnWith_ball_and_forall_energyFormH1_restrictL_eq hβ hβα hq hβq hWV hR hW ha hG
      hf hGQ hfQ hu
  refine ⟨G', Ka', KG', haK', hM'.trans_le (by gcongr), hGK', hKG', ?_, ?_⟩
  · have hgrad := ae_restrict_of_ae_restrict_of_subset hW (W1p.gradient_restrictL_ae hB u)
    have hint : ∫ y in W, ‖W1p.gradient (W1p.restrictL hB u) y‖ ^ 2 =
        ∫ y in W, ‖W1p.gradient u y‖ ^ 2 :=
      integral_congr_ae (hgrad.mono fun y hy => by simp only [hy])
    rw [hint]
    refine hΦ.trans (pow_le_pow_left₀ (by positivity) ?_ 2)
    gcongr
    exact le_mul_of_one_le_left hQ hk
  · simpa only [W1p.restrictL_restrictL] using hu'

end PDE

end TauCeti
