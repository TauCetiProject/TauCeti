/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.EnergyForm.Sobolev
import TauCeti.Analysis.PDE.DirichletProblem
import TauCeti.Analysis.PDE.MaximumPrinciple.GlobalBoundedness.LowerOrder
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.MeasureTheory.Measure.OpenPos

/-!
# Bounded Dirichlet solutions on balls with a drift

Consider a uniformly elliptic divergence-form operator on a ball of radius `ρ` in `ℝⁿ`, with
ellipticity constant `λ`, drift bounded by `β`, and a bounded nonnegative zero-order coefficient.
Assume `2βρ ≤ λ`.

* `TauCeti.PDE.exists_forall_energyFormH1_eq_ae_abs_le_divergence_lowerOrder` constructs a
  zero-boundary solution for `div F`, where `F ∈ L^q` and `q > max(n, 2)`. The two-sided maximum
  principle bounds its essential supremum in absolute value by a constant times
  `ρ^(1 - n/q) ‖F‖_q / λ`.
* `TauCeti.PDE.exists_forall_energyFormH1_eq_setIntegral_sub_setIntegral_inner_ae_abs_le_lowerOrder`
  adds the solution for `f ∈ L^r` in positive dimension, with `r ≥ 1` and `r > n/2`. The bound
  for `f + div F` gains the term `ρ^(2 - n/r) ‖f‖_r / λ`.

## References

* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Theorems 8.15 and 8.16.
* G. Stampacchia, *Le problème de Dirichlet pour les équations elliptiques du second ordre à
  coefficients discontinus*, Ann. Inst. Fourier 15 (1965).
-/

public section

noncomputable section

open MeasureTheory Metric TopologicalSpace
open scoped ENNReal NNReal RealInnerProductSpace

namespace TauCeti.PDE

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {mu : Measure (EuclideanSpace ℝ ι)}
  [mu.IsAddHaarMeasure]

/-- **Stampacchia's bound on a ball with a small drift, for a right-hand side in divergence
form.** Let `n` be the dimension and let `q > 2` with `q > n`. There is `K > 0`, depending
only on `n`, `q` and the normalization of `mu`, such that the following holds. Let `a` be
measurable and uniformly elliptic on `B = B(x₀, ρ)` with constants `λ, Λ`, let `b` be measurable
with `‖b‖ ≤ β` on `B` and `2βρ ≤ λ`, let `c` be measurable, bounded and nonnegative on `B`, and let
`F ∈ L^q(B; ℝⁿ)`. Then the Dirichlet problem `-∂ᵢ(aⁱʲ ∂ⱼw) + bⁱ ∂ᵢw + c w = ∂ᵢFⁱ` in `B`,
`w = 0` on `∂B`, has a weak solution `w ∈ H¹₀(B)`, that is `a(w, v) = -∫_B ⟪F, ∇v⟫` for every
`v ∈ H¹₀(B)`, with

`|w| ≤ K ρ^(1 - n/q) ‖F‖_{L^q(B)} / λ` almost everywhere on `B`.

In dimension zero the vector datum vanishes, and on an empty ball the bound is vacuous.
In positive dimension and at positive radius, the solution is given by
`TauCeti.PDE.UniformlyEllipticOn.existsUnique_forall_energyFormH1_eq_ball` for
the functional `TauCeti.PDE.divergenceForcing F`, and the bound is the weak maximum principle with
data `TauCeti.PDE.exists_ae_abs_value_le_add_of_sub_mem_w1p0Submodule` on the ball, where the
drift size `β |B|^(1/n)` is at most `|B(0, 1)|^(1/n) λ / 2` and `|B|^(1/n - 1/q)` is a multiple of
`ρ^(1 - n/q)`. -/
theorem exists_forall_energyFormH1_eq_ae_abs_le_divergence_lowerOrder {q : ℝ≥0}
    (hq : 2 < (q : ℝ)) (hqn : (Fintype.card ι : ℝ) < q) :
    ∃ K : ℝ, 0 < K ∧ ∀ {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
      {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {c : EuclideanSpace ℝ ι → ℝ}
      {lam Lam beta gamma : ℝ} {F : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
      {x₀ : EuclideanSpace ℝ ι} {ρ : ℝ},
      UniformlyEllipticOn (ball x₀ ρ) a lam Lam → AEStronglyMeasurable a (mu.restrict (ball x₀ ρ)) →
      AEStronglyMeasurable b (mu.restrict (ball x₀ ρ)) →
      AEStronglyMeasurable c (mu.restrict (ball x₀ ρ)) → (∀ x ∈ ball x₀ ρ, ‖b x‖ ≤ beta) →
      (∀ x ∈ ball x₀ ρ, ‖c x‖ ≤ gamma) → (∀ x ∈ ball x₀ ρ, 0 ≤ c x) → 2 * beta * ρ ≤ lam →
      MemLp F q (mu.restrict (ball x₀ ρ)) →
      ∃ w : W1p0 mu ⟨ball x₀ ρ, isOpen_ball⟩ 2,
        (∀ v : W1p0 mu ⟨ball x₀ ρ, isOpen_ball⟩ 2,
          energyFormH1 a b c (w : W1p mu ⟨ball x₀ ρ, isOpen_ball⟩ 2)
              (v : W1p mu ⟨ball x₀ ρ, isOpen_ball⟩ 2) =
            -∫ x in ball x₀ ρ,
              ⟪F x, W1p.gradient (v : W1p mu ⟨ball x₀ ρ, isOpen_ball⟩ 2) x⟫ ∂mu) ∧
        ∀ᵐ x ∂mu.restrict (ball x₀ ρ), |W1p.value (w : W1p mu ⟨ball x₀ ρ, isOpen_ball⟩ 2) x| ≤
          K * ρ ^ (1 - (Fintype.card ι : ℝ) / q) *
            (eLpNorm F q (mu.restrict (ball x₀ ρ))).toReal / lam := by
  rcases isEmpty_or_nonempty ι with hempty | hι
  · refine ⟨1, one_pos, ?_⟩
    intro a b c lam Lam beta gamma F x₀ ρ _ _ _ _ _ _ _ _ _
    have hF : F = 0 := Subsingleton.elim _ _
    subst F
    refine ⟨0, fun v => by simp, ?_⟩
    filter_upwards [W1p.value_zero_ae (mu := mu) (Omega := ⟨ball x₀ ρ, isOpen_ball⟩) (p := 2)]
      with x hx
    rw [Submodule.coe_zero, hx]
    simp
  set n : ℝ := (Fintype.card ι : ℝ)
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 Fintype.card_pos
  set ω := mu.real (ball (0 : EuclideanSpace ℝ ι) 1)
  have hω : 0 < ω := measureReal_ball_pos _ _ one_pos
  obtain ⟨C, hC, hbound⟩ :=
    exists_ae_abs_value_le_add_of_sub_mem_w1p0Submodule (mu := mu) hq hqn (ω ^ n⁻¹ / 2)
  set e : ℝ := n⁻¹ - (q : ℝ)⁻¹
  refine ⟨C * ω ^ e, by positivity, ?_⟩
  intro a b c lam Lam beta gamma F x₀ ρ h ha hb hc hb_bound hc_bound hc_nonneg hsmall hF
  rcases le_or_gt ρ 0 with hρ | hρ
  · exact ⟨0, fun v => by simp [ball_eq_empty.mpr hρ], by simp [ball_eq_empty.mpr hρ]⟩
  set B : Opens (EuclideanSpace ℝ ι) := ⟨ball x₀ ρ, isOpen_ball⟩
  have hBfin : mu B ≠ ∞ := measure_ball_lt_top.ne
  have : IsFiniteMeasure (mu.restrict (B : Set (EuclideanSpace ℝ ι))) :=
    isFiniteMeasure_restrict.2 hBfin
  have hF2 : MemLp F 2 (mu.restrict B) :=
    hF.mono_exponent (by exact_mod_cast (show ((2 : ℝ≥0) : ℝ) ≤ q by exact_mod_cast hq.le))
  obtain ⟨w, hw, -⟩ := h.existsUnique_forall_energyFormH1_eq_ball ha hb hc hb_bound hc_bound
    hc_nonneg hsmall hρ (divergenceForcing (hF2.toLp F))
  have hwF := fun v => (hw v).trans (divergenceForcing_toLp_apply hF2 v)
  refine ⟨w, hwF, ?_⟩
  -- Haar scaling gives both the dimensionless drift bound and the power of the radius in the data.
  have hvol {t s : ℝ} (ht : n * t = s) :
      mu.real (B : Set (EuclideanSpace ℝ ι)) ^ t = ρ ^ s * ω ^ t :=
    mu.addHaar_real_ball_rpow_of_finrank_mul_eq x₀ hρ (by rwa [finrank_euclideanSpace])
  have hdrift : beta * mu.real (B : Set (EuclideanSpace ℝ ι)) ^ n⁻¹ ≤ ω ^ n⁻¹ / 2 * lam := by
    rw [hvol (mul_inv_cancel₀ hn.ne'), Real.rpow_one]
    nlinarith [Real.rpow_pos_of_pos hω n⁻¹]
  have hzero : ∀ᵐ x ∂mu.restrict B, |W1p.value (0 : W1p mu B 2) x| ≤ 0 :=
    W1p.value_zero_ae.mono fun _ hx => by rw [hx, Pi.zero_apply, abs_zero]
  have hwbound := hbound (u := (w : W1p mu B 2)) (g := 0) (k := 0) (f := 0) hBfin h ha hb hc
    hb_bound hc_bound hc_nonneg hdrift MemLp.zero hF (fun v => by
      rw [hwF v]
      simp only [B, Opens.coe_mk, Pi.zero_apply, zero_mul, integral_zero, zero_sub])
    (by rw [sub_zero]; exact w.property) hzero
  rw [hvol (t := e) (s := 1 - n / q) (by dsimp [e]; field_simp)] at hwbound
  simp only [eLpNorm_zero, ENNReal.toReal_zero, zero_mul, zero_add] at hwbound
  filter_upwards [hwbound] with x hx
  exact hx.trans_eq (by simp only [Opens.coe_mk]; ring)

/-- **The Dirichlet problem with a datum `f + ∂ᵢFⁱ` on a small ball, with a bound.** Let `n ≥ 1`
be the dimension, let `r ≥ 1` with `r > n/2`, and let `q > 2` with `q > n`. There is `K > 0`,
depending only on `n`, `r`, `q` and the normalization of `mu`, such that the following holds. Let
`a` be measurable and uniformly elliptic on `B = B(x₀, ρ)` with constants `λ, Λ`, let `b` be
measurable with `‖b‖ ≤ β` on `B` and `2βρ ≤ λ`, let `c` be measurable, bounded and nonnegative on
`B`, and let `f ∈ Lʳ(B)` and `F ∈ L^q(B; ℝⁿ)`. Then the Dirichlet problem
`-∂ᵢ(aⁱʲ ∂ⱼw) + bⁱ ∂ᵢw + c w = f + ∂ᵢFⁱ` in `B`, `w = 0` on `∂B`, has a weak solution
`w ∈ H¹₀(B)`, that is `a(w, v) = ∫_B f v - ∫_B ⟪F, ∇v⟫` for every `v ∈ H¹₀(B)`, with

`|w| ≤ K (ρ^(2 - n/r) ‖f‖_{Lʳ(B)} + ρ^(1 - n/q) ‖F‖_{L^q(B)}) / λ` almost everywhere on `B`.

It is the sum of the solutions with the data `f`
(`TauCeti.PDE.exists_forall_energyFormH1_eq_setIntegral_ae_abs_le_lowerOrder`) and `∂ᵢFⁱ`
(`TauCeti.PDE.exists_forall_energyFormH1_eq_ae_abs_le_divergence_lowerOrder`). -/
theorem exists_forall_energyFormH1_eq_setIntegral_sub_setIntegral_inner_ae_abs_le_lowerOrder
    [Nonempty ι] {r q : ℝ≥0} (hr : 1 ≤ r) (hrn : (Fintype.card ι : ℝ) < 2 * r)
    (hq : 2 < (q : ℝ)) (hqn : (Fintype.card ι : ℝ) < q) :
    ∃ K : ℝ, 0 < K ∧ ∀ {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
      {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {c : EuclideanSpace ℝ ι → ℝ}
      {lam Lam beta gamma : ℝ} {f : EuclideanSpace ℝ ι → ℝ}
      {F : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {x₀ : EuclideanSpace ℝ ι} {ρ : ℝ},
      UniformlyEllipticOn (ball x₀ ρ) a lam Lam → AEStronglyMeasurable a (mu.restrict (ball x₀ ρ)) →
      AEStronglyMeasurable b (mu.restrict (ball x₀ ρ)) →
      AEStronglyMeasurable c (mu.restrict (ball x₀ ρ)) → (∀ x ∈ ball x₀ ρ, ‖b x‖ ≤ beta) →
      (∀ x ∈ ball x₀ ρ, ‖c x‖ ≤ gamma) → (∀ x ∈ ball x₀ ρ, 0 ≤ c x) → 2 * beta * ρ ≤ lam →
      MemLp f r (mu.restrict (ball x₀ ρ)) → MemLp F q (mu.restrict (ball x₀ ρ)) →
      ∃ w : W1p0 mu ⟨ball x₀ ρ, isOpen_ball⟩ 2,
        (∀ v : W1p0 mu ⟨ball x₀ ρ, isOpen_ball⟩ 2,
          energyFormH1 a b c (w : W1p mu ⟨ball x₀ ρ, isOpen_ball⟩ 2)
              (v : W1p mu ⟨ball x₀ ρ, isOpen_ball⟩ 2) =
            ∫ x in ball x₀ ρ, f x * W1p.value (v : W1p mu ⟨ball x₀ ρ, isOpen_ball⟩ 2) x ∂mu -
              ∫ x in ball x₀ ρ,
                ⟪F x, W1p.gradient (v : W1p mu ⟨ball x₀ ρ, isOpen_ball⟩ 2) x⟫ ∂mu) ∧
        ∀ᵐ x ∂mu.restrict (ball x₀ ρ), |W1p.value (w : W1p mu ⟨ball x₀ ρ, isOpen_ball⟩ 2) x| ≤
          K * (ρ ^ (2 - (Fintype.card ι : ℝ) / r) *
              (eLpNorm f r (mu.restrict (ball x₀ ρ))).toReal +
            ρ ^ (1 - (Fintype.card ι : ℝ) / q) *
              (eLpNorm F q (mu.restrict (ball x₀ ρ))).toReal) / lam := by
  obtain ⟨K₁, -, hsolve₁⟩ :=
    exists_forall_energyFormH1_eq_setIntegral_ae_abs_le_lowerOrder (mu := mu) hr hrn
  obtain ⟨K₂, hK₂, hsolve₂⟩ :=
    exists_forall_energyFormH1_eq_ae_abs_le_divergence_lowerOrder (mu := mu) hq hqn
  refine ⟨max K₁ K₂, lt_max_of_lt_right hK₂, ?_⟩
  intro a b c lam Lam beta gamma f F x₀ ρ h ha hb hc hb_bound hc_bound hc_nonneg hsmall hf hF
  rcases le_or_gt ρ 0 with hρ | hρ
  · exact ⟨0, fun v => by simp [ball_eq_empty.mpr hρ], by simp [ball_eq_empty.mpr hρ]⟩
  set B : Opens (EuclideanSpace ℝ ι) := ⟨ball x₀ ρ, isOpen_ball⟩
  obtain ⟨w₁, hw₁, hb₁⟩ := hsolve₁ h ha hb hc hb_bound hc_bound hc_nonneg hsmall hf hρ
  obtain ⟨w₂, hw₂, hb₂⟩ := hsolve₂ h ha hb hc hb_bound hc_bound hc_nonneg hsmall hF
  have hcoeff := memLp_energyIntegrand_of_bounds (Omega := B) h.upper_nonneg ha hb hc
    (fun _x hx eta xi => h.upper_bound hx eta xi) hb_bound hc_bound
  refine ⟨w₁ + w₂, fun v => ?_, ?_⟩
  · rw [Submodule.coe_add, energyFormH1_add_left hcoeff, hw₁ v, hw₂ v, sub_eq_add_neg]
  filter_upwards [hb₁, hb₂, W1p.value_add_ae (w₁ : W1p mu B 2) (w₂ : W1p mu B 2)]
    with x hx₁ hx₂ hxa
  rw [Submodule.coe_add, hxa, Pi.add_apply]
  have hlam := h.pos
  calc _ ≤ |W1p.value (w₁ : W1p mu B 2) x| + |W1p.value (w₂ : W1p mu B 2) x| := abs_add_le _ _
    _ ≤ max K₁ K₂ * ρ ^ (2 - (Fintype.card ι : ℝ) / r) *
          (eLpNorm f r (mu.restrict (ball x₀ ρ))).toReal / lam +
        max K₁ K₂ * ρ ^ (1 - (Fintype.card ι : ℝ) / q) *
          (eLpNorm F q (mu.restrict (ball x₀ ρ))).toReal / lam := by
        grw [hx₁, hx₂]
        gcongr
        exacts [le_max_left _ _, le_max_right _ _]
    _ = _ := by ring

end TauCeti.PDE
