/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.MaximumPrinciple.GlobalBoundedness.LowerOrder
import TauCeti.Analysis.PDE.EnergyForm.SmallDrift
import TauCeti.MeasureTheory.Function.EssSup.Basic
import TauCeti.MeasureTheory.Function.Lp.Linfty.FixedPoint
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.MeasureTheory.Measure.OpenPos

/-!
# The Dirichlet problem on a small ball with a mass coefficient of either sign

Let `B = B(x₀, ρ) ⊆ ℝⁿ`, let `a` be measurable and uniformly elliptic on `B` with constants
`0 < λ ≤ Λ`, and let `b` and `c` be measurable with `‖b‖ ≤ β` and `|c| ≤ γ` on `B`, with no
condition on the sign of `c`. For `f ∈ Lʳ(B)`, `r > max(1, n/2)`, and `F ∈ L^q(B; ℝⁿ)`,
`q > max(2, n)`, consider the Dirichlet problem

`-∂ᵢ(aⁱʲ ∂ⱼw) + bⁱ ∂ᵢw + c w = f + ∂ᵢFⁱ` in `B`, `w = 0` on `∂B`.

This file proves that when the ball is small against the lower-order coefficients,
`βρ ≤ ηλ` and `γρ² ≤ ηλ` for a constant `η > 0` depending only on `n`, `r`, `q` and the
normalization of the Haar measure, the problem has a weak solution `w ∈ H¹₀(B)` with

`|w| ≤ K (ρ^(2 - n/r) ‖f‖_{Lʳ(B)} + ρ^(1 - n/q) ‖F‖_{L^q(B)}) / λ` almost everywhere on `B`

(in the `TauCeti.PDE` namespace,
`exists_forall_energyFormH1_eq_setIntegral_sub_setIntegral_inner_ae_abs_le_of_mul_sq_le`).
For `c ≥ 0` this holds on every ball with `2βρ ≤ λ` (in the `TauCeti.PDE` namespace,
`exists_forall_energyFormH1_eq_setIntegral_sub_setIntegral_inner_ae_abs_le_lowerOrder`), by
Stampacchia's truncation method. Without a sign on `c`, testing against the truncations
`(w - l)⁺` leaves the term `l ∫ c (w - l)⁺`, which has no sign, so the truncation method does not
apply directly. The smallness of `γρ²` replaces the sign condition: it is what splits a weak
solution of the equation with data and a mass term of either sign into a bounded part and a
solution of the homogeneous equation, the step by which De Giorgi's local boundedness passes from
the homogeneous equation to the equation with data (Gilbarg–Trudinger, Theorem 8.17).

## The argument

The mass term is moved to the right-hand side and the resulting map is a contraction of
`L∞(B)`. For `z ∈ L∞(B)` let `S z ∈ H¹₀(B)` be a solution with the bound above of

`-∂ᵢ(aⁱʲ ∂ⱼw) + bⁱ ∂ᵢw = (f - c z) + ∂ᵢFⁱ`,

which exists since the mass coefficient of this equation is `0`. The difference `S z₁ - S z₂`
solves the same equation with the bounded datum `c (z₂ - z₁)` and no divergence term, so
Stampacchia's bound for arbitrary solutions in `H¹₀(B)`
(`TauCeti.PDE.exists_ae_abs_value_le_mul_div_mul_rpow_drift`) bounds it by
`K₂ ρ² γ ‖z₁ - z₂‖_{L∞} / λ`, at most `‖z₁ - z₂‖_{L∞} / 2` when `K₂ γρ² ≤ λ / 2`. Banach's fixed
point theorem gives `z = S z` almost everywhere, and then `w = S z` solves the equation with the
mass term, since `c z = c w`. The fixed point is at distance at most `2 ‖S 0‖_{L∞}` from `0`,
which gives the bound with `K = 2 K₁`, `K₁` the constant for the datum `f + ∂ᵢFⁱ` without mass
term.

## References

* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Theorems 8.15 and 8.17.
* G. Stampacchia, *Le problème de Dirichlet pour les équations elliptiques du second ordre à
  coefficients discontinus*, Ann. Inst. Fourier 15 (1965), 189–258.
-/

public section

noncomputable section

open MeasureTheory Metric Set TopologicalSpace TauCeti.MeasureTheory
open scoped ENNReal NNReal RealInnerProductSpace

namespace TauCeti.PDE

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {mu : Measure (EuclideanSpace ℝ ι)}
  [mu.IsAddHaarMeasure]

/-- **Stampacchia's bound on a small ball for a bounded datum.** Let `n ≥ 1` be the dimension and
let `r > 1` with `r > n/2`. There is `K > 0`, depending only on `n`, `r` and the normalization of
`mu`, such that every weak solution `w ∈ H¹₀(B)` of `-∂ᵢ(aⁱʲ ∂ⱼw) + bⁱ ∂ᵢw = g` on
`B = B(x₀, ρ)`, with `a` uniformly elliptic, `‖b‖ ≤ β`, `2βρ ≤ λ` and `|g| ≤ M` almost everywhere
on `B`, satisfies `|w| ≤ K ρ² M / λ` almost everywhere on `B`. -/
private theorem exists_ae_abs_value_le_mul_sq_mul_div_of_ae_abs_le [Nonempty ι] {r : ℝ≥0}
    (hr : 1 < r) (hrn : (Fintype.card ι : ℝ) < 2 * r) :
    ∃ K : ℝ, 0 < K ∧ ∀ {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
      {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {lam Lam beta M : ℝ}
      {g : EuclideanSpace ℝ ι → ℝ} {x₀ : EuclideanSpace ℝ ι} {ρ : ℝ}
      {w : W1p0 mu ⟨ball x₀ ρ, isOpen_ball⟩ 2},
      UniformlyEllipticOn (ball x₀ ρ) a lam Lam → AEStronglyMeasurable a (mu.restrict (ball x₀ ρ)) →
      AEStronglyMeasurable b (mu.restrict (ball x₀ ρ)) → (∀ x ∈ ball x₀ ρ, ‖b x‖ ≤ beta) →
      2 * beta * ρ ≤ lam → 0 < ρ → AEStronglyMeasurable g (mu.restrict (ball x₀ ρ)) →
      (∀ᵐ x ∂mu.restrict (ball x₀ ρ), |g x| ≤ M) →
      (∀ v : W1p0 mu ⟨ball x₀ ρ, isOpen_ball⟩ 2,
        energyFormH1 a b 0 (w : W1p mu ⟨ball x₀ ρ, isOpen_ball⟩ 2)
            (v : W1p mu ⟨ball x₀ ρ, isOpen_ball⟩ 2) =
          ∫ x in ball x₀ ρ, g x * W1p.value (v : W1p mu ⟨ball x₀ ρ, isOpen_ball⟩ 2) x ∂mu) →
      ∀ᵐ x ∂mu.restrict (ball x₀ ρ), |W1p.value (w : W1p mu ⟨ball x₀ ρ, isOpen_ball⟩ 2) x| ≤
        K * (ρ ^ 2 * M) / lam := by
  set n : ℝ := (Fintype.card ι : ℝ)
  obtain ⟨C, hC, hstamp⟩ := exists_ae_abs_value_le_mul_div_mul_rpow_drift (mu := mu) hr hrn
  set ω := mu.real (ball (0 : EuclideanSpace ℝ ι) 1)
  have hω : 0 < ω := measureReal_ball_pos _ _ one_pos
  set e : ℝ := 2 / n - (r : ℝ)⁻¹
  refine ⟨C * ω ^ e * ω ^ (1 / (r : ℝ)), by positivity, ?_⟩
  intro a b lam Lam beta M g x₀ ρ w h ha hb hb_bound hsmall hρ hg hgM hw
  set B : Opens (EuclideanSpace ℝ ι) := ⟨ball x₀ ρ, isOpen_ball⟩
  have hBfin : mu B ≠ ∞ := measure_ball_lt_top.ne
  have : IsFiniteMeasure (mu.restrict (ball x₀ ρ)) := isFiniteMeasure_restrict.2 hBfin
  have hlam := h.pos
  have hbeta : 0 ≤ beta := (norm_nonneg _).trans (hb_bound x₀ (mem_ball_self hρ))
  have hgM' : ∀ᵐ x ∂mu.restrict (ball x₀ ρ), ‖g x‖ ≤ M :=
    hgM.mono fun x hx => by rwa [Real.norm_eq_abs]
  -- The Poincaré inequality `‖v‖_{L²} ≤ ρ ‖∇v‖_{L²}` on `H¹₀(B)` makes the drift small.
  have hsmallB : ∀ v ∈ w1p0Submodule mu B 2,
      2 * beta * ‖W1p.value v‖ ≤ lam * ‖W1p.gradient v‖ := fun v hv => by
    calc 2 * beta * ‖W1p.value v‖ ≤ 2 * beta * (ρ * ‖W1p.gradient v‖) := by
          gcongr
          exact W1p.norm_value_le_mul_norm_gradient_of_eq_ball hρ rfl hv
      _ = 2 * beta * ρ * ‖W1p.gradient v‖ := by ring
      _ ≤ lam * ‖W1p.gradient v‖ := by gcongr
  -- `|B|^e = ρ^(2 - n/r) |B(0, 1)|^e` and `ρ^(2 - n/r) ‖g‖_{Lʳ(B)} ≤ |B(0, 1)|^(1/r) ρ² M`.
  have hmeas : mu.real (ball x₀ ρ) ^ e = ρ ^ (2 - n / r) * ω ^ e :=
    Measure.addHaar_real_ball_rpow_of_finrank_mul_eq _ _ hρ (by
      rw [finrank_euclideanSpace]
      simp only [e, n]
      field_simp)
  have hdatum := Measure.rpow_sub_mul_toReal_eLpNorm_ball_le_of_ae_norm_le mu (p := r) 2 hρ hg hgM'
  rw [finrank_euclideanSpace, ENNReal.ofReal_coe_nnreal] at hdatum
  filter_upwards [hstamp (Omega := B) (c := 0) (gamma := 0) hBfin h ha hb
    aestronglyMeasurable_const hb_bound (fun _ _ => by simp) (fun _ _ => le_rfl) hsmallB
    (MemLp.of_bound hg M hgM') hw] with x hx
  refine hx.trans ?_
  simp only [B, Opens.coe_mk, hmeas]
  calc C * (eLpNorm g r (mu.restrict (ball x₀ ρ))).toReal / lam * (ρ ^ (2 - n / r) * ω ^ e)
      = C * ω ^ e * (ρ ^ (2 - n / r) * (eLpNorm g r (mu.restrict (ball x₀ ρ))).toReal) / lam := by
        ring
    _ ≤ C * ω ^ e * (ω ^ (1 / (r : ℝ)) * (ρ ^ (2 : ℝ) * M)) / lam := by gcongr
    _ = _ := by rw [Real.rpow_two]; ring

omit [DecidableEq ι] in
/-- The difference of two weak solutions of `-∂ᵢ(aⁱʲ ∂ⱼw) + bⁱ ∂ᵢw = (f - c zₖ) + ∂ᵢFⁱ`, `k = 1, 2`,
solves `-∂ᵢ(aⁱʲ ∂ⱼw) + bⁱ ∂ᵢw = c (z₂ - z₁)`, when both data lie in `Lʳ(U)` with `r > 1` and
`n (2 - r) < 2 r`, so that they pair with `H¹₀(U)`. -/
private theorem energyFormH1_sub_eq_setIntegral_mul_sub [Nonempty ι]
    {U : Opens (EuclideanSpace ℝ ι)} {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {c f z₁ z₂ : EuclideanSpace ℝ ι → ℝ}
    {F : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {w₁ w₂ : W1p mu U 2} {r : ℝ≥0}
    (hUfin : mu U ≠ ∞) (hab : MemLp (fun x => energyIntegrand (a x) (b x) 0) ⊤ (mu.restrict U))
    (hr : 1 < r) (hrn : (Fintype.card ι : ℝ) * (2 - r) < 2 * r)
    (hf₁ : MemLp (fun x => f x - c x * z₁ x) r (mu.restrict U))
    (hf₂ : MemLp (fun x => f x - c x * z₂ x) r (mu.restrict U))
    (hw₁ : ∀ v : W1p0 mu U 2, energyFormH1 a b 0 w₁ (v : W1p mu U 2) =
      ∫ x in U, (f x - c x * z₁ x) * W1p.value (v : W1p mu U 2) x ∂mu -
        ∫ x in U, ⟪F x, W1p.gradient (v : W1p mu U 2) x⟫ ∂mu)
    (hw₂ : ∀ v : W1p0 mu U 2, energyFormH1 a b 0 w₂ (v : W1p mu U 2) =
      ∫ x in U, (f x - c x * z₂ x) * W1p.value (v : W1p mu U 2) x ∂mu -
        ∫ x in U, ⟪F x, W1p.gradient (v : W1p mu U 2) x⟫ ∂mu)
    (v : W1p0 mu U 2) :
    energyFormH1 a b 0 (w₁ - w₂) (v : W1p mu U 2) =
      ∫ x in U, c x * (z₂ x - z₁ x) * W1p.value (v : W1p mu U 2) x ∂mu := by
  have hrn' : (Module.finrank ℝ (EuclideanSpace ℝ ι) : ℝ) * (2 - r) < 2 * r := by
    rwa [finrank_euclideanSpace]
  rw [energyFormH1_sub_left (c := 0) hab, hw₁ v, hw₂ v, sub_sub_sub_cancel_right,
    ← integral_sub (W1p0.integrable_mul_value_of_memLp hUfin hr hrn' hf₁ v)
      (W1p0.integrable_mul_value_of_memLp hUfin hr hrn' hf₂ v)]
  exact integral_congr_ae (.of_forall fun x => by ring)

omit [DecidableEq ι] in
/-- If `w` solves `-∂ᵢ(aⁱʲ ∂ⱼw) + bⁱ ∂ᵢw = (f - c z) + ∂ᵢFⁱ` on `U` and `w = z` almost everywhere,
then `w` solves `-∂ᵢ(aⁱʲ ∂ⱼw) + bⁱ ∂ᵢw + c w = f + ∂ᵢFⁱ`, when `f` and `c z` lie in `Lʳ(U)` with
`r > 1` and `n (2 - r) < 2 r`. -/
private theorem energyFormH1_eq_setIntegral_sub_setIntegral_inner_of_ae_eq [Nonempty ι]
    {U : Opens (EuclideanSpace ℝ ι)} {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {c f z : EuclideanSpace ℝ ι → ℝ}
    {F : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {w : W1p mu U 2} {r : ℝ≥0}
    (hUfin : mu U ≠ ∞) (hab : MemLp (fun x => energyIntegrand (a x) (b x) 0) ⊤ (mu.restrict U))
    (hc : MemLp c ⊤ (mu.restrict U)) (hr : 1 < r)
    (hrn : (Fintype.card ι : ℝ) * (2 - r) < 2 * r) (hf : MemLp f r (mu.restrict U))
    (hcz : MemLp (fun x => c x * z x) r (mu.restrict U))
    (hwz : W1p.value w =ᵐ[mu.restrict U] z)
    (hw : ∀ v : W1p0 mu U 2, energyFormH1 a b 0 w (v : W1p mu U 2) =
      ∫ x in U, (f x - c x * z x) * W1p.value (v : W1p mu U 2) x ∂mu -
        ∫ x in U, ⟪F x, W1p.gradient (v : W1p mu U 2) x⟫ ∂mu)
    (v : W1p0 mu U 2) :
    energyFormH1 a b c w (v : W1p mu U 2) =
      ∫ x in U, f x * W1p.value (v : W1p mu U 2) x ∂mu -
        ∫ x in U, ⟪F x, W1p.gradient (v : W1p mu U 2) x⟫ ∂mu := by
  have hrn' : (Module.finrank ℝ (EuclideanSpace ℝ ι) : ℝ) * (2 - r) < 2 * r := by
    rwa [finrank_euclideanSpace]
  have hmass : ∫ x in U, c x * W1p.value w x * W1p.value (v : W1p mu U 2) x ∂mu =
      ∫ x in U, c x * z x * W1p.value (v : W1p mu U 2) x ∂mu :=
    integral_congr_ae (hwz.mono fun x hx => by simp only [hx])
  rw [energyFormH1_eq_energyFormH1_zero_add_setIntegral hab hc, hw v, hmass]
  simp only [sub_mul]
  rw [integral_sub (W1p0.integrable_mul_value_of_memLp hUfin hr hrn' hf v)
    (W1p0.integrable_mul_value_of_memLp hUfin hr hrn' hcz v)]
  ring

/-- **The contraction estimate.** Let `n ≥ 1` be the dimension and let `r > 1` with `r > n/2`.
There is `η ∈ (0, 1/2]`, depending only on `n`, `r` and the normalization of `mu`, such that the
following holds on `B = B(x₀, ρ)` with `a` uniformly elliptic, `‖b‖ ≤ β`, `|c| ≤ γ`, `βρ ≤ ηλ` and
`γρ² ≤ ηλ`. If `w₁, w₂ ∈ H¹₀(B)` solve `-∂ᵢ(aⁱʲ ∂ⱼw) + bⁱ ∂ᵢw = (f - c zₖ) + ∂ᵢFⁱ` for
`z₁, z₂ ∈ L∞(B)`, then

`|w₁ - w₂| ≤ ‖z₁ - z₂‖_{L∞(B)} / 2` almost everywhere on `B`. -/
private theorem exists_ae_abs_value_sub_value_le [Nonempty ι] {r : ℝ≥0} (hr : 1 < r)
    (hrn : (Fintype.card ι : ℝ) < 2 * r) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1 / 2 ∧ ∀ {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
      {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {c : EuclideanSpace ℝ ι → ℝ}
      {lam Lam beta gamma : ℝ} {f : EuclideanSpace ℝ ι → ℝ}
      {F : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {x₀ : EuclideanSpace ℝ ι} {ρ : ℝ}
      {z₁ z₂ : Lp ℝ ∞ (mu.restrict (ball x₀ ρ))} {w₁ w₂ : W1p0 mu ⟨ball x₀ ρ, isOpen_ball⟩ 2},
      UniformlyEllipticOn (ball x₀ ρ) a lam Lam → AEStronglyMeasurable a (mu.restrict (ball x₀ ρ)) →
      AEStronglyMeasurable b (mu.restrict (ball x₀ ρ)) →
      AEStronglyMeasurable c (mu.restrict (ball x₀ ρ)) → (∀ x ∈ ball x₀ ρ, ‖b x‖ ≤ beta) →
      (∀ x ∈ ball x₀ ρ, ‖c x‖ ≤ gamma) → beta * ρ ≤ η * lam → gamma * ρ ^ 2 ≤ η * lam → 0 < ρ →
      MemLp (fun x => f x - c x * z₁ x) r (mu.restrict (ball x₀ ρ)) →
      MemLp (fun x => f x - c x * z₂ x) r (mu.restrict (ball x₀ ρ)) →
      (∀ v : W1p0 mu ⟨ball x₀ ρ, isOpen_ball⟩ 2,
        energyFormH1 a b 0 (w₁ : W1p mu ⟨ball x₀ ρ, isOpen_ball⟩ 2)
            (v : W1p mu ⟨ball x₀ ρ, isOpen_ball⟩ 2) =
          ∫ x in ball x₀ ρ,
              (f x - c x * z₁ x) * W1p.value (v : W1p mu ⟨ball x₀ ρ, isOpen_ball⟩ 2) x ∂mu -
            ∫ x in ball x₀ ρ,
              ⟪F x, W1p.gradient (v : W1p mu ⟨ball x₀ ρ, isOpen_ball⟩ 2) x⟫ ∂mu) →
      (∀ v : W1p0 mu ⟨ball x₀ ρ, isOpen_ball⟩ 2,
        energyFormH1 a b 0 (w₂ : W1p mu ⟨ball x₀ ρ, isOpen_ball⟩ 2)
            (v : W1p mu ⟨ball x₀ ρ, isOpen_ball⟩ 2) =
          ∫ x in ball x₀ ρ,
              (f x - c x * z₂ x) * W1p.value (v : W1p mu ⟨ball x₀ ρ, isOpen_ball⟩ 2) x ∂mu -
            ∫ x in ball x₀ ρ,
              ⟪F x, W1p.gradient (v : W1p mu ⟨ball x₀ ρ, isOpen_ball⟩ 2) x⟫ ∂mu) →
      ∀ᵐ x ∂mu.restrict (ball x₀ ρ),
        |W1p.value (w₁ : W1p mu ⟨ball x₀ ρ, isOpen_ball⟩ 2) x -
            W1p.value (w₂ : W1p mu ⟨ball x₀ ρ, isOpen_ball⟩ 2) x| ≤
          1 / 2 * ‖z₁ - z₂‖ := by
  obtain ⟨K, hK, hbound⟩ := exists_ae_abs_value_le_mul_sq_mul_div_of_ae_abs_le (mu := mu) hr hrn
  refine ⟨min (1 / 2) (2 * K)⁻¹, by positivity, min_le_left _ _, ?_⟩
  intro a b c lam Lam beta gamma f F x₀ ρ z₁ z₂ w₁ w₂ h ha hb hc hb_bound hc_bound hβρ hγρ hρ hf₁
    hf₂ hw₁ hw₂
  have hlam := h.pos
  have hgamma : 0 ≤ gamma := (norm_nonneg _).trans (hc_bound x₀ (mem_ball_self hρ))
  have hsmall : 2 * beta * ρ ≤ lam := by nlinarith [min_le_left (1 / 2 : ℝ) (2 * K)⁻¹]
  -- The contraction constant `K γ ρ² / λ` is at most `1/2`.
  have hmass : K * (gamma * ρ ^ 2) ≤ lam / 2 :=
    calc K * (gamma * ρ ^ 2) ≤ K * ((2 * K)⁻¹ * lam) := mul_le_mul_of_nonneg_left
          (hγρ.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hlam.le)) hK.le
      _ = lam / 2 := by field_simp
  have hr1 : (1 : ℝ) < r := by exact_mod_cast hr
  have hab := memLp_energyIntegrand_of_bounds (Omega := ⟨ball x₀ ρ, isOpen_ball⟩) (c := 0)
    (gamma := 0) h.upper_nonneg ha hb aestronglyMeasurable_const
    (fun _x hx eta xi => h.upper_bound hx eta xi) hb_bound
    (fun _ _ => by simp)
  -- The datum `c (z₂ - z₁)` of the difference is bounded by `γ ‖z₁ - z₂‖`.
  have hdatum : ∀ᵐ x ∂mu.restrict (ball x₀ ρ), |c x * (z₂ x - z₁ x)| ≤ gamma * ‖z₁ - z₂‖ := by
    filter_upwards [Lp.coeFn_sub z₁ z₂, Lp.ae_norm_le_norm_top (z₁ - z₂),
      ae_restrict_mem measurableSet_ball] with x hx hxn hxB
    rw [hx, Pi.sub_apply, Real.norm_eq_abs] at hxn
    rw [abs_mul, abs_sub_comm]
    exact mul_le_mul (hc_bound x hxB) hxn (abs_nonneg _) hgamma
  have hd := hbound (w := w₁ - w₂) (g := fun x => c x * (z₂ x - z₁ x)) h ha hb hb_bound hsmall hρ
    (hc.mul ((Lp.aestronglyMeasurable z₂).sub (Lp.aestronglyMeasurable z₁))) hdatum
    (fun v => by
      rw [Submodule.coe_sub]
      exact energyFormH1_sub_eq_setIntegral_mul_sub measure_ball_lt_top.ne hab hr
        (mul_two_sub_lt_two_mul_of_lt_two_mul (Nat.cast_nonneg _) hr1 hrn) hf₁ hf₂ hw₁ hw₂ v)
  filter_upwards [hd, W1p.value_sub_ae (w₁ : W1p mu ⟨ball x₀ ρ, isOpen_ball⟩ 2)
    (w₂ : W1p mu ⟨ball x₀ ρ, isOpen_ball⟩ 2)] with x hx hxs
  rw [Submodule.coe_sub, hxs, Pi.sub_apply] at hx
  refine hx.trans ?_
  rw [div_le_iff₀ hlam]
  nlinarith [norm_nonneg (z₁ - z₂)]

omit [DecidableEq ι] in
/-- On a ball, a bounded measurable coefficient `c` times an element `z` of `L∞` lies in every
`Lʳ`. -/
private theorem memLp_mul_coeFn {c : EuclideanSpace ℝ ι → ℝ} {gamma : ℝ}
    {x₀ : EuclideanSpace ℝ ι} {ρ : ℝ} {r : ℝ≥0∞}
    (hc : AEStronglyMeasurable c (mu.restrict (ball x₀ ρ)))
    (hc_bound : ∀ x ∈ ball x₀ ρ, ‖c x‖ ≤ gamma) (z : Lp ℝ ∞ (mu.restrict (ball x₀ ρ))) :
    MemLp (fun x => c x * z x) r (mu.restrict (ball x₀ ρ)) := by
  have : IsFiniteMeasure (mu.restrict (ball x₀ ρ)) :=
    isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  refine MemLp.of_bound (hc.mul (Lp.aestronglyMeasurable z)) (gamma * ‖z‖) ?_
  filter_upwards [Lp.ae_norm_le_norm_top z, ae_restrict_mem measurableSet_ball] with x hx hxB
  rw [norm_mul]
  exact mul_le_mul (hc_bound x hxB) hx (norm_nonneg _) ((norm_nonneg _).trans (hc_bound x hxB))

/-- **The Dirichlet problem with a mass coefficient of either sign on a small ball, with a
bound.** Let `n ≥ 1` be the dimension, let `r > 1` with `r > n/2`, and let `q > 2` with `q > n`.
There are `η > 0` and `K > 0`, depending only on `n`, `r`, `q` and the normalization of `mu`, such
that the following holds. Let `a` be measurable and uniformly elliptic on `B = B(x₀, ρ)` with
constants `λ, Λ`, let `b` and `c` be measurable with `‖b‖ ≤ β` and `|c| ≤ γ` on `B`, `c` of either
sign, with `βρ ≤ ηλ` and `γρ² ≤ ηλ`, and let `f ∈ Lʳ(B)` and `F ∈ L^q(B; ℝⁿ)`. Then the Dirichlet
problem `-∂ᵢ(aⁱʲ ∂ⱼw) + bⁱ ∂ᵢw + c w = f + ∂ᵢFⁱ` in `B`, `w = 0` on `∂B`, has a weak solution
`w ∈ H¹₀(B)`, that is `a(w, v) = ∫_B f v - ∫_B ⟪F, ∇v⟫` for every `v ∈ H¹₀(B)`, with

`|w| ≤ K (ρ^(2 - n/r) ‖f‖_{Lʳ(B)} + ρ^(1 - n/q) ‖F‖_{L^q(B)}) / λ` almost everywhere on `B`.

For `c ≥ 0` the smallness of `γρ²` is not needed:
`TauCeti.PDE.exists_forall_energyFormH1_eq_setIntegral_sub_setIntegral_inner_ae_abs_le_lowerOrder`.
-/
theorem exists_forall_energyFormH1_eq_setIntegral_sub_setIntegral_inner_ae_abs_le_of_mul_sq_le
    [Nonempty ι] {r q : ℝ≥0} (hr : 1 < r) (hrn : (Fintype.card ι : ℝ) < 2 * r)
    (hq : 2 < (q : ℝ)) (hqn : (Fintype.card ι : ℝ) < q) :
    ∃ η K : ℝ, 0 < η ∧ 0 < K ∧ ∀ {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
      {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {c : EuclideanSpace ℝ ι → ℝ}
      {lam Lam beta gamma : ℝ} {f : EuclideanSpace ℝ ι → ℝ}
      {F : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {x₀ : EuclideanSpace ℝ ι} {ρ : ℝ},
      UniformlyEllipticOn (ball x₀ ρ) a lam Lam → AEStronglyMeasurable a (mu.restrict (ball x₀ ρ)) →
      AEStronglyMeasurable b (mu.restrict (ball x₀ ρ)) →
      AEStronglyMeasurable c (mu.restrict (ball x₀ ρ)) → (∀ x ∈ ball x₀ ρ, ‖b x‖ ≤ beta) →
      (∀ x ∈ ball x₀ ρ, ‖c x‖ ≤ gamma) → beta * ρ ≤ η * lam → gamma * ρ ^ 2 ≤ η * lam →
      MemLp f r (mu.restrict (ball x₀ ρ)) → MemLp F q (mu.restrict (ball x₀ ρ)) → 0 < ρ →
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
  have hr1 : (1 : ℝ) < r := by exact_mod_cast hr
  have hrn' := mul_two_sub_lt_two_mul_of_lt_two_mul (Nat.cast_nonneg (Fintype.card ι)) hr1 hrn
  obtain ⟨K₁, hK₁, hsolve⟩ :=
    exists_forall_energyFormH1_eq_setIntegral_sub_setIntegral_inner_ae_abs_le_lowerOrder
      (mu := mu) hr hrn hq hqn
  obtain ⟨η, hη, hη2, hcontr⟩ := exists_ae_abs_value_sub_value_le (mu := mu) hr hrn
  refine ⟨η, 2 * K₁, hη, by positivity, ?_⟩
  intro a b c lam Lam beta gamma f F x₀ ρ h ha hb hc hb_bound hc_bound hβρ hγρ hf hF hρ
  set B : Opens (EuclideanSpace ℝ ι) := ⟨ball x₀ ρ, isOpen_ball⟩
  have : IsFiniteMeasure (mu.restrict (ball x₀ ρ)) :=
    isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  have hlam := h.pos
  have hsmall : 2 * beta * ρ ≤ lam := by nlinarith
  -- The datum `f - c z` lies in `Lʳ(B)` for every `z ∈ L∞(B)`.
  have hcz := fun z => memLp_mul_coeFn (r := r) hc hc_bound z
  have hdatum : ∀ z : Lp ℝ ∞ (mu.restrict (ball x₀ ρ)),
      MemLp (fun x => f x - c x * z x) r (mu.restrict (ball x₀ ρ)) := fun z => hf.sub (hcz z)
  -- The solutions `S z` of the equation without mass term and with the datum `f - c z`.
  choose S hS hSb using fun z : Lp ℝ ∞ (mu.restrict (ball x₀ ρ)) =>
    hsolve (c := 0) (gamma := 0) h ha hb aestronglyMeasurable_const hb_bound (fun _ _ => by simp)
      (fun _ _ => le_rfl) hsmall (hdatum z) hF hρ
  -- The values of `S` have a fixed point `z` in `L∞(B)`, and `w = S z` solves the equation.
  set P := K₁ * (ρ ^ (2 - (Fintype.card ι : ℝ) / r) *
      (eLpNorm f r (mu.restrict (ball x₀ ρ))).toReal +
    ρ ^ (1 - (Fintype.card ι : ℝ) / q) * (eLpNorm F q (mu.restrict (ball x₀ ρ))).toReal) / lam
  have hP : 0 ≤ P := div_nonneg (mul_nonneg hK₁.le (add_nonneg
    (mul_nonneg (Real.rpow_nonneg hρ.le _) ENNReal.toReal_nonneg)
    (mul_nonneg (Real.rpow_nonneg hρ.le _) ENNReal.toReal_nonneg))) hlam.le
  have hf0 : eLpNorm (fun x => f x - c x * (0 : Lp ℝ ∞ (mu.restrict (ball x₀ ρ))) x) r
      (mu.restrict (ball x₀ ρ)) = eLpNorm f r (mu.restrict (ball x₀ ρ)) :=
    eLpNorm_congr_ae ((Lp.coeFn_zero _ _ _).mono fun x hx => by
      dsimp only
      rw [hx, Pi.zero_apply, mul_zero, sub_zero])
  obtain ⟨z, hwz, hz⟩ := Lp.exists_ae_eq_and_norm_le_of_ae_norm_sub_le
    (V := fun z => W1p.value (S z : W1p mu B 2)) (K := 1 / 2) (by norm_num) hP
    (fun z => memLp_top_of_bound (Lp.aestronglyMeasurable _) _
      ((hSb z).mono fun x hx => by rwa [Real.norm_eq_abs]))
    (fun z₁ z₂ => (hcontr h ha hb hc hb_bound hc_bound hβρ hγρ hρ (hdatum z₁) (hdatum z₂) (hS z₁)
      (hS z₂)).mono fun x hx => by rw [Real.norm_eq_abs]; exact_mod_cast hx)
    ((hSb 0).mono fun x hx => by
      rw [Real.norm_eq_abs]
      simpa only [hf0] using hx)
  refine ⟨S z, energyFormH1_eq_setIntegral_sub_setIntegral_inner_of_ae_eq
    measure_ball_lt_top.ne (memLp_energyIntegrand_of_bounds (c := 0) (gamma := 0)
      h.upper_nonneg ha hb aestronglyMeasurable_const (fun _x hx eta xi => h.upper_bound hx eta xi)
      hb_bound (fun _ _ => by simp))
    (memLp_top_of_bound hc gamma ((ae_restrict_mem measurableSet_ball).mono hc_bound)) hr hrn' hf
    (hcz z) hwz (hS z), ?_⟩
  -- The bound `‖z‖ ≤ P / (1 - 1/2) = 2 P`.
  filter_upwards [hwz, Lp.ae_norm_le_norm_top z] with x h₁ h₂
  rw [h₁, ← Real.norm_eq_abs]
  calc ‖z x‖ ≤ P / (1 - (1 / 2 : ℝ≥0)) := h₂.trans hz
    _ = _ := by simp only [P]; norm_num; ring

end TauCeti.PDE
