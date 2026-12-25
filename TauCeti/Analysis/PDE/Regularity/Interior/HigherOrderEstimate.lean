/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Regularity.Interior.Estimate
public import TauCeti.Analysis.PDE.Regularity.Interior.SobolevCoefficients
import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic
import TauCeti.Analysis.Normed.Lp.PiLp.Basic
import TauCeti.Analysis.Normed.Module.Ball
import TauCeti.Analysis.PDE.Ellipticity.Regularity
import TauCeti.Analysis.Sobolev.W1p.Lipschitz.Basic
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv.Assembly
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.Lp.Restriction
import TauCeti.Topology.Instances.Matrix

/-!
# The scaled interior `H^{k+2}` estimate

Let `k ≥ 0`, let `u ∈ H¹(Ω)` be a weak solution of

`-∂ᵢ(aⁱʲ ∂ⱼu) + ⟪b, ∇u⟫ + c u = F` in `Ω`, with `F ∈ W^{k,2}(Ω)`

and no boundary condition, where `a` is uniformly elliptic with constants `λ ≤ Λ` and
`K`-Lipschitz, with entries in `W^{k+1,∞}(Ω)`, and `b`, `c` have components in `W^{k,∞}(Ω)`.
Interior regularity `u ∈ H^{k+2}_loc(Ω)` is
`TauCeti.PDE.UniformlyEllipticOn.exists_value_eq_value_restrictL_of_wkp_top`; its estimate from the
closed graph theorem has a constant depending on the coefficients themselves. This file proves the
estimate in the scaled form of Evans (§6.3.1, Theorem 2) and Gilbarg–Trudinger (Theorem 8.10), on
every open `V` whose `δ`-thickening lies in `Ω`
(`TauCeti.PDE.UniformlyEllipticOn.exists_value_eq_value_restrictL_and_seminorm_le_of_thickening`):
if the dimensionless coefficient parameters

`Λ / λ`, `δ K / λ`, `δ ^ l |Aⁱʲ|_{l,∞} / λ` (`2 ≤ l ≤ k + 1`),
`δ ^ (l + 1) |Bᵢ|_{l,∞} / λ`, `δ ^ (l + 2) |C|_{l,∞} / λ` (`l ≤ k`)

are at most `M`, and `δ ^ (l + 2) |F|_{l,2} ≤ D λ` for `l ≤ k`, then

`δ ^ l |u|_{l,2; V} ≤ C (D + ‖u‖_{L²(Ω)})` for every `l ≤ k + 2`,

with `C` depending only on the dimension, `k` and `M`. Every quantity has the scaling of the
dilation `x ↦ δ x`, so the constant does not depend on `δ`, `Ω`, `V` or the coefficients beyond
these bounds. The case `k = 0` is the interior `H²` estimate of
`TauCeti.Analysis.PDE.Regularity.Interior.Estimate`, and the case `k = 1` under classical
hypotheses on the coefficients is `TauCeti.Analysis.PDE.Regularity.Interior.ThirdOrder`.

For the principal equation with a coefficient of class `C^{k+1}` whose derivatives of order at most
`k + 1` are bounded by `A`, the estimate on a ball gives, near each point of `Ω`,

`‖u‖_{W^{k+2,2}} ≤ C (‖F‖_{W^{k,2}(Ω)} + ‖u‖_{H¹(Ω)})`,

with `C` depending on the coefficient only through `λ`, `Λ` and `A`
(`TauCeti.PDE.exists_value_eq_value_restrictL_and_norm_le_of_mem`). Dividing `(a, F)` by `λ` does
not change the solutions, so if `Λ ≤ ratio · λ` and the derivatives are bounded by `A λ`, then
`‖u‖_{W^{k+2,2}} ≤ C (‖F‖_{W^{k,2}(Ω)} / λ + ‖u‖_{H¹(Ω)})` with `C` depending on `λ` and `Λ` only
through `ratio` (`TauCeti.PDE.exists_value_eq_value_restrictL_and_norm_le_of_mem_of_le_mul`).

## The argument

The proof is an induction on `k`, with `M` fixed. For the step from `k` to `k + 1`, let
`W = V_{δ/2}` be the `δ / 2`-thickening of `V`, so that `W_{δ/2} ⊆ V_δ ⊆ Ω`.

* **The solution on `W`.** The estimate of order `k` at the scale `δ / 2` bounds the seminorms of
  `u` on `W` of order at most `k + 2`; the coefficient bounds at the scale `δ` imply those at the
  scale `δ / 2`.
* **The principal equation on `W`.** On `W`, `u` solves `-∂ᵢ(aⁱʲ ∂ⱼu) = G` with
  `G = F - ⟪b, ∇u⟫ - c u ∈ W^{k+1,2}(W)`, and the Leibniz estimate bounds `δ ^ (l + 2) |G|_{l,2}`
  by `λ` times a multiple of `D + ‖u‖`
  (`TauCeti.PDE.exists_wkp_forcing_energyFormH1_principal_eq_and_seminorm_le_of_wkp_top`).
* **The differentiated equation.** Along each basis vector `eᵢ`, `∂ᵢu` solves the principal
  equation on `W` with forcing `∂ᵢG + ∑ⱼₗ ∂ⱼ((∂ᵢaʲˡ) ∂ₗu) ∈ W^{k,2}(W)`, again bounded in scaled
  form (in the `TauCeti.PDE` namespace,
  `exists_hasWeakLineDerivOn_and_energyFormH1_eq_setIntegral_and_seminorm_le_of_wkp_top`).
  The estimate of order `k` at the scale `δ / 2`, from `W` to `V`, bounds the seminorms of `∂ᵢu`
  on `V` of order at most `k + 2`.
* **Assembly.** So `u ∈ W^{k+3,2}(V)`
  (`TauCeti.Wkp.exists_value_eq_and_lineDerivL_eq_of_forall_hasWeakLineDerivOn`), and
  `|u|_{l+1,2} ≤ ∑ᵢ |∂ᵢu|_{l,2}`, by `TauCeti.Wkp.seminorm_succ_self_le_sum_seminorm_lineDerivL` at
  order `l + 1`.

Only the scale changes from one application to the next, never `M`: halving `δ` preserves every
bound on the coefficients. The constant grows with `k` through the factors `2 ^ l` from the change
of scale and the binomial sums of the Leibniz estimate.

## References

* L. C. Evans, *Partial Differential Equations*, §6.3.1, Theorem 2.
* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Theorem 8.10.
-/

public section

noncomputable section

open LineDeriv MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal InnerProductSpace

namespace TauCeti

namespace PDE

variable {ι : Type*} [Fintype ι]

local notation "E" => EuclideanSpace ℝ ι

/-! ### The two forcings of the induction, in scaled form -/

/-- The power identity behind the scaled forcing bounds: for `l ≤ m` and `δ ≠ 0`,
`δ ^ (m + s) * (x / δ ^ (l + s - t)) * (y / δ ^ (m - l + t)) = x * y`. Here `s ≥ t`. -/
private theorem pow_mul_div_pow_mul_div_pow {δ x y : ℝ} (hδ : δ ≠ 0) {l m s t : ℕ} (hlm : l ≤ m)
    (hts : t ≤ s) :
    δ ^ (m + s) * (x / δ ^ (l + s - t)) * (y / δ ^ (m - l + t)) = x * y := by
  have h : m + s = (l + s - t) + (m - l + t) := by omega
  rw [h, pow_add]
  field_simp

/-- The scaled terms of the bound on the forcing of the principal equation: with
`β j = M λ / δ ^ (j + 1)`, `γ j = M λ / δ ^ (j + 2)` and `η j = Q / δ ^ j`, the bound
`n ^ l ∑_{j ≤ l} (l choose j) (n β j η (l - j + 1) + γ j η (l - j))` times `δ ^ (l + 2)` is a
multiple of `Q λ`. -/
private theorem pow_add_two_mul_sum_choose_eq {δ lam M Q n : ℝ} (hδ : δ ≠ 0) (l : ℕ) :
    δ ^ (l + 2) * (n ^ l * ∑ j ∈ Finset.range (l + 1), (l.choose j : ℝ) *
      (n * (M * lam / δ ^ (j + 1)) * (Q / δ ^ (l - j + 1)) +
        M * lam / δ ^ (j + 2) * (Q / δ ^ (l - j)))) =
      (n ^ l * ∑ j ∈ Finset.range (l + 1), (l.choose j : ℝ) * (n * M + M)) * Q * lam := by
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjl : j ≤ l := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have h₁ := pow_mul_div_pow_mul_div_pow hδ (x := M * lam) (y := Q) hjl (show 1 ≤ 2 by norm_num)
  have h₂ := pow_mul_div_pow_mul_div_pow hδ (x := M * lam) (y := Q) hjl (show 0 ≤ 2 by norm_num)
  simp only [show j + 2 - 1 = j + 1 by omega, Nat.sub_zero, add_zero] at h₁ h₂
  calc δ ^ (l + 2) * (n ^ l * ((l.choose j : ℝ) * (n * (M * lam / δ ^ (j + 1)) *
        (Q / δ ^ (l - j + 1)) + M * lam / δ ^ (j + 2) * (Q / δ ^ (l - j)))))
      = n ^ l * (l.choose j : ℝ) * (n * (δ ^ (l + 2) * (M * lam / δ ^ (j + 1)) *
        (Q / δ ^ (l - j + 1))) + δ ^ (l + 2) * (M * lam / δ ^ (j + 2)) * (Q / δ ^ (l - j))) := by
        ring
    _ = _ := by rw [h₁, h₂]; ring

/-- The scaled terms of the bound on the forcing of the differentiated equation: with
`α (j + 1) = M λ / δ ^ (j + 1)` and `β j = Q / δ ^ j`, the bound
`n ^ (l + 3) ∑_{j ≤ l + 1} (l + 1 choose j) α (j + 1) β (l + 2 - j)` times `δ ^ (l + 3)` is a
multiple of `Q λ`. -/
private theorem pow_add_three_mul_sum_choose_eq {δ lam M Q n : ℝ} (hδ : δ ≠ 0) (l : ℕ) :
    δ ^ (l + 3) * (n ^ (l + 3) * ∑ j ∈ Finset.range (l + 2),
      ((l + 1).choose j : ℝ) * (M * lam / δ ^ (j + 1)) * (Q / δ ^ (l + 2 - j))) =
      (n ^ (l + 3) * ∑ j ∈ Finset.range (l + 2), ((l + 1).choose j : ℝ) * M) * Q * lam := by
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjl : j ≤ l + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have h₁ := pow_mul_div_pow_mul_div_pow hδ (x := M * lam) (y := Q) hjl (show 1 ≤ 2 by norm_num)
  simp only [show j + 2 - 1 = j + 1 by omega, show l + 1 - j + 1 = l + 2 - j by omega,
    show l + 1 + 2 = l + 3 by omega] at h₁
  calc δ ^ (l + 3) * (n ^ (l + 3) * (((l + 1).choose j : ℝ) * (M * lam / δ ^ (j + 1)) *
        (Q / δ ^ (l + 2 - j))))
      = n ^ (l + 3) * ((l + 1).choose j : ℝ) *
        (δ ^ (l + 3) * (M * lam / δ ^ (j + 1)) * (Q / δ ^ (l + 2 - j))) := by ring
    _ = _ := by rw [h₁]; ring

/-- **The forcing of the principal equation, in scaled form.** If the drift, mass and forcing
satisfy `δ ^ (l + 1) |Bᵢ|_l ≤ M λ`, `δ ^ (l + 2) |C|_l ≤ M λ` and `δ ^ (l + 2) |F|_l ≤ D λ`, and
the solution satisfies `δ ^ l |w|_l ≤ Q`, then the forcing `G = F - ⟪b, ∇u⟫ - c u` of the principal
equation satisfies `δ ^ (l + 2) |G|_l ≤ (D + c₁ Q) λ`, with `c₁` depending only on the dimension,
`k` and `M`. -/
private theorem exists_forcing_principal_eq_and_seminorm_le {mu : Measure E} [mu.IsAddHaarMeasure]
    {Omega : Opens E} {a : E → Matrix ι ι ℝ} {b : E → E} {c : E → ℝ} {δ lam M D Q : ℝ}
    (hδ : 0 < δ) (hlam : 0 < lam) (hM : 0 ≤ M)
    (ha : MemLp (fun x => energyIntegrand (a x) 0 0) ⊤ (mu.restrict Omega)) (k : ℕ)
    (B : ι → Wkp mu Omega ∞ k)
    (hB : ∀ i, (Wkp.value k (B i) : E → ℝ) =ᵐ[mu.restrict Omega] fun x => b x i)
    (C : Wkp mu Omega ∞ k) (hC : (Wkp.value k C : E → ℝ) =ᵐ[mu.restrict Omega] c)
    {F : Wkp mu Omega 2 k} {u : W1p mu Omega 2} (w : Wkp mu Omega 2 (k + 1))
    (hw : Wkp.value (k + 1) w = W1p.value u)
    (hu : ∀ v : W1p0 mu Omega 2, energyFormH1 a b c u (v : W1p mu Omega 2) =
      ∫ x in Omega, Wkp.value k F x * W1p.value (v : W1p mu Omega 2) x ∂mu)
    (hBb : ∀ i l (hl : l ≤ k), δ ^ (l + 1) * Wkp.seminorm k l hl (B i) ≤ M * lam)
    (hCb : ∀ l (hl : l ≤ k), δ ^ (l + 2) * Wkp.seminorm k l hl C ≤ M * lam)
    (hFb : ∀ l (hl : l ≤ k), δ ^ (l + 2) * Wkp.seminorm k l hl F ≤ D * lam)
    (hwb : ∀ l (hl : l ≤ k + 1), δ ^ l * Wkp.seminorm (k + 1) l hl w ≤ Q) :
    ∃ G : Wkp mu Omega 2 k, (∀ v : W1p0 mu Omega 2, energyFormH1 a 0 0 u (v : W1p mu Omega 2) =
      ∫ x in Omega, Wkp.value k G x * W1p.value (v : W1p mu Omega 2) x ∂mu) ∧
      ∀ l (hl : l ≤ k), δ ^ (l + 2) * Wkp.seminorm k l hl G ≤
        (D + (∑ m ∈ Finset.range (k + 1), (Fintype.card ι : ℝ) ^ m *
          ∑ j ∈ Finset.range (m + 1), (m.choose j : ℝ) * ((Fintype.card ι : ℝ) * M + M)) * Q) *
            lam := by
  have hδ' := hδ.ne'
  obtain ⟨G, hG, hGb⟩ := exists_wkp_forcing_energyFormH1_principal_eq_and_seminorm_le_of_wkp_top ha
    k B hB C hC w hw hu (β := fun l => M * lam / δ ^ (l + 1)) (γ := fun l => M * lam / δ ^ (l + 2))
    (η := fun l => Q / δ ^ l)
    (fun i l hl => by rw [le_div_iff₀' (by positivity)]; exact hBb i l hl)
    (fun l hl => by rw [le_div_iff₀' (by positivity)]; exact hCb l hl)
    (fun l hl => by rw [le_div_iff₀' (by positivity)]; exact hwb l hl)
  refine ⟨G, hG, fun l hl => ?_⟩
  set n : ℝ := (Fintype.card ι : ℝ)
  -- Each term of the bound scales to a multiple of `Q λ`.
  have hterm := pow_add_two_mul_sum_choose_eq hδ' (lam := lam) (M := M) (Q := Q) (n := n) l
  have hsum := Finset.single_le_sum (f := fun m => (n : ℝ) ^ m *
      ∑ j ∈ Finset.range (m + 1), (m.choose j : ℝ) * (n * M + M))
    (fun m _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_of_le hl))
  have hQ : 0 ≤ Q := by
    have h := hwb 0 (Nat.zero_le _)
    rw [pow_zero, one_mul] at h
    exact (apply_nonneg _ _).trans h
  calc δ ^ (l + 2) * Wkp.seminorm k l hl G
      ≤ δ ^ (l + 2) * Wkp.seminorm k l hl F + δ ^ (l + 2) * (n ^ l *
          ∑ j ∈ Finset.range (l + 1), (l.choose j : ℝ) * (n * (M * lam / δ ^ (j + 1)) *
            (Q / δ ^ (l - j + 1)) + M * lam / δ ^ (j + 2) * (Q / δ ^ (l - j)))) := by
        rw [← mul_add]
        exact mul_le_mul_of_nonneg_left (hGb l hl) (by positivity)
    _ ≤ D * lam + (∑ m ∈ Finset.range (k + 1), (n : ℝ) ^ m *
          ∑ j ∈ Finset.range (m + 1), (m.choose j : ℝ) * (n * M + M)) * Q * lam := by
        rw [hterm]
        exact add_le_add (hFb l hl)
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsum hQ) hlam.le)
    _ = _ := by ring

/-- **The differentiated equation, in scaled form.** If the principal coefficients satisfy
`δ ^ l |Aⁱʲ|_l ≤ M λ` for `1 ≤ l ≤ k + 2`, the forcing `δ ^ (l + 2) |F|_l ≤ D λ` and the solution
`δ ^ l |w|_l ≤ Q`, then along a unit vector `e` the derivative `∂ₑu` solves a principal equation
whose forcing satisfies `δ ^ (l + 3) |G|_l ≤ (D + c₂ Q) λ`, with `c₂` depending only on the
dimension, `k` and `M`. -/
private theorem exists_hasWeakLineDerivOn_and_energyFormH1_eq_and_seminorm_le {mu : Measure E}
    [mu.IsAddHaarMeasure] {Omega : Opens E} {a : E → Matrix ι ι ℝ} {δ lam M D Q : ℝ} (hδ : 0 < δ)
    (hlam : 0 < lam) (hM : 0 ≤ M) (k : ℕ) (A : ι → ι → Wkp mu Omega ∞ (k + 2))
    (hA : ∀ i j, (Wkp.value (k + 2) (A i j) : E → ℝ) =ᵐ[mu.restrict Omega] fun x => a x i j)
    {F : Wkp mu Omega 2 (k + 1)} {u : W1p mu Omega 2} (w : Wkp mu Omega 2 (k + 2))
    (hw : Wkp.value (k + 2) w = W1p.value u)
    (hu : ∀ v : W1p0 mu Omega 2, energyFormH1 a 0 0 u (v : W1p mu Omega 2) =
      ∫ x in Omega, Wkp.value (k + 1) F x * W1p.value (v : W1p mu Omega 2) x ∂mu)
    {e : E} (he : ‖e‖ = 1)
    (hAb : ∀ i j l (hl : l ≤ k + 2), 1 ≤ l → δ ^ l * Wkp.seminorm (k + 2) l hl (A i j) ≤ M * lam)
    (hFb : ∀ l (hl : l ≤ k + 1), δ ^ (l + 2) * Wkp.seminorm (k + 1) l hl F ≤ D * lam)
    (hwb : ∀ l (hl : l ≤ k + 2), δ ^ l * Wkp.seminorm (k + 2) l hl w ≤ Q) :
    ∃ (d : W1p mu Omega 2) (G : Wkp mu Omega 2 k),
      HasWeakLineDerivOn mu Omega (W1p.value u) (W1p.value d) e ∧
      (∀ v : W1p0 mu Omega 2, energyFormH1 a 0 0 d (v : W1p mu Omega 2) =
        ∫ x in Omega, Wkp.value k G x * W1p.value (v : W1p mu Omega 2) x ∂mu) ∧
      ∀ l (hl : l ≤ k), δ ^ (l + 3) * Wkp.seminorm k l hl G ≤
        (D + (∑ m ∈ Finset.range (k + 1), (Fintype.card ι : ℝ) ^ (m + 3) *
          ∑ j ∈ Finset.range (m + 2), ((m + 1).choose j : ℝ) * M) * Q) * lam := by
  have hδ' := hδ.ne'
  -- Only the derivatives of `A` enter the bound; its order-zero seminorm is bounded by the sum.
  set α : ℕ → ℝ := fun l => if l = 0 then ∑ i, ∑ j, Wkp.seminorm (k + 2) 0 (Nat.zero_le _) (A i j)
    else M * lam / δ ^ l
  have hα : ∀ i j l (hl : l ≤ k + 2), Wkp.seminorm (k + 2) l hl (A i j) ≤ α l := by
    intro i j l hl
    rcases Nat.eq_zero_or_pos l with rfl | hl1
    · simp only [α, ↓reduceIte]
      exact (Finset.single_le_sum (f := fun j => Wkp.seminorm (k + 2) 0 _ (A i j))
        (fun _ _ => apply_nonneg _ _) (Finset.mem_univ j)).trans
        (Finset.single_le_sum (f := fun i => ∑ j, Wkp.seminorm (k + 2) 0 _ (A i j))
          (fun _ _ => Finset.sum_nonneg fun _ _ => apply_nonneg _ _) (Finset.mem_univ i))
    · simp only [α, hl1.ne', ↓reduceIte]
      rw [le_div_iff₀' (pow_pos hδ l)]
      exact hAb i j l hl hl1
  obtain ⟨d, G, hd, hG, hGb⟩ :=
    exists_hasWeakLineDerivOn_and_energyFormH1_eq_setIntegral_and_seminorm_le_of_wkp_top k A hA w
      hw hu e (β := fun l => Q / δ ^ l) hα
      (fun l hl => by rw [le_div_iff₀' (by positivity)]; exact hwb l hl)
  refine ⟨d, G, hd, hG, fun l hl => ?_⟩
  set n : ℝ := (Fintype.card ι : ℝ)
  have hQ : 0 ≤ Q := by
    have h := hwb 0 (Nat.zero_le _)
    rw [pow_zero, one_mul] at h
    exact (apply_nonneg _ _).trans h
  -- Only `α (j + 1) = M λ / δ ^ (j + 1)` enters, and each term scales to a multiple of `Q λ`.
  simp only [α, Nat.add_one_ne_zero, ↓reduceIte] at hGb
  have hterm := pow_add_three_mul_sum_choose_eq hδ' (lam := lam) (M := M) (Q := Q) (n := n) l
  have hsum := Finset.single_le_sum (f := fun m => (n : ℝ) ^ (m + 3) *
      ∑ j ∈ Finset.range (m + 2), ((m + 1).choose j : ℝ) * M)
    (fun m _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_of_le hl))
  have hF := hFb (l + 1) (Nat.succ_le_succ hl)
  rw [show l + 1 + 2 = l + 3 by omega] at hF
  calc δ ^ (l + 3) * Wkp.seminorm k l hl G
      ≤ δ ^ (l + 3) * Wkp.seminorm (k + 1) (l + 1) (Nat.succ_le_succ hl) F +
          δ ^ (l + 3) * (n ^ (l + 3) * ∑ j ∈ Finset.range (l + 2),
            ((l + 1).choose j : ℝ) * (M * lam / δ ^ (j + 1)) * (Q / δ ^ (l + 2 - j))) := by
        rw [← mul_add]
        refine mul_le_mul_of_nonneg_left ((hGb l hl).trans_eq ?_) (by positivity)
        rw [he, one_mul]
    _ ≤ D * lam + (∑ m ∈ Finset.range (k + 1), (n : ℝ) ^ (m + 3) *
          ∑ j ∈ Finset.range (m + 2), ((m + 1).choose j : ℝ) * M) * Q * lam := by
        rw [hterm]
        exact add_le_add hF
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsum hQ) hlam.le)
    _ = _ := by ring

/-! ### The induction -/

/-- The statement of the scaled interior `H^{k+2}` estimate with constant `C`, which the induction
on `k` carries; it is
`TauCeti.PDE.UniformlyEllipticOn.exists_value_eq_value_restrictL_and_seminorm_le_of_thickening`. -/
private def HigherOrderEstimate [DecidableEq ι] (k : ℕ) (M C : ℝ) : Prop :=
  ∀ (mu : Measure E) [mu.IsAddHaarMeasure] ⦃Omega V : Opens E⦄ ⦃a : E → Matrix ι ι ℝ⦄
    ⦃b : E → E⦄ ⦃c : E → ℝ⦄ ⦃δ lam Lam D : ℝ⦄ ⦃K : ℝ≥0⦄
    (A : ι → ι → Wkp mu Omega ∞ (k + 1)) (B : ι → Wkp mu Omega ∞ k) (C' : Wkp mu Omega ∞ k)
    ⦃F : Wkp mu Omega 2 k⦄ ⦃u : W1p mu Omega 2⦄ (hδ : 0 < δ)
    (hΩ : Metric.thickening δ (V : Set E) ⊆ Omega),
    UniformlyEllipticOn (Omega : Set E) a lam Lam →
    LipschitzOnWith K (fun x => matrixBilinearForm (a x)) (Omega : Set E) →
    (∀ i j, (Wkp.value (k + 1) (A i j) : E → ℝ) =ᵐ[mu.restrict Omega] fun x => a x i j) →
    (∀ i, (Wkp.value k (B i) : E → ℝ) =ᵐ[mu.restrict Omega] fun x => b x i) →
    (Wkp.value k C' : E → ℝ) =ᵐ[mu.restrict Omega] c →
    Lam ≤ M * lam → δ * K ≤ M * lam →
    (∀ i j l (hl : l ≤ k + 1), 2 ≤ l → δ ^ l * Wkp.seminorm (k + 1) l hl (A i j) ≤ M * lam) →
    (∀ i l (hl : l ≤ k), δ ^ (l + 1) * Wkp.seminorm k l hl (B i) ≤ M * lam) →
    (∀ l (hl : l ≤ k), δ ^ (l + 2) * Wkp.seminorm k l hl C' ≤ M * lam) →
    (∀ l (hl : l ≤ k), δ ^ (l + 2) * Wkp.seminorm k l hl F ≤ D * lam) →
    (∀ v : W1p0 mu Omega 2, energyFormH1 a b c u (v : W1p mu Omega 2) =
      ∫ x in Omega, Wkp.value k F x * W1p.value (v : W1p mu Omega 2) x ∂mu) →
    ∃ U : Wkp mu V 2 (k + 2), Wkp.value (k + 2) U = W1p.value (W1p.restrictL
        (SetLike.coe_subset_coe.mp ((Metric.self_subset_thickening hδ _).trans hΩ)) u) ∧
      ∀ l (hl : l ≤ k + 2), δ ^ l * Wkp.seminorm (k + 2) l hl U ≤ C * (D + ‖W1p.value u‖)

/-- The base of the induction: the interior `H²` estimate, with `b` and `c` bounded through the
order-zero seminorms of their representatives in `L∞`. -/
private theorem higherOrderEstimate_zero [DecidableEq ι] (M : ℝ) :
    ∃ C, 0 ≤ C ∧ HigherOrderEstimate (ι := ι) 0 M C := by
  obtain ⟨C₀, hC₀, hbase⟩ :=
    UniformlyEllipticOn.exists_lowerOrder_eq_restrictL_and_seminorm_le_of_thickening (ι := ι)
      ((Fintype.card ι + 1) * M)
  refine ⟨C₀, hC₀, ?_⟩
  intro mu _ Omega V a b c δ lam Lam D K A B C' F u hδ hΩ ha hK _ hB hC hMΛ hMK _ hBb hCb hFb hu
  have hlam := ha.pos
  have hM : 0 ≤ M := nonneg_of_mul_nonneg_left (ha.upper_nonneg.trans hMΛ) hlam
  set T := Metric.thickening δ (V : Set E)
  set n : ℝ := (Fintype.card ι : ℝ)
  have hMn : M * lam ≤ (n + 1) * M * lam := by
    have := mul_nonneg (mul_nonneg (Nat.cast_nonneg (Fintype.card ι) : (0 : ℝ) ≤ n) hM) hlam.le
    nlinarith
  -- The drift and the mass are bounded by the `L∞` norms of their representatives.
  have hβ : ∀ᵐ x ∂mu.restrict T, ‖b x‖ ≤ n * (M * lam / δ) := by
    refine ae_restrict_of_ae_restrict_of_subset hΩ ?_
    filter_upwards [ae_all_iff.2 hB,
      ae_all_iff.2 fun i => Lp.ae_norm_le_norm_top (Wkp.value 0 (B i))] with x hxB hxN
    have hi : ∀ i, ‖b x i‖ ≤ M * lam / δ := fun i => by
      rw [← hxB i, le_div_iff₀' hδ]
      have h := hBb i 0 le_rfl
      rw [zero_add, pow_one, Wkp.seminorm_zero_apply] at h
      exact (mul_le_mul_of_nonneg_left (hxN i) hδ.le).trans h
    calc ‖b x‖ ≤ ∑ i, ‖b x i‖ := PiLp.norm_le_sum_norm _
      _ ≤ ∑ _i : ι, M * lam / δ := Finset.sum_le_sum fun i _ => hi i
      _ = n * (M * lam / δ) := by simp [Finset.sum_const, Finset.card_univ, n]
  have hγ : ∀ᵐ x ∂mu.restrict T, |c x| ≤ M * lam / δ ^ 2 := by
    refine ae_restrict_of_ae_restrict_of_subset hΩ ?_
    filter_upwards [hC, Lp.ae_norm_le_norm_top (Wkp.value 0 C')] with x hxC hxN
    rw [← hxC, ← Real.norm_eq_abs, le_div_iff₀' (by positivity)]
    have h := hCb 0 le_rfl
    rw [zero_add, Wkp.seminorm_zero_apply] at h
    exact (mul_le_mul_of_nonneg_left hxN (by positivity)).trans h
  have hF0 := hFb 0 le_rfl
  rw [zero_add, Wkp.seminorm_zero_apply] at hF0
  obtain ⟨U, hUu, hUb⟩ := hbase mu hδ hΩ (ha.mono_set hΩ) (hK.mono hΩ)
    (memLp_piLp_iff.2 fun i => (Lp.memLp _).ae_eq (hB i)) ((Lp.memLp _).ae_eq hC) hβ hγ
    (hMΛ.trans hMn) (by field_simp; nlinarith) (hMK.trans hMn) (by field_simp; nlinarith)
    (f := Wkp.value 0 F) hu
  refine ⟨U, by rw [← Wkp.value_lowerOrder_one, hUu], fun l hl => (hUb l hl).trans ?_⟩
  -- The norms on `V_δ` are at most those on `Ω`.
  gcongr
  · rw [div_le_iff₀ hlam]
    exact (mul_le_mul_of_nonneg_left (Lp.toReal_eLpNorm_restrict_le_norm _ hΩ)
      (by positivity)).trans hF0
  · exact Lp.toReal_eLpNorm_restrict_le_norm _ hΩ

/-- Shrinking the scale: `(δ / 2) ^ j ≤ δ ^ j` for `δ ≥ 0`. -/
private theorem half_pow_le_pow {δ : ℝ} (hδ : 0 ≤ δ) (j : ℕ) : (δ / 2) ^ j ≤ δ ^ j :=
  pow_le_pow_left₀ (by positivity) (half_le_self hδ) j

/-- Undoing the scale `δ / 2`: `δ ^ l s = 2 ^ l ((δ / 2) ^ l s)`. -/
private theorem pow_mul_eq_two_pow_mul_half_pow_mul (δ s : ℝ) (l : ℕ) :
    δ ^ l * s = 2 ^ l * ((δ / 2) ^ l * s) := by
  rw [div_pow]
  field_simp

/-- Passing a forcing bound of the differentiated equation from the scale `δ` to `δ / 2`: if
`δ ^ (l + 3) s ≤ X λ` and `s ≥ 0`, then `(δ / 2) ^ (l + 2) s ≤ (X / δ) λ`. -/
private theorem half_pow_add_two_mul_le {δ s X lam : ℝ} (hδ : 0 < δ) (hs : 0 ≤ s) (l : ℕ)
    (h : δ ^ (l + 3) * s ≤ X * lam) : (δ / 2) ^ (l + 2) * s ≤ X / δ * lam := by
  rw [div_mul_eq_mul_div, le_div_iff₀ hδ]
  calc (δ / 2) ^ (l + 2) * s * δ ≤ δ ^ (l + 2) * s * δ := by gcongr; linarith
    _ = δ ^ (l + 3) * s := by ring
    _ ≤ _ := h

/-- Undoing the scale `δ / 2`: if `(δ / 2) ^ l s ≤ C (X / δ + Y)` and `Y ≤ Z / δ`, then
`δ ^ (l + 1) s ≤ 2 ^ l C (X + Z)`. -/
private theorem pow_succ_mul_le_of_half_pow_mul_le {δ s C X Y Z : ℝ} (hδ : 0 < δ) (hC : 0 ≤ C)
    (l : ℕ) (h : (δ / 2) ^ l * s ≤ C * (X / δ + Y)) (hY : Y ≤ Z / δ) :
    δ ^ (l + 1) * s ≤ 2 ^ l * C * (X + Z) := by
  calc δ ^ (l + 1) * s = 2 ^ l * δ * ((δ / 2) ^ l * s) := by
        linear_combination δ * pow_mul_eq_two_pow_mul_half_pow_mul δ s l
    _ ≤ 2 ^ l * δ * (C * (X / δ + Z / δ)) := by
        refine mul_le_mul_of_nonneg_left (h.trans ?_) (by positivity)
        gcongr
    _ = 2 ^ l * C * (X + Z) := by field_simp

/-- The bounds on the principal coefficients from order one: the first derivatives of the entries
of `a` are bounded by the Lipschitz constant `K` of `a`, so `δ K ≤ M λ` and the bounds of order at
least two give `δ ^ l |Aⁱʲ|_l ≤ M λ` for `1 ≤ l ≤ k + 2`. -/
private theorem pow_mul_seminorm_le_of_lipschitzOnWith {mu : Measure E} [mu.IsAddHaarMeasure]
    {Omega : Opens E} {a : E → Matrix ι ι ℝ} {δ lam M : ℝ} {K : ℝ≥0} {k : ℕ} (hδ : 0 < δ)
    (hK : LipschitzOnWith K (fun x => matrixBilinearForm (a x)) (Omega : Set E))
    (hMK : δ * K ≤ M * lam) (A : ι → ι → Wkp mu Omega ∞ (k + 2))
    (hA : ∀ i j, (Wkp.value (k + 2) (A i j) : E → ℝ) =ᵐ[mu.restrict Omega] fun x => a x i j)
    (hAb : ∀ i j l (hl : l ≤ k + 2), 2 ≤ l → δ ^ l * Wkp.seminorm (k + 2) l hl (A i j) ≤ M * lam)
    (i j : ι) (l : ℕ) (hl : l ≤ k + 2) (hl1 : 1 ≤ l) :
    δ ^ l * Wkp.seminorm (k + 2) l hl (A i j) ≤ M * lam := by
  rcases hl1.eq_or_lt with rfl | hl2
  · have hval : (W1p.value (Wkp.toOrderL hl (A i j)) : E → ℝ) =ᵐ[mu.restrict Omega]
        fun x => a x i j := by
      rw [← Wkp.value_one, Wkp.value_toOrderL]
      exact hA i j
    have hg := W1p.ae_norm_gradient_le_of_lipschitzOnWith _ hval
      (lipschitzOnWith_apply_apply_of_matrixBilinearForm hK i j)
    rw [pow_one, Wkp.seminorm_succ_apply, Wkp.iteratedGradient_zero]
    exact (mul_le_mul_of_nonneg_left (Lp.norm_le_of_ae_bound_top K.coe_nonneg hg) hδ.le).trans hMK
  · exact hAb i j l hl hl2

/-- One direction of the induction step: if `u`, the value of `w ∈ W^{k+2,2}(Ω)` with
`δ ^ l |w|_l ≤ Q`, solves the principal equation with forcing `δ ^ (l + 2) |G|_l ≤ D λ`, then on a
set `V` at distance `δ / 2` from the boundary the derivative `∂ₑu` along a unit vector lies in
`W^{k+2,2}(V)`, with `δ ^ (l + 1) |∂ₑu|_l ≤ 2 ^ l C (D + c₂ Q + Q)`. -/
private theorem exists_hasWeakLineDerivOn_and_seminorm_le_of_higherOrderEstimate [DecidableEq ι]
    {k : ℕ} {M C : ℝ} (h : HigherOrderEstimate (ι := ι) k M C) (hC : 0 ≤ C) {mu : Measure E}
    [mu.IsAddHaarMeasure] {Omega V : Opens E} {a : E → Matrix ι ι ℝ} {δ lam Lam D Q : ℝ}
    {K : ℝ≥0} (hδ : 0 < δ) (hΩ : Metric.thickening (δ / 2) (V : Set E) ⊆ Omega)
    (ha : UniformlyEllipticOn (Omega : Set E) a lam Lam)
    (hK : LipschitzOnWith K (fun x => matrixBilinearForm (a x)) (Omega : Set E))
    (hMΛ : Lam ≤ M * lam) (hMK : δ * K ≤ M * lam) (A : ι → ι → Wkp mu Omega ∞ (k + 2))
    (hA : ∀ i j, (Wkp.value (k + 2) (A i j) : E → ℝ) =ᵐ[mu.restrict Omega] fun x => a x i j)
    (hAb : ∀ i j l (hl : l ≤ k + 2), 2 ≤ l → δ ^ l * Wkp.seminorm (k + 2) l hl (A i j) ≤ M * lam)
    {G : Wkp mu Omega 2 (k + 1)} {u : W1p mu Omega 2}
    (hu : ∀ v : W1p0 mu Omega 2, energyFormH1 a 0 0 u (v : W1p mu Omega 2) =
      ∫ x in Omega, Wkp.value (k + 1) G x * W1p.value (v : W1p mu Omega 2) x ∂mu)
    (hGb : ∀ l (hl : l ≤ k + 1), δ ^ (l + 2) * Wkp.seminorm (k + 1) l hl G ≤ D * lam)
    (w : Wkp mu Omega 2 (k + 2)) (hw : Wkp.value (k + 2) w = W1p.value u)
    (hwb : ∀ l (hl : l ≤ k + 2), δ ^ l * Wkp.seminorm (k + 2) l hl w ≤ Q) {e : E}
    (he : ‖e‖ = 1) :
    ∃ Z : Wkp mu V 2 (k + 2), HasWeakLineDerivOn mu V (W1p.value (W1p.restrictL
        (SetLike.coe_subset_coe.mp ((Metric.self_subset_thickening (half_pos hδ) _).trans hΩ)) u))
        (Wkp.value (k + 2) Z) e ∧
      ∀ l (hl : l ≤ k + 2), δ ^ (l + 1) * Wkp.seminorm (k + 2) l hl Z ≤
        2 ^ l * C * (D + (∑ m ∈ Finset.range (k + 1), (Fintype.card ι : ℝ) ^ (m + 3) *
          ∑ j ∈ Finset.range (m + 2), ((m + 1).choose j : ℝ) * M) * Q + Q) := by
  have hlam := ha.pos
  have hM : 0 ≤ M := nonneg_of_mul_nonneg_left (ha.upper_nonneg.trans hMΛ) hlam
  have hδ2 : 0 < δ / 2 := half_pos hδ
  set c₂ := ∑ m ∈ Finset.range (k + 1), (Fintype.card ι : ℝ) ^ (m + 3) *
    ∑ j ∈ Finset.range (m + 2), ((m + 1).choose j : ℝ) * M
  -- The derivative `d = ∂ₑu` solves the principal equation with forcing `G'`.
  obtain ⟨d, G', hd, hG', hG'b⟩ :=
    exists_hasWeakLineDerivOn_and_energyFormH1_eq_and_seminorm_le hδ hlam hM k A hA w hw hu he
      (pow_mul_seminorm_le_of_lipschitzOnWith hδ hK hMK A hA hAb) hGb hwb
  -- Its value is bounded by the first derivatives of `w`.
  have hdQ : ‖W1p.value d‖ ≤ Q / δ := by
    have hdw : W1p.value d = Wkp.value (k + 1) (Wkp.lineDerivL e (k + 1) w) :=
      Lp.ext (hd.ae_eq (hw ▸ Wkp.hasWeakLineDerivOn_lineDerivL e (k + 1) w))
    have h1 := hwb 1 (by omega)
    rw [pow_one] at h1
    rw [hdw, ← Wkp.seminorm_zero_apply (k + 1) (Nat.zero_le _), le_div_iff₀' hδ]
    refine (mul_le_mul_of_nonneg_left (Wkp.seminorm_lineDerivL_le e (Nat.zero_le _) w)
      hδ.le).trans ?_
    rwa [he, one_mul]
  -- The estimate of order `k` applies to `d` at the scale `δ / 2`, with no lower-order terms.
  obtain ⟨Z, hZd, hZb⟩ := h mu (D := (D + c₂ * Q) / δ) (fun i j => Wkp.lowerOrder (k + 1) (A i j))
    (fun _ => 0) 0 hδ2 hΩ ha hK (fun i j => (Wkp.value_succ (k + 1) (A i j)) ▸ hA i j)
    (fun i => (Wkp.value_zero_ae k).trans (Filter.Eventually.of_forall fun _ => by simp) :
      ∀ i, (Wkp.value k (0 : Wkp mu Omega ∞ k) : E → ℝ) =ᵐ[mu.restrict Omega]
        fun x => (0 : E → E) x i) (Wkp.value_zero_ae k) hMΛ
    ((mul_le_mul_of_nonneg_right (by linarith) K.coe_nonneg).trans hMK)
    (fun i j l hl hl1 => by
      rw [Wkp.seminorm_lowerOrder]
      exact (mul_le_mul_of_nonneg_right (half_pow_le_pow hδ.le l) (apply_nonneg _ _)).trans
        (hAb i j l _ hl1))
    (fun _ l hl => by rw [map_zero, mul_zero]; positivity)
    (fun l hl => by rw [map_zero, mul_zero]; positivity)
    (fun l hl => half_pow_add_two_mul_le hδ (apply_nonneg _ _) l (hG'b l hl))
    (fun v => by simpa using hG' v)
  set hVΩ : V ≤ Omega :=
    SetLike.coe_subset_coe.mp ((Metric.self_subset_thickening hδ2 _).trans hΩ)
  refine ⟨Z, ((hd.mono hVΩ).congr_ae (W1p.value_restrictL_ae hVΩ u).symm).congr_ae_deriv ?_,
    fun l hl => pow_succ_mul_le_of_half_pow_mul_le hδ hC l (hZb l hl) hdQ⟩
  rw [hZd]
  exact (W1p.value_restrictL_ae hVΩ d).symm

/-- The arithmetic of the induction step: with `Q = 2 ^ (k + 2) C (D + N)`, the bound
`n 2 ^ (k + 2) C ((D + c₁ Q) + c₂ Q + Q)` on the derivatives is at most
`(1 + n 2 ^ (k + 2) C (1 + (c₁ + c₂ + 1) 2 ^ (k + 2) C)) (D + N)`. -/
private theorem mul_pow_mul_add_le {n C D N c₁ c₂ : ℝ} {k : ℕ} (hn : 0 ≤ n) (hC : 0 ≤ C)
    (hD : 0 ≤ D) (hN : 0 ≤ N) :
    n * (2 ^ (k + 2) * C * (D + c₁ * (2 ^ (k + 2) * C * (D + N)) +
      c₂ * (2 ^ (k + 2) * C * (D + N)) + 2 ^ (k + 2) * C * (D + N))) ≤
      (1 + n * 2 ^ (k + 2) * C * (1 + (c₁ + c₂ + 1) * 2 ^ (k + 2) * C)) * (D + N) := by
  set Q := 2 ^ (k + 2) * C * (D + N)
  calc n * (2 ^ (k + 2) * C * (D + c₁ * Q + c₂ * Q + Q))
      ≤ n * (2 ^ (k + 2) * C * ((D + N) + (c₁ + c₂ + 1) * Q)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) hn
    _ ≤ (D + N) + n * (2 ^ (k + 2) * C * ((D + N) + (c₁ + c₂ + 1) * Q)) :=
        le_add_of_nonneg_left (add_nonneg hD hN)
    _ = _ := by ring

/-- The forcing of the principal equation on an open subset `W ⊆ Ω`, in scaled form: the data are
those on `Ω`, restricted to `W`, and the solution is represented on `W` by `w` with
`δ ^ l |w|_l ≤ Q`. -/
private theorem exists_forcing_restrictL_principal_eq_and_seminorm_le [DecidableEq ι]
    {mu : Measure E} [mu.IsAddHaarMeasure] {Omega W : Opens E} (hWΩ : W ≤ Omega)
    {a : E → Matrix ι ι ℝ} {b : E → E} {c : E → ℝ} {δ lam Lam M D Q : ℝ} {K : ℝ≥0} (hδ : 0 < δ)
    (ha : UniformlyEllipticOn (Omega : Set E) a lam Lam)
    (hK : LipschitzOnWith K (fun x => matrixBilinearForm (a x)) (Omega : Set E)) (hM : 0 ≤ M)
    (k : ℕ) (B : ι → Wkp mu Omega ∞ k)
    (hB : ∀ i, (Wkp.value k (B i) : E → ℝ) =ᵐ[mu.restrict Omega] fun x => b x i)
    (C : Wkp mu Omega ∞ k) (hC : (Wkp.value k C : E → ℝ) =ᵐ[mu.restrict Omega] c)
    {F : Wkp mu Omega 2 k} {u : W1p mu Omega 2} (w : Wkp mu W 2 (k + 1))
    (hw : Wkp.value (k + 1) w = W1p.value (W1p.restrictL hWΩ u))
    (hu : ∀ v : W1p0 mu Omega 2, energyFormH1 a b c u (v : W1p mu Omega 2) =
      ∫ x in Omega, Wkp.value k F x * W1p.value (v : W1p mu Omega 2) x ∂mu)
    (hBb : ∀ i l (hl : l ≤ k), δ ^ (l + 1) * Wkp.seminorm k l hl (B i) ≤ M * lam)
    (hCb : ∀ l (hl : l ≤ k), δ ^ (l + 2) * Wkp.seminorm k l hl C ≤ M * lam)
    (hFb : ∀ l (hl : l ≤ k), δ ^ (l + 2) * Wkp.seminorm k l hl F ≤ D * lam)
    (hwb : ∀ l (hl : l ≤ k + 1), δ ^ l * Wkp.seminorm (k + 1) l hl w ≤ Q) :
    ∃ G : Wkp mu W 2 k, (∀ v : W1p0 mu W 2,
      energyFormH1 a 0 0 (W1p.restrictL hWΩ u) (v : W1p mu W 2) =
        ∫ x in W, Wkp.value k G x * W1p.value (v : W1p mu W 2) x ∂mu) ∧
      ∀ l (hl : l ≤ k), δ ^ (l + 2) * Wkp.seminorm k l hl G ≤
        (D + (∑ m ∈ Finset.range (k + 1), (Fintype.card ι : ℝ) ^ m *
          ∑ j ∈ Finset.range (m + 1), (m.choose j : ℝ) * ((Fintype.card ι : ℝ) * M + M)) * Q) *
            lam := by
  have hWΩ' : (W : Set E) ⊆ Omega := SetLike.coe_subset_coe.mpr hWΩ
  -- Restricting a datum to `W` does not increase its seminorms.
  have hres : ∀ {p : ℝ≥0∞} [Fact (1 ≤ p)] (X : Wkp mu Omega p k) (j : ℕ) (hj : j ≤ k)
      (s : ℕ) (R : ℝ), δ ^ (j + s) * Wkp.seminorm k j hj X ≤ R →
        δ ^ (j + s) * Wkp.seminorm k j hj (Wkp.restrictL hWΩ k X) ≤ R := fun X j hj s R hX =>
    (mul_le_mul_of_nonneg_left (Wkp.seminorm_restrictL_le hWΩ hj _) (by positivity)).trans hX
  exact exists_forcing_principal_eq_and_seminorm_le hδ ha.pos hM
    ((ha.mono_set hWΩ').memLp_energyIntegrand_zero_zero
      (((continuousOn_of_continuousOn_matrixBilinearForm hK.continuousOn).mono
        hWΩ').aestronglyMeasurable W.isOpen.measurableSet)) k
    (fun i => Wkp.restrictL hWΩ k (B i))
    (fun i => (Wkp.value_restrictL_ae hWΩ k (B i)).trans
      (ae_restrict_of_ae_restrict_of_subset hWΩ' (hB i)))
    (Wkp.restrictL hWΩ k C) ((Wkp.value_restrictL_ae hWΩ k C).trans
      (ae_restrict_of_ae_restrict_of_subset hWΩ' hC))
    (F := Wkp.restrictL hWΩ k F) w hw (energyFormH1_restrictL_eq_setIntegral_restrictL hWΩ hu)
    (fun i l hl => hres (B i) l hl 1 _ (hBb i l hl)) (fun l hl => hres C l hl 2 _ (hCb l hl))
    (fun l hl => hres F l hl 2 _ (hFb l hl)) hwb

/-- The first part of the induction step: the estimate of order `k`, applied at the scale `δ / 2`
on an open set `W` whose `δ / 2`-thickening lies in `Ω`, to data of order `k + 1` satisfying the
bounds at the scale `δ`. -/
private theorem exists_value_eq_and_seminorm_le_of_higherOrderEstimate [DecidableEq ι] {k : ℕ}
    {M C : ℝ} (h : HigherOrderEstimate (ι := ι) k M C) {mu : Measure E} [mu.IsAddHaarMeasure]
    {Omega W : Opens E} {a : E → Matrix ι ι ℝ} {b : E → E} {c : E → ℝ} {δ lam Lam D : ℝ}
    {K : ℝ≥0} (A : ι → ι → Wkp mu Omega ∞ (k + 2)) (B : ι → Wkp mu Omega ∞ (k + 1))
    (C' : Wkp mu Omega ∞ (k + 1)) {F : Wkp mu Omega 2 (k + 1)} {u : W1p mu Omega 2} (hδ : 0 < δ)
    (hΩ : Metric.thickening (δ / 2) (W : Set E) ⊆ Omega)
    (ha : UniformlyEllipticOn (Omega : Set E) a lam Lam)
    (hK : LipschitzOnWith K (fun x => matrixBilinearForm (a x)) (Omega : Set E))
    (hA : ∀ i j, (Wkp.value (k + 2) (A i j) : E → ℝ) =ᵐ[mu.restrict Omega] fun x => a x i j)
    (hB : ∀ i, (Wkp.value (k + 1) (B i) : E → ℝ) =ᵐ[mu.restrict Omega] fun x => b x i)
    (hC : (Wkp.value (k + 1) C' : E → ℝ) =ᵐ[mu.restrict Omega] c) (hMΛ : Lam ≤ M * lam)
    (hMK : δ * K ≤ M * lam)
    (hAb : ∀ i j l (hl : l ≤ k + 2), 2 ≤ l → δ ^ l * Wkp.seminorm (k + 2) l hl (A i j) ≤ M * lam)
    (hBb : ∀ i l (hl : l ≤ k + 1), δ ^ (l + 1) * Wkp.seminorm (k + 1) l hl (B i) ≤ M * lam)
    (hCb : ∀ l (hl : l ≤ k + 1), δ ^ (l + 2) * Wkp.seminorm (k + 1) l hl C' ≤ M * lam)
    (hFb : ∀ l (hl : l ≤ k + 1), δ ^ (l + 2) * Wkp.seminorm (k + 1) l hl F ≤ D * lam)
    (hu : ∀ v : W1p0 mu Omega 2, energyFormH1 a b c u (v : W1p mu Omega 2) =
      ∫ x in Omega, Wkp.value (k + 1) F x * W1p.value (v : W1p mu Omega 2) x ∂mu) :
    ∃ U : Wkp mu W 2 (k + 2), Wkp.value (k + 2) U = W1p.value (W1p.restrictL
        (SetLike.coe_subset_coe.mp ((Metric.self_subset_thickening (half_pos hδ) _).trans hΩ)) u) ∧
      ∀ l (hl : l ≤ k + 2), δ ^ l * Wkp.seminorm (k + 2) l hl U ≤
        2 ^ (k + 2) * C * (D + ‖W1p.value u‖) := by
  -- Forgetting the top derivative of every datum preserves its seminorms of lower order.
  have hlow : ∀ {m : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (X : Wkp mu Omega p (m + 1)) (j : ℕ) (hj : j ≤ m)
      (s : ℕ) (R : ℝ), δ ^ (j + s) * Wkp.seminorm (m + 1) j (Nat.le_succ_of_le hj) X ≤ R →
        (δ / 2) ^ (j + s) * Wkp.seminorm m j hj (Wkp.lowerOrder m X) ≤ R := fun X j hj s R hX => by
    rw [Wkp.seminorm_lowerOrder]
    exact (mul_le_mul_of_nonneg_right (half_pow_le_pow hδ.le _) (apply_nonneg _ _)).trans hX
  obtain ⟨U, hUu, hUb⟩ := h mu (D := D) (fun i j => Wkp.lowerOrder (k + 1) (A i j))
    (fun i => Wkp.lowerOrder k (B i)) (Wkp.lowerOrder k C') (F := Wkp.lowerOrder k F)
    (half_pos hδ) hΩ ha hK (fun i j => (Wkp.value_succ (k + 1) (A i j)) ▸ hA i j)
    (fun i => (Wkp.value_succ k (B i)) ▸ hB i) ((Wkp.value_succ k C') ▸ hC) hMΛ
    ((mul_le_mul_of_nonneg_right (by linarith) K.coe_nonneg).trans hMK)
    (fun i j l hl hl1 => hlow (A i j) l hl 0 _ (hAb i j l _ hl1))
    (fun i l hl => hlow (B i) l hl 1 _ (hBb i l _)) (fun l hl => hlow C' l hl 2 _ (hCb l _))
    (fun l hl => hlow F l hl 2 _ (hFb l _)) (fun v => by rw [hu v, Wkp.value_succ])
  refine ⟨U, hUu, fun l hl => ?_⟩
  -- Undo the scale `δ / 2`.
  calc δ ^ l * Wkp.seminorm (k + 2) l hl U
      = 2 ^ l * ((δ / 2) ^ l * Wkp.seminorm (k + 2) l hl U) :=
        pow_mul_eq_two_pow_mul_half_pow_mul _ _ _
    _ ≤ 2 ^ (k + 2) * (C * (D + ‖W1p.value u‖)) :=
        mul_le_mul (pow_le_pow_right₀ one_le_two hl) (hUb l hl)
          ((mul_nonneg (by positivity) (apply_nonneg _ _))) (by positivity)
    _ = _ := by ring

/-- The last part of the induction step: if the value of `U ∈ W^{k+3,2}(V)` is the restriction of
`u` and its derivatives along the standard basis are the `Zᵢ`, with `δ ^ (j + 1) |Zᵢ|_j ≤ Y`, then
every scaled seminorm `δ ^ l |U|_l` is at most any `R` with `‖u‖ ≤ R` and `n Y ≤ R`. -/
private theorem pow_mul_seminorm_le_of_lineDerivL_eq {mu : Measure E} [mu.IsAddHaarMeasure]
    {Omega V : Opens E} (hVΩ : V ≤ Omega) {u : W1p mu Omega 2} {k : ℕ} {δ Y R : ℝ} (hδ : 0 < δ)
    (U : Wkp mu V 2 (k + 3)) (hU : Wkp.value (k + 3) U = W1p.value (W1p.restrictL hVΩ u))
    (Z : ι → Wkp mu V 2 (k + 2))
    (hUZ : ∀ i, Wkp.lineDerivL (EuclideanSpace.basisFun ι ℝ i) (k + 2) U = Z i)
    (hZ : ∀ i j (hj : j ≤ k + 2), δ ^ (j + 1) * Wkp.seminorm (k + 2) j hj (Z i) ≤ Y)
    (huR : ‖W1p.value u‖ ≤ R) (hYR : Fintype.card ι * Y ≤ R) :
    ∀ l (hl : l ≤ k + 3), δ ^ l * Wkp.seminorm (k + 3) l hl U ≤ R
  | 0, _ => by
    rw [pow_zero, one_mul, Wkp.seminorm_zero_apply, hU]
    exact (W1p.norm_value_restrictL_le hVΩ u).trans huR
  | j + 1, hl => by
    have hj : j ≤ k + 2 := Nat.le_of_succ_le_succ hl
    calc δ ^ (j + 1) * Wkp.seminorm (k + 3) (j + 1) hl U
        ≤ δ ^ (j + 1) * ∑ i, Wkp.seminorm (k + 2) j hj (Z i) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          -- Read `|U|_{j+1}` at order `j + 1`, where it is at most `∑ᵢ |∂ᵢU|_j`.
          rw [← Wkp.seminorm_toOrderL le_rfl hl]
          refine (Wkp.seminorm_succ_self_le_sum_seminorm_lineDerivL (EuclideanSpace.basisFun ι ℝ) j
            _).trans_eq (Finset.sum_congr rfl fun i _ => ?_)
          rw [← Wkp.toOrderL_lineDerivL (h := hj), Wkp.seminorm_toOrderL, hUZ]
      _ ≤ ∑ _i : ι, Y := by
          rw [Finset.mul_sum]
          exact Finset.sum_le_sum fun i _ => hZ i j hj
      _ = Fintype.card ι * Y := by simp [Finset.sum_const, Finset.card_univ]
      _ ≤ R := hYR

/-- The induction step: the estimate of order `k` for `u` on the `δ / 2`-thickening `W` of `V`, the
two forcings of the induction on `W`, and the estimate of order `k` for each derivative `∂ᵢu` on
`V` give the estimate of order `k + 1`. -/
private theorem higherOrderEstimate_succ [DecidableEq ι] {k : ℕ} {M C : ℝ} (hC : 0 ≤ C)
    (h : HigherOrderEstimate (ι := ι) k M C) :
    ∃ C'', 0 ≤ C'' ∧ HigherOrderEstimate (ι := ι) (k + 1) M C'' := by
  set n : ℝ := (Fintype.card ι : ℝ)
  set c₁ := ∑ m ∈ Finset.range (k + 2), n ^ m *
    ∑ j ∈ Finset.range (m + 1), (m.choose j : ℝ) * (n * M + M)
  set c₂ := ∑ m ∈ Finset.range (k + 1), n ^ (m + 3) *
    ∑ j ∈ Finset.range (m + 2), ((m + 1).choose j : ℝ) * M
  refine ⟨1 + n * 2 ^ (k + 2) * C * (1 + (|c₁| + |c₂| + 1) * 2 ^ (k + 2) * C), by positivity, ?_⟩
  intro mu _ Omega V a b c δ lam Lam D K A B C' F u hδ hΩ ha hK hA hB hCc hMΛ hMK hAb hBb hCb hFb hu
  have hlam := ha.pos
  have hM : 0 ≤ M := nonneg_of_mul_nonneg_left (ha.upper_nonneg.trans hMΛ) hlam
  have hD : 0 ≤ D := nonneg_of_mul_nonneg_left
    ((mul_nonneg (by positivity) (apply_nonneg _ _)).trans (hFb 0 (Nat.zero_le _))) hlam
  -- The intermediate open set `W = V_{δ/2}`, whose `δ / 2`-thickening lies in `Ω`.
  set W : Opens E := ⟨Metric.thickening (δ / 2) (V : Set E), Metric.isOpen_thickening⟩
  have hWΩ' : (W : Set E) ⊆ Omega := (Metric.thickening_mono (by linarith) _).trans hΩ
  have hWΩ : W ≤ Omega := SetLike.coe_subset_coe.mp hWΩ'
  have hWW : Metric.thickening (δ / 2) (W : Set E) ⊆ Omega :=
    (Metric.thickening_thickening_subset _ _ _).trans (by rw [add_halves]; exact hΩ)
  -- The estimate of order `k` for `u` on `W`.
  obtain ⟨U₁, hU₁u, hU₁Q⟩ := exists_value_eq_and_seminorm_le_of_higherOrderEstimate h A B C' hδ
    hWW ha hK hA hB hCc hMΛ hMK hAb hBb hCb hFb hu
  set Q := 2 ^ (k + 2) * C * (D + ‖W1p.value u‖)
  -- On `W`, `u` solves the principal equation with a forcing `G` of order `k + 1`.
  obtain ⟨G, hG, hGb⟩ := exists_forcing_restrictL_principal_eq_and_seminorm_le hWΩ hδ ha hK hM
    (k + 1) B hB C' hCc U₁ hU₁u hu hBb hCb hFb hU₁Q
  -- Each derivative `∂ᵢu` lies in `W^{k+2,2}(V)`, with the estimate of order `k`; `W` is the
  -- `δ / 2`-thickening of `V` itself.
  choose Z hZ hZb using fun i => exists_hasWeakLineDerivOn_and_seminorm_le_of_higherOrderEstimate
    h hC hδ (V := V) (Omega := W) subset_rfl (ha.mono_set hWΩ') (hK.mono hWΩ') hMΛ hMK
    (fun i j => Wkp.restrictL hWΩ (k + 2) (A i j))
    (fun i j => (Wkp.value_restrictL_ae hWΩ (k + 2) (A i j)).trans
      (ae_restrict_of_ae_restrict_of_subset hWΩ' (hA i j)))
    (fun i j l hl hl1 => (mul_le_mul_of_nonneg_left (Wkp.seminorm_restrictL_le hWΩ hl _)
      (by positivity)).trans (hAb i j l hl hl1)) hG hGb U₁ hU₁u hU₁Q
    ((EuclideanSpace.basisFun ι ℝ).orthonormal.1 i)
  -- So `u` lies in `W^{k+3,2}(V)`, and its seminorms are those of the `∂ᵢu` one order lower.
  set hVΩ : V ≤ Omega := SetLike.coe_subset_coe.mp ((Metric.self_subset_thickening hδ _).trans hΩ)
  obtain ⟨U, hUu, hUZ⟩ := Wkp.exists_value_eq_and_lineDerivL_eq_of_forall_hasWeakLineDerivOn
    (EuclideanSpace.basisFun ι ℝ) _ (k + 2) Z fun i => by
      simpa only [W1p.restrictL_restrictL] using hZ i
  have hc : 0 ≤ D + c₁ * Q + c₂ * Q + Q := by positivity
  have hc₁ : 0 ≤ c₁ := by positivity
  have hc₂ : 0 ≤ c₂ := by positivity
  rw [abs_of_nonneg hc₁, abs_of_nonneg hc₂]
  refine ⟨U, hUu, pow_mul_seminorm_le_of_lineDerivL_eq hVΩ hδ U hUu Z hUZ
    (fun i j hj => (hZb i j hj).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ one_le_two hj) hC) hc)) ?_ (mul_pow_mul_add_le (by positivity) hC hD
        (norm_nonneg _))⟩
  exact (le_add_of_nonneg_left hD).trans (le_mul_of_one_le_left (by positivity)
    (le_add_of_nonneg_right (by positivity)))

/-! ### The scaled interior `H^{k+2}` estimate -/

/-- **The scaled interior `H^{k+2}` estimate** (Evans, §6.3.1, Theorem 2; Gilbarg–Trudinger,
Theorem 8.10). Fix `k` and `M`. There is a constant `C`, depending only on the dimension `n`, on
`k` and on `M`, with the following property. Let `V` be open, let `δ > 0`, and let the
`δ`-thickening `V_δ` of `V` lie in `Ω`. Let `a` be uniformly elliptic on `Ω` with constants
`λ ≤ Λ`, with `x ↦ a(x)` `K`-Lipschitz on `Ω` in the operator norm of its bilinear forms, and with
entries the values of `Aⁱʲ ∈ W^{k+1,∞}(Ω)`; let the components of the drift `b` and the mass `c`
be the values of `Bᵢ, C' ∈ W^{k,∞}(Ω)`. Suppose that the dimensionless coefficient parameters are
bounded,

`Λ ≤ M λ`, `δ K ≤ M λ`, `δ ^ l |Aⁱʲ|_{l,∞} ≤ M λ` (`2 ≤ l ≤ k + 1`),
`δ ^ (l + 1) |Bᵢ|_{l,∞} ≤ M λ` and `δ ^ (l + 2) |C'|_{l,∞} ≤ M λ` (`l ≤ k`),

where the first derivatives of the `Aⁱʲ` need no separate bound, being bounded by `K`, and that the
forcing `F ∈ W^{k,2}(Ω)` has `δ ^ (l + 2) |F|_{l,2} ≤ D λ` for `l ≤ k`. Let `u ∈ H¹(Ω)` be a weak
solution of

`-∂ᵢ(aⁱʲ ∂ⱼu) + ⟪b, ∇u⟫ + c u = F` in `Ω`

with no boundary condition. Then the restriction of `u` to `V` is the value of some
`U ∈ W^{k+2,2}(V)` with

`δ ^ l |U|_{l,2} ≤ C (D + ‖u‖_{L²(Ω)})` for every `l ≤ k + 2`.

Every quantity is in the dimensionless form of the dilation `x ↦ δ x` and of
`(a, b, c, F) ↦ (a, b, c, F) / λ`, so the constant does not depend on `δ`, `λ`, `Ω`, `V` or the
coefficients beyond these bounds. It is quantitative in `u`, as it must be, since the equation with
`F = 0` is invariant under `u ↦ t u`. Neither the sign of `c` nor the regularity of `∂Ω` enters. At
`k = 0` this is the interior `H²` estimate (in the `TauCeti.PDE.UniformlyEllipticOn` namespace,
`exists_norm_le_eLpNorm_value_hasWeakLineDerivOn_gradient_of_thickening`) together with
Caccioppoli's inequality, seminorm by seminorm. -/
theorem UniformlyEllipticOn.exists_value_eq_value_restrictL_and_seminorm_le_of_thickening
    [DecidableEq ι] (k : ℕ) (M : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (mu : Measure E) [mu.IsAddHaarMeasure] ⦃Omega V : Opens E⦄
      ⦃a : E → Matrix ι ι ℝ⦄ ⦃b : E → E⦄ ⦃c : E → ℝ⦄ ⦃δ lam Lam D : ℝ⦄ ⦃K : ℝ≥0⦄
      (A : ι → ι → Wkp mu Omega ∞ (k + 1)) (B : ι → Wkp mu Omega ∞ k) (C' : Wkp mu Omega ∞ k)
      ⦃F : Wkp mu Omega 2 k⦄ ⦃u : W1p mu Omega 2⦄ (hδ : 0 < δ)
      (hΩ : Metric.thickening δ (V : Set E) ⊆ Omega),
      UniformlyEllipticOn (Omega : Set E) a lam Lam →
      LipschitzOnWith K (fun x => matrixBilinearForm (a x)) (Omega : Set E) →
      (∀ i j, (Wkp.value (k + 1) (A i j) : E → ℝ) =ᵐ[mu.restrict Omega] fun x => a x i j) →
      (∀ i, (Wkp.value k (B i) : E → ℝ) =ᵐ[mu.restrict Omega] fun x => b x i) →
      (Wkp.value k C' : E → ℝ) =ᵐ[mu.restrict Omega] c →
      Lam ≤ M * lam → δ * K ≤ M * lam →
      (∀ i j l (hl : l ≤ k + 1), 2 ≤ l → δ ^ l * Wkp.seminorm (k + 1) l hl (A i j) ≤ M * lam) →
      (∀ i l (hl : l ≤ k), δ ^ (l + 1) * Wkp.seminorm k l hl (B i) ≤ M * lam) →
      (∀ l (hl : l ≤ k), δ ^ (l + 2) * Wkp.seminorm k l hl C' ≤ M * lam) →
      (∀ l (hl : l ≤ k), δ ^ (l + 2) * Wkp.seminorm k l hl F ≤ D * lam) →
      (∀ v : W1p0 mu Omega 2, energyFormH1 a b c u (v : W1p mu Omega 2) =
        ∫ x in Omega, Wkp.value k F x * W1p.value (v : W1p mu Omega 2) x ∂mu) →
      ∃ U : Wkp mu V 2 (k + 2), Wkp.value (k + 2) U = W1p.value (W1p.restrictL
          (SetLike.coe_subset_coe.mp ((Metric.self_subset_thickening hδ _).trans hΩ)) u) ∧
        ∀ l (hl : l ≤ k + 2), δ ^ l * Wkp.seminorm (k + 2) l hl U ≤ C * (D + ‖W1p.value u‖) := by
  -- The statement is `HigherOrderEstimate k M C`, proved by induction on `k`.
  induction k with
  | zero => exact higherOrderEstimate_zero M
  | succ k ih =>
    obtain ⟨C, hC, h⟩ := ih
    exact higherOrderEstimate_succ hC h

/-! ### The interior `H^{m+2}` estimate for `C^{m+1}` coefficients, uniformly in the coefficient -/

section Ball

open Metric

variable [DecidableEq ι] {mu : Measure (EuclideanSpace ℝ ι)} [mu.IsAddHaarMeasure]
  {Omega : Opens (EuclideanSpace ℝ ι)}

omit [DecidableEq ι] in
/-- A coefficient field whose entries are `C^{m+1}` on `Ω`, with derivatives of order at most
`m + 1` bounded by `A` there, has entries in `W^{m+1,∞}(B)` with seminorms at most `max A 0` on a
ball `B ⊆ Ω`, and is Lipschitz on `B` with a constant determined by `A`. -/
private theorem exists_wkp_top_and_lipschitzOnWith_of_ball (m : ℕ) {x : EuclideanSpace ℝ ι}
    {ρ A : ℝ} (hBρ : ball x ρ ⊆ (Omega : Set (EuclideanSpace ℝ ι)))
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    (hdiff : ∀ i j, ContDiffOn ℝ (m + 1) (fun x => a x i j) Omega)
    (hA : ∀ i j l, l ≤ m + 1 → ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)),
      ‖iteratedFDeriv ℝ l (fun y => a y i j) x‖ ≤ A) :
    (∃ Aij : ι → ι → Wkp mu ⟨ball x ρ, isOpen_ball⟩ ⊤ (m + 1),
      (∀ i j, (Wkp.value (m + 1) (Aij i j) : EuclideanSpace ℝ ι → ℝ) =ᵐ[mu.restrict (ball x ρ)]
        fun y => a y i j) ∧
      ∀ i j l (hl : l ≤ m + 1), Wkp.seminorm (m + 1) l hl (Aij i j) ≤ max A 0) ∧
    LipschitzOnWith (∑ _i : ι, ∑ _j : ι, A.toNNReal) (fun y => matrixBilinearForm (a y))
      (ball x ρ) := by
  choose Aij hAij hAs using fun i j => Wkp.exists_value_ae_eq_and_seminorm_le_of_contDiffOn
    (mu := mu) (Omega := ⟨ball x ρ, isOpen_ball⟩) (m + 1) ((hdiff i j).mono hBρ)
    (R := fun _ => max A 0) (fun _ _ => le_max_right _ _)
    fun l hl y hy => (hA i j l hl y (hBρ hy)).trans (le_max_left _ _)
  exact ⟨⟨Aij, hAij, hAs⟩,
    lipschitzOnWith_matrixBilinearForm_of_contDiffOn_of_norm_iteratedFDeriv_one_le
      (convex_ball x ρ) Omega.isOpen hBρ (by simp) hdiff
      fun i j y hy => hA i j 1 (by omega) y (hBρ hy)⟩

/-- **The interior estimate on a ball, uniformly in the coefficient.** Let `B(x, 2δ) ⊆ Ω`. There
is a constant `C` such that for every `a` uniformly elliptic on `Ω` with constants `λ`, `Λ`, with
entries of class `C^{m+1}` on `Ω` whose derivatives of order at most `m + 1` are bounded by `A`
there, and every weak solution `u ∈ H¹(Ω)` of `-∂ᵢ(aⁱʲ ∂ⱼu) = F` with `F ∈ W^{m,2}(Ω)`, the
function `u` is almost everywhere on `B(x, δ)` the value of some `U ∈ W^{m+2,2}(B(x, δ))` with
`δ ^ l |U|_l ≤ C (‖F‖ + ‖u‖_{H¹(Ω)})` for every `l ≤ m + 2`. -/
private theorem exists_value_ae_eq_and_seminorm_le_of_ball (m : ℕ) {x : EuclideanSpace ℝ ι}
    {δ : ℝ} (hδ : 0 < δ) (hBΩ : ball x (2 * δ) ⊆ (Omega : Set (EuclideanSpace ℝ ι)))
    (lam Lam A : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ},
      UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam →
      (∀ i j, ContDiffOn ℝ (m + 1) (fun x => a x i j) Omega) →
      (∀ i j l, l ≤ m + 1 → ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)),
        ‖iteratedFDeriv ℝ l (fun y => a y i j) x‖ ≤ A) →
      ∀ {F : Wkp mu Omega 2 m} {u : W1p mu Omega 2},
        (∀ v : W1p0 mu Omega 2, energyFormH1 a 0 0 u (v : W1p mu Omega 2) =
          ∫ x in Omega, Wkp.value m F x * W1p.value (v : W1p mu Omega 2) x ∂mu) →
        ∃ U : Wkp mu ⟨ball x δ, isOpen_ball⟩ 2 (m + 2),
          (Wkp.value (m + 2) U : EuclideanSpace ℝ ι → ℝ) =ᵐ[mu.restrict (ball x δ)]
            W1p.value u ∧
          ∀ l (hl : l ≤ m + 2), δ ^ l * Wkp.seminorm (m + 2) l hl U ≤ C * (‖F‖ + ‖u‖) := by
  let Bρ : Opens (EuclideanSpace ℝ ι) := ⟨ball x (2 * δ), isOpen_ball⟩
  have hBρ : Bρ ≤ Omega := hBΩ
  have hthick : thickening δ (ball x δ) ⊆ (Bρ : Set (EuclideanSpace ℝ ι)) :=
    (thickening_ball x δ δ).trans (ball_subset_ball (by linarith))
  rcases le_or_gt lam 0 with hlam | hlam
  · exact ⟨0, le_rfl, fun {_} ha _ _ {_ _} _ => (hlam.not_gt ha.pos).elim⟩
  set K : ℝ≥0 := ∑ _i : ι, ∑ _j : ι, A.toNNReal
  set N : ℝ := max 1 δ ^ (m + 2)
  obtain ⟨C₀, hC₀, hint⟩ :=
    UniformlyEllipticOn.exists_value_eq_value_restrictL_and_seminorm_le_of_thickening (ι := ι) m
      ((|Lam| + δ * K + N * max A 0) / lam)
  have hM : (|Lam| + δ * K + N * max A 0) / lam * lam = |Lam| + δ * K + N * max A 0 :=
    div_mul_cancel₀ _ hlam.ne'
  have hN (l : ℕ) (hl : l ≤ m + 2) : δ ^ l ≤ N :=
    (pow_le_pow_left₀ hδ.le (le_max_right _ _) _).trans (pow_le_pow_right₀ (le_max_left _ _) hl)
  have hN0 : 0 ≤ N := by positivity
  refine ⟨C₀ * max (N / lam) 1, by positivity, fun {a} ha hdiff hA {F u} hu => ?_⟩
  obtain ⟨⟨Aij, hAij, hAs⟩, hK⟩ := exists_wkp_top_and_lipschitzOnWith_of_ball (mu := mu) m hBΩ
    hdiff hA
  obtain ⟨U, hU, hUle⟩ := hint mu (Omega := Bρ) (V := ⟨ball x δ, isOpen_ball⟩) (b := 0) (c := 0)
    (D := N * ‖F‖ / lam) (F := Wkp.restrictL hBρ m F) (u := W1p.restrictL hBρ u) Aij 0 0 hδ
    hthick (ha.mono_set hBρ) hK hAij
    (fun i => (Wkp.value_zero_ae m).trans (ae_of_all _ fun _ => by simp))
    ((Wkp.value_zero_ae m).trans (ae_of_all _ fun _ => by simp))
    (by rw [hM]; linarith [le_abs_self Lam, mul_nonneg hδ.le K.coe_nonneg,
      mul_nonneg hN0 (le_max_right A 0)])
    (by rw [hM]; linarith [abs_nonneg Lam, mul_nonneg hN0 (le_max_right A 0)])
    (fun i j l hl _ => by
      rw [hM]; nlinarith [abs_nonneg Lam, mul_nonneg hδ.le K.coe_nonneg,
        mul_le_mul (hN l (by omega)) (hAs i j l hl) (apply_nonneg _ (Aij i j)) hN0])
    (fun i l hl => by simp only [Pi.zero_apply, map_zero, mul_zero]; positivity)
    (fun l hl => by simp only [map_zero, mul_zero]; positivity)
    (fun l hl => by
      rw [div_mul_cancel₀ _ hlam.ne']
      exact mul_le_mul (hN (l + 2) (by omega)) ((Wkp.seminorm_le_norm hl _).trans
        (Wkp.norm_restrictL_le _ _ F)) (apply_nonneg _ _) (by positivity))
    fun v => (energyFormH1_restrictL_eq_setIntegral hBρ hu v).trans (integral_congr_ae (by
      filter_upwards [Wkp.value_restrictL_ae hBρ m F] with y hy
      rw [hy]))
  refine ⟨U, ?_, fun l hl => (hUle l hl).trans (mul_le_mul_of_nonneg_left ?_ hC₀ |>.trans_eq
    (mul_assoc _ _ _).symm)⟩
  · rw [hU]
    exact (W1p.value_restrictL_ae _ _).trans (ae_restrict_of_ae_restrict_of_subset
      ((self_subset_thickening hδ _).trans hthick) (W1p.value_restrictL_ae hBρ u))
  have h₁ : N * ‖F‖ / lam ≤ max (N / lam) 1 * ‖F‖ := by
    rw [mul_div_right_comm]; exact mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
  have h₂ : ‖W1p.value (W1p.restrictL hBρ u)‖ ≤ max (N / lam) 1 * ‖u‖ :=
    ((W1p.norm_value_le _).trans (W1p.norm_restrictL_le _ u)).trans
      (le_mul_of_one_le_left (norm_nonneg _) (le_max_right _ _))
  linarith

/-- **The interior `H^{m+2}` estimate near a point, uniformly in the coefficient.** For `x ∈ Ω`
there are a ball `V` about `x` and a constant `C` such that for every `a` uniformly elliptic on
`Ω` with constants `λ`, `Λ`, with entries of class `C^{m+1}` on `Ω` whose derivatives of order at
most `m + 1` are bounded by `A` there, and every weak solution `u ∈ H¹(Ω)` of
`-∂ᵢ(aⁱʲ ∂ⱼu) = F` with `F ∈ W^{m,2}(Ω)`, the restriction of `u` to `Ω ∩ V` is the value of some
`w ∈ W^{m+2,2}(Ω ∩ V)` with `‖w‖ ≤ C (‖F‖ + ‖u‖_{H¹(Ω)})`. -/
theorem exists_value_eq_value_restrictL_and_norm_le_of_mem (m : ℕ)
    {x : EuclideanSpace ℝ ι} (hx : x ∈ (Omega : Set (EuclideanSpace ℝ ι))) (lam Lam A : ℝ) :
    ∃ V : Opens (EuclideanSpace ℝ ι), x ∈ V ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ},
        UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam →
        (∀ i j, ContDiffOn ℝ (m + 1) (fun x => a x i j) Omega) →
        (∀ i j l, l ≤ m + 1 → ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)),
          ‖iteratedFDeriv ℝ l (fun y => a y i j) x‖ ≤ A) →
        ∀ {F : Wkp mu Omega 2 m} {u : W1p mu Omega 2},
          (∀ v : W1p0 mu Omega 2, energyFormH1 a 0 0 u (v : W1p mu Omega 2) =
            ∫ x in Omega, Wkp.value m F x * W1p.value (v : W1p mu Omega 2) x ∂mu) →
          ∃ w : Wkp mu (Omega ⊓ V) 2 (m + 2),
            Wkp.value (m + 2) w = W1p.value (W1p.restrictL inf_le_left u) ∧
            ‖w‖ ≤ C * (‖F‖ + ‖u‖) := by
  -- A ball `B(x, δ)` with `B(x, 2δ) ⊆ Ω`.
  obtain ⟨ρ, hρ, hρΩ⟩ := Metric.isOpen_iff.1 Omega.isOpen x hx
  obtain ⟨C, hC, hest⟩ := exists_value_ae_eq_and_seminorm_le_of_ball (mu := mu) m
    (half_pos hρ) (by rwa [mul_div_cancel₀ _ two_ne_zero]) lam Lam A
  refine ⟨⟨ball x (ρ / 2), isOpen_ball⟩, mem_ball_self (half_pos hρ),
    (m + 3) * max 1 (ρ / 2)⁻¹ ^ (m + 2) * C, by positivity, fun {a} ha hdiff hA {F u} hu => ?_⟩
  obtain ⟨U, hU, hUle⟩ := hest ha hdiff hA hu
  refine ⟨Wkp.restrictL inf_le_right (m + 2) U, Lp.ext ?_, ?_⟩
  · filter_upwards [Wkp.value_restrictL_ae inf_le_right (m + 2) U,
      W1p.value_restrictL_ae inf_le_left u, ae_restrict_of_ae_restrict_of_subset
        inter_subset_right hU] with y h₁ h₂ h₃
    rw [h₁, h₂, h₃]
  refine (Wkp.norm_restrictL_le _ _ U).trans
    ((Wkp.norm_le_of_forall_pow_mul_seminorm_le U (half_pos hρ) hUle).trans_eq ?_)
  push_cast
  ring

/-- **The interior `H^{m+2}` estimate near a point, normalized by the ellipticity constant.** For
`x ∈ Ω` and bounds `ratio` and `A`, there are a ball `V` about `x` and a constant `C`, depending
only on `x`, `Ω`, the Haar measure `mu`, `m`, `ratio` and `A`, with the following property. Let `a`
be uniformly elliptic on `Ω` with constants `λ ≤ Λ ≤ ratio · λ`, with entries of class `C^{m+1}` on
`Ω` whose derivatives of order at most `m + 1` are bounded by `A λ` there, and let `u ∈ H¹(Ω)` be a
weak solution of `-∂ᵢ(aⁱʲ ∂ⱼu) = F` with `F ∈ W^{m,2}(Ω)`. Then the restriction of `u` to `Ω ∩ V`
is the value of some `w ∈ W^{m+2,2}(Ω ∩ V)` with

`‖w‖_{W^{m+2,2}(Ω ∩ V)} ≤ C (‖F‖_{W^{m,2}(Ω)} / λ + ‖u‖_{H¹(Ω)})`.

The equation is invariant under dividing `(a, F)` by `λ`, which normalizes the ellipticity
constants to `1` and `Λ / λ`; so `λ` and `Λ` enter only through `Λ / λ`, while the coefficient
bounds and the forcing are measured relative to `λ`. Compare
`TauCeti.PDE.exists_value_eq_value_restrictL_and_norm_le_of_mem`, whose ball and constant depend
on `λ`, `Λ` and `A` separately. -/
theorem exists_value_eq_value_restrictL_and_norm_le_of_mem_of_le_mul (m : ℕ)
    {x : EuclideanSpace ℝ ι} (hx : x ∈ (Omega : Set (EuclideanSpace ℝ ι))) (ratio A : ℝ) :
    ∃ V : Opens (EuclideanSpace ℝ ι), x ∈ V ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {lam Lam : ℝ},
        UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam →
        Lam ≤ ratio * lam →
        (∀ i j, ContDiffOn ℝ (m + 1) (fun x => a x i j) Omega) →
        (∀ i j l, l ≤ m + 1 → ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)),
          ‖iteratedFDeriv ℝ l (fun y => a y i j) x‖ ≤ A * lam) →
        ∀ {F : Wkp mu Omega 2 m} {u : W1p mu Omega 2},
          (∀ v : W1p0 mu Omega 2, energyFormH1 a 0 0 u (v : W1p mu Omega 2) =
            ∫ x in Omega, Wkp.value m F x * W1p.value (v : W1p mu Omega 2) x ∂mu) →
          ∃ w : Wkp mu (Omega ⊓ V) 2 (m + 2),
            Wkp.value (m + 2) w = W1p.value (W1p.restrictL inf_le_left u) ∧
            ‖w‖ ≤ C * (‖F‖ / lam + ‖u‖) := by
  obtain ⟨V, hV, C, hC, hest⟩ :=
    exists_value_eq_value_restrictL_and_norm_le_of_mem (mu := mu) m hx 1 ratio A
  refine ⟨V, hV, C, hC, fun {a lam Lam} ha hratio hdiff hA {F u} hu => ?_⟩
  have hlam := ha.pos
  obtain ⟨w, hw, hle⟩ := hest (a := lam⁻¹ • a) (F := lam⁻¹ • F) (ha.inv_smul_of_le_mul hratio)
    (fun i j => (hdiff i j).const_smul lam⁻¹)
    (fun i j l hl y hy => by
      simp only [Pi.smul_apply, Matrix.smul_apply]
      rw [iteratedFDeriv_fun_const_smul_apply, norm_inv_smul_le_iff hlam]
      exact (hA i j l hl y hy).trans_eq (mul_comm _ _))
    (fun v => by
      simpa only [smul_zero] using energyFormH1_smul_coefficients_eq_integral_mul_of_eq lam⁻¹
        (Wkp.value_smul_ae m lam⁻¹ F) (hu v))
  refine ⟨w, hw, hle.trans_eq ?_⟩
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hlam.le), inv_mul_eq_div]

end Ball

end PDE

end TauCeti
