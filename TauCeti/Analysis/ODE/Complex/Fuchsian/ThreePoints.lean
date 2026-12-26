/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Hypergeometric.RiemannEquation
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import TauCeti.Analysis.Contour.PolarPart.PartialFraction
import TauCeti.Analysis.Normed.Field.AtInfinity
import TauCeti.Analysis.ODE.Complex.Wronskian

/-!
# Fuchsian equations with at most three singular points

A second-order Fuchsian equation `w'' + f(z) w' + g(z) w = 0` with few singular points is
determined by its exponents. At a finite regular singular point `c` the exponents `ρ, ρ'` are the
roots of the indicial polynomial `X (X - 1) + f₀ X + g₀`, with `f₀ = lim (z - c) f(z)` and
`g₀ = lim (z - c)² g(z)`; so `f₀ = 1 - ρ - ρ'` and `g₀ = ρ ρ'`. At `∞` the exponents `σ, σ'`,
for which solutions behave like `z^{-σ}`, are the roots of `X (X + 1) - f₀ X + g₀` with
`f₀ = lim z f(z)` and `g₀ = lim z² g(z)`; so `f₀ = 1 + σ + σ'` and `g₀ = σ σ'`.

* With **three finite singular points** `α, β, γ` and `∞` an ordinary point, the coefficients are
  those of Riemann's equation (the Papperitz equation, DLMF 15.11.1) with the given exponents,
  which satisfy Fuchs's relation (DLMF 15.11.2) (`TauCeti.fuchsian_coeffs_eq_riemann`). Every
  solution is then a product of powers with a solution of the hypergeometric equation in a Möbius
  variable (DLMF 15.11.7, `TauCeti.fuchsian_iff_hypergeometricEquation`). That `∞` is ordinary
  enters through `z f(z) → 2` and `z³ g(z) → 0`: if the coefficients `2/t - f(1/t)/t²` and
  `g(1/t)/t⁴` of the equation in `t = 1/z` are holomorphic at `t = 0`, both limits hold.
* With **two finite singular points** `α, β` and `∞` a regular singular point, the coefficients are
  those of the form of Riemann's equation with singular points `α, β, ∞` (DLMF 15.11.1 with
  `γ = ∞`) (`TauCeti.fuchsian_coeffs_eq_riemann_infty`).
* With **one finite singular point** `c` and `∞`, the equation is Euler's equation
  `w'' + (1 - ρ - ρ')/(z - c) w' + ρ ρ'/(z - c)² w = 0`, and the exponents at `∞` have
  `σ + σ' = -(ρ + ρ')` and `σ σ' = ρ ρ'`, so they are `-ρ, -ρ'`
  (`TauCeti.fuchsian_coeffs_eq_euler`). On a preconnected open set on which `z - c` lies in the slit
  plane, the solutions of Euler's equation are the combinations of `(z - c)^ρ` and `(z - c)^{ρ'}`
  when `ρ ≠ ρ'` (`TauCeti.eulerEquation_iff`), and of `(z - c)^ρ` and `(z - c)^ρ log (z - c)` when
  `ρ = ρ'` (`TauCeti.eulerEquation_iff_of_eq`).

In each case the coefficients are determined by the exponents. No meromorphy is assumed at the
singular points: holomorphy off them and the existence of the limits suffice.

## Main results

* `TauCeti.fuchsian_coeffs_eq_riemann`: three finite singular points and `∞` ordinary give
  Riemann's equation.
* `TauCeti.fuchsian_iff_hypergeometricEquation`: the solutions in that case, by DLMF 15.11.7.
* `TauCeti.fuchsian_coeffs_eq_riemann_infty`: two finite singular points and `∞` give Riemann's
  equation with `γ = ∞`.
* `TauCeti.fuchsian_coeffs_eq_euler`: one finite singular point and `∞` give Euler's equation.
* `TauCeti.eulerEquation_iff`, `TauCeti.eulerEquation_iff_of_eq`: the solutions of Euler's
  equation.

## Implementation notes

The partial fractions of `f`, and of `g` times the product of the `z - c`, are fixed by the limits
at the singular points (`TauCeti.Contour.eqOn_sum_div_sub_of_tendsto_of_injective`), and the
remaining constants by the limits at `∞`. Fuchs's relation comes out of the limit of `z f(z)`.

That the claimed functions solve Euler's equation is checked by a first integral: with
`s = z - c`, the derivative of `s^{-ρ'} (s w' - ρ w)` is `s^{1 - ρ'}` times the left side of the
equation, so a function with `s w' - ρ w = K s^{ρ'}` is a solution. Conversely, `s^ρ` and `s^{ρ'}`
(or `s^ρ` and `s^ρ log s` when `ρ = ρ'`) have a Wronskian without zeros, so they span all
solutions on a preconnected open set
(`IsOpen.exists_eq_mul_add_mul_of_secondOrderLinearEquation`).

## References

* E. T. Whittaker and G. N. Watson, *A Course of Modern Analysis*, §§10.7–10.8.
* K. Iwasaki, H. Kimura, S. Shimomura, M. Yoshida, *From Gauss to Painlevé*, Vieweg, 1991,
  Chapter 2, Proposition 1.1.1.
* Y. Haraoka, *Linear Differential Equations in the Complex Domain*, Lecture Notes in Mathematics
  2271, Springer, 2020, §7.2.
* [DLMF] *NIST Digital Library of Mathematical Functions*, §15.11, <https://dlmf.nist.gov/15.11>.
-/

public section

open Complex Filter Bornology Set
open scoped Topology

namespace TauCeti

/-! ### Limits at infinity -/

/-- If `f` is a partial-fraction sum with poles `a i` and residues `c i` off a bounded set, then
`z f(z)` tends to the sum of the residues at infinity. -/
private theorem tendsto_mul_cobounded_of_eqOn {ι : Type*} [Fintype ι] {a c : ι → ℂ}
    {f : ℂ → ℂ} (hf : EqOn f (fun z => ∑ i, c i / (z - a i)) (range a)ᶜ) :
    Tendsto (fun z => z * f z) (cobounded ℂ) (𝓝 (∑ i, c i)) := by
  refine (tendsto_mul_sum_div_sub_cobounded (S := Finset.univ) a c).congr' ?_
  filter_upwards [isBounded_def.mp (finite_range a).isBounded] with z hz
  rw [hf hz]

/-- If `(z - s)² g(z) → L` as `z → s` and `φ(z) = (z - s)² g(z) q(z) + (z - s) r(z)` with `q` and
`r` continuous at `s`, then `φ(z) → L q(s)`. -/
private theorem tendsto_of_tendsto_sub_sq_mul {g q r φ : ℂ → ℂ} {s L M : ℂ}
    (hg : Tendsto (fun z => (z - s) ^ 2 * g z) (𝓝[≠] s) (𝓝 L)) (hq : ContinuousAt q s)
    (hr : ContinuousAt r s) (hφ : ∀ z, φ z = (z - s) ^ 2 * g z * q z + (z - s) * r z)
    (hM : L * q s = M) : Tendsto φ (𝓝[≠] s) (𝓝 M) := by
  have hlin : Tendsto (fun z : ℂ => z - s) (𝓝[≠] s) (𝓝 0) := by
    simpa using ((continuous_sub_right s).tendsto s).mono_left nhdsWithin_le_nhds
  have h := (hg.mul (hq.tendsto.mono_left nhdsWithin_le_nhds)).add
    (hlin.mul (hr.tendsto.mono_left nhdsWithin_le_nhds))
  rw [zero_mul, add_zero, hM] at h
  exact h.congr fun z => (hφ z).symm

/-! ### Identification of the coefficients -/

/-- **Three finite singular points: Riemann's equation.** Let `f`, `g` be holomorphic off three
distinct points `α, β, γ`, each a regular singular point of `w'' + f w' + g w = 0` with exponents
`{a₁, a₂}`, `{b₁, b₂}`, `{c₁, c₂}` (so `(z - α) f(z) → 1 - a₁ - a₂` and
`(z - α)² g(z) → a₁ a₂` as `z → α`, and similarly at `β` and `γ`), and let `∞` be an ordinary
point, in the sense that `z f(z) → 2` and `z³ g(z) → 0`. Then the exponents satisfy Fuchs's
relation (DLMF 15.11.2) and, off `α, β, γ`, the coefficients `f` and `g` are those of Riemann's
equation (DLMF 15.11.1) with these singular points and exponents. -/
theorem fuchsian_coeffs_eq_riemann {α β γ a₁ a₂ b₁ b₂ c₁ c₂ : ℂ} (hαβ : α ≠ β) (hβγ : β ≠ γ)
    (hαγ : α ≠ γ) {f g : ℂ → ℂ} (hf : DifferentiableOn ℂ f {α, β, γ}ᶜ)
    (hg : DifferentiableOn ℂ g {α, β, γ}ᶜ)
    (hfα : Tendsto (fun z => (z - α) * f z) (𝓝[≠] α) (𝓝 (1 - a₁ - a₂)))
    (hfβ : Tendsto (fun z => (z - β) * f z) (𝓝[≠] β) (𝓝 (1 - b₁ - b₂)))
    (hfγ : Tendsto (fun z => (z - γ) * f z) (𝓝[≠] γ) (𝓝 (1 - c₁ - c₂)))
    (hgα : Tendsto (fun z => (z - α) ^ 2 * g z) (𝓝[≠] α) (𝓝 (a₁ * a₂)))
    (hgβ : Tendsto (fun z => (z - β) ^ 2 * g z) (𝓝[≠] β) (𝓝 (b₁ * b₂)))
    (hgγ : Tendsto (fun z => (z - γ) ^ 2 * g z) (𝓝[≠] γ) (𝓝 (c₁ * c₂)))
    (hfinf : Tendsto (fun z => z * f z) (cobounded ℂ) (𝓝 2))
    (hginf : Tendsto (fun z => z ^ 3 * g z) (cobounded ℂ) (𝓝 0)) :
    a₁ + a₂ + b₁ + b₂ + c₁ + c₂ = 1 ∧ ∀ z ∉ ({α, β, γ} : Set ℂ),
      f z = (1 - a₁ - a₂) / (z - α) + (1 - b₁ - b₂) / (z - β) + (1 - c₁ - c₂) / (z - γ) ∧
      g z = ((α - β) * (α - γ) * a₁ * a₂ / (z - α) + (β - α) * (β - γ) * b₁ * b₂ / (z - β) +
        (γ - α) * (γ - β) * c₁ * c₂ / (z - γ)) / ((z - α) * (z - β) * (z - γ)) := by
  have hinj : Function.Injective ![α, β, γ] := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [eq_comm]
  have hran : range ![α, β, γ] = {α, β, γ} := by
    ext; simp [Matrix.range_cons, or_comm, or_left_comm]
  have hf' := Contour.eqOn_sum_div_sub_of_tendsto_of_injective hinj
    (c := ![1 - a₁ - a₂, 1 - b₁ - b₂, 1 - c₁ - c₂]) (hran ▸ hf)
    (fun i => by fin_cases i <;> assumption)
    (tendsto_zero_of_tendsto_mul_cobounded le_rfl hfinf)
  -- `g` times the product of the `z - c` has simple poles and tends to `0` at infinity.
  have hh := Contour.eqOn_sum_div_sub_of_tendsto_of_injective hinj
    (f := fun z => (z - α) * (z - β) * (z - γ) * g z)
    (c := ![(α - β) * (α - γ) * a₁ * a₂, (β - α) * (β - γ) * b₁ * b₂,
      (γ - α) * (γ - β) * c₁ * c₂])
    (hran ▸ (by fun_prop : DifferentiableOn ℂ (fun z => (z - α) * (z - β) * (z - γ)) _).mul hg)
    (fun i => by
      fin_cases i
      · exact tendsto_of_tendsto_sub_sq_mul hgα (q := fun z => (z - β) * (z - γ)) (r := fun _ => 0)
          (by fun_prop) (by fun_prop) (fun z => by simp; ring) (by simp; ring)
      · exact tendsto_of_tendsto_sub_sq_mul hgβ (q := fun z => (z - α) * (z - γ)) (r := fun _ => 0)
          (by fun_prop) (by fun_prop) (fun z => by simp; ring) (by simp; ring)
      · exact tendsto_of_tendsto_sub_sq_mul hgγ (q := fun z => (z - α) * (z - β)) (r := fun _ => 0)
          (by fun_prop) (by fun_prop) (fun z => by simp; ring) (by simp; ring))
    (by
      have h := hginf.mul (Finset.tendsto_prod_one_sub_mul_inv_pow {α, β, γ} 1)
      rw [zero_mul] at h
      refine h.congr' ?_
      filter_upwards [eventually_ne_cobounded 0] with z hz
      simp only [Finset.prod_insert, Finset.mem_insert, Finset.mem_singleton, hαβ, hαγ, hβγ,
        or_self, not_false_eq_true, Finset.prod_singleton, Pi.one_apply, pow_one]
      field_simp)
  -- Fuchs's relation is the limit of `z f(z)`.
  have hsum := tendsto_nhds_unique (tendsto_mul_cobounded_of_eqOn hf') hfinf
  simp only [Fin.sum_univ_three, Matrix.cons_val] at hsum
  refine ⟨by linear_combination -hsum, fun z hz => ?_⟩
  have hz' : z ∉ range ![α, β, γ] := hran ▸ hz
  simp only [mem_insert_iff, mem_singleton_iff, not_or] at hz
  obtain ⟨hzα, hzβ, hzγ⟩ := hz
  have hzα' := sub_ne_zero.2 hzα
  have hzβ' := sub_ne_zero.2 hzβ
  have hzγ' := sub_ne_zero.2 hzγ
  refine ⟨by simpa [Fin.sum_univ_three] using hf' hz', ?_⟩
  have h := hh hz'
  simp only [Fin.sum_univ_three, Matrix.cons_val] at h
  rw [eq_div_iff (by simp [hzα', hzβ', hzγ']), ← h]
  ring

/-- **Two finite singular points: Riemann's equation with `γ = ∞`.** Let `f`, `g` be holomorphic
off two distinct points `α, β`, each a regular singular point of `w'' + f w' + g w = 0` with
exponents `{a₁, a₂}`, `{b₁, b₂}` (so `(z - α) f(z) → 1 - a₁ - a₂` and `(z - α)² g(z) → a₁ a₂`
as `z → α`, and similarly at `β`), and let `∞` be a regular singular point with exponents
`{c₁, c₂}` (so `z f(z) → 1 + c₁ + c₂` and `z² g(z) → c₁ c₂`). Then the exponents satisfy Fuchs's
relation and, off `α, β`, the coefficients `f` and `g` are those of the form of Riemann's equation
with singular points `α, β, ∞` and these exponents (DLMF 15.11.1 with `γ = ∞`). In particular the
equation is determined by its exponents. -/
theorem fuchsian_coeffs_eq_riemann_infty {α β a₁ a₂ b₁ b₂ c₁ c₂ : ℂ} (hαβ : α ≠ β)
    {f g : ℂ → ℂ} (hf : DifferentiableOn ℂ f {α, β}ᶜ) (hg : DifferentiableOn ℂ g {α, β}ᶜ)
    (hfα : Tendsto (fun z => (z - α) * f z) (𝓝[≠] α) (𝓝 (1 - a₁ - a₂)))
    (hfβ : Tendsto (fun z => (z - β) * f z) (𝓝[≠] β) (𝓝 (1 - b₁ - b₂)))
    (hgα : Tendsto (fun z => (z - α) ^ 2 * g z) (𝓝[≠] α) (𝓝 (a₁ * a₂)))
    (hgβ : Tendsto (fun z => (z - β) ^ 2 * g z) (𝓝[≠] β) (𝓝 (b₁ * b₂)))
    (hfinf : Tendsto (fun z => z * f z) (cobounded ℂ) (𝓝 (1 + c₁ + c₂)))
    (hginf : Tendsto (fun z => z ^ 2 * g z) (cobounded ℂ) (𝓝 (c₁ * c₂))) :
    a₁ + a₂ + b₁ + b₂ + c₁ + c₂ = 1 ∧ ∀ z ∉ ({α, β} : Set ℂ),
      f z = (1 - a₁ - a₂) / (z - α) + (1 - b₁ - b₂) / (z - β) ∧
      g z = ((α - β) * a₁ * a₂ / (z - α) + (β - α) * b₁ * b₂ / (z - β) + c₁ * c₂) /
        ((z - α) * (z - β)) := by
  have hinj : Function.Injective ![α, β] := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [eq_comm]
  have hran : range ![α, β] = {α, β} := by
    ext; simp [Matrix.range_cons, or_comm]
  have hf' := Contour.eqOn_sum_div_sub_of_tendsto_of_injective hinj
    (c := ![1 - a₁ - a₂, 1 - b₁ - b₂]) (hran ▸ hf)
    (fun i => by fin_cases i <;> assumption)
    (tendsto_zero_of_tendsto_mul_cobounded le_rfl hfinf)
  -- `g` times the product of the `z - c`, less its limit at infinity, has simple poles.
  have hh := Contour.eqOn_sum_div_sub_of_tendsto_of_injective hinj
    (f := fun z => (z - α) * (z - β) * g z - c₁ * c₂)
    (c := ![(α - β) * a₁ * a₂, (β - α) * b₁ * b₂])
    (hran ▸ ((by fun_prop : DifferentiableOn ℂ (fun z => (z - α) * (z - β)) _).mul hg).sub_const _)
    (fun i => by
      fin_cases i
      · exact tendsto_of_tendsto_sub_sq_mul hgα (q := fun z => z - β)
          (r := fun _ => -(c₁ * c₂)) (by fun_prop) (by fun_prop) (fun z => by simp; ring)
          (by simp; ring)
      · exact tendsto_of_tendsto_sub_sq_mul hgβ (q := fun z => z - α)
          (r := fun _ => -(c₁ * c₂)) (by fun_prop) (by fun_prop) (fun z => by simp; ring)
          (by simp; ring))
    (by
      have h := (hginf.mul (Finset.tendsto_prod_one_sub_mul_inv_pow {α, β} 1)).sub_const (c₁ * c₂)
      simp only [mul_one, sub_self] at h
      refine h.congr' ?_
      filter_upwards [eventually_ne_cobounded 0] with z hz
      simp only [Finset.prod_insert, Finset.mem_singleton, hαβ, not_false_eq_true,
        Finset.prod_singleton, Pi.one_apply, pow_one]
      field_simp)
  have hsum := tendsto_nhds_unique (tendsto_mul_cobounded_of_eqOn hf') hfinf
  simp only [Fin.sum_univ_two, Matrix.cons_val] at hsum
  refine ⟨by linear_combination -hsum, fun z hz => ?_⟩
  have hz' : z ∉ range ![α, β] := hran ▸ hz
  simp only [mem_insert_iff, mem_singleton_iff, not_or] at hz
  have hzα' := sub_ne_zero.2 hz.1
  have hzβ' := sub_ne_zero.2 hz.2
  refine ⟨by simpa [Fin.sum_univ_two] using hf' hz', ?_⟩
  have h := hh hz'
  simp only [Fin.sum_univ_two, Matrix.cons_val] at h
  rw [eq_div_iff (by simp [hzα', hzβ']), add_comm _ (c₁ * c₂), ← sub_eq_iff_eq_add', ← h]
  ring

/-- **One finite singular point: Euler's equation.** Let `f`, `g` be holomorphic off a point `c`
which is a regular singular point of `w'' + f w' + g w = 0` with exponents `{ρ, ρ'}` (so
`(z - c) f(z) → 1 - ρ - ρ'` and `(z - c)² g(z) → ρ ρ'` as `z → c`), and let `∞` be a regular
singular point with exponents `{σ, σ'}` (so `z f(z) → 1 + σ + σ'` and `z² g(z) → σ σ'`). Then
`ρ + ρ' + σ + σ' = 0` and `σ σ' = ρ ρ'`, so that the exponents at `∞` are `-ρ, -ρ'`, and off `c`
the equation is Euler's equation, `f(z) = (1 - ρ - ρ')/(z - c)` and `g(z) = ρ ρ'/(z - c)²`. -/
theorem fuchsian_coeffs_eq_euler {c ρ ρ' σ σ' : ℂ} {f g : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f {c}ᶜ) (hg : DifferentiableOn ℂ g {c}ᶜ)
    (hfc : Tendsto (fun z => (z - c) * f z) (𝓝[≠] c) (𝓝 (1 - ρ - ρ')))
    (hgc : Tendsto (fun z => (z - c) ^ 2 * g z) (𝓝[≠] c) (𝓝 (ρ * ρ')))
    (hfinf : Tendsto (fun z => z * f z) (cobounded ℂ) (𝓝 (1 + σ + σ')))
    (hginf : Tendsto (fun z => z ^ 2 * g z) (cobounded ℂ) (𝓝 (σ * σ'))) :
    ρ + ρ' + σ + σ' = 0 ∧ σ * σ' = ρ * ρ' ∧ ∀ z ≠ c,
      f z = (1 - ρ - ρ') / (z - c) ∧ g z = ρ * ρ' / (z - c) ^ 2 := by
  have hc : Tendsto (fun z : ℂ => 1 - c * z⁻¹) (cobounded ℂ) (𝓝 1) := by
    simpa using Finset.tendsto_prod_one_sub_mul_inv_pow {c} 1
  have hinj : Function.Injective ![c] := fun i j _ => Subsingleton.elim i j
  have hran : range ![c] = {c} := by simp
  have hf' := Contour.eqOn_sum_div_sub_of_tendsto_of_injective hinj (c := ![1 - ρ - ρ'])
    (hran ▸ hf) (fun i => by fin_cases i; assumption)
    (tendsto_zero_of_tendsto_mul_cobounded le_rfl hfinf)
  -- `(z - c) g(z)` has a simple pole at `c` and tends to `0` at infinity.
  have hh := Contour.eqOn_sum_div_sub_of_tendsto_of_injective hinj
    (f := fun z => (z - c) * g z) (c := ![ρ * ρ'])
    (hran ▸ (by fun_prop : DifferentiableOn ℂ (fun z => z - c) _).mul hg)
    (fun i => by fin_cases i; simpa [← mul_assoc, ← sq] using hgc)
    (by
      have h := (tendsto_zero_of_tendsto_mul_cobounded le_rfl (ψ := fun z => z * g z)
        (by simpa [← mul_assoc, ← sq] using hginf)).mul hc
      rw [zero_mul] at h
      refine h.congr' ?_
      filter_upwards [eventually_ne_cobounded 0] with z hz
      field_simp)
  have hgeq (z : ℂ) (hz : z ≠ c) : g z = ρ * ρ' / (z - c) ^ 2 := by
    have h := hh (show z ∉ range ![c] by simpa using hz)
    simp only [Finset.univ_unique, Fin.default_eq_zero, Matrix.cons_val_fin_one,
      Finset.sum_singleton] at h
    have hzc := sub_ne_zero.2 hz
    rw [eq_div_iff (pow_ne_zero 2 hzc), sq, ← mul_assoc, mul_comm (g z), h]
    field_simp
  have hsum := tendsto_nhds_unique (tendsto_mul_cobounded_of_eqOn hf') hfinf
  simp only [Finset.univ_unique, Fin.default_eq_zero, Matrix.cons_val_fin_one,
    Finset.sum_singleton] at hsum
  -- `z² g(z) = ρ ρ' (1 - c z⁻¹)⁻²` tends to `ρ ρ'`.
  have hprod : Tendsto (fun z => z ^ 2 * g z) (cobounded ℂ) (𝓝 (ρ * ρ')) := by
    have h := ((hc.inv₀ one_ne_zero).pow 2).const_mul (ρ * ρ')
    rw [inv_one, one_pow, mul_one] at h
    refine h.congr' ?_
    filter_upwards [eventually_ne_cobounded 0, eventually_ne_cobounded c] with z hz hzc
    rw [hgeq z hzc]
    have hzc' := sub_ne_zero.2 hzc
    field_simp
  refine ⟨by linear_combination -hsum, tendsto_nhds_unique hginf hprod, fun z hz =>
    ⟨by simpa using hf' (show z ∉ range ![c] by simpa using hz), hgeq z hz⟩⟩

/-! ### Solutions -/

/-- **DLMF 15.11.7 for Fuchsian equations with three singular points.** Under the hypotheses of
`TauCeti.fuchsian_coeffs_eq_riemann`, on an open set `U` where `(z - α)/(z - γ)` and
`(z - β)/(z - γ)` lie in the slit plane, `w` solves `w'' + f w' + g w = 0` on `U` if and only if
`((z - α)/(z - γ))^{-a₁} ((z - β)/(z - γ))^{-b₁} w(z) = u(ζ)` on `U`, with the Möbius variable
`ζ = (z - α)(β - γ)/((z - γ)(β - α))`, for some `u` analytic on the image of `U` under `ζ` that
solves the hypergeometric equation (DLMF 15.10.1) with `a = a₁ + b₁ + c₁`, `b = a₁ + b₁ + c₂`,
`c = 1 + a₁ - a₂` there. -/
theorem fuchsian_iff_hypergeometricEquation {α β γ a₁ a₂ b₁ b₂ c₁ c₂ : ℂ} (hαβ : α ≠ β)
    (hβγ : β ≠ γ) (hαγ : α ≠ γ) {f g : ℂ → ℂ} (hf : DifferentiableOn ℂ f {α, β, γ}ᶜ)
    (hg : DifferentiableOn ℂ g {α, β, γ}ᶜ)
    (hfα : Tendsto (fun z => (z - α) * f z) (𝓝[≠] α) (𝓝 (1 - a₁ - a₂)))
    (hfβ : Tendsto (fun z => (z - β) * f z) (𝓝[≠] β) (𝓝 (1 - b₁ - b₂)))
    (hfγ : Tendsto (fun z => (z - γ) * f z) (𝓝[≠] γ) (𝓝 (1 - c₁ - c₂)))
    (hgα : Tendsto (fun z => (z - α) ^ 2 * g z) (𝓝[≠] α) (𝓝 (a₁ * a₂)))
    (hgβ : Tendsto (fun z => (z - β) ^ 2 * g z) (𝓝[≠] β) (𝓝 (b₁ * b₂)))
    (hgγ : Tendsto (fun z => (z - γ) ^ 2 * g z) (𝓝[≠] γ) (𝓝 (c₁ * c₂)))
    (hfinf : Tendsto (fun z => z * f z) (cobounded ℂ) (𝓝 2))
    (hginf : Tendsto (fun z => z ^ 3 * g z) (cobounded ℂ) (𝓝 0)) {U : Set ℂ} (hU : IsOpen U)
    (hUs : ∀ z ∈ U, (z - α) / (z - γ) ∈ slitPlane ∧ (z - β) / (z - γ) ∈ slitPlane)
    {w : ℂ → ℂ} :
    (DifferentiableOn ℂ w U ∧ ∀ z ∈ U, deriv (deriv w) z + f z * deriv w z + g z * w z = 0) ↔
      ∃ u : ℂ → ℂ,
        AnalyticOnNhd ℂ u ((fun z => (z - α) * (β - γ) / ((z - γ) * (β - α))) '' U) ∧
        (∀ ζ ∈ (fun z => (z - α) * (β - γ) / ((z - γ) * (β - α))) '' U,
          ζ * (1 - ζ) * deriv (deriv u) ζ +
            (1 + a₁ - a₂ - ((a₁ + b₁ + c₁) + (a₁ + b₁ + c₂) + 1) * ζ) * deriv u ζ -
              (a₁ + b₁ + c₁) * (a₁ + b₁ + c₂) * u ζ = 0) ∧
        ∀ z ∈ U, ((z - α) / (z - γ)) ^ (-a₁) * ((z - β) / (z - γ)) ^ (-b₁) * w z =
          u ((z - α) * (β - γ) / ((z - γ) * (β - α))) := by
  obtain ⟨hsum, hfg⟩ := fuchsian_coeffs_eq_riemann hαβ hβγ hαγ hf hg hfα hfβ hfγ hgα hgβ hgγ
    hfinf hginf
  rw [← riemannEquation_iff_hypergeometricEquation hαβ hβγ hαγ hsum hU hUs]
  refine and_congr_right fun _ => forall₂_congr fun z hz => ?_
  -- The slit-plane conditions keep `z` off the singular points.
  have hz' : z ∉ ({α, β, γ} : Set ℂ) := by
    have h₁ := slitPlane_ne_zero (hUs z hz).1
    have h₂ := slitPlane_ne_zero (hUs z hz).2
    simp only [ne_eq, div_eq_zero_iff, sub_eq_zero, not_or] at h₁ h₂
    simp [h₁.1, h₂.1, h₁.2]
  rw [(hfg z hz').1, (hfg z hz').2]

/-- The first integral of Euler's equation: with `s = z - c`, the derivative of
`s^{-ρ'} (s w' - ρ w)` is `s^{1 - ρ'}` times the left side of Euler's equation. -/
private theorem hasDerivAt_euler_firstIntegral {c ρ ρ' z : ℂ} {w : ℂ → ℂ}
    (hz : z - c ∈ slitPlane) (hw : DifferentiableAt ℂ w z)
    (hw' : DifferentiableAt ℂ (deriv w) z) :
    HasDerivAt (fun x => (x - c) ^ (-ρ') * ((x - c) * deriv w x - ρ * w x))
      ((z - c) ^ (1 - ρ') * (deriv (deriv w) z + (1 - ρ - ρ') / (z - c) * deriv w z +
        ρ * ρ' / (z - c) ^ 2 * w z)) z := by
  have hs : HasDerivAt (fun x => x - c) 1 z := (hasDerivAt_id z).sub_const c
  have h := (hs.cpow_const (c := -ρ') hz).fun_mul
    ((hs.fun_mul hw'.hasDerivAt).fun_sub (hw.hasDerivAt.const_mul ρ))
  convert h using 1
  have hz0 := slitPlane_ne_zero hz
  rw [show (1 : ℂ) - ρ' = 1 + -ρ' by ring, cpow_add _ _ hz0, cpow_sub _ _ hz0, cpow_one]
  field_simp
  ring

/-- A function differentiable on an open set with `s w' - ρ w = K s^{ρ'}` there, with
`s = z - c`, solves Euler's equation there. -/
private theorem euler_of_firstIntegral {c ρ ρ' K : ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hUs : ∀ z ∈ U, z - c ∈ slitPlane) {w : ℂ → ℂ} (hw : DifferentiableOn ℂ w U)
    (hK : ∀ z ∈ U, (z - c) * deriv w z - ρ * w z = K * (z - c) ^ ρ') (z : ℂ) (hz : z ∈ U) :
    deriv (deriv w) z + (1 - ρ - ρ') / (z - c) * deriv w z + ρ * ρ' / (z - c) ^ 2 * w z = 0 := by
  have ha := hw.analyticOnNhd hU
  have h := (hasDerivAt_euler_firstIntegral (ρ := ρ) (ρ' := ρ') (hUs z hz)
    (ha z hz).differentiableAt (ha z hz).deriv.differentiableAt).deriv
  have hev : (fun x => (x - c) ^ (-ρ') * ((x - c) * deriv w x - ρ * w x)) =ᶠ[𝓝 z]
      fun _ => K := by
    filter_upwards [hU.mem_nhds hz] with x hx
    have hx0 := slitPlane_ne_zero (hUs x hx)
    rw [hK x hx, cpow_neg, mul_comm K, ← mul_assoc, inv_mul_cancel₀ (by simp [hx0]), one_mul]
  rw [hev.deriv_eq, deriv_const] at h
  exact (mul_eq_zero.mp h.symm).resolve_left (by simp [slitPlane_ne_zero (hUs z hz)])

/-- **Solutions of Euler's equation, distinct exponents.** On a preconnected open set `U` on which
`z - c` lies in the slit plane, and for `ρ ≠ ρ'`, the solutions of Euler's equation
`w'' + (1 - ρ - ρ')/(z - c) w' + ρ ρ'/(z - c)² w = 0` on `U` are exactly the combinations
`C₁ (z - c)^ρ + C₂ (z - c)^{ρ'}` of principal powers. -/
theorem eulerEquation_iff {c ρ ρ' : ℂ} (hρ : ρ ≠ ρ') {U : Set ℂ} (hU : IsOpen U)
    (hUc : IsPreconnected U) (hUs : ∀ z ∈ U, z - c ∈ slitPlane) {w : ℂ → ℂ} :
    (DifferentiableOn ℂ w U ∧ ∀ z ∈ U, deriv (deriv w) z + (1 - ρ - ρ') / (z - c) * deriv w z +
      ρ * ρ' / (z - c) ^ 2 * w z = 0) ↔
      ∃ C₁ C₂ : ℂ, ∀ z ∈ U, w z = C₁ * (z - c) ^ ρ + C₂ * (z - c) ^ ρ' := by
  have hs (z : ℂ) : HasDerivAt (fun x => x - c) 1 z := (hasDerivAt_id z).sub_const c
  -- The combinations of the two powers solve the equation.
  have hsol (C₁ C₂ : ℂ) {w : ℂ → ℂ} (hC : ∀ z ∈ U, w z = C₁ * (z - c) ^ ρ + C₂ * (z - c) ^ ρ') :
      DifferentiableOn ℂ w U ∧ ∀ z ∈ U, deriv (deriv w) z + (1 - ρ - ρ') / (z - c) * deriv w z +
        ρ * ρ' / (z - c) ^ 2 * w z = 0 := by
    have hd (z : ℂ) (hz : z ∈ U) := (((hs z).cpow_const (c := ρ) (hUs z hz)).const_mul C₁).fun_add
      (((hs z).cpow_const (c := ρ') (hUs z hz)).const_mul C₂)
    have hw : DifferentiableOn ℂ w U := fun z hz =>
      (hd z hz).differentiableAt.differentiableWithinAt.congr hC (hC z hz)
    refine ⟨hw, euler_of_firstIntegral (K := C₂ * (ρ' - ρ)) hU hUs hw fun z hz => ?_⟩
    have hz0 := slitPlane_ne_zero (hUs z hz)
    rw [Set.EqOn.deriv hC hU hz, (hd z hz).deriv, hC z hz, cpow_sub _ _ hz0, cpow_sub _ _ hz0,
      cpow_one]
    field_simp
    ring
  refine ⟨fun ⟨hw, hw'⟩ => ?_, fun ⟨C₁, C₂, hC⟩ => hsol C₁ C₂ hC⟩
  rcases U.eq_empty_or_nonempty with rfl | ⟨z₀, hz₀⟩
  · exact ⟨0, 0, fun _ h => h.elim⟩
  -- The two powers span the solutions: their Wronskian is `(ρ' - ρ) s^{ρ + ρ' - 1}`.
  obtain ⟨h₁, h₁'⟩ := hsol 1 0 (w := fun z => (z - c) ^ ρ) fun z _ => by ring
  obtain ⟨h₂, h₂'⟩ := hsol 0 1 (w := fun z => (z - c) ^ ρ') fun z _ => by ring
  refine hU.exists_eq_mul_add_mul_of_secondOrderLinearEquation hUc dense_univ (P := 1)
    (Q := fun z => (1 - ρ - ρ') / (z - c)) (R := fun z => ρ * ρ' / (z - c) ^ 2)
    (fun _ _ => one_ne_zero) h₁ h₂ hw (fun z hz => by simpa using h₁' z hz.1)
    (fun z hz => by simpa using h₂' z hz.1) (fun z hz => by simpa using hw' z hz.1) hz₀ ?_
  have hz0 := slitPlane_ne_zero (hUs z₀ hz₀)
  rw [((hs z₀).cpow_const (c := ρ) (hUs z₀ hz₀)).deriv,
    ((hs z₀).cpow_const (c := ρ') (hUs z₀ hz₀)).deriv, cpow_sub _ _ hz0, cpow_sub _ _ hz0,
    cpow_one]
  have hp (σ : ℂ) : (z₀ - c) ^ σ ≠ 0 := by simp [hz0]
  rw [show (z₀ - c) ^ ρ * (ρ' * ((z₀ - c) ^ ρ' / (z₀ - c)) * 1) -
      ρ * ((z₀ - c) ^ ρ / (z₀ - c)) * 1 * (z₀ - c) ^ ρ' =
      (ρ' - ρ) * (z₀ - c) ^ ρ * (z₀ - c) ^ ρ' / (z₀ - c) by ring]
  exact div_ne_zero (mul_ne_zero (mul_ne_zero (sub_ne_zero.2 hρ.symm) (hp ρ)) (hp ρ')) hz0

/-- **Solutions of Euler's equation, equal exponents.** On a preconnected open set `U` on which
`z - c` lies in the slit plane, the solutions of Euler's equation with the double exponent `ρ`,
`w'' + (1 - 2ρ)/(z - c) w' + ρ²/(z - c)² w = 0`, on `U` are exactly the functions
`(z - c)^ρ (C₁ + C₂ log (z - c))`, with principal powers and logarithm. -/
theorem eulerEquation_iff_of_eq {c ρ : ℂ} {U : Set ℂ} (hU : IsOpen U) (hUc : IsPreconnected U)
    (hUs : ∀ z ∈ U, z - c ∈ slitPlane) {w : ℂ → ℂ} :
    (DifferentiableOn ℂ w U ∧ ∀ z ∈ U, deriv (deriv w) z + (1 - 2 * ρ) / (z - c) * deriv w z +
      ρ ^ 2 / (z - c) ^ 2 * w z = 0) ↔
      ∃ C₁ C₂ : ℂ, ∀ z ∈ U, w z = (z - c) ^ ρ * (C₁ + C₂ * log (z - c)) := by
  have hs (z : ℂ) : HasDerivAt (fun x => x - c) 1 z := (hasDerivAt_id z).sub_const c
  have hE (w : ℂ → ℂ) (z : ℂ) : deriv (deriv w) z + (1 - 2 * ρ) / (z - c) * deriv w z +
      ρ ^ 2 / (z - c) ^ 2 * w z = deriv (deriv w) z + (1 - ρ - ρ) / (z - c) * deriv w z +
      ρ * ρ / (z - c) ^ 2 * w z := by ring
  simp only [hE]
  -- The functions `s^ρ (C₁ + C₂ log s)` solve the equation.
  have hsol (C₁ C₂ : ℂ) {w : ℂ → ℂ} (hC : ∀ z ∈ U, w z = (z - c) ^ ρ * (C₁ + C₂ * log (z - c))) :
      DifferentiableOn ℂ w U ∧ ∀ z ∈ U, deriv (deriv w) z + (1 - ρ - ρ) / (z - c) * deriv w z +
        ρ * ρ / (z - c) ^ 2 * w z = 0 := by
    have hd (z : ℂ) (hz : z ∈ U) := ((hs z).cpow_const (c := ρ) (hUs z hz)).fun_mul
      ((((hs z).clog (hUs z hz)).const_mul C₂).const_add C₁)
    have hw : DifferentiableOn ℂ w U := fun z hz =>
      (hd z hz).differentiableAt.differentiableWithinAt.congr hC (hC z hz)
    refine ⟨hw, euler_of_firstIntegral (K := C₂) hU hUs hw fun z hz => ?_⟩
    have hz0 := slitPlane_ne_zero (hUs z hz)
    rw [Set.EqOn.deriv hC hU hz, (hd z hz).deriv, hC z hz, cpow_sub _ _ hz0, cpow_one]
    field_simp
    ring
  refine ⟨fun ⟨hw, hw'⟩ => ?_, fun ⟨C₁, C₂, hC⟩ => hsol C₁ C₂ hC⟩
  rcases U.eq_empty_or_nonempty with rfl | ⟨z₀, hz₀⟩
  · exact ⟨0, 0, fun _ h => h.elim⟩
  -- `s^ρ` and `s^ρ log s` span the solutions: their Wronskian is `s^{2ρ - 1}`.
  obtain ⟨h₁, h₁'⟩ := hsol 1 0 (w := fun z => (z - c) ^ ρ) fun z _ => by ring
  obtain ⟨h₂, h₂'⟩ := hsol 0 1 (w := fun z => (z - c) ^ ρ * log (z - c)) fun z _ => by ring
  obtain ⟨A, B, hAB⟩ := hU.exists_eq_mul_add_mul_of_secondOrderLinearEquation hUc dense_univ
    (P := 1) (Q := fun z => (1 - ρ - ρ) / (z - c)) (R := fun z => ρ * ρ / (z - c) ^ 2)
    (fun _ _ => one_ne_zero) h₁ h₂ hw (fun z hz => by simpa using h₁' z hz.1)
    (fun z hz => by simpa using h₂' z hz.1) (fun z hz => by simpa using hw' z hz.1) hz₀ (by
      have hz0 := slitPlane_ne_zero (hUs z₀ hz₀)
      have hpow := (hs z₀).cpow_const (c := ρ) (hUs z₀ hz₀)
      rw [hpow.deriv, (hpow.fun_mul ((hs z₀).clog (hUs z₀ hz₀))).deriv, cpow_sub _ _ hz0,
        cpow_one]
      have hp : (z₀ - c) ^ ρ ≠ 0 := by simp [hz0]
      rw [show (z₀ - c) ^ ρ * (ρ * ((z₀ - c) ^ ρ / (z₀ - c)) * 1 * log (z₀ - c) +
          (z₀ - c) ^ ρ * (1 / (z₀ - c))) - ρ * ((z₀ - c) ^ ρ / (z₀ - c)) * 1 *
          ((z₀ - c) ^ ρ * log (z₀ - c)) = (z₀ - c) ^ ρ * (z₀ - c) ^ ρ / (z₀ - c) by ring]
      exact div_ne_zero (mul_ne_zero hp hp) hz0)
  exact ⟨A, B, fun z hz => by rw [hAB z hz]; ring⟩

end TauCeti
