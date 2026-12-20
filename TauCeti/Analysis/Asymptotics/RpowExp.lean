/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Asymptotics.Lemmas
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Products of functions of power-exponential size

The weights `x ^ e exp a`, with `x > 0`, multiply by adding the exponents `e` and the rates `a`.
Hence so do bounds by such weights (`Asymptotics.IsBigO.listProd_rpow_mul_exp`), and exact sizes:
`TauCeti.HasRpowExpSize f e c` says that `‖f τ‖ / (τ ^ e exp (c τ))` tends to a positive limit as
`τ → +∞`. These rules combine the estimates of single factors, such as Stirling's formula for Gamma
functions, into estimates of products and quotients.

## Main definitions

* `TauCeti.HasRpowExpSize`: exact power-exponential size at `+∞`.

## Main results

* `Real.rpow_mul_exp_mul_rpow_mul_exp`, `Real.inv_rpow_mul_exp`, `Real.prod_map_rpow_mul_exp`,
  `Real.prod_map_rpow_mul_exp_le`: products, inverses and list products of the weights
  `x ^ e exp a`.
* `Asymptotics.IsBigO.listProd_rpow_mul_exp`: a product over a list of functions bounded by weights
  is bounded by the weight with the sums of the exponents and of the rates.
* `TauCeti.HasRpowExpSize.mul`, `TauCeti.HasRpowExpSize.inv`, `TauCeti.HasRpowExpSize.listProd`: the
  same rules for exact sizes.
-/

public section

open Filter
open scoped Topology

/-! ### The weights -/

namespace Real

/-- The weights `x ^ e exp a` multiply by adding the exponents and the rates. -/
theorem rpow_mul_exp_mul_rpow_mul_exp {x : ℝ} (hx : 0 < x) (e e' a b : ℝ) :
    x ^ e * exp a * (x ^ e' * exp b) = x ^ (e + e') * exp (a + b) := by
  rw [rpow_add hx, exp_add, mul_mul_mul_comm]

/-- The inverse of the weight `x ^ e exp a` is the weight with the opposite exponent and rate. -/
theorem inv_rpow_mul_exp {x : ℝ} (hx : 0 ≤ x) (e a : ℝ) :
    (x ^ e * exp a)⁻¹ = x ^ (-e) * exp (-a) := by
  rw [rpow_neg hx, exp_neg, mul_inv]

/-- A product of weights `x ^ e exp a` over a list is the weight with the sums of the exponents and
of the rates. -/
theorem prod_map_rpow_mul_exp {ι : Type*} {x : ℝ} (hx : 0 < x) (L : List ι) (e a : ι → ℝ) :
    (L.map fun i ↦ x ^ e i * exp (a i)).prod = x ^ (L.map e).sum * exp (L.map a).sum := by
  induction L with
  | nil => simp
  | cons i L ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons, ih, rpow_mul_exp_mul_rpow_mul_exp hx]

/-- At `x ≥ 0` a product of weights `x ^ e exp a` over a list is at most the weight with the sums of
the exponents and of the rates. At `x = 0` the product vanishes if some exponent is not `0`, while
the exponents may add up to `0`. -/
theorem prod_map_rpow_mul_exp_le {ι : Type*} {x : ℝ} (hx : 0 ≤ x) (L : List ι) (e a : ι → ℝ) :
    (L.map fun i ↦ x ^ e i * exp (a i)).prod ≤ x ^ (L.map e).sum * exp (L.map a).sum := by
  induction L with
  | nil => simp
  | cons i L ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    calc _ ≤ x ^ e i * exp (a i) * (x ^ (L.map e).sum * exp (L.map a).sum) := by gcongr
      _ = x ^ e i * x ^ (L.map e).sum * exp (a i + (L.map a).sum) := by
        rw [exp_add, mul_mul_mul_comm]
      _ ≤ _ := by
        gcongr
        exact le_rpow_add hx _ _

end Real

/-! ### Bounds by weights -/

/-- If every `f i` is bounded by the weight `x ^ e i exp (a i)`, where `x ≥ 0`, then the product of
the `f i` over a list is bounded by the weight with the sums of the exponents and of the rates. All
of `x`, `e i` and `a i` may depend on the variable. -/
theorem Asymptotics.IsBigO.listProd_rpow_mul_exp {α ι R : Type*} [SeminormedRing R] {l : Filter α}
    {L : List ι} {f : ι → α → R} {x : α → ℝ} {e a : ι → α → ℝ} (hx : ∀ᶠ t in l, 0 ≤ x t)
    (h : ∀ i ∈ L, f i =O[l] fun t ↦ x t ^ e i t * Real.exp (a i t)) :
    (fun t ↦ (L.map (f · t)).prod) =O[l]
      fun t ↦ x t ^ (L.map (e · t)).sum * Real.exp (L.map (a · t)).sum := by
  refine (IsBigO.listProd h).trans (.of_bound' (hx.mono fun t ht ↦ ?_))
  have h0 : 0 ≤ (L.map fun i ↦ x t ^ e i t * Real.exp (a i t)).prod :=
    List.prod_nonneg (List.forall_mem_map.2 fun i _ ↦ by positivity)
  have hle := Real.prod_map_rpow_mul_exp_le ht L (e · t) (a · t)
  rwa [Real.norm_of_nonneg h0, Real.norm_of_nonneg (h0.trans hle)]

namespace TauCeti

/-! ### Functions of exact power-exponential size -/

/-- The function `f` has the size `τ ^ e exp (c τ)` as `τ → +∞`, up to a positive constant:
the quotient of `‖f τ‖` by this weight tends to a positive limit. -/
def HasRpowExpSize {E : Type*} [Norm E] (f : ℝ → E) (e c : ℝ) : Prop :=
  ∃ C > 0, Tendsto (fun τ : ℝ ↦ ‖f τ‖ / (τ ^ e * Real.exp (c * τ))) atTop (𝓝 C)

/-- The defining condition of `TauCeti.HasRpowExpSize`. -/
theorem hasRpowExpSize_iff {E : Type*} [Norm E] {f : ℝ → E} {e c : ℝ} :
    HasRpowExpSize f e c ↔
      ∃ C > 0, Tendsto (fun τ : ℝ ↦ ‖f τ‖ / (τ ^ e * Real.exp (c * τ))) atTop (𝓝 C) :=
  Iff.rfl

namespace HasRpowExpSize

/-- Power-exponential sizes multiply: the exponents and the rates add up. -/
theorem mul {R : Type*} [Norm R] [Mul R] [NormMulClass R] {f g : ℝ → R} {e e' c c' : ℝ}
    (hf : HasRpowExpSize f e c) (hg : HasRpowExpSize g e' c') :
    HasRpowExpSize (fun τ ↦ f τ * g τ) (e + e') (c + c') := by
  obtain ⟨C, hC, hf⟩ := hf
  obtain ⟨D, hD, hg⟩ := hg
  refine ⟨C * D, mul_pos hC hD, (hf.mul hg).congr' ?_⟩
  filter_upwards [eventually_gt_atTop 0] with τ hτ
  rw [norm_mul, div_mul_div_comm, Real.rpow_mul_exp_mul_rpow_mul_exp hτ, ← add_mul]

/-- The inverse of a function of exact power-exponential size has the opposite exponent and rate. -/
theorem inv {𝕜 : Type*} [NormedDivisionRing 𝕜] {f : ℝ → 𝕜} {e c : ℝ}
    (hf : HasRpowExpSize f e c) : HasRpowExpSize (fun τ ↦ (f τ)⁻¹) (-e) (-c) := by
  obtain ⟨C, hC, hf⟩ := hf
  refine ⟨C⁻¹, inv_pos.2 hC, (hf.inv₀ hC.ne').congr' ?_⟩
  filter_upwards [eventually_gt_atTop 0] with τ hτ
  rw [norm_inv, neg_mul, ← Real.inv_rpow_mul_exp hτ.le, inv_div, inv_div_inv]

/-- The product over a list of functions of exact power-exponential size has the sums of the
exponents and of the rates. -/
theorem listProd {ι R : Type*} [Monoid R] [Norm R] [NormMulClass R] [NormOneClass R] {L : List ι}
    {f : ι → ℝ → R} {e c : ι → ℝ} (h : ∀ x ∈ L, HasRpowExpSize (f x) (e x) (c x)) :
    HasRpowExpSize (fun τ ↦ (L.map (f · τ)).prod) (L.map e).sum (L.map c).sum := by
  induction L with
  | nil => exact ⟨1, one_pos, by simp⟩
  | cons x L ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    exact (h x List.mem_cons_self).mul (ih fun y hy ↦ h y (List.mem_cons_of_mem x hy))

end HasRpowExpSize

end TauCeti
