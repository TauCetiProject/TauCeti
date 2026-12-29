/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.RiemannTheta.Basic
import TauCeti.Analysis.SpecialFunctions.RiemannTheta.Analytic
import TauCeti.Analysis.SpecialFunctions.RiemannTheta.Parity
import TauCeti.Analysis.SpecialFunctions.RiemannTheta.Product

/-!
# Theta functions of order `N`

For `N : ℕ` and `Ω : Matrix ι ι ℂ`, the **theta functions of order `N`** are the entire functions
`f : ℂ^g → ℂ` with

  `f(z + m) = f(z)` and `f(z + Ωm) = exp(−πiN m·Ωm − 2πiN m·z) f(z)` for all `m ∈ ℤ^g`;

they form a complex vector space (`TauCeti.thetaFunctionsOfOrder N Ω`, Mumford's `R_N^Ω`). The
product of theta functions of orders `N₁` and `N₂` has order `N₁ + N₂`
(`TauCeti.mul_mem_thetaFunctionsOfOrder`).

For an integer vector `a`, the function `θ[a/N, 0](Nz|NΩ)` (`TauCeti.riemannThetaOfOrder N a z Ω`)
depends on `a` only modulo `N` (`TauCeti.riemannThetaOfOrder_add_nsmul`); for `N = 1` it is the
Riemann theta function `θ(z|Ω)` (`TauCeti.riemannThetaOfOrder_one`). When `Ω` is symmetric and the
quadratic form of `Im Ω` is positive on nonzero real vectors, in particular on the Siegel upper half
space, it is a theta function of order `N`
(`TauCeti.riemannThetaOfOrder_mem_thetaFunctionsOfOrder`). For `N = 0` the totalized definition
gives the constant `θ[0, 0](0|0)` (`TauCeti.riemannThetaOfOrder_zero`).

By the addition formula `TauCeti.riemannTheta_add_mul_riemannTheta_sub`,

  `θ(z + w|Ω) θ(z − w|Ω) = ∑_{a∈{0,1}^g} θ[a/2, 0](2z|2Ω) θ[a/2, 0](2w|2Ω)`,

the function `z ↦ θ(z + w|Ω)θ(z − w|Ω)` is a combination of the `θ[a/2, 0](2z|2Ω)` and hence a
theta function of order two for symmetric `Ω` with positive quadratic form of `Im Ω`
(`TauCeti.riemannTheta_add_mul_riemannTheta_sub_mem_thetaFunctionsOfOrder`).

## Main definitions

* `TauCeti.thetaFunctionsOfOrder N Ω`: the space of theta functions of order `N`.
* `TauCeti.riemannThetaOfOrder N a z Ω`: the function `θ[a/N, 0](Nz|NΩ)`, with
  `TauCeti.riemannThetaOfOrder_def`.

## Main results

* `TauCeti.mem_thetaFunctionsOfOrder_iff`: the defining conditions.
* `TauCeti.mul_mem_thetaFunctionsOfOrder`: orders add under products.
* `TauCeti.riemannThetaOfOrder_zero`, `TauCeti.riemannThetaOfOrder_one`,
  `TauCeti.riemannThetaOfOrder_add_nsmul`: evaluations and periodicity in the label.
* `TauCeti.riemannThetaOfOrder_add_intVec`, `TauCeti.riemannThetaOfOrder_add_mulVec_intVec`,
  `TauCeti.differentiable_riemannThetaOfOrder`,
  `TauCeti.riemannThetaOfOrder_mem_thetaFunctionsOfOrder`: `θ[a/N, 0](Nz|NΩ)` has order `N`.
* `TauCeti.riemannTheta_add_mul_riemannTheta_sub_mem_thetaFunctionsOfOrder`:
  `z ↦ θ(z + w|Ω)θ(z − w|Ω)` has order two.

The definitions and the order-`N` statements are adapted from
`DLMF/RiemannTheta/Basic/Sections.lean` and `DLMF/RiemannTheta/Basic/HigherOrder.lean` of
B. Braams, `lean-DLMF` (<https://github.com/bjbraams/lean-DLMF>, Apache-2.0).
The order-two product theorem corresponds to `riemannTheta_add_mul_sub_mem_thetaSectionSpace`
in `DLMF/RiemannTheta/HigherOrderAddition.lean` of the same project.

## References

* D. Mumford, *Tata Lectures on Theta I*, Birkhäuser, 1983, Ch. II, Def. 1.2, p. 122, and
  Prop. 1.3, p. 124.
* J.-I. Igusa, *Theta Functions*, Springer, 1972, Ch. II, Thm. 4, p. 72, and Ch. IV §1.
* E. Freitag, *Complex Analysis II*, Ch. VI, Thm. 8.6, p. 390.
-/

public section

open Complex Matrix
open scoped Real

namespace TauCeti

variable {ι : Type*} [Fintype ι]

/-! ### The space of theta functions of order `N` -/

/-- The space of **theta functions of order `N`** for the period matrix `Ω`: the entire functions
`f : ℂ^g → ℂ` with `f(z + m) = f(z)` and `f(z + Ωm) = exp(−πiN m·Ωm − 2πiN m·z) f(z)` for all
`m ∈ ℤ^g`. No condition on `Ω` is imposed. -/
noncomputable def thetaFunctionsOfOrder (N : ℕ) (Ω : Matrix ι ι ℂ) :
    Submodule ℂ ((ι → ℂ) → ℂ) where
  carrier := {f | Differentiable ℂ f ∧ (∀ z (m : ι → ℤ), f (z + intVec m) = f z) ∧
    ∀ z (m : ι → ℤ), f (z + Ω *ᵥ intVec m) =
      cexp (-(π * I * N * (intVec m ⬝ᵥ (Ω *ᵥ intVec m))) - 2 * π * I * N * (intVec m ⬝ᵥ z)) *
        f z}
  zero_mem' := ⟨differentiable_const 0, fun _ _ ↦ rfl, fun _ _ ↦ (mul_zero _).symm⟩
  add_mem' {f g} hf hg := ⟨hf.1.add hg.1, fun z m ↦ by simp only [Pi.add_apply, hf.2.1, hg.2.1],
    fun z m ↦ by simp only [Pi.add_apply, hf.2.2, hg.2.2, mul_add]⟩
  smul_mem' c f hf := ⟨hf.1.const_smul c, fun z m ↦ by simp only [Pi.smul_apply, hf.2.1],
    fun z m ↦ by simp only [Pi.smul_apply, hf.2.2, smul_eq_mul, mul_left_comm]⟩

/-- Membership in the space of theta functions of order `N`: `f` is entire, `f(z + m) = f(z)` and
`f(z + Ωm) = exp(−πiN m·Ωm − 2πiN m·z) f(z)` for all `m ∈ ℤ^g`. -/
theorem mem_thetaFunctionsOfOrder_iff {N : ℕ} {Ω : Matrix ι ι ℂ} {f : (ι → ℂ) → ℂ} :
    f ∈ thetaFunctionsOfOrder N Ω ↔ Differentiable ℂ f ∧
      (∀ z (m : ι → ℤ), f (z + intVec m) = f z) ∧
      ∀ z (m : ι → ℤ), f (z + Ω *ᵥ intVec m) =
        cexp (-(π * I * N * (intVec m ⬝ᵥ (Ω *ᵥ intVec m))) -
          2 * π * I * N * (intVec m ⬝ᵥ z)) * f z :=
  Iff.rfl

/-- **Products add orders**: the product of theta functions of orders `N₁` and `N₂` is a theta
function of order `N₁ + N₂`. -/
theorem mul_mem_thetaFunctionsOfOrder {N₁ N₂ : ℕ} {Ω : Matrix ι ι ℂ} {f g : (ι → ℂ) → ℂ}
    (hf : f ∈ thetaFunctionsOfOrder N₁ Ω) (hg : g ∈ thetaFunctionsOfOrder N₂ Ω) :
    f * g ∈ thetaFunctionsOfOrder (N₁ + N₂) Ω := by
  rw [mem_thetaFunctionsOfOrder_iff] at hf hg ⊢
  refine ⟨hf.1.mul hg.1, fun z m ↦ by simp only [Pi.mul_apply, hf.2.1, hg.2.1], fun z m ↦ ?_⟩
  rw [Pi.mul_apply, Pi.mul_apply, hf.2.2, hg.2.2, mul_mul_mul_comm, ← exp_add]
  congr 2
  push_cast
  ring

/-! ### The functions `θ[a/N, 0](Nz|NΩ)` -/

/-- The theta function of order `N` with integer label `a`, `θ[a/N, 0](Nz|NΩ)`. For `N = 0` the
totalized definition gives the constant `θ[0, 0](0|0)`. -/
noncomputable def riemannThetaOfOrder (N : ℕ) (a : ι → ℤ) (z : ι → ℂ) (Ω : Matrix ι ι ℂ) : ℂ :=
  riemannThetaChar (fun i ↦ (a i : ℝ) / N) 0 ((N : ℂ) • z) ((N : ℂ) • Ω)

/-- The defining formula `θ[a/N, 0](Nz|NΩ)`. -/
theorem riemannThetaOfOrder_def (N : ℕ) (a : ι → ℤ) (z : ι → ℂ) (Ω : Matrix ι ι ℂ) :
    riemannThetaOfOrder N a z Ω =
      riemannThetaChar (fun i ↦ (a i : ℝ) / N) 0 ((N : ℂ) • z) ((N : ℂ) • Ω) := (rfl)

/-- At order zero, `θ[a/N, 0](Nz|NΩ)` is the constant `θ[0, 0](0|0)`. -/
@[simp]
theorem riemannThetaOfOrder_zero (a : ι → ℤ) (z : ι → ℂ) (Ω : Matrix ι ι ℂ) :
    riemannThetaOfOrder 0 a z Ω = riemannThetaChar (ι := ι) 0 0 0 0 := by
  simp only [riemannThetaOfOrder_def, Nat.cast_zero, div_zero, zero_smul, ← Pi.zero_def]

/-- At order one, `θ[a, 0](z|Ω) = θ(z|Ω)` for every integer vector `a`. -/
@[simp]
theorem riemannThetaOfOrder_one (a : ι → ℤ) (z : ι → ℂ) (Ω : Matrix ι ι ℂ) :
    riemannThetaOfOrder 1 a z Ω = riemannTheta z Ω := by
  have h := riemannThetaChar_add_int 0 0 a 0 z Ω
  simp only [Pi.zero_apply, zero_add, Int.cast_zero, add_zero, ofReal_zero, ← Pi.zero_def,
    zero_dotProduct, mul_zero, exp_zero, one_mul] at h
  rw [riemannThetaOfOrder_def, riemannTheta_def, ← h]
  simp

/-- The label of `θ[a/N, 0](Nz|NΩ)` matters only modulo `N`. -/
@[simp↓]
theorem riemannThetaOfOrder_add_nsmul (N : ℕ) (a k : ι → ℤ) (z : ι → ℂ) (Ω : Matrix ι ι ℂ) :
    riemannThetaOfOrder N (a + N • k) z Ω = riemannThetaOfOrder N a z Ω := by
  rcases eq_or_ne N 0 with rfl | hN
  · simp
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN
  have ha : (fun i ↦ ((a + N • k) i : ℝ) / N) = fun i ↦ (a i : ℝ) / N + k i := by
    funext i
    simp only [Pi.add_apply, nsmul_eq_mul, Pi.mul_apply, Pi.natCast_apply]
    push_cast
    field_simp
  have h := riemannThetaChar_add_int (fun i ↦ (a i : ℝ) / N) 0 k 0 ((N : ℂ) • z) ((N : ℂ) • Ω)
  simp only [Pi.zero_apply, Int.cast_zero, add_zero, ← Pi.zero_def, intVec_zero, dotProduct_zero,
    mul_zero, exp_zero, one_mul] at h
  rw [riemannThetaOfOrder_def, riemannThetaOfOrder_def, ha, ← h]

/-- Integer translations are periods of `θ[a/N, 0](Nz|NΩ)`, for every matrix `Ω`. -/
@[simp]
theorem riemannThetaOfOrder_add_intVec (N : ℕ) (a m : ι → ℤ) (z : ι → ℂ) (Ω : Matrix ι ι ℂ) :
    riemannThetaOfOrder N a (z + intVec m) Ω = riemannThetaOfOrder N a z Ω := by
  rcases eq_or_ne N 0 with rfl | hN
  · simp
  have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN
  have harg : (N : ℂ) • (z + intVec m) =
      (N : ℂ) • z + intVec (N • m) + ((N : ℂ) • Ω) *ᵥ intVec 0 := by
    funext i
    simp [mul_add]
  have hphase : (fun i ↦ (((a i : ℝ) / N : ℝ) : ℂ)) ⬝ᵥ intVec (N • m) = ((a ⬝ᵥ m : ℤ) : ℂ) := by
    simp only [dotProduct, intVec_apply, nsmul_eq_mul, Pi.mul_apply, Pi.natCast_apply,
      Int.cast_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    push_cast
    field_simp
  rw [riemannThetaOfOrder_def, riemannThetaOfOrder_def, harg,
    riemannThetaChar_add_lattice _ _ _ _ _ (by simp), hphase]
  simp only [intVec_zero, mulVec_zero, zero_dotProduct, mul_zero, sub_zero]
  rw [mul_comm (2 * (π : ℂ) * I), exp_int_mul_two_pi_mul_I, one_mul]

/-- **Quasi-periodicity** of `θ[a/N, 0](Nz|NΩ)`: for `m ∈ ℤ^g` with `Ωᵀm = Ωm` (for instance any
`m` when `Ω` is symmetric),
`θ[a/N, 0](N(z + Ωm)|NΩ) = exp(−πiN m·Ωm − 2πiN m·z) θ[a/N, 0](Nz|NΩ)`. -/
theorem riemannThetaOfOrder_add_mulVec_intVec (N : ℕ) (a m : ι → ℤ) (z : ι → ℂ)
    {Ω : Matrix ι ι ℂ} (hshift : Ωᵀ *ᵥ intVec m = Ω *ᵥ intVec m) :
    riemannThetaOfOrder N a (z + Ω *ᵥ intVec m) Ω =
      cexp (-(π * I * N * (intVec m ⬝ᵥ (Ω *ᵥ intVec m))) - 2 * π * I * N * (intVec m ⬝ᵥ z)) *
        riemannThetaOfOrder N a z Ω := by
  have harg : (N : ℂ) • (z + Ω *ᵥ intVec m) =
      (N : ℂ) • z + intVec 0 + ((N : ℂ) • Ω) *ᵥ intVec m := by
    rw [intVec_zero, add_zero, smul_add, smul_mulVec]
  rw [riemannThetaOfOrder_def, riemannThetaOfOrder_def, harg,
    riemannThetaChar_add_lattice _ _ _ _ _ (by rw [transpose_smul, smul_mulVec, hshift,
      smul_mulVec])]
  congr 2
  simp only [intVec_zero, dotProduct_zero, mul_zero, zero_sub, Pi.zero_apply, ofReal_zero,
    ← Pi.zero_def, add_zero, smul_mulVec, dotProduct_smul, smul_eq_mul]
  ring

/-- `θ[a/N, 0](Nz|NΩ)` is entire in `z` when the quadratic form of `Im Ω` is positive on nonzero
real vectors. -/
theorem differentiable_riemannThetaOfOrder (N : ℕ) (a : ι → ℤ) {Ω : Matrix ι ι ℂ}
    (hΩ : ∀ x : ι → ℝ, x ≠ 0 → 0 < x ⬝ᵥ (Ω.map Complex.im *ᵥ x)) :
    Differentiable ℂ fun z ↦ riemannThetaOfOrder N a z Ω := by
  rcases eq_or_ne N 0 with rfl | hN
  · simp
  have hpos (x : ι → ℝ) (hx : x ≠ 0) : 0 < x ⬝ᵥ (((N : ℂ) • Ω).map Complex.im *ᵥ x) := by
    simpa only [ofReal_natCast] using
      dotProduct_smul_map_im_mulVec_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero hN)) (hΩ x hx)
  exact (differentiable_riemannThetaChar _ 0 hpos).comp (by fun_prop)

/-- For symmetric `Ω` such that the quadratic form of `Im Ω` is positive on nonzero real vectors,
in particular on the Siegel upper half space, `z ↦ θ[a/N, 0](Nz|NΩ)` is a theta function of
order `N`. -/
theorem riemannThetaOfOrder_mem_thetaFunctionsOfOrder (N : ℕ) (a : ι → ℤ) {Ω : Matrix ι ι ℂ}
    (hΩ : Ωᵀ = Ω) (hpos : ∀ x : ι → ℝ, x ≠ 0 → 0 < x ⬝ᵥ (Ω.map Complex.im *ᵥ x)) :
    (fun z ↦ riemannThetaOfOrder N a z Ω) ∈ thetaFunctionsOfOrder N Ω :=
  mem_thetaFunctionsOfOrder_iff.2 ⟨differentiable_riemannThetaOfOrder N a hpos,
    fun z m ↦ riemannThetaOfOrder_add_intVec N a m z Ω,
    fun z m ↦ riemannThetaOfOrder_add_mulVec_intVec N a m z (by rw [hΩ])⟩

/-! ### Products of order two -/

/-- For symmetric `Ω` such that the quadratic form of `Im Ω` is positive on nonzero real vectors,
`z ↦ θ(z + w|Ω) θ(z − w|Ω)` is a theta function of order two, for every `w ∈ ℂ^g`. -/
theorem riemannTheta_add_mul_riemannTheta_sub_mem_thetaFunctionsOfOrder (w : ι → ℂ)
    {Ω : Matrix ι ι ℂ} (hΩ : Ωᵀ = Ω)
    (hpos : ∀ x : ι → ℝ, x ≠ 0 → 0 < x ⬝ᵥ (Ω.map Complex.im *ᵥ x)) :
    (fun z ↦ riemannTheta (z + w) Ω * riemannTheta (z - w) Ω) ∈ thetaFunctionsOfOrder 2 Ω := by
  classical
  have heq : (fun z ↦ riemannTheta (z + w) Ω * riemannTheta (z - w) Ω) =
      ∑ a : ι → Fin 2, riemannThetaOfOrder 2 (fun i ↦ (a i : ℕ)) w Ω •
        fun z ↦ riemannThetaOfOrder 2 (fun i ↦ (a i : ℕ)) z Ω := by
    funext z
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, riemannThetaOfOrder_def,
      riemannTheta_add_mul_riemannTheta_sub z w hpos, Int.cast_natCast, Nat.cast_ofNat, mul_comm]
  rw [heq]
  exact Submodule.sum_mem _ fun a _ ↦ Submodule.smul_mem _ _
    (riemannThetaOfOrder_mem_thetaFunctionsOfOrder 2 _ hΩ hpos)

end TauCeti
