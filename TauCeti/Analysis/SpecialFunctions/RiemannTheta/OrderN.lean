/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TauCeti.Analysis.SpecialFunctions.RiemannTheta.Basic
import TauCeti.Analysis.SpecialFunctions.RiemannTheta.Analytic
import TauCeti.Analysis.SpecialFunctions.RiemannTheta.Parity
import TauCeti.Analysis.SpecialFunctions.RiemannTheta.Product
import TauCeti.Analysis.Fourier.Torus.Holomorphic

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

**The basis theorem.** For `N ≥ 1`, symmetric `Ω` and positive quadratic form of `Im Ω`, every
theta function of order `N` is a combination, with unique coefficients, of the `N^g` functions
`θ[a/N, 0](Nz|NΩ)`, `a ∈ {0, …, N − 1}^g` (`TauCeti.existsUnique_eq_sum_riemannThetaOfOrder`), so
the space of theta functions of order `N` has dimension `N^g`
(`TauCeti.finrank_thetaFunctionsOfOrder`). Its ingredients are statements about the Fourier
coefficients `c(m) = ∫ exp(−2πi m·x) f(x) dx` over the unit cube `[0, 1]^g ⊆ ℝ^g`. For a theta
function `f` of order `N` and any `Ω` they satisfy `c(m + Nm′) = exp(πiN m′·Ωm′ + 2πi m·Ωm′) c(m)`
(`TauCeti.setIntegral_cexp_mul_add_nsmul_of_mem_thetaFunctionsOfOrder`), so that for `N ≥ 1` the
`N^g` coefficients at `a ∈ {0, …, N − 1}^g` determine `f`
(`TauCeti.eq_zero_of_mem_thetaFunctionsOfOrder_of_forall_setIntegral_eq_zero`). The coefficient of
`θ[a/N, 0](Nz|NΩ)` at `m` is `exp(πi m·Ωm/N)` for `m ≡ a (mod N)` and `0` otherwise
(`TauCeti.setIntegral_cexp_mul_riemannThetaOfOrder`).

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
* `TauCeti.setIntegral_cexp_mul_add_nsmul_of_mem_thetaFunctionsOfOrder`,
  `TauCeti.eq_zero_of_mem_thetaFunctionsOfOrder_of_forall_setIntegral_eq_zero`: the recurrence of
  the Fourier coefficients of a theta function of order `N`, and its consequence that `N^g`
  coefficients determine the function.
* `TauCeti.setIntegral_cexp_mul_riemannThetaOfOrder`: the Fourier coefficients of
  `θ[a/N, 0](Nz|NΩ)`.
* `TauCeti.linearIndependent_riemannThetaOfOrder`, `TauCeti.span_range_riemannThetaOfOrder`,
  `TauCeti.existsUnique_eq_sum_riemannThetaOfOrder`, `TauCeti.finrank_thetaFunctionsOfOrder`:
  the basis theorem.

## Implementation notes

The recurrence of the Fourier coefficients comes from computing `c(m)` on the unit cube translated
by `Ωm′`, which does not change it because `f` is entire and periodic
(`TauCeti.UnitAddTorus.setIntegral_unitCube_cexp_mul_comp_add_eq_of_differentiable`), and applying
the second automorphy law there. The coefficients of `θ[a/N, 0](Nz|NΩ)` are computed by integrating
its series term by term.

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


/-! ### Fourier coefficients and the basis theorem -/

section Basis

open MeasureTheory Set

/-- **The Fourier coefficients of a theta function of order `N`** satisfy the recurrence
`c(m + Nm′) = exp(πiN m′·Ωm′ + 2πi m·Ωm′) c(m)`, where
`c(m) = ∫ exp(−2πi m·x) f(x) dx` over the unit cube `[0, 1]^g ⊆ ℝ^g`. No condition on `Ω` is
needed. -/
theorem setIntegral_cexp_mul_add_nsmul_of_mem_thetaFunctionsOfOrder {N : ℕ} {Ω : Matrix ι ι ℂ}
    {f : (ι → ℂ) → ℂ} (hf : f ∈ thetaFunctionsOfOrder N Ω) (m m' : ι → ℤ) :
    ∫ x in univ.pi (fun _ ↦ Icc (0 : ℝ) 1),
        cexp (-(2 * π * I * ∑ i, ((m + N • m') i : ℂ) * x i)) * f (fun i ↦ (x i : ℂ)) =
      cexp (π * I * N * (intVec m' ⬝ᵥ (Ω *ᵥ intVec m')) +
          2 * π * I * (intVec m ⬝ᵥ (Ω *ᵥ intVec m'))) *
        ∫ x in univ.pi (fun _ ↦ Icc (0 : ℝ) 1),
          cexp (-(2 * π * I * ∑ i, (m i : ℂ) * x i)) * f (fun i ↦ (x i : ℂ)) := by
  obtain ⟨hdiff, hper, hquasi⟩ := mem_thetaFunctionsOfOrder_iff.1 hf
  have hper' (z : ι → ℂ) (n : ι → ℤ) : f (z + fun i ↦ (n i : ℂ)) = f z := by
    rw [show (fun i ↦ (n i : ℂ)) = intVec n from funext fun i ↦ (intVec_apply n i).symm, hper]
  set X : ℂ := π * I * N * (intVec m' ⬝ᵥ (Ω *ᵥ intVec m')) +
    2 * π * I * (intVec m ⬝ᵥ (Ω *ᵥ intVec m'))
  -- Compute the coefficient at `m` on the unit cube translated by `Ωm′`.
  have htrans (x : ι → ℝ) :
      cexp (-(2 * π * I * ∑ i, (m i : ℂ) * (x i + (Ω *ᵥ intVec m') i))) *
        f ((fun i ↦ (x i : ℂ)) + Ω *ᵥ intVec m') =
      cexp (-X) * (cexp (-(2 * π * I * ∑ i, ((m + N • m') i : ℂ) * x i)) *
        f (fun i ↦ (x i : ℂ))) := by
    simp only [hquasi, ← mul_assoc, ← exp_add]
    congr 2
    simp only [X, dotProduct, intVec_apply, Pi.add_apply, nsmul_eq_mul, Pi.mul_apply,
      Pi.natCast_apply, Int.cast_add, Int.cast_mul, Int.cast_natCast, mul_add, add_mul,
      Finset.sum_add_distrib, Finset.mul_sum]
    ring_nf
  have key := UnitAddTorus.setIntegral_unitCube_cexp_mul_comp_add_eq_of_differentiable hdiff hper'
    m (Ω *ᵥ intVec m')
  simp only [htrans, integral_const_mul] at key
  rw [← key, ← mul_assoc, ← exp_add, add_neg_cancel, exp_zero, one_mul]

/-- **An order-`N` theta function is determined by `N^g` Fourier coefficients**: for `N ≥ 1`, a
theta function of order `N` whose Fourier coefficients `∫ exp(−2πi a·x) f(x) dx` over the unit
cube vanish for the `N^g` labels `a ∈ {0, …, N − 1}^g` is zero. -/
theorem eq_zero_of_mem_thetaFunctionsOfOrder_of_forall_setIntegral_eq_zero {N : ℕ} (hN : 0 < N)
    {Ω : Matrix ι ι ℂ} {f : (ι → ℂ) → ℂ} (hf : f ∈ thetaFunctionsOfOrder N Ω)
    (h : ∀ a : ι → Fin N, ∫ x in univ.pi (fun _ ↦ Icc (0 : ℝ) 1),
      cexp (-(2 * π * I * ∑ i, ((a i : ℕ) : ℂ) * x i)) * f (fun i ↦ (x i : ℂ)) = 0) :
    f = 0 := by
  obtain ⟨hdiff, hper, -⟩ := mem_thetaFunctionsOfOrder_iff.1 hf
  have hper' (z : ι → ℂ) (n : ι → ℤ) : f (z + fun i ↦ (n i : ℂ)) = f z := by
    rw [show (fun i ↦ (n i : ℂ)) = intVec n from funext fun i ↦ (intVec_apply n i).symm, hper]
  refine UnitAddTorus.eq_zero_of_differentiable_of_forall_setIntegral_eq_zero hdiff hper'
    fun n ↦ ?_
  -- Write `n = a + N m′` with `a ∈ {0, …, N − 1}^g`.
  have hN' : (0 : ℤ) < N := Int.natCast_pos.2 hN
  set a : ι → Fin N := fun i ↦ ⟨(n i % N).toNat, by
    have := Int.emod_lt_of_pos (n i) hN'
    have := Int.emod_nonneg (n i) hN'.ne'
    omega⟩
  have ha (i : ι) : ((a i : ℕ) : ℤ) = n i % N :=
    Int.toNat_of_nonneg (Int.emod_nonneg (n i) hN'.ne')
  have hn : n = (fun i ↦ ((a i : ℕ) : ℤ)) + N • fun i ↦ n i / N := by
    funext i
    simp only [Pi.add_apply, nsmul_eq_mul, Pi.mul_apply, Pi.natCast_apply, ha]
    exact (Int.emod_add_mul_ediv (n i) N).symm
  rw [hn, setIntegral_cexp_mul_add_nsmul_of_mem_thetaFunctionsOfOrder hf]
  simp only [Int.cast_natCast, h a, mul_zero]

/-- The terms of the series of `θ[a/N, 0](Nz|NΩ)`: with `k = a + Nn`, the `n`-th term is
`exp(πi k·Ωk/N + 2πi k·z)`. -/
private theorem riemannThetaCharTerm_div_smul {N : ℕ} (hN : N ≠ 0) (a n : ι → ℤ) (z : ι → ℂ)
    (Ω : Matrix ι ι ℂ) :
    riemannThetaCharTerm (fun i ↦ (a i : ℝ) / N) 0 ((N : ℂ) • z) ((N : ℂ) • Ω) n =
      cexp (π * I * (intVec (a + N • n) ⬝ᵥ (Ω *ᵥ intVec (a + N • n))) / N) *
        cexp (2 * π * I * (intVec (a + N • n) ⬝ᵥ z)) := by
  have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN
  have hx : (fun i ↦ (n i : ℂ) + (((a i : ℝ) / N : ℝ) : ℂ)) = (N : ℂ)⁻¹ • intVec (a + N • n) := by
    funext i
    simp only [intVec_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, nsmul_eq_mul, Pi.mul_apply,
      Pi.natCast_apply, Int.cast_add, Int.cast_mul, Int.cast_natCast]
    push_cast
    field_simp
    ring
  rw [riemannThetaCharTerm_def, hx, ← exp_add]
  simp only [Pi.zero_apply, ofReal_zero, add_zero, smul_mulVec, mulVec_smul, smul_dotProduct,
    dotProduct_smul, smul_eq_mul]
  congr 1
  field_simp

/-- Termwise integration of the series of `θ[a/N, 0](Nz|NΩ)`: the Fourier coefficient
`∫ exp(−2πi m·x) θ[a/N, 0](Nx|NΩ) dx` over the unit cube is the sum of `exp(πi k·Ωk/N)` over the
`k = a + Nn` equal to `m`. -/
private theorem setIntegral_cexp_mul_riemannThetaOfOrder_eq_tsum {N : ℕ} (hN : 0 < N)
    {Ω : Matrix ι ι ℂ} (hpos : ∀ x : ι → ℝ, x ≠ 0 → 0 < x ⬝ᵥ (Ω.map Complex.im *ᵥ x))
    (a m : ι → ℤ) :
    ∫ x in univ.pi (fun _ ↦ Icc (0 : ℝ) 1),
        cexp (-(2 * π * I * ∑ i, (m i : ℂ) * x i)) *
          riemannThetaOfOrder N a (fun i ↦ (x i : ℂ)) Ω =
      ∑' n : ι → ℤ, if a + N • n = m then
        cexp (π * I * (intVec (a + N • n) ⬝ᵥ (Ω *ᵥ intVec (a + N • n))) / N) else 0 := by
  have hN0 : N ≠ 0 := hN.ne'
  set Q : Set (ι → ℝ) := univ.pi fun _ ↦ Icc (0 : ℝ) 1 with hQ_def
  set c : (ι → ℤ) → ℂ := fun k ↦ cexp (π * I * (intVec k ⬝ᵥ (Ω *ᵥ intVec k)) / N)
  set F : (ι → ℤ) → (ι → ℝ) → ℂ := fun n x ↦
    c (a + N • n) * cexp (2 * π * I * ∑ i, ((a + N • n - m) i : ℂ) * x i)
  have hposN (x : ι → ℝ) (hx : x ≠ 0) : 0 < x ⬝ᵥ (((N : ℂ) • Ω).map Complex.im *ᵥ x) := by
    simpa only [ofReal_natCast] using dotProduct_smul_map_im_mulVec_pos (Nat.cast_pos.2 hN)
      (hpos x hx)
  -- The integrand is the sum of the `F n`.
  have hF_sum (x : ι → ℝ) : cexp (-(2 * π * I * ∑ i, (m i : ℂ) * x i)) *
      riemannThetaOfOrder N a (fun i ↦ (x i : ℂ)) Ω = ∑' n, F n x := by
    rw [riemannThetaOfOrder_def, riemannThetaChar_def, ← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    rw [riemannThetaCharTerm_div_smul hN0]
    simp only [F]
    generalize a + N • n = k
    rw [mul_left_comm, ← exp_add]
    congr 2
    simp only [dotProduct, intVec_apply, Pi.sub_apply, Int.cast_sub, sub_mul,
      Finset.sum_sub_distrib]
    ring
  have hnormexp (k : ι → ℤ) (x : ι → ℝ) : ‖cexp (2 * π * I * ∑ i, (k i : ℂ) * x i)‖ = 1 := by
    rw [show 2 * π * I * ∑ i, (k i : ℂ) * x i = ((2 * π * ∑ i, k i * x i : ℝ) : ℂ) * I by
      push_cast; ring]
    exact norm_exp_ofReal_mul_I _
  have hF_cont (n : ι → ℤ) : Continuous (F n) := by
    simp only [F]
    fun_prop
  have hQ : IsCompact Q := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hF_int (n : ι → ℤ) : Integrable (F n) (volume.restrict Q) :=
    (hF_cont n).continuousOn.integrableOn_compact hQ
  have hvol : (volume : Measure (ι → ℝ)).real Q = 1 := by
    simp [Q, measureReal_def, pi_univ_Icc, Real.volume_Icc_pi]
  have hc_sum : Summable fun n ↦ ‖c (a + N • n)‖ := by
    refine (summable_norm_riemannThetaCharTerm (fun i ↦ (a i : ℝ) / N) 0 0 hposN).congr
      fun n ↦ ?_
    have h := riemannThetaCharTerm_div_smul hN0 a n 0 Ω
    rw [smul_zero] at h
    simp [h, c]
  have hF_norm : Summable fun n ↦ ∫ x in Q, ‖F n x‖ := by
    refine hc_sum.congr fun n ↦ ?_
    simp only [F, norm_mul, hnormexp, mul_one, setIntegral_const, hvol, smul_eq_mul, one_mul]
  rw [integral_congr_ae (ae_of_all _ hF_sum),
    ← integral_tsum_of_summable_integral_norm hF_int hF_norm]
  simp only [F, hQ_def, integral_const_mul, UnitAddTorus.setIntegral_unitCube_cexp, sub_eq_zero,
    mul_ite, mul_one, mul_zero]
  rfl

/-- **The Fourier coefficients of `θ[a/N, 0](Nz|NΩ)`.** For `N ≥ 1`, labels `a, m ∈ ℤ^g` and `Ω`
whose imaginary part has positive quadratic form, `∫ exp(−2πi m·x) θ[a/N, 0](Nx|NΩ) dx` over the
unit cube is `exp(πi m·Ωm/N)` when `m ≡ a (mod N)` and `0` otherwise. -/
theorem setIntegral_cexp_mul_riemannThetaOfOrder {N : ℕ} (hN : 0 < N) {Ω : Matrix ι ι ℂ}
    (hpos : ∀ x : ι → ℝ, x ≠ 0 → 0 < x ⬝ᵥ (Ω.map Complex.im *ᵥ x)) (a m : ι → ℤ) :
    ∫ x in univ.pi (fun _ ↦ Icc (0 : ℝ) 1),
        cexp (-(2 * π * I * ∑ i, (m i : ℂ) * x i)) *
          riemannThetaOfOrder N a (fun i ↦ (x i : ℂ)) Ω =
      if ∀ i, (N : ℤ) ∣ m i - a i then cexp (π * I * (intVec m ⬝ᵥ (Ω *ᵥ intVec m)) / N)
      else 0 := by
  rw [setIntegral_cexp_mul_riemannThetaOfOrder_eq_tsum hN hpos]
  have hinj {n n' : ι → ℤ} (h : a + N • n = a + N • n') : n = n' := by
    funext i
    have := congrFun h i
    simp only [Pi.add_apply, nsmul_eq_mul, Pi.mul_apply, Pi.natCast_apply, add_right_inj] at this
    exact mul_left_cancel₀ (Int.natCast_ne_zero.2 hN.ne') this
  split_ifs with hdvd
  · -- The only term is the one with `a + Nn = m`.
    choose n₀ hn₀ using hdvd
    have hm : a + N • (fun i ↦ n₀ i) = m := by
      funext i
      simp only [Pi.add_apply, nsmul_eq_mul, Pi.mul_apply, Pi.natCast_apply, ← hn₀]
      ring
    rw [tsum_eq_single (fun i ↦ n₀ i) fun n hn ↦
      ite_eq_right_iff.2 fun h ↦ (hn (hinj (h.trans hm.symm))).elim, ite_eq_left hm, hm]
  · -- No term has `a + Nn = m`.
    refine (tsum_congr fun n ↦ ite_eq_right_iff.2 fun h ↦ (hdvd fun i ↦ ⟨n i, ?_⟩).elim).trans
      tsum_zero
    rw [← h]
    simp [Pi.add_apply, nsmul_eq_mul]

/-- The Fourier coefficients of `θ[a/N, 0](Nz|NΩ)` at the labels `b ∈ {0, …, N − 1}^g`: they vanish
for `b ≠ a`, and the coefficient at `b = a` is `exp(πi a·Ωa/N)`. -/
private theorem setIntegral_cexp_mul_riemannThetaOfOrder_fin {N : ℕ} (hN : 0 < N)
    {Ω : Matrix ι ι ℂ} (hpos : ∀ x : ι → ℝ, x ≠ 0 → 0 < x ⬝ᵥ (Ω.map Complex.im *ᵥ x))
    (a b : ι → Fin N) :
    ∫ x in univ.pi (fun _ ↦ Icc (0 : ℝ) 1),
        cexp (-(2 * π * I * ∑ i, ((b i : ℕ) : ℂ) * x i)) *
          riemannThetaOfOrder N (fun i ↦ (a i : ℕ)) (fun i ↦ (x i : ℂ)) Ω =
      if a = b then cexp (π * I * (intVec (fun i ↦ (a i : ℕ)) ⬝ᵥ
        (Ω *ᵥ intVec (fun i ↦ (a i : ℕ)))) / N) else 0 := by
  have h := setIntegral_cexp_mul_riemannThetaOfOrder hN hpos (fun i ↦ (a i : ℕ))
    (fun i ↦ (b i : ℕ))
  simp only [Int.cast_natCast] at h
  rw [h]
  have hiff : (∀ i, (N : ℤ) ∣ ((b i : ℕ) : ℤ) - ((a i : ℕ) : ℤ)) ↔ a = b :=
    ⟨fun h ↦ funext fun i ↦ Fin.ext <|
      Nat.ModEq.eq_of_lt_of_lt (Nat.modEq_iff_dvd.2 (h i)) (a i).isLt (b i).isLt,
      fun h ↦ by simp [h]⟩
  by_cases hab : a = b
  · subst hab
    simp
  · rw [ite_eq_right_iff.2 fun h ↦ (hab (hiff.1 h)).elim, ite_eq_right_iff.2 fun h ↦ (hab h).elim]

/-- A continuous function, multiplied by an exponential, is integrable on the unit cube. -/
private theorem integrable_cexp_mul_comp_ofReal {F : (ι → ℂ) → ℂ} (hF : Continuous F)
    (μ : ι → ℂ) :
    Integrable (fun x : ι → ℝ ↦ cexp (-(2 * π * I * ∑ i, μ i * x i)) * F (fun i ↦ (x i : ℂ)))
      (volume.restrict (univ.pi fun _ ↦ Icc (0 : ℝ) 1)) := by
  refine ContinuousOn.integrableOn_compact (isCompact_univ_pi fun _ ↦ isCompact_Icc) ?_
  exact ((by fun_prop : Continuous fun x : ι → ℝ ↦ cexp (-(2 * π * I * ∑ i, μ i * x i))).mul
    (hF.comp (continuous_pi fun i ↦ continuous_ofReal.comp (continuous_apply i)))).continuousOn

/-- The Fourier coefficients on the unit cube are linear on finite combinations of continuous
functions. -/
private theorem setIntegral_cexp_mul_sum {κ : Type*} [Fintype κ] {F : κ → (ι → ℂ) → ℂ}
    (hF : ∀ k, Continuous (F k)) (g : κ → ℂ) (μ : ι → ℂ) :
    ∫ x in univ.pi (fun _ ↦ Icc (0 : ℝ) 1),
        cexp (-(2 * π * I * ∑ i, μ i * x i)) * ∑ k, g k * F k (fun i ↦ (x i : ℂ)) =
      ∑ k, g k * ∫ x in univ.pi (fun _ ↦ Icc (0 : ℝ) 1),
        cexp (-(2 * π * I * ∑ i, μ i * x i)) * F k (fun i ↦ (x i : ℂ)) := by
  have h (x : ι → ℝ) : cexp (-(2 * π * I * ∑ i, μ i * x i)) *
      ∑ k, g k * F k (fun i ↦ (x i : ℂ)) =
        ∑ k, g k * (cexp (-(2 * π * I * ∑ i, μ i * x i)) * F k (fun i ↦ (x i : ℂ))) :=
    (Finset.mul_sum _ _ _).trans (Finset.sum_congr rfl fun k _ ↦ mul_left_comm _ _ _)
  rw [integral_congr_ae (ae_of_all _ h), integral_finsetSum _ fun k _ ↦
    (integrable_cexp_mul_comp_ofReal (hF k) μ).const_mul (g k)]
  exact Finset.sum_congr rfl fun k _ ↦ integral_const_mul _ _

/-- **The functions `θ[a/N, 0](Nz|NΩ)`, `a ∈ {0, …, N − 1}^g`, are linearly independent**, for
every `Ω` whose imaginary part has positive quadratic form. -/
theorem linearIndependent_riemannThetaOfOrder {N : ℕ} {Ω : Matrix ι ι ℂ}
    (hpos : ∀ x : ι → ℝ, x ≠ 0 → 0 < x ⬝ᵥ (Ω.map Complex.im *ᵥ x)) :
    LinearIndependent ℂ fun (a : ι → Fin N) (z : ι → ℂ) ↦
      riemannThetaOfOrder N (fun i ↦ (a i : ℕ)) z Ω := by
  classical
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · -- At order zero there is no label in positive genus, and in genus zero the only function is the
    -- constant `θ[0, 0](0|0) = 1`.
    rcases isEmpty_or_nonempty ι with hι | ⟨⟨i⟩⟩
    · rw [linearIndependent_unique_iff]
      intro h
      have h1 : riemannThetaChar (ι := ι) 0 0 0 0 = 1 := by
        rw [riemannThetaChar_def, tsum_eq_single 0 fun n hn ↦ (hn (Subsingleton.elim _ _)).elim]
        simp [riemannThetaCharTerm_def, dotProduct]
      have := congrFun h 0
      simp only [riemannThetaOfOrder_zero, h1, Pi.zero_apply] at this
      exact one_ne_zero this
    · have : IsEmpty (ι → Fin 0) := ⟨fun a ↦ (a i).elim0⟩
      exact linearIndependent_empty_type
  rw [Fintype.linearIndependent_iff]
  intro g hg b
  -- Take the Fourier coefficient at `b` of the vanishing combination.
  have hzero : ∫ x in univ.pi (fun _ ↦ Icc (0 : ℝ) 1),
      cexp (-(2 * π * I * ∑ i, ((b i : ℕ) : ℂ) * x i)) *
        ∑ a, g a * riemannThetaOfOrder N (fun i ↦ (a i : ℕ)) (fun i ↦ (x i : ℂ)) Ω = 0 := by
    have h (x : ι → ℝ) :
        ∑ a, g a * riemannThetaOfOrder N (fun i ↦ (a i : ℕ)) (fun i ↦ (x i : ℂ)) Ω = 0 := by
      simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using
        congrFun hg fun i ↦ (x i : ℂ)
    simp only [h, mul_zero, integral_zero]
  rw [setIntegral_cexp_mul_sum
    (F := fun (a : ι → Fin N) z ↦ riemannThetaOfOrder N (fun i ↦ (a i : ℕ)) z Ω)
    (fun a ↦ (differentiable_riemannThetaOfOrder N _ hpos).continuous)] at hzero
  simp only [setIntegral_cexp_mul_riemannThetaOfOrder_fin hN hpos, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hzero
  exact (mul_eq_zero.1 hzero).resolve_right (exp_ne_zero _)

/-- Every theta function of order `N ≥ 1` is a combination of the `θ[a/N, 0](Nz|NΩ)`. -/
private theorem exists_eq_sum_riemannThetaOfOrder [DecidableEq ι] {N : ℕ} (hN : 0 < N)
    {Ω : Matrix ι ι ℂ} (hΩ : Ωᵀ = Ω)
    (hpos : ∀ x : ι → ℝ, x ≠ 0 → 0 < x ⬝ᵥ (Ω.map Complex.im *ᵥ x))
    {f : (ι → ℂ) → ℂ} (hf : f ∈ thetaFunctionsOfOrder N Ω) :
    ∃ c : (ι → Fin N) → ℂ,
      f = ∑ a, c a • fun z ↦ riemannThetaOfOrder N (fun i ↦ (a i : ℕ)) z Ω := by
  set θ : (ι → Fin N) → (ι → ℂ) → ℂ := fun a z ↦ riemannThetaOfOrder N (fun i ↦ (a i : ℕ)) z Ω
  have hθ (a : ι → Fin N) : θ a ∈ thetaFunctionsOfOrder N Ω :=
    riemannThetaOfOrder_mem_thetaFunctionsOfOrder N _ hΩ hpos
  have hθc (a : ι → Fin N) : Continuous (θ a) :=
    (differentiable_riemannThetaOfOrder N _ hpos).continuous
  have hfc := (mem_thetaFunctionsOfOrder_iff.1 hf).1.continuous
  -- The coefficient of `θ a` is the Fourier coefficient of `f` at `a`, divided by that of `θ a`.
  set coeff : (ι → Fin N) → ℂ := fun b ↦ ∫ x in univ.pi (fun _ ↦ Icc (0 : ℝ) 1),
    cexp (-(2 * π * I * ∑ i, ((b i : ℕ) : ℂ) * x i)) * f (fun i ↦ (x i : ℂ))
  set c : (ι → Fin N) → ℂ := fun a ↦ coeff a *
    cexp (-(π * I * (intVec (fun i ↦ (a i : ℕ)) ⬝ᵥ (Ω *ᵥ intVec (fun i ↦ (a i : ℕ)))) / N))
  refine ⟨c, (sub_eq_zero.1 ?_)⟩
  refine eq_zero_of_mem_thetaFunctionsOfOrder_of_forall_setIntegral_eq_zero hN
    (sub_mem hf (Submodule.sum_mem _ fun a _ ↦ Submodule.smul_mem _ _ (hθ a))) fun b ↦ ?_
  have hval (x : ι → ℝ) : (f - ∑ a, c a • fun z ↦ riemannThetaOfOrder N (fun i ↦ (a i : ℕ)) z Ω)
      (fun i ↦ (x i : ℂ)) =
      f (fun i ↦ (x i : ℂ)) - ∑ a, c a * θ a (fun i ↦ (x i : ℂ)) := by
    simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, θ]
  simp only [hval, mul_sub]
  rw [integral_sub (integrable_cexp_mul_comp_ofReal hfc _)
      (integrable_cexp_mul_comp_ofReal (F := fun z ↦ ∑ a, c a * θ a z)
        (continuous_finsetSum _ fun a _ ↦ continuous_const.mul (hθc a)) _),
    setIntegral_cexp_mul_sum hθc]
  simp only [θ, setIntegral_cexp_mul_riemannThetaOfOrder_fin hN hpos, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, c]
  rw [mul_assoc (coeff b), ← exp_add, neg_add_cancel, exp_zero, mul_one]
  exact sub_self _

/-- **The theta functions `θ[a/N, 0](Nz|NΩ)` span the space of theta functions of order `N`**:
for `N ≥ 1`, symmetric `Ω` and positive quadratic form of `Im Ω`, in particular on the Siegel upper
half space, the theta functions of order `N` are exactly the linear combinations of the `N^g`
functions `θ[a/N, 0](Nz|NΩ)`, `a ∈ {0, …, N − 1}^g`. -/
theorem span_range_riemannThetaOfOrder {N : ℕ} (hN : 0 < N) {Ω : Matrix ι ι ℂ} (hΩ : Ωᵀ = Ω)
    (hpos : ∀ x : ι → ℝ, x ≠ 0 → 0 < x ⬝ᵥ (Ω.map Complex.im *ᵥ x)) :
    Submodule.span ℂ (range fun (a : ι → Fin N) (z : ι → ℂ) ↦
      riemannThetaOfOrder N (fun i ↦ (a i : ℕ)) z Ω) = thetaFunctionsOfOrder N Ω := by
  classical
  refine le_antisymm (Submodule.span_le.2 ?_) fun f hf ↦ ?_
  · rintro _ ⟨a, rfl⟩
    exact riemannThetaOfOrder_mem_thetaFunctionsOfOrder N _ hΩ hpos
  · obtain ⟨c, rfl⟩ := exists_eq_sum_riemannThetaOfOrder hN hΩ hpos hf
    exact Submodule.sum_mem _ fun a _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)

/-- **The basis theorem for theta functions of order `N`**: for `N ≥ 1`, symmetric `Ω` and
positive quadratic form of `Im Ω`, in particular on the Siegel upper half space, every theta
function `f` of order `N` is `f(z) = ∑_a c_a θ[a/N, 0](Nz|NΩ)`, summed over `a ∈ {0, …, N − 1}^g`,
with unique coefficients `c_a`. -/
theorem existsUnique_eq_sum_riemannThetaOfOrder [DecidableEq ι] {N : ℕ} (hN : 0 < N)
    {Ω : Matrix ι ι ℂ} (hΩ : Ωᵀ = Ω) (hpos : ∀ x : ι → ℝ, x ≠ 0 → 0 < x ⬝ᵥ (Ω.map Complex.im *ᵥ x))
    {f : (ι → ℂ) → ℂ} (hf : f ∈ thetaFunctionsOfOrder N Ω) :
    ∃! c : (ι → Fin N) → ℂ,
      ∀ z, f z = ∑ a, c a * riemannThetaOfOrder N (fun i ↦ (a i : ℕ)) z Ω := by
  obtain ⟨c, hc⟩ := exists_eq_sum_riemannThetaOfOrder hN hΩ hpos hf
  refine ⟨c, fun z ↦ by simp [hc], fun c' hc' ↦ ?_⟩
  have h := Fintype.linearIndependent_iff.1 (linearIndependent_riemannThetaOfOrder (N := N) hpos)
    (c' - c) (by
      funext z
      simp only [Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, sub_mul,
        Finset.sum_sub_distrib, ← hc', Pi.zero_apply, hc]
      simp)
  funext a
  exact sub_eq_zero.1 (h a)

/-- **The space of theta functions of order `N` has dimension `N^g`**, for `N ≥ 1`, symmetric `Ω`
and positive quadratic form of `Im Ω`, in particular on the Siegel upper half space. -/
theorem finrank_thetaFunctionsOfOrder {N : ℕ} (hN : 0 < N) {Ω : Matrix ι ι ℂ} (hΩ : Ωᵀ = Ω)
    (hpos : ∀ x : ι → ℝ, x ≠ 0 → 0 < x ⬝ᵥ (Ω.map Complex.im *ᵥ x)) :
    Module.finrank ℂ (thetaFunctionsOfOrder N Ω) = N ^ Fintype.card ι := by
  classical
  rw [← span_range_riemannThetaOfOrder hN hΩ hpos,
    finrank_span_eq_card (linearIndependent_riemannThetaOfOrder hpos), Fintype.card_fun,
    Fintype.card_fin]

end Basis

end TauCeti
