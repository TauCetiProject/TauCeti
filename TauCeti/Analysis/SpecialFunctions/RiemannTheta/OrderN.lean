/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.RiemannTheta.Basic
import TauCeti.Analysis.SpecialFunctions.RiemannTheta.Analytic
import TauCeti.Analysis.SpecialFunctions.RiemannTheta.Parity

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

The **addition formula** of order two separates the variables in `θ(z + w)θ(z − w)`:

  `θ(z + w|Ω) θ(z − w|Ω) = ∑_{a∈{0,1}^g} θ[a/2, 0](2z|2Ω) θ[a/2, 0](2w|2Ω)`

for every matrix `Ω` (`TauCeti.riemannTheta_add_mul_riemannTheta_sub`); when the theta series on
the left diverge, both sides are `0` by the totalized `tsum`. At `w = 0` it gives
`θ(z|Ω)² = ∑_{a∈{0,1}^g} θ[a/2, 0](2z|2Ω) θ[a/2, 0](0|2Ω)` (`TauCeti.riemannTheta_sq`), and it
shows that `z ↦ θ(z + w|Ω)θ(z − w|Ω)` is a theta function of order two for symmetric `Ω` with
positive quadratic form of `Im Ω`
(`TauCeti.riemannTheta_add_mul_riemannTheta_sub_mem_thetaFunctionsOfOrder`). The proof reindexes
the double series over `(n, m) ∈ (ℤ^g)²` by `n = k + l + a`, `m = k − l` with `a ∈ {0, 1}^g` the
parity of `n + m`. In genus one the square identity is the case `w = z` of the genus-one
addition formula, with `θ[0, 0](2z|2τ) = θ₃(2πz|2τ)` and `θ[½, 0](2z|2τ) = θ₂(2πz|2τ)`.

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
* `TauCeti.dotProduct_map_im_smul_mulVec_pos`: positivity of the quadratic form of `Im Ω` is
  preserved by positive real scaling of `Ω`.
* `TauCeti.riemannTheta_add_mul_riemannTheta_sub`, `TauCeti.riemannTheta_sq`,
  `TauCeti.riemannTheta_add_mul_riemannTheta_sub_mem_thetaFunctionsOfOrder`: the addition formula
  of order two and its consequences.

The definitions and the order-`N` statements are adapted from
`DLMF/RiemannTheta/Basic/Sections.lean`, `DLMF/RiemannTheta/Basic/HigherOrder.lean` and
`DLMF/RiemannTheta/HigherOrderAddition.lean` of B. Braams, `lean-DLMF`
(<https://github.com/bjbraams/lean-DLMF>, Apache-2.0); the addition formula there is derived from a
general product formula, and the direct reindexing proof here is new.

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

/-! ### Positivity under scaling -/

/-- If the quadratic form of `Im Ω` is positive on nonzero real vectors, so is that of
`Im (c • Ω)` for every real `c > 0`. -/
theorem dotProduct_map_im_smul_mulVec_pos {Ω : Matrix ι ι ℂ}
    (hΩ : ∀ x : ι → ℝ, x ≠ 0 → 0 < x ⬝ᵥ (Ω.map Complex.im *ᵥ x)) {c : ℝ} (hc : 0 < c) :
    ∀ x : ι → ℝ, x ≠ 0 → 0 < x ⬝ᵥ (((c : ℂ) • Ω).map Complex.im *ᵥ x) := by
  have him : ((c : ℂ) • Ω).map Complex.im = c • Ω.map Complex.im := by
    ext i j
    simp
  intro x hx
  rw [him, smul_mulVec, dotProduct_smul, smul_eq_mul]
  exact mul_pos hc (hΩ x hx)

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
  have hpos := dotProduct_map_im_smul_mulVec_pos hΩ (Nat.cast_pos.2 (Nat.pos_of_ne_zero hN))
  rw [ofReal_natCast] at hpos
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

/-! ### The addition formula of order two -/

/-- The parametrization `(a, k, l) ↦ (k + l + a, k − l)` of `(ℤ^g)²` by `{0, 1}^g × (ℤ^g)²`, in
which `a` is the parity of the sum of the two vectors. -/
private def addSub (q : (ι → Fin 2) × (ι → ℤ) × (ι → ℤ)) : (ι → ℤ) × (ι → ℤ) :=
  (fun i ↦ q.2.1 i + q.2.2 i + (q.1 i : ℕ), q.2.1 - q.2.2)

omit [Fintype ι] in
/-- `addSub` is a bijection `{0, 1}^g × (ℤ^g)² ≃ (ℤ^g)²`. -/
private theorem bijective_addSub : Function.Bijective (addSub (ι := ι)) := by
  refine ⟨?_, fun p ↦ ?_⟩
  · rintro ⟨a, k, l⟩ ⟨a', k', l'⟩ h
    simp only [addSub, Prod.mk.injEq] at h
    obtain ⟨h₁, h₂⟩ := h
    have key (i : ι) : a i = a' i ∧ k i = k' i ∧ l i = l' i := by
      have := congrFun h₁ i
      have := congrFun h₂ i
      have := (a i).isLt
      have := (a' i).isLt
      simp only [Pi.sub_apply] at *
      exact ⟨Fin.ext (by omega), by omega, by omega⟩
    rw [funext fun i ↦ (key i).1, funext fun i ↦ (key i).2.1, funext fun i ↦ (key i).2.2]
  · refine ⟨(fun i ↦ ⟨((p.1 i + p.2 i) % 2).toNat, by omega⟩, fun i ↦ (p.1 i + p.2 i) / 2,
      fun i ↦ (p.1 i + p.2 i) / 2 - p.2 i), Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)⟩ <;>
    · simp only [addSub, Pi.sub_apply]
      omega

/-- The parametrization of `(ℤ^g)²` by `{0, 1}^g × (ℤ^g)²`. -/
private noncomputable def addSubEquiv (ι : Type*) :
    (ι → Fin 2) × (ι → ℤ) × (ι → ℤ) ≃ (ι → ℤ) × (ι → ℤ) :=
  Equiv.ofBijective _ bijective_addSub

omit [Fintype ι] in
private theorem addSubEquiv_apply (q : (ι → Fin 2) × (ι → ℤ) × (ι → ℤ)) :
    addSubEquiv ι q = addSub q := (rfl)

omit [Fintype ι] in
/-- If the products `u n * v m` over the pairs `(n, m)` with `n + m ≡ a (mod 2)` are absolutely
summable and `v` does not vanish, then `u` is absolutely summable. -/
private theorem summable_norm_of_summable_norm_addSub [Finite ι] {u v : (ι → ℤ) → ℂ}
    (hv : ∀ m, v m ≠ 0) (a : ι → Fin 2)
    (h : Summable fun p : (ι → ℤ) × (ι → ℤ) ↦ ‖u (addSub (a, p)).1 * v (addSub (a, p)).2‖) :
    Summable fun n ↦ ‖u n‖ := by
  classical
  have := Fintype.ofFinite ι
  -- Pair `n` with the parity vector `b n ∈ {0, 1}^g` of `n - a` and write `(n, b n)` via `addSub`.
  let b (n : ι → ℤ) : ι → Fin 2 := fun i ↦ ⟨((n i - a i) % 2).toNat, by omega⟩
  let p (n : ι → ℤ) : (ι → ℤ) × (ι → ℤ) :=
    (fun i ↦ (n i - a i + (b n i : ℕ)) / 2, fun i ↦ (n i - a i + (b n i : ℕ)) / 2 - (b n i : ℕ))
  have hp (n : ι → ℤ) : addSub (a, p n) = (n, fun i ↦ ((b n i : ℕ) : ℤ)) := by
    refine Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_) <;>
    · simp only [addSub, p, b, Pi.sub_apply]
      omega
  have hinj : Function.Injective p := fun n n' hnn ↦ by
    simpa only [hp] using congrArg (fun q ↦ (addSub (a, q)).1) hnn
  set C := ∑ c : ι → Fin 2, ‖v fun i ↦ ((c i : ℕ) : ℤ)‖⁻¹
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    ((h.comp_injective hinj).mul_left C)
  have hb := norm_pos_iff.2 (hv fun i ↦ ((b n i : ℕ) : ℤ))
  simp only [Function.comp_apply, hp, norm_mul]
  calc ‖u n‖ = ‖v fun i ↦ ((b n i : ℕ) : ℤ)‖⁻¹ * (‖u n‖ * ‖v fun i ↦ ((b n i : ℕ) : ℤ)‖) := by
        field_simp
    _ ≤ C * (‖u n‖ * ‖v fun i ↦ ((b n i : ℕ) : ℤ)‖) := by
        gcongr
        exact Finset.single_le_sum (f := fun c : ι → Fin 2 ↦ ‖v fun i ↦ ((c i : ℕ) : ℤ)‖⁻¹)
          (fun _ _ ↦ by positivity) (Finset.mem_univ (b n))

/-- The exponents of the terms of `θ(z + w)θ(z − w)` at `(u + v, u − v)` and of
`θ[c, 0](2z|2Ω)θ[c, 0](2w|2Ω)` at `(u, v)` agree, for any matrix `Ω`. -/
private theorem exponent_add_sub (Ω : Matrix ι ι ℂ) {u v V₁ V₂ z w Z₁ Z₂ Z₃ Z₄ : ι → ℂ}
    (h₁ : V₁ = u + v) (h₂ : V₂ = u - v) (h₃ : Z₁ = z + w) (h₄ : Z₂ = z - w)
    (h₅ : Z₃ = (2 : ℂ) • z) (h₆ : Z₄ = (2 : ℂ) • w) :
    π * I * (V₁ ⬝ᵥ (Ω *ᵥ V₁)) + 2 * π * I * (V₁ ⬝ᵥ Z₁) +
        (π * I * (V₂ ⬝ᵥ (Ω *ᵥ V₂)) + 2 * π * I * (V₂ ⬝ᵥ Z₂)) =
      π * I * (u ⬝ᵥ (((2 : ℂ) • Ω) *ᵥ u)) + 2 * π * I * (u ⬝ᵥ Z₃) +
        (π * I * (v ⬝ᵥ (((2 : ℂ) • Ω) *ᵥ v)) + 2 * π * I * (v ⬝ᵥ Z₄)) := by
  subst h₁ h₂ h₃ h₄ h₅ h₆
  simp only [mulVec_add, mulVec_sub, smul_mulVec, add_dotProduct, sub_dotProduct, dotProduct_add,
    dotProduct_sub, dotProduct_smul, smul_eq_mul]
  ring

/-- The term of index `addSub (a, k, l)` of the product series of `θ(z + w)θ(z − w)` is the term
of index `(k, l)` of the product series of `θ[a/2, 0](2z|2Ω)θ[a/2, 0](2w|2Ω)`. -/
private theorem riemannThetaCharTerm_addSub (a : ι → Fin 2) (k l : ι → ℤ) (z w : ι → ℂ)
    (Ω : Matrix ι ι ℂ) :
    riemannThetaCharTerm 0 0 (z + w) Ω (addSub (a, k, l)).1 *
        riemannThetaCharTerm 0 0 (z - w) Ω (addSub (a, k, l)).2 =
      riemannThetaCharTerm (fun i ↦ (((a i : ℕ) : ℤ) : ℝ) / 2) 0 ((2 : ℂ) • z) ((2 : ℂ) • Ω) k *
        riemannThetaCharTerm (fun i ↦ (((a i : ℕ) : ℤ) : ℝ) / 2) 0 ((2 : ℂ) • w)
          ((2 : ℂ) • Ω) l := by
  simp only [riemannThetaCharTerm_def, ← exp_add]
  congr 1
  refine exponent_add_sub Ω (z := z) (w := w) ?_ ?_ ?_ ?_ ?_ ?_ <;>
  · funext i
    simp only [addSub, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul]
    push_cast
    ring

/-- If, for some `a ∈ {0, 1}^g`, the series of `θ[a/2, 0](2z|2Ω)` and `θ[a/2, 0](2w|2Ω)` converge
absolutely, so do the series of `θ(z + w|Ω)` and `θ(z − w|Ω)`. -/
private theorem summable_norm_riemannThetaCharTerm_add_sub (a : ι → Fin 2) (z w : ι → ℂ)
    (Ω : Matrix ι ι ℂ) (hF : Summable fun k ↦ ‖riemannThetaCharTerm
      (fun i ↦ (((a i : ℕ) : ℤ) : ℝ) / 2) 0 ((2 : ℂ) • z) ((2 : ℂ) • Ω) k‖)
    (hG : Summable fun l ↦ ‖riemannThetaCharTerm
      (fun i ↦ (((a i : ℕ) : ℤ) : ℝ) / 2) 0 ((2 : ℂ) • w) ((2 : ℂ) • Ω) l‖) :
    (Summable fun n ↦ ‖riemannThetaCharTerm 0 0 (z + w) Ω n‖) ∧
      Summable fun m ↦ ‖riemannThetaCharTerm 0 0 (z - w) Ω m‖ := by
  have hA := (hF.mul_norm hG).congr fun p ↦
    congrArg norm (riemannThetaCharTerm_addSub a p.1 p.2 z w Ω).symm
  refine ⟨summable_norm_of_summable_norm_addSub (riemannThetaCharTerm_ne_zero _ _ _ _) a hA, ?_⟩
  -- `(k, l) ↦ (k, -l - a)` exchanges the two components of `addSub (a, ·)`.
  have hi : Function.Injective fun p : (ι → ℤ) × (ι → ℤ) ↦
      (p.1, -p.2 - fun i ↦ ((a i : ℕ) : ℤ)) := fun p q h ↦
    Prod.ext (by simpa using congrArg Prod.fst h) (by simpa using congrArg Prod.snd h)
  refine summable_norm_of_summable_norm_addSub (u := riemannThetaCharTerm 0 0 (z - w) Ω)
    (v := riemannThetaCharTerm 0 0 (z + w) Ω)
    (riemannThetaCharTerm_ne_zero _ _ _ _) a ((hA.comp_injective hi).congr fun p ↦ ?_)
  rw [Function.comp_apply, mul_comm]
  congr 3 <;> funext i <;> simp only [addSub, Pi.sub_apply, Pi.neg_apply] <;> ring

/-- **The addition formula of order two**: for every matrix `Ω`,
`θ(z + w|Ω) θ(z − w|Ω) = ∑_{a∈{0,1}^g} θ[a/2, 0](2z|2Ω) θ[a/2, 0](2w|2Ω)`. If the theta series on
the left diverge, both sides are `0` by the totalized `tsum`. -/
theorem riemannTheta_add_mul_riemannTheta_sub [DecidableEq ι] (z w : ι → ℂ) (Ω : Matrix ι ι ℂ) :
    riemannTheta (z + w) Ω * riemannTheta (z - w) Ω =
      ∑ a : ι → Fin 2, riemannThetaOfOrder 2 (fun i ↦ (a i : ℕ)) z Ω *
        riemannThetaOfOrder 2 (fun i ↦ (a i : ℕ)) w Ω := by
  simp only [riemannTheta_def, riemannThetaOfOrder_def, riemannThetaChar_def, Nat.cast_ofNat]
  by_cases h : (Summable fun n ↦ ‖riemannThetaCharTerm 0 0 (z + w) Ω n‖) ∧
    Summable fun m ↦ ‖riemannThetaCharTerm 0 0 (z - w) Ω m‖
  · obtain ⟨hx, hy⟩ := h
    have hN := hx.mul_norm hy
    have hS : Summable fun q ↦ riemannThetaCharTerm 0 0 (z + w) Ω (addSubEquiv ι q).1 *
        riemannThetaCharTerm 0 0 (z - w) Ω (addSubEquiv ι q).2 :=
      (addSubEquiv ι).summable_iff.2 hN.of_norm
    rw [tsum_mul_tsum_of_summable_norm hx hy, ← (addSubEquiv ι).tsum_eq, hS.tsum_prod,
      tsum_fintype]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    -- The product series of the `a`-th term on the right is a subseries of that on the left.
    have hA := (hN.comp_injective ((addSubEquiv ι).injective.comp
      (Prod.mk_right_injective a))).congr fun p ↦
        (congrArg norm (riemannThetaCharTerm_addSub a p.1 p.2 z w Ω)).trans (norm_mul _ _)
    have hF : Summable fun k ↦ ‖riemannThetaCharTerm (fun i ↦ (((a i : ℕ) : ℤ) : ℝ) / 2) 0
        ((2 : ℂ) • z) ((2 : ℂ) • Ω) k‖ :=
      (summable_mul_right_iff (norm_ne_zero_iff.2 (riemannThetaCharTerm_ne_zero _ _ _ _ 0))).1
        (hA.prod_symm.prod_factor 0)
    have hG : Summable fun l ↦ ‖riemannThetaCharTerm (fun i ↦ (((a i : ℕ) : ℤ) : ℝ) / 2) 0
        ((2 : ℂ) • w) ((2 : ℂ) • Ω) l‖ :=
      (summable_mul_left_iff (norm_ne_zero_iff.2 (riemannThetaCharTerm_ne_zero _ _ _ _ 0))).1
        (hA.prod_factor 0)
    exact (tsum_congr fun p : (ι → ℤ) × (ι → ℤ) ↦ riemannThetaCharTerm_addSub a p.1 p.2 z w Ω).trans
      (tsum_mul_tsum_of_summable_norm hF hG).symm
  · -- One series on the left diverges, and then for each `a` one series on the right diverges.
    have hdiv {u : (ι → ℤ) → ℂ} (hu : ∑' n, u n ≠ 0) : Summable fun n ↦ ‖u n‖ :=
      summable_norm_iff.2 (by_contra fun h' ↦ hu (tsum_eq_zero_of_not_summable h'))
    trans 0
    · by_contra ha
      exact h ⟨hdiv (left_ne_zero_of_mul ha), hdiv (right_ne_zero_of_mul ha)⟩
    · refine (Finset.sum_eq_zero fun a _ ↦ ?_).symm
      by_contra ha
      exact h (summable_norm_riemannThetaCharTerm_add_sub a z w Ω
        (hdiv (left_ne_zero_of_mul ha)) (hdiv (right_ne_zero_of_mul ha)))

/-- **The square of the Riemann theta function** as a sum of theta functions of order two: for
every matrix `Ω`, `θ(z|Ω)² = ∑_{a∈{0,1}^g} θ[a/2, 0](2z|2Ω) θ[a/2, 0](0|2Ω)` (both sides are `0`
if the theta series diverge). -/
theorem riemannTheta_sq [DecidableEq ι] (z : ι → ℂ) (Ω : Matrix ι ι ℂ) :
    riemannTheta z Ω ^ 2 =
      ∑ a : ι → Fin 2, riemannThetaOfOrder 2 (fun i ↦ (a i : ℕ)) z Ω *
        riemannThetaOfOrder 2 (fun i ↦ (a i : ℕ)) 0 Ω := by
  simpa only [add_zero, sub_zero, ← sq] using riemannTheta_add_mul_riemannTheta_sub z 0 Ω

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
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      riemannTheta_add_mul_riemannTheta_sub z w Ω, mul_comm]
  rw [heq]
  exact Submodule.sum_mem _ fun a _ ↦ Submodule.smul_mem _ _
    (riemannThetaOfOrder_mem_thetaFunctionsOfOrder 2 _ hΩ hpos)

end TauCeti
