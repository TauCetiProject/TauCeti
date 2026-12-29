/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Prod
public import TauCeti.NumberTheory.LocalField.RankinSelberg.Basic
public import TauCeti.MeasureTheory.Group.QuotientMeasure.Subgroup
import TauCeti.Analysis.Complex.ParametricIntegralHolomorphy
import TauCeti.MeasureTheory.Measure.Haar.DistribChar.LinearEquiv
import TauCeti.Topology.Algebra.Module.ModuleTopology

/-!
# The local Rankin–Selberg integrals of `GLₙ × GLₘ` for `m < n`

Let `F` be a local field, `m < n`, and `N ⊆ GLₘ(F)` the upper-unitriangular matrices. For Whittaker
functions `W` on `GLₙ(F)` and `W'` on `GLₘ(F)` with opposite characters `ψ` and `ψ⁻¹`, and for
`0 ≤ j ≤ n - m - 1`, the **local Rankin–Selberg integral** is

`Ψ_j(s, W, W') = ∫_{N \ GLₘ} ∫_{Mat_{j,m}} W([[g, 0, 0], [x, I_j, 0], [0, 0, I]]) W'(g)
|det g| ^ (s - (n - m) / 2) dx dg`.

This file defines it for arbitrary functions `W` and `W'`, a measure `ρ` on `N \ GLₘ(F)` and a
measure `μ` on the `j × m` matrices, and proves the identities that come from the shape of the
integrand. In the applications `μ` is an additive Haar measure and `ρ` is the invariant measure,
which exists by `TauCeti.UpperUnitriangularGroup.exists_smulInvariantMeasure`. Absolute convergence
on a half-plane is a hypothesis here: for the Whittaker functions of a representation it is a
theorem about their growth.

## Main definitions

* `TauCeti.RankinSelberg.localIntegrand`, `TauCeti.RankinSelberg.localIntegral`: the integrand and
  the integral.

## Main results

* `TauCeti.RankinSelberg.localIntegrand_coe_mul`: the integrand is a function on `N \ GLₘ(F)`.
* `TauCeti.RankinSelberg.localIntegral_add_left`, `TauCeti.RankinSelberg.localIntegral_add_right`
  and the `const_smul` lemmas: bilinearity in `W` and `W'`.
* `TauCeti.RankinSelberg.localIntegral_absDet_cpow_mul_left`: twisting by `|det| ^ t` translates `s`
  to `s + t`.
* `TauCeti.RankinSelberg.localIntegral_comp_mul_right`: translating `W` by `diag(k, I)` and `W'` by
  `k` multiplies the integral by `|det k| ^ ((n - m) / 2 - s - j)`.
* `TauCeti.RankinSelberg.differentiableOn_localIntegral`: holomorphy on a half-plane of absolute
  convergence.

## References

* J. W. Cogdell, *Lectures on L-functions, converse theorems, and functoriality for GLₙ*, in
  *Lectures on Automorphic L-functions*, Fields Institute Monographs 20 (2004), Lectures 6 and 8.
* H. Jacquet, I. I. Piatetski-Shapiro, J. A. Shalika, *Rankin–Selberg convolutions*, Amer. J. Math.
  105 (1983), 367–464.
-/

public section
noncomputable section

open Matrix MeasureTheory Measure

open scoped NNReal

namespace TauCeti.RankinSelberg

variable {F : Type*} [Field F] [TopologicalSpace F] [IsTopologicalRing F] [LocallyCompactSpace F]
  {m j n : ℕ}

/-! ### The integrand -/

/-- The integrand `W([[g, 0, 0], [x, I_j, 0], [0, 0, I]]) W'(g) |det g| ^ (s - (n - m) / 2)` of the
local Rankin–Selberg integral `Ψ_j(s, W, W')`. The hypothesis `m + j < n` is the condition
`0 ≤ j ≤ n - m - 1` on the auxiliary index. -/
def localIntegrand (h : m + j < n) (W : GL (Fin n) F → ℂ) (W' : GL (Fin m) F → ℂ) (s : ℂ)
    (g : GL (Fin m) F) (x : Matrix (Fin j) (Fin m) F) : ℂ :=
  W (blockEmbedding h.le g x) * W' g * ((absDet F m g : ℝ) : ℂ) ^ (s - ((n : ℂ) - m) / 2)

theorem localIntegrand_def (h : m + j < n) (W : GL (Fin n) F → ℂ) (W' : GL (Fin m) F → ℂ) (s : ℂ)
    (g : GL (Fin m) F) (x : Matrix (Fin j) (Fin m) F) :
    localIntegrand h W W' s g x =
      W (blockEmbedding h.le g x) * W' g * ((absDet F m g : ℝ) : ℂ) ^ (s - ((n : ℂ) - m) / 2) :=
  (rfl)

/-- The integrand of right translates: replacing `W` by `W(· diag(k, I))` and `W'` by `W'(· k)`
amounts to replacing `(g, x)` by `(g k, x k)`, up to a power of `|det k|`. -/
theorem localIntegrand_comp_mul_right (h : m + j < n) (W : GL (Fin n) F → ℂ) (W' : GL (Fin m) F → ℂ)
    (s : ℂ) (k g : GL (Fin m) F) (x : Matrix (Fin j) (Fin m) F) :
    localIntegrand h (fun a ↦ W (a * stabilizeGL F ((Nat.le_add_right m j).trans h.le) k))
        (fun a ↦ W' (a * k)) s g x =
      ((absDet F m k : ℝ) : ℂ) ^ (((n : ℂ) - m) / 2 - s) *
        localIntegrand h W W' s (g * k) (x * (k : Matrix (Fin m) (Fin m) F)) := by
  rw [localIntegrand_def, localIntegrand_def, blockEmbedding_mul_stabilizeGL, absDet_mul_cpow,
    ← neg_sub s, Complex.cpow_neg,
    eq_inv_mul_iff_mul_eq₀ (Complex.cpow_ne_zero_iff.2 (.inl (coe_absDet_ne_zero k)))]
  ring

/-- **The integrand is well defined on `N \ GLₘ(F)`**: if `W` and `W'` are Whittaker functions for
opposite characters, it is invariant under left multiplication of `g` by upper-unitriangular
matrices. -/
theorem localIntegrand_coe_mul {m n : ℕ} (h : m + 1 + j < n + 1) {ψ : AddChar F ℂ}
    {W : GL (Fin (n + 1)) F → ℂ} {W' : GL (Fin (m + 1)) F → ℂ}
    (hW : IsWhittakerFunction ψ W) (hW' : IsWhittakerFunction ψ⁻¹ W') (s : ℂ)
    (u : upperUnitriangularGroup (Fin (m + 1)) F) (g : GL (Fin (m + 1)) F)
    (x : Matrix (Fin j) (Fin (m + 1)) F) :
    localIntegrand h W W' s (u * g) x = localIntegrand h W W' s g x := by
  rw [localIntegrand_def, localIntegrand_def, ← stabilizeGL_mul_blockEmbedding,
    hW.mul_apply_mul hW', map_mul, absDet_coe_upperUnitriangularGroup, one_mul]

/-! ### The integral -/

section Integral

variable [MeasurableSpace (GL (Fin m) F)] [MeasurableSpace (Matrix (Fin j) (Fin m) F)]

/-- The **local Rankin–Selberg integral** of `GLₙ × GLₘ` for `m < n` and `0 ≤ j ≤ n - m - 1`,
`Ψ_j(s, W, W') = ∫_{N \ GLₘ} ∫_{Mat_{j,m}} W([[g, 0, 0], [x, I_j, 0], [0, 0, I]]) W'(g)
|det g| ^ (s - (n - m) / 2) dx dg`,
for a measure `ρ` on `N \ GLₘ(F)` and a measure `μ` on the `j × m` matrices. A coset `q` enters
through the representative `q.out`; for Whittaker functions of opposite characters the integrand
does not depend on it (`localIntegrand_coe_mul`). These are Mathlib's Bochner integrals, which are
`0` for functions that are not integrable. -/
def localIntegral (h : m + j < n) (ρ : Measure (UnipotentQuotient F m))
    (μ : Measure (Matrix (Fin j) (Fin m) F)) (W : GL (Fin n) F → ℂ) (W' : GL (Fin m) F → ℂ)
    (s : ℂ) : ℂ :=
  ∫ q, ∫ x, localIntegrand h W W' s q.out x ∂μ ∂ρ

variable (h : m + j < n) (ρ : Measure (UnipotentQuotient F m))
  (μ : Measure (Matrix (Fin j) (Fin m) F)) (W : GL (Fin n) F → ℂ) (W' : GL (Fin m) F → ℂ) (s : ℂ)

theorem localIntegral_def :
    localIntegral h ρ μ W W' s = ∫ q, ∫ x, localIntegrand h W W' s q.out x ∂μ ∂ρ :=
  (rfl)

/-- The integral as an integral over the product of `N \ GLₘ(F)` and the `j × m` matrices, when the
integrand is integrable there. -/
theorem localIntegral_eq_integral_prod [SFinite ρ] [SFinite μ]
    (hint : Integrable (fun p : UnipotentQuotient F m × Matrix (Fin j) (Fin m) F ↦
      localIntegrand h W W' s p.1.out p.2) (ρ.prod μ)) :
    localIntegral h ρ μ W W' s = ∫ p, localIntegrand h W W' s p.1.out p.2 ∂ρ.prod μ :=
  (integral_prod _ hint).symm

/-! ### Bilinearity and twists -/

variable {W W' s} in
/-- Fubini's theorem for a sum of two integrands. -/
private theorem localIntegral_eq_add [SFinite ρ] [SFinite μ] {W₁ W₂ : GL (Fin n) F → ℂ}
    {W₁' W₂' : GL (Fin m) F → ℂ}
    (h₁ : Integrable (fun p : UnipotentQuotient F m × Matrix (Fin j) (Fin m) F ↦
      localIntegrand h W₁ W₁' s p.1.out p.2) (ρ.prod μ))
    (h₂ : Integrable (fun p : UnipotentQuotient F m × Matrix (Fin j) (Fin m) F ↦
      localIntegrand h W₂ W₂' s p.1.out p.2) (ρ.prod μ))
    (hadd : ∀ g x, localIntegrand h W W' s g x =
      localIntegrand h W₁ W₁' s g x + localIntegrand h W₂ W₂' s g x) :
    localIntegral h ρ μ W W' s =
      localIntegral h ρ μ W₁ W₁' s + localIntegral h ρ μ W₂ W₂' s := by
  rw [localIntegral_eq_integral_prod _ _ _ _ _ _ h₁, localIntegral_eq_integral_prod _ _ _ _ _ _ h₂,
    localIntegral_eq_integral_prod _ _ _ _ _ _
      ((h₁.add h₂).congr (.of_forall fun p ↦ (hadd _ _).symm)), ← integral_add h₁ h₂]
  simp only [hadd]

variable {W W' s} in
/-- The integral is additive in `W`, for absolutely convergent integrals. -/
theorem localIntegral_add_left [SFinite ρ] [SFinite μ] {W₂ : GL (Fin n) F → ℂ}
    (h₁ : Integrable (fun p : UnipotentQuotient F m × Matrix (Fin j) (Fin m) F ↦
      localIntegrand h W W' s p.1.out p.2) (ρ.prod μ))
    (h₂ : Integrable (fun p : UnipotentQuotient F m × Matrix (Fin j) (Fin m) F ↦
      localIntegrand h W₂ W' s p.1.out p.2) (ρ.prod μ)) :
    localIntegral h ρ μ (W + W₂) W' s =
      localIntegral h ρ μ W W' s + localIntegral h ρ μ W₂ W' s :=
  localIntegral_eq_add h ρ μ h₁ h₂ fun g x ↦ by
    simp only [localIntegrand_def, Pi.add_apply, add_mul]

variable {W W' s} in
/-- The integral is additive in `W'`, for absolutely convergent integrals. -/
theorem localIntegral_add_right [SFinite ρ] [SFinite μ] {W₂ : GL (Fin m) F → ℂ}
    (h₁ : Integrable (fun p : UnipotentQuotient F m × Matrix (Fin j) (Fin m) F ↦
      localIntegrand h W W' s p.1.out p.2) (ρ.prod μ))
    (h₂ : Integrable (fun p : UnipotentQuotient F m × Matrix (Fin j) (Fin m) F ↦
      localIntegrand h W W₂ s p.1.out p.2) (ρ.prod μ)) :
    localIntegral h ρ μ W (W' + W₂) s =
      localIntegral h ρ μ W W' s + localIntegral h ρ μ W W₂ s :=
  localIntegral_eq_add h ρ μ h₁ h₂ fun g x ↦ by
    simp only [localIntegrand_def, Pi.add_apply, mul_add, add_mul]

/-- The integral is homogeneous in `W`. -/
theorem localIntegral_const_smul_left (c : ℂ) :
    localIntegral h ρ μ (c • W) W' s = c * localIntegral h ρ μ W W' s := by
  simp only [localIntegral_def, localIntegrand_def, Pi.smul_apply, smul_eq_mul, mul_assoc,
    integral_const_mul]

/-- The integral is homogeneous in `W'`. -/
theorem localIntegral_const_smul_right (c : ℂ) :
    localIntegral h ρ μ W (c • W') s = c * localIntegral h ρ μ W W' s := by
  simp only [localIntegral_def, localIntegrand_def, Pi.smul_apply, smul_eq_mul, mul_assoc,
    mul_left_comm _ c, integral_const_mul]

/-- **Twisting `W` by `|det|ᵗ` translates `s` to `s + t`.** -/
theorem localIntegral_absDet_cpow_mul_left (t : ℂ) :
    localIntegral h ρ μ (fun a ↦ ((absDet F n a : ℝ) : ℂ) ^ t * W a) W' s =
      localIntegral h ρ μ W W' (s + t) := by
  simp only [localIntegral_def, localIntegrand_def, absDet_blockEmbedding, add_sub_right_comm s t,
    Complex.cpow_add _ _ (coe_absDet_ne_zero _)]
  congr! 4
  ring

/-- **Twisting `W'` by `|det|ᵗ` translates `s` to `s + t`.** -/
theorem localIntegral_absDet_cpow_mul_right (t : ℂ) :
    localIntegral h ρ μ W (fun a ↦ ((absDet F m a : ℝ) : ℂ) ^ t * W' a) s =
      localIntegral h ρ μ W W' (s + t) := by
  simp only [localIntegral_def, localIntegrand_def, add_sub_right_comm s t,
    Complex.cpow_add _ _ (coe_absDet_ne_zero _)]
  congr! 4
  ring

end Integral

/-- **The integral for `j = 0`** has no inner integration: it is
`∫_{N \ GLₘ} W(diag(g, I)) W'(g) |det g| ^ (s - (n - m) / 2) dg`, times the mass of the space of
`0 × m` matrices, which is a point. -/
theorem localIntegral_index_zero [MeasurableSpace (GL (Fin m) F)] (h : m + 0 < n)
    (ρ : Measure (UnipotentQuotient F m)) [MeasurableSpace (Matrix (Fin 0) (Fin m) F)]
    (μ : Measure (Matrix (Fin 0) (Fin m) F)) (W : GL (Fin n) F → ℂ) (W' : GL (Fin m) F → ℂ)
    (s : ℂ) :
    localIntegral h ρ μ W W' s = μ.real Set.univ *
      ∫ q, W (stabilizeGL F ((Nat.le_add_right m 0).trans h.le) q.out) * W' q.out *
        ((absDet F m q.out : ℝ) : ℂ) ^ (s - ((n : ℂ) - m) / 2) ∂ρ := by
  have hx (x : Matrix (Fin 0) (Fin m) F) : x = 0 := Subsingleton.elim x 0
  simp only [localIntegral_def, localIntegrand_def, hx, blockEmbedding_zero, integral_const,
    Complex.real_smul, integral_const_mul]

/-! ### Translation -/

/-- **Equivariance under `GLₘ`**: right translation of `W` by `diag(k, I)` and of `W'` by `k`
multiplies `Ψ_j(s, W, W')` by `|det k| ^ ((n - m) / 2 - s - j)`. The term `j` comes from the change
of variables `x ↦ x k` on the `j × m` matrices. -/
theorem localIntegral_comp_mul_right {m n : ℕ} [SecondCountableTopology F]
    [MeasurableSpace (GL (Fin (m + 1)) F)] [MeasurableMul (GL (Fin (m + 1)) F)]
    [MeasurableSpace (Matrix (Fin j) (Fin (m + 1)) F)] [BorelSpace (Matrix (Fin j) (Fin (m + 1)) F)]
    (h : m + 1 + j < n + 1)
    (ρ : Measure (UnipotentQuotient F (m + 1)))
    [SMulInvariantMeasure (GL (Fin (m + 1)) F)ᵐᵒᵖ (UnipotentQuotient F (m + 1)) ρ]
    (μ : Measure (Matrix (Fin j) (Fin (m + 1)) F)) [μ.IsAddHaarMeasure] {ψ : AddChar F ℂ}
    {W : GL (Fin (n + 1)) F → ℂ} {W' : GL (Fin (m + 1)) F → ℂ} (hW : IsWhittakerFunction ψ W)
    (hW' : IsWhittakerFunction ψ⁻¹ W') (s : ℂ) (k : GL (Fin (m + 1)) F) :
    localIntegral h ρ μ (fun a ↦ W (a * stabilizeGL F ((Nat.le_add_right _ j).trans h.le) k))
        (fun a ↦ W' (a * k)) s =
      ((absDet F (m + 1) k : ℝ) : ℂ) ^ (((n : ℂ) - m) / 2 - s - j) *
        localIntegral h ρ μ W W' s := by
  have hinv := Subgroup.integral_out_mul _ ρ (f := fun g ↦ ∫ x, localIntegrand h W W' s g x ∂μ)
    (fun u g ↦ by simp only [localIntegrand_coe_mul h hW hW']) k
  have hexp : (((n + 1 : ℕ) : ℂ) - ((m + 1 : ℕ) : ℂ)) / 2 = ((n : ℂ) - m) / 2 := by
    push_cast
    ring
  simp only [localIntegral_def, localIntegrand_comp_mul_right, integral_const_mul, hexp,
    GeneralLinearGroup.integral_comp_mul_right_addHaar k μ (localIntegrand h W W' s _),
    ← absDet_apply, NNReal.smul_def, Complex.real_smul, Fintype.card_fin]
  rw [hinv, ← mul_assoc, Complex.cpow_sub _ (j : ℂ) (coe_absDet_ne_zero k), Complex.cpow_natCast]
  push_cast
  ring

/-- **Invariance under the unipotent matrices of the `x` variable**: right translation of `W` by
`[[I, 0, 0], [y, I_j, 0], [0, 0, I]]` does not change `Ψ_j(s, W, W')`. -/
theorem localIntegral_comp_mul_blockEmbedding_one [MeasurableSpace (GL (Fin m) F)]
    [MeasurableSpace (Matrix (Fin j) (Fin m) F)] [MeasurableAdd (Matrix (Fin j) (Fin m) F)]
    (h : m + j < n) (ρ : Measure (UnipotentQuotient F m)) (μ : Measure (Matrix (Fin j) (Fin m) F))
    [μ.IsAddRightInvariant] (W : GL (Fin n) F → ℂ) (W' : GL (Fin m) F → ℂ) (s : ℂ)
    (y : Matrix (Fin j) (Fin m) F) :
    localIntegral h ρ μ (fun a ↦ W (a * blockEmbedding h.le 1 y)) W' s =
      localIntegral h ρ μ W W' s := by
  simp only [localIntegral_def, localIntegrand_def, blockEmbedding_mul_blockEmbedding_one]
  congr! 2 with q
  exact integral_add_right_eq_self (localIntegrand h W W' s q.out) y

/-! ### Convergence and holomorphy -/

section Convergence

variable [MeasurableSpace (GL (Fin m) F)] [MeasurableSpace (Matrix (Fin j) (Fin m) F)]
  (h : m + j < n) {ρ : Measure (UnipotentQuotient F m)} {μ : Measure (Matrix (Fin j) (Fin m) F)}
  {W : GL (Fin n) F → ℂ} {W' : GL (Fin m) F → ℂ}

omit [MeasurableSpace (GL (Fin m) F)] [MeasurableSpace (Matrix (Fin j) (Fin m) F)] in
private theorem localIntegrand_ofReal (σ : ℝ)
    (p : UnipotentQuotient F m × Matrix (Fin j) (Fin m) F) :
    localIntegrand h W W' σ p.1.out p.2 = W (blockEmbedding h.le p.1.out p.2) * W' p.1.out *
      ((absDet F m p.1.out : ℝ) ^ (σ - ((n : ℝ) - m) / 2) : ℝ) := by
  rw [localIntegrand_def, Complex.ofReal_cpow (NNReal.coe_nonneg _)]
  simp

/-- **Convergence on a half-plane.** If `Ψ_j(σ, W, W')` converges absolutely for every real
`σ > α`, then `Ψ_j(s, W, W')` converges absolutely for every `s` with `α < re s`. -/
theorem integrable_localIntegrand_of_forall_lt {α : ℝ}
    (hint : ∀ σ : ℝ, α < σ → Integrable (fun p : UnipotentQuotient F m × Matrix (Fin j) (Fin m) F ↦
      localIntegrand h W W' σ p.1.out p.2) (ρ.prod μ)) {s : ℂ} (hs : α < s.re) :
    Integrable (fun p : UnipotentQuotient F m × Matrix (Fin j) (Fin m) F ↦
      localIntegrand h W W' s p.1.out p.2) (ρ.prod μ) := by
  obtain ⟨σ₁, hα, hσ₁⟩ := exists_between hs
  have h₁ := hint σ₁ hα
  have h₂ := hint (s.re + 1) (by linarith)
  simp only [localIntegrand_ofReal] at h₁ h₂
  exact integrable_mul_cpow_of_re_mem_Icc (fun p ↦ absDet_pos _) (by linarith) h₁ h₂
    ⟨by simpa using hσ₁.le, by simp⟩

/-- **Holomorphy on a half-plane.** If `Ψ_j(σ, W, W')` converges absolutely for every real `σ > α`,
then `Ψ_j(s, W, W')` is holomorphic in `s` on `α < re s`. -/
theorem differentiableOn_localIntegral [SFinite ρ] [SFinite μ] {α : ℝ}
    (hint : ∀ σ : ℝ, α < σ → Integrable (fun p : UnipotentQuotient F m × Matrix (Fin j) (Fin m) F ↦
      localIntegrand h W W' σ p.1.out p.2) (ρ.prod μ)) :
    DifferentiableOn ℂ (localIntegral h ρ μ W W') {s | α < s.re} := by
  refine DifferentiableOn.congr (f := fun s ↦ ∫ p, localIntegrand h W W' s p.1.out p.2 ∂ρ.prod μ) ?_
    fun s hs ↦ localIntegral_eq_integral_prod _ _ _ _ _ _
      (integrable_localIntegrand_of_forall_lt h hint hs)
  -- Shift the exponent by `(n - m) / 2` to apply the result on Mellin-type integrals.
  have hd := differentiableOn_integral_mul_cpow (ρ.prod μ) (α := α - ((n : ℝ) - m) / 2)
    (F := fun p : UnipotentQuotient F m × Matrix (Fin j) (Fin m) F ↦
      W (blockEmbedding h.le p.1.out p.2) * W' p.1.out)
    (a := fun p ↦ (absDet F m p.1.out : ℝ)) (fun p ↦ absDet_pos _) fun σ hσ ↦ by
      refine (hint (σ + ((n : ℝ) - m) / 2) (by linarith)).norm.congr (.of_forall fun p ↦ ?_)
      dsimp only
      rw [localIntegrand_ofReal, add_sub_cancel_right, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg (NNReal.coe_nonneg _) _)]
  exact DifferentiableOn.comp (f := fun s : ℂ ↦ s - ((n : ℂ) - m) / 2) hd
    (differentiable_id.sub_const _).differentiableOn fun s hs ↦ by simpa using hs

end Convergence

end TauCeti.RankinSelberg
