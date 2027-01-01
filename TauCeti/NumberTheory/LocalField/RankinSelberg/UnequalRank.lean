/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Prod
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperUnitriangular.Quotient
public import TauCeti.MeasureTheory.Group.QuotientMeasure.Subgroup
public import TauCeti.NumberTheory.LocalField.RankinSelberg.Basic
public import TauCeti.RepresentationTheory.Whittaker.Function
import TauCeti.Analysis.Complex.ParametricIntegralHolomorphy
import TauCeti.GroupTheory.Coset.Basic
import TauCeti.MeasureTheory.Measure.Haar.DistribChar.LinearEquiv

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
on a half-plane is a hypothesis here. Over a nonarchimedean local field, for the Whittaker functions
of finitely generated admissible representations and `ψ ≠ 1`, it is the theorem
`TauCeti.RankinSelberg.exists_forall_integrable_unequalRankIntegrand`.
Except for the change of variables under `GLₘ`, the results hold over any locally compact
commutative ring `F`.

## Main definitions

* `TauCeti.RankinSelberg.unequalRankIntegrand`, `TauCeti.RankinSelberg.unequalRankIntegral`:
  the integrand and the integral.

## Main results

* `TauCeti.RankinSelberg.unequalRankIntegrand_coe_mul`,
  `TauCeti.RankinSelberg.unequalRankIntegrand_out_mk`: the integrand is a function on `N \ GLₘ(F)`.
* `TauCeti.RankinSelberg.unequalRankIntegral_add_left`,
  `TauCeti.RankinSelberg.unequalRankIntegral_add_right`
  and the `const_smul` lemmas: additivity for absolutely convergent integrals, and homogeneity, in
  `W` and `W'`.
* `TauCeti.RankinSelberg.unequalRankIntegral_absDet_cpow_mul_left`: twisting by `|det| ^ t`
  translates `s` to `s + t`.
* `TauCeti.RankinSelberg.unequalRankIntegral_comp_mul_right`: translating `W` by `diag(k, I)`
  and `W'` by `k` multiplies the integral by `|det k| ^ ((n - m) / 2 - s - j)`.
* `TauCeti.RankinSelberg.differentiableOn_unequalRankIntegral`: holomorphy on a half-plane of
  absolute convergence.

## References

* J. W. Cogdell, *Lectures on L-functions, converse theorems, and functoriality for GLₙ*, in
  *Lectures on Automorphic L-functions*, Fields Institute Monographs 20 (2004), Lectures 6 and 8.
* H. Jacquet, I. I. Piatetski-Shapiro, J. A. Shalika, *Rankin–Selberg convolutions*, Amer. J. Math.
  105 (1983), 367–464.
-/

public section
noncomputable section

open Matrix GeneralLinearGroup MeasureTheory Measure

open scoped NNReal

namespace TauCeti.RankinSelberg

variable {F : Type*} [CommRing F] [TopologicalSpace F] [IsTopologicalRing F]
  [LocallyCompactSpace F]
  {m j n : ℕ}

/-! ### The integrand -/

/-- The integrand `W([[g, 0, 0], [x, I_j, 0], [0, 0, I]]) W'(g) |det g| ^ (s - (n - m) / 2)` of the
local Rankin–Selberg integral `Ψ_j(s, W, W')`. The hypothesis `m + j < n` is the condition
`0 ≤ j ≤ n - m - 1` on the auxiliary index. -/
def unequalRankIntegrand (h : m + j < n) (W : GL (Fin n) F → ℂ) (W' : GL (Fin m) F → ℂ) (s : ℂ)
    (g : GL (Fin m) F) (x : Matrix (Fin j) (Fin m) F) : ℂ :=
  W (blockEmbedding h.le g x) * W' g * ((absDet g : ℝ) : ℂ) ^ (s - ((n : ℂ) - m) / 2)

theorem unequalRankIntegrand_def (h : m + j < n) (W : GL (Fin n) F → ℂ) (W' : GL (Fin m) F → ℂ)
    (s : ℂ) (g : GL (Fin m) F) (x : Matrix (Fin j) (Fin m) F) :
    unequalRankIntegrand h W W' s g x =
      W (blockEmbedding h.le g x) * W' g * ((absDet g : ℝ) : ℂ) ^ (s - ((n : ℂ) - m) / 2) :=
  (rfl)

/-- The integrand of right translates: replacing `W` by `W(· diag(k, I))` and `W'` by `W'(· k)`
amounts to replacing `(g, x)` by `(g k, x k)`, up to a power of `|det k|`. -/
theorem unequalRankIntegrand_comp_mul_right (h : m + j < n) (W : GL (Fin n) F → ℂ)
    (W' : GL (Fin m) F → ℂ) (s : ℂ) (k g : GL (Fin m) F) (x : Matrix (Fin j) (Fin m) F) :
    unequalRankIntegrand h (fun a ↦ W (a * stabilizeGL F ((Nat.le_add_right m j).trans h.le) k))
        (fun a ↦ W' (a * k)) s g x =
      ((absDet k : ℝ) : ℂ) ^ (((n : ℂ) - m) / 2 - s) *
        unequalRankIntegrand h W W' s (g * k) (x * (k : Matrix (Fin m) (Fin m) F)) := by
  rw [unequalRankIntegrand_def, unequalRankIntegrand_def, blockEmbedding_mul_stabilizeGL,
    absDet_mul_cpow, ← neg_sub s, Complex.cpow_neg,
    eq_inv_mul_iff_mul_eq₀ (Complex.cpow_ne_zero_iff.2 (.inl (coe_absDet_ne_zero k)))]
  ring

/-- **The integrand is well defined on `N \ GLₘ(F)`**: if `W` and `W'` are Whittaker functions for
opposite characters, it is invariant under left multiplication of `g` by upper-unitriangular
matrices. -/
theorem unequalRankIntegrand_coe_mul {m n : ℕ} (h : m + 1 + j < n + 1) {ψ : AddChar F ℂ}
    {W : GL (Fin (n + 1)) F → ℂ} {W' : GL (Fin (m + 1)) F → ℂ}
    (hW : IsWhittakerFunction ψ W) (hW' : IsWhittakerFunction ψ⁻¹ W') (s : ℂ)
    (u : upperUnitriangularGroup (Fin (m + 1)) F) (g : GL (Fin (m + 1)) F)
    (x : Matrix (Fin j) (Fin (m + 1)) F) :
    unequalRankIntegrand h W W' s (u * g) x = unequalRankIntegrand h W W' s g x := by
  rw [unequalRankIntegrand_def, unequalRankIntegrand_def, ← stabilizeGL_mul_blockEmbedding,
    hW.mul_apply_mul hW', map_mul, absDet_coe_upperUnitriangularGroup, one_mul]

/-- The integrand of the local integral for `m < n` takes the same value at `g` and at the
representative of the coset `N g`. -/
theorem unequalRankIntegrand_out_mk {m n : ℕ} (h : m + 1 + j < n + 1) {ψ : AddChar F ℂ}
    {W : GL (Fin (n + 1)) F → ℂ} {W' : GL (Fin (m + 1)) F → ℂ} (hW : IsWhittakerFunction ψ W)
    (hW' : IsWhittakerFunction ψ⁻¹ W') (s : ℂ) (g : GL (Fin (m + 1)) F)
    (x : Matrix (Fin j) (Fin (m + 1)) F) :
    unequalRankIntegrand h W W' s
        (Quotient.mk _ g : UpperUnitriangularQuotient (Fin (m + 1)) F).out x =
      unequalRankIntegrand h W W' s g x :=
  QuotientGroup.apply_out_mk_rightRel (f := fun g ↦ unequalRankIntegrand h W W' s g x)
    (fun u hu g ↦ unequalRankIntegrand_coe_mul h hW hW' s ⟨u, hu⟩ g x) g

/-! ### The integral -/

section Integral

variable [MeasurableSpace (GL (Fin m) F)] [MeasurableSpace (Matrix (Fin j) (Fin m) F)]

/-- The **local Rankin–Selberg integral** of `GLₙ × GLₘ` for `m < n` and `0 ≤ j ≤ n - m - 1`,
`Ψ_j(s, W, W') = ∫_{N \ GLₘ} ∫_{Mat_{j,m}} W([[g, 0, 0], [x, I_j, 0], [0, 0, I]]) W'(g)
|det g| ^ (s - (n - m) / 2) dx dg`,
for a measure `ρ` on `N \ GLₘ(F)` and a measure `μ` on the `j × m` matrices. A coset `q` enters
through the representative `q.out`; for Whittaker functions of opposite characters the integrand
does not depend on it (`unequalRankIntegrand_coe_mul`). These are Mathlib's Bochner integrals, which
are `0` for functions that are not integrable. -/
def unequalRankIntegral (h : m + j < n) (ρ : Measure (UpperUnitriangularQuotient (Fin m) F))
    (μ : Measure (Matrix (Fin j) (Fin m) F)) (W : GL (Fin n) F → ℂ) (W' : GL (Fin m) F → ℂ)
    (s : ℂ) : ℂ :=
  ∫ q, ∫ x, unequalRankIntegrand h W W' s q.out x ∂μ ∂ρ

variable (h : m + j < n) (ρ : Measure (UpperUnitriangularQuotient (Fin m) F))
  (μ : Measure (Matrix (Fin j) (Fin m) F)) (W : GL (Fin n) F → ℂ) (W' : GL (Fin m) F → ℂ) (s : ℂ)

theorem unequalRankIntegral_def :
    unequalRankIntegral h ρ μ W W' s = ∫ q, ∫ x, unequalRankIntegrand h W W' s q.out x ∂μ ∂ρ :=
  (rfl)

/-- The integral as an integral over the product of `N \ GLₘ(F)` and the `j × m` matrices, when the
integrand is integrable there. -/
theorem unequalRankIntegral_eq_integral_prod [SFinite ρ] [SFinite μ]
    (hint : Integrable (fun p : UpperUnitriangularQuotient (Fin m) F × Matrix (Fin j) (Fin m) F ↦
      unequalRankIntegrand h W W' s p.1.out p.2) (ρ.prod μ)) :
    unequalRankIntegral h ρ μ W W' s = ∫ p, unequalRankIntegrand h W W' s p.1.out p.2 ∂ρ.prod μ :=
  (integral_prod _ hint).symm

/-! ### Bilinearity and twists -/

variable {W W' s} in
/-- If the integrand of `(W, W')` is the sum of two integrands that are integrable on the product,
then its integral is the sum of their integrals. -/
private theorem unequalRankIntegral_eq_add [SFinite ρ] [SFinite μ] {W₁ W₂ : GL (Fin n) F → ℂ}
    {W₁' W₂' : GL (Fin m) F → ℂ}
    (h₁ : Integrable (fun p : UpperUnitriangularQuotient (Fin m) F × Matrix (Fin j) (Fin m) F ↦
      unequalRankIntegrand h W₁ W₁' s p.1.out p.2) (ρ.prod μ))
    (h₂ : Integrable (fun p : UpperUnitriangularQuotient (Fin m) F × Matrix (Fin j) (Fin m) F ↦
      unequalRankIntegrand h W₂ W₂' s p.1.out p.2) (ρ.prod μ))
    (hadd : ∀ g x, unequalRankIntegrand h W W' s g x =
      unequalRankIntegrand h W₁ W₁' s g x + unequalRankIntegrand h W₂ W₂' s g x) :
    unequalRankIntegral h ρ μ W W' s =
      unequalRankIntegral h ρ μ W₁ W₁' s + unequalRankIntegral h ρ μ W₂ W₂' s := by
  rw [unequalRankIntegral_eq_integral_prod _ _ _ _ _ _ h₁,
    unequalRankIntegral_eq_integral_prod _ _ _ _ _ _ h₂,
    unequalRankIntegral_eq_integral_prod _ _ _ _ _ _
      ((h₁.add h₂).congr (.of_forall fun p ↦ (hadd _ _).symm)), ← integral_add h₁ h₂]
  simp only [hadd]

variable {W W' s} in
/-- The integral is additive in `W`, for absolutely convergent integrals. -/
theorem unequalRankIntegral_add_left [SFinite ρ] [SFinite μ] {W₂ : GL (Fin n) F → ℂ}
    (h₁ : Integrable (fun p : UpperUnitriangularQuotient (Fin m) F × Matrix (Fin j) (Fin m) F ↦
      unequalRankIntegrand h W W' s p.1.out p.2) (ρ.prod μ))
    (h₂ : Integrable (fun p : UpperUnitriangularQuotient (Fin m) F × Matrix (Fin j) (Fin m) F ↦
      unequalRankIntegrand h W₂ W' s p.1.out p.2) (ρ.prod μ)) :
    unequalRankIntegral h ρ μ (W + W₂) W' s =
      unequalRankIntegral h ρ μ W W' s + unequalRankIntegral h ρ μ W₂ W' s :=
  unequalRankIntegral_eq_add h ρ μ h₁ h₂ fun g x ↦ by
    simp only [unequalRankIntegrand_def, Pi.add_apply, add_mul]

variable {W W' s} in
/-- The integral is additive in `W'`, for absolutely convergent integrals. -/
theorem unequalRankIntegral_add_right [SFinite ρ] [SFinite μ] {W₂ : GL (Fin m) F → ℂ}
    (h₁ : Integrable (fun p : UpperUnitriangularQuotient (Fin m) F × Matrix (Fin j) (Fin m) F ↦
      unequalRankIntegrand h W W' s p.1.out p.2) (ρ.prod μ))
    (h₂ : Integrable (fun p : UpperUnitriangularQuotient (Fin m) F × Matrix (Fin j) (Fin m) F ↦
      unequalRankIntegrand h W W₂ s p.1.out p.2) (ρ.prod μ)) :
    unequalRankIntegral h ρ μ W (W' + W₂) s =
      unequalRankIntegral h ρ μ W W' s + unequalRankIntegral h ρ μ W W₂ s :=
  unequalRankIntegral_eq_add h ρ μ h₁ h₂ fun g x ↦ by
    simp only [unequalRankIntegrand_def, Pi.add_apply, mul_add, add_mul]

/-- The integral is homogeneous in `W`. -/
theorem unequalRankIntegral_const_smul_left (c : ℂ) :
    unequalRankIntegral h ρ μ (c • W) W' s = c * unequalRankIntegral h ρ μ W W' s := by
  simp only [unequalRankIntegral_def, unequalRankIntegrand_def, Pi.smul_apply, smul_eq_mul,
    mul_assoc, integral_const_mul]

/-- The integral is homogeneous in `W'`. -/
theorem unequalRankIntegral_const_smul_right (c : ℂ) :
    unequalRankIntegral h ρ μ W (c • W') s = c * unequalRankIntegral h ρ μ W W' s := by
  simp only [unequalRankIntegral_def, unequalRankIntegrand_def, Pi.smul_apply, smul_eq_mul,
    mul_assoc, mul_left_comm _ c, integral_const_mul]

/-- **Twisting `W` by `|det|ᵗ` translates `s` to `s + t`.** -/
theorem unequalRankIntegral_absDet_cpow_mul_left (t : ℂ) :
    unequalRankIntegral h ρ μ (fun a ↦ ((absDet a : ℝ) : ℂ) ^ t * W a) W' s =
      unequalRankIntegral h ρ μ W W' (s + t) := by
  simp only [unequalRankIntegral_def, unequalRankIntegrand_def, absDet_blockEmbedding,
    add_sub_right_comm s t, Complex.cpow_add _ _ (coe_absDet_ne_zero _)]
  congr! 4
  ring

/-- **Twisting `W'` by `|det|ᵗ` translates `s` to `s + t`.** -/
theorem unequalRankIntegral_absDet_cpow_mul_right (t : ℂ) :
    unequalRankIntegral h ρ μ W (fun a ↦ ((absDet a : ℝ) : ℂ) ^ t * W' a) s =
      unequalRankIntegral h ρ μ W W' (s + t) := by
  simp only [unequalRankIntegral_def, unequalRankIntegrand_def, add_sub_right_comm s t,
    Complex.cpow_add _ _ (coe_absDet_ne_zero _)]
  congr! 4
  ring

end Integral

/-- **The integral for `j = 0`** has no inner integration: it is
`∫_{N \ GLₘ} W(diag(g, I)) W'(g) |det g| ^ (s - (n - m) / 2) dg`, times the mass of the space of
`0 × m` matrices, which is a point. -/
theorem unequalRankIntegral_index_zero [MeasurableSpace (GL (Fin m) F)] (h : m + 0 < n)
    (ρ : Measure (UpperUnitriangularQuotient (Fin m) F))
    [MeasurableSpace (Matrix (Fin 0) (Fin m) F)] (μ : Measure (Matrix (Fin 0) (Fin m) F))
    (W : GL (Fin n) F → ℂ) (W' : GL (Fin m) F → ℂ) (s : ℂ) :
    unequalRankIntegral h ρ μ W W' s = μ.real Set.univ *
      ∫ q, W (stabilizeGL F ((Nat.le_add_right m 0).trans h.le) q.out) * W' q.out *
        ((absDet q.out : ℝ) : ℂ) ^ (s - ((n : ℂ) - m) / 2) ∂ρ := by
  have hx (x : Matrix (Fin 0) (Fin m) F) : x = 0 := Subsingleton.elim x 0
  simp only [unequalRankIntegral_def, unequalRankIntegrand_def, hx, blockEmbedding_zero,
    integral_const, Complex.real_smul, integral_const_mul]

/-! ### Translation -/

/-- **Equivariance under `GLₘ`**: right translation of `W` by `diag(k, I)` and of `W'` by `k`
multiplies `Ψ_j(s, W, W')` by `|det k| ^ ((n - m) / 2 - s - j)`. The term `j` comes from the change
of variables `x ↦ x k` on the `j × m` matrices. -/
theorem unequalRankIntegral_comp_mul_right {F : Type*} [Field F] [TopologicalSpace F]
    [IsTopologicalRing F] [LocallyCompactSpace F] [SecondCountableTopology F] {m n : ℕ}
    [MeasurableSpace (GL (Fin (m + 1)) F)] [MeasurableMul (GL (Fin (m + 1)) F)]
    [MeasurableSpace (Matrix (Fin j) (Fin (m + 1)) F)] [BorelSpace (Matrix (Fin j) (Fin (m + 1)) F)]
    (h : m + 1 + j < n + 1)
    (ρ : Measure (UpperUnitriangularQuotient (Fin (m + 1)) F))
    [SMulInvariantMeasure (GL (Fin (m + 1)) F)ᵐᵒᵖ (UpperUnitriangularQuotient (Fin (m + 1)) F) ρ]
    (μ : Measure (Matrix (Fin j) (Fin (m + 1)) F)) [μ.IsAddHaarMeasure] {ψ : AddChar F ℂ}
    {W : GL (Fin (n + 1)) F → ℂ} {W' : GL (Fin (m + 1)) F → ℂ} (hW : IsWhittakerFunction ψ W)
    (hW' : IsWhittakerFunction ψ⁻¹ W') (s : ℂ) (k : GL (Fin (m + 1)) F) :
    unequalRankIntegral h ρ μ (fun a ↦ W (a * stabilizeGL F ((Nat.le_add_right _ j).trans h.le) k))
        (fun a ↦ W' (a * k)) s =
      ((absDet k : ℝ) : ℂ) ^ (((n : ℂ) - m) / 2 - s - j) *
        unequalRankIntegral h ρ μ W W' s := by
  have hinv := Subgroup.integral_out_mul_eq_self _ ρ
    (f := fun g ↦ ∫ x, unequalRankIntegrand h W W' s g x ∂μ)
    (fun u g ↦ by simp only [unequalRankIntegrand_coe_mul h hW hW']) k
  have hexp : (((n + 1 : ℕ) : ℂ) - ((m + 1 : ℕ) : ℂ)) / 2 = ((n : ℂ) - m) / 2 := by
    push_cast
    ring
  simp only [unequalRankIntegral_def, unequalRankIntegrand_comp_mul_right, integral_const_mul, hexp,
    GeneralLinearGroup.integral_comp_mul_right_addHaar k μ (unequalRankIntegrand h W W' s _),
    ← absDet_apply, NNReal.smul_def, Complex.real_smul, Fintype.card_fin]
  rw [hinv, ← mul_assoc, Complex.cpow_sub _ (j : ℂ) (coe_absDet_ne_zero k), Complex.cpow_natCast]
  push_cast
  ring

/-- **Invariance under the unipotent matrices of the `x` variable**: right translation of `W` by
`[[I, 0, 0], [y, I_j, 0], [0, 0, I]]` does not change `Ψ_j(s, W, W')`. -/
theorem unequalRankIntegral_comp_mul_blockEmbedding_one [MeasurableSpace (GL (Fin m) F)]
    [MeasurableSpace (Matrix (Fin j) (Fin m) F)] [MeasurableAdd (Matrix (Fin j) (Fin m) F)]
    (h : m + j < n) (ρ : Measure (UpperUnitriangularQuotient (Fin m) F))
    (μ : Measure (Matrix (Fin j) (Fin m) F))
    [μ.IsAddRightInvariant] (W : GL (Fin n) F → ℂ) (W' : GL (Fin m) F → ℂ) (s : ℂ)
    (y : Matrix (Fin j) (Fin m) F) :
    unequalRankIntegral h ρ μ (fun a ↦ W (a * blockEmbedding h.le 1 y)) W' s =
      unequalRankIntegral h ρ μ W W' s := by
  simp only [unequalRankIntegral_def, unequalRankIntegrand_def,
    blockEmbedding_mul_blockEmbedding_one]
  congr! 2 with q
  simpa only [unequalRankIntegrand_def] using
    integral_add_right_eq_self (unequalRankIntegrand h W W' s q.out) y

/-! ### Convergence and holomorphy -/

section Convergence

variable [MeasurableSpace (GL (Fin m) F)] [MeasurableSpace (Matrix (Fin j) (Fin m) F)]
  (h : m + j < n) {ρ : Measure (UpperUnitriangularQuotient (Fin m) F)}
  {μ : Measure (Matrix (Fin j) (Fin m) F)}
  {W : GL (Fin n) F → ℂ} {W' : GL (Fin m) F → ℂ}

omit [MeasurableSpace (GL (Fin m) F)] [MeasurableSpace (Matrix (Fin j) (Fin m) F)] in
private theorem unequalRankIntegrand_ofReal (σ : ℝ)
    (p : UpperUnitriangularQuotient (Fin m) F × Matrix (Fin j) (Fin m) F) :
    unequalRankIntegrand h W W' σ p.1.out p.2 = W (blockEmbedding h.le p.1.out p.2) * W' p.1.out *
      ((absDet p.1.out : ℝ) ^ (σ - ((n : ℝ) - m) / 2) : ℝ) := by
  rw [unequalRankIntegrand_def, Complex.ofReal_cpow (NNReal.coe_nonneg _)]
  simp

/-- The hypothesis of absolute convergence, with the exponent shifted by `(n - m) / 2`. -/
private theorem integrable_mul_rpow_of_forall_lt {α : ℝ}
    (hint : ∀ σ : ℝ, α < σ → Integrable (fun p : UpperUnitriangularQuotient (Fin m) F ×
      Matrix (Fin j) (Fin m) F ↦ unequalRankIntegrand h W W' σ p.1.out p.2) (ρ.prod μ)) (σ : ℝ)
    (hσ : α - ((n : ℝ) - m) / 2 < σ) :
    Integrable (fun p : UpperUnitriangularQuotient (Fin m) F × Matrix (Fin j) (Fin m) F ↦
      W (blockEmbedding h.le p.1.out p.2) * W' p.1.out * ((absDet p.1.out : ℝ) ^ σ : ℝ))
      (ρ.prod μ) := by
  refine (hint (σ + ((n : ℝ) - m) / 2) (by linarith)).congr (.of_forall fun p ↦ ?_)
  dsimp only
  rw [unequalRankIntegrand_ofReal, add_sub_cancel_right]

/-- **Convergence on a half-plane.** If `Ψ_j(σ, W, W')` converges absolutely for every real
`σ > α`, then `Ψ_j(s, W, W')` converges absolutely for every `s` with `α < re s`. -/
theorem integrable_unequalRankIntegrand_of_forall_lt {α : ℝ}
    (hint : ∀ σ : ℝ, α < σ → Integrable (fun p : UpperUnitriangularQuotient (Fin m) F ×
      Matrix (Fin j) (Fin m) F ↦ unequalRankIntegrand h W W' σ p.1.out p.2) (ρ.prod μ))
    {s : ℂ} (hs : α < s.re) :
    Integrable (fun p : UpperUnitriangularQuotient (Fin m) F × Matrix (Fin j) (Fin m) F ↦
      unequalRankIntegrand h W W' s p.1.out p.2) (ρ.prod μ) := by
  simp only [unequalRankIntegrand_def]
  exact integrable_mul_cpow_of_lt_re (fun p ↦ NNReal.coe_pos.2 (absDet_pos _))
    (integrable_mul_rpow_of_forall_lt h hint) (by simpa using hs)

/-- **Holomorphy on a half-plane.** If `Ψ_j(σ, W, W')` converges absolutely for every real `σ > α`,
then `Ψ_j(s, W, W')` is holomorphic in `s` on `α < re s`. -/
theorem differentiableOn_unequalRankIntegral [SFinite ρ] [SFinite μ] {α : ℝ}
    (hint : ∀ σ : ℝ, α < σ → Integrable (fun p : UpperUnitriangularQuotient (Fin m) F ×
      Matrix (Fin j) (Fin m) F ↦ unequalRankIntegrand h W W' σ p.1.out p.2) (ρ.prod μ)) :
    DifferentiableOn ℂ (unequalRankIntegral h ρ μ W W') {s | α < s.re} := by
  refine DifferentiableOn.congr
    (f := fun s ↦ ∫ p, unequalRankIntegrand h W W' s p.1.out p.2 ∂ρ.prod μ) ?_
    fun s hs ↦ unequalRankIntegral_eq_integral_prod _ _ _ _ _ _
      (integrable_unequalRankIntegrand_of_forall_lt h hint hs)
  -- Shift the exponent by `(n - m) / 2` to apply the result on Mellin-type integrals.
  have hd := differentiableOn_integral_mul_cpow_of_forall_integrable
    (fun p ↦ NNReal.coe_pos.2 (absDet_pos _)) (integrable_mul_rpow_of_forall_lt h hint)
  simp only [unequalRankIntegrand_def]
  exact DifferentiableOn.comp (f := fun s : ℂ ↦ s - ((n : ℂ) - m) / 2) hd
    (differentiable_id.sub_const _).differentiableOn fun s hs ↦ by simpa using hs

end Convergence

end TauCeti.RankinSelberg
