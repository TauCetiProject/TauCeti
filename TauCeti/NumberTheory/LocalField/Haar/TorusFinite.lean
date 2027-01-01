/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Equiv.Basic
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperUnitriangular.Quotient
public import TauCeti.MeasureTheory.Group.QuotientMeasure.Subgroup
public import TauCeti.MeasureTheory.Measure.Haar.DistribChar.AbsDet
public import TauCeti.NumberTheory.HeckeRing.GLn.DiscreteValuationRing.Minuscule
public import TauCeti.NumberTheory.HeckeRing.GLn.LocalField
public import TauCeti.NumberTheory.LocalField.Uniformizer
import Mathlib.Data.Int.Interval
import Mathlib.Data.Pi.Interval
import TauCeti.Algebra.Polynomial.Reverse
import TauCeti.GroupTheory.Coset.Basic
import TauCeti.LinearAlgebra.End.Aeval
import TauCeti.LinearAlgebra.End.FunLeft
import TauCeti.MeasureTheory.Constructions.BorelSpace.OrbitQuotient
import TauCeti.NumberTheory.LocalField.Haar.AbsDet
import TauCeti.NumberTheory.LocalField.Haar.UpperUnitriangularQuotient
import TauCeti.NumberTheory.LocalField.Topology
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.UpperUnitriangular
import TauCeti.Topology.Instances.Matrix

/-!
# Rationality of integrals over `N \ GLₙ(F)`

Let `F` be a nonarchimedean local field with uniformizer `π` and residue field of order `q`, and `N`
the group of upper unitriangular matrices in `GLₘ₊₁(F)`. By the Iwasawa decomposition every matrix
is a product of an element of `N`, a matrix `diag(π ^ e)` with `e ∈ ℤ ^ (m + 1)`, and an element of
`GLₘ₊₁(𝒪[F])`. This file proves that the integral `∫ f(g) |det g| ^ s dg` over `N \ GLₘ₊₁(F)` is a
rational function of `q ^ (-s)` if `f` vanishes when some difference `eₖ - eₖ₊₁` is small, and is
finite under the torus when it is large. The second condition is a monic polynomial equation
`Q_k(S_k) f = 0`, for large `eₖ - eₖ₊₁`, where `S_k f(g) = f(a_k g)` is the left translation by
`a_k = diag(π, …, π, 1, …, 1)`, with `k + 1` entries `π`.

Left multiplication by `a_k` acts on `N \ GLₘ₊₁(F)` and multiplies the invariant measure by a
constant. So `Q_k(S_k)` multiplies the integral by `Q_k(c q ^ ((k + 1) s))`. After applying all the
operators `Q_k(S_k)`, which commute, one gets a function supported in finitely many of the cells
`N diag(π ^ e) GLₘ₊₁(𝒪[F])`. On a cell `|det g| ^ s` is constant, so the integral is a Laurent
polynomial in `q ^ (-s)`. The denominator depends only on the polynomials `Q_k`, which is how the
local Rankin–Selberg integrals of two representations get a common denominator. No formula for the
measure of the cells is needed.

## Main definitions

* `TauCeti.UpperUnitriangularQuotient.gap e k`: the difference `eₖ - eₖ₊₁`.
* `TauCeti.UpperUnitriangularQuotient.gapFilter π k l`: the filter on `GLₘ₊₁(F)` which expresses
  that `eₖ - eₖ₊₁` is large, or small.

## Main results

* `TauCeti.UpperUnitriangularQuotient.exists_forall_integral_aeval_funLeft_minusculeDiag`: the
  effect of a polynomial in `S_k` on the integral.
* `TauCeti.UpperUnitriangularQuotient.exists_forall_integral_mul_absDet_cpow_mul_eval_eq`:
  rationality, with a uniform denominator.

## References

* J. W. Cogdell, *Lectures on L-functions, converse theorems, and functoriality for GLₙ*, in
  *Lectures on Automorphic L-functions*, Fields Institute Monographs 20 (2004), Lecture 6,
  Proposition 6.3.
* H. Jacquet, I. I. Piatetski-Shapiro, J. A. Shalika, *Rankin–Selberg convolutions*, Amer. J. Math.
  105 (1983), 367–464, Theorem 2.7.
-/

public section

open Filter HeckeRing.GLn Matrix GeneralLinearGroup MeasureTheory Measure Polynomial ValuativeRel

namespace TauCeti.UpperUnitriangularQuotient

/-! ### The exponents of the Iwasawa decomposition -/

variable {m : ℕ}

/-- The difference `eₖ - eₖ₊₁` of consecutive exponents, where `eₘ₊₁ = 0`, so that the last
difference is `eₘ`. In `TauCeti.exponentGap`, which has the opposite sign, the last entry of `e`
does not occur on its own. -/
def gap (e : Fin (m + 1) → ℤ) (k : Fin (m + 1)) : ℤ :=
  e k - if h : (k : ℕ) + 1 < m + 1 then e ⟨k + 1, h⟩ else 0

theorem gap_def (e : Fin (m + 1) → ℤ) (k : Fin (m + 1)) :
    gap e k = e k - if h : (k : ℕ) + 1 < m + 1 then e ⟨k + 1, h⟩ else 0 := (rfl)

@[simp]
theorem gap_last (e : Fin (m + 1) → ℤ) : gap e (Fin.last m) = e (Fin.last m) := by simp [gap]

@[simp]
theorem gap_castSucc (e : Fin (m + 1) → ℤ) (i : Fin m) :
    gap e i.castSucc = e i.castSucc - e i.succ := by
  simp [gap, Fin.succ]

/-- Adding `1` to the exponents up to `j` adds `1` to the difference at `j` only. -/
theorem gap_add_ite (e : Fin (m + 1) → ℤ) (j k : Fin (m + 1)) :
    gap (fun i ↦ e i + if (i : ℕ) < j + 1 then 1 else 0) k = gap e k + if k = j then 1 else 0 := by
  simp only [gap, Fin.ext_iff]
  split_ifs <;> lia

/-- The exponents are determined by their consecutive differences. -/
theorem gap_injective : Function.Injective (gap (m := m)) := by
  refine fun e e' h ↦ funext fun i ↦ ?_
  induction i using Fin.reverseInduction with
  | last => simpa only [gap_last] using congrFun h (Fin.last m)
  | cast i ih =>
    have := congrFun h i.castSucc
    rw [gap_castSucc, gap_castSucc, ih] at this
    exact sub_left_injective this

variable {F : Type*} [Field F] [ValuativeRel F]

/-- The filter on `GLₘ₊₁(F)` along which the matrix is of the form `diag(π ^ e) κ`, for
`κ ∈ GLₘ₊₁(𝒪[F])`, with `eₖ - eₖ₊₁` tending along the filter `l` of `ℤ`. For `l = atTop` a property
holds eventually if it holds for all such matrices with `eₖ - eₖ₊₁` large. -/
def gapFilter (π : Fˣ) (k : Fin (m + 1)) (l : Filter ℤ) : Filter (GL (Fin (m + 1)) F) :=
  Filter.map (fun p : (Fin (m + 1) → ℤ) × integralGL 𝒪[F] F (Fin (m + 1)) ↦
    GeneralLinearGroup.diagonal (fun i ↦ π ^ p.1 i) * p.2) (comap (fun p ↦ gap p.1 k) l)

theorem eventually_gapFilter_iff {π : Fˣ} {k : Fin (m + 1)} {l : Filter ℤ}
    {p : GL (Fin (m + 1)) F → Prop} :
    (∀ᶠ g in gapFilter π k l, p g) ↔ ∀ᶠ x in l, ∀ e, gap e k = x →
      ∀ κ ∈ integralGL 𝒪[F] F (Fin (m + 1)),
        p (GeneralLinearGroup.diagonal (fun i ↦ π ^ e i) * κ) := by
  simp only [gapFilter, eventually_map, eventually_comap, Prod.forall, Subtype.forall]
  exact eventually_congr <| .of_forall fun x ↦
    ⟨fun h e he κ hκ ↦ h e κ hκ he, fun h e κ hκ he ↦ h e he κ hκ⟩

/-- A property holds eventually along `gapFilter π k atTop` if it holds when `eₖ - eₖ₊₁` is large.
-/
theorem eventually_gapFilter_atTop_iff {π : Fˣ} {k : Fin (m + 1)}
    {p : GL (Fin (m + 1)) F → Prop} :
    (∀ᶠ g in gapFilter π k atTop, p g) ↔ ∃ c : ℤ, ∀ e, c ≤ gap e k →
      ∀ κ ∈ integralGL 𝒪[F] F (Fin (m + 1)),
        p (GeneralLinearGroup.diagonal (fun i ↦ π ^ e i) * κ) := by
  rw [eventually_gapFilter_iff, eventually_atTop]
  exact exists_congr fun c ↦ ⟨fun h e he ↦ h _ he e rfl, fun h x hx e he ↦ h e (he ▸ hx)⟩

/-- A property holds eventually along `gapFilter π k atBot` if it holds when `eₖ - eₖ₊₁` is small.
-/
theorem eventually_gapFilter_atBot_iff {π : Fˣ} {k : Fin (m + 1)}
    {p : GL (Fin (m + 1)) F → Prop} :
    (∀ᶠ g in gapFilter π k atBot, p g) ↔ ∃ c : ℤ, ∀ e, gap e k ≤ c →
      ∀ κ ∈ integralGL 𝒪[F] F (Fin (m + 1)),
        p (GeneralLinearGroup.diagonal (fun i ↦ π ^ e i) * κ) := by
  rw [eventually_gapFilter_iff, eventually_atBot]
  exact exists_congr fun c ↦ ⟨fun h e he ↦ h _ he e rfl, fun h x hx e he ↦ h e (he ▸ hx)⟩

/-- Left multiplication by `diag(π, …, π, 1, …, 1)` adds `1` to one of the differences `eₖ - eₖ₊₁`
and does not change the others, so it preserves the filters `gapFilter π k atTop` and
`gapFilter π k atBot`. -/
theorem tendsto_minusculeDiag_mul_gapFilter (π : Fˣ) (j k : Fin (m + 1)) {l : Filter ℤ}
    (hl : Tendsto (· + 1) l l) :
    Tendsto (minusculeDiag π (m + 1) (j + 1) * ·) (gapFilter π k l) (gapFilter π k l) := by
  refine tendsto_iff_eventually.2 fun p hp ↦ ?_
  rw [eventually_gapFilter_iff] at hp ⊢
  have hl' : Tendsto (· + if k = j then (1 : ℤ) else 0) l l := by
    split_ifs
    · exact hl
    · simpa using! tendsto_id
  filter_upwards [hl'.eventually hp] with x hx e he κ hκ
  rw [← mul_assoc, minusculeDiag_mul_diagonal_zpow]
  exact hx _ (by rw [gap_add_ite, he]) κ hκ

/-! ### Translations under the integral -/

variable [TopologicalSpace F] [IsNonarchimedeanLocalField F]

variable (F) in
private theorem natCard_residueField_cpow_ne_zero (s : ℂ) : (Nat.card 𝓀[F] : ℂ) ^ s ≠ 0 :=
  Complex.cpow_ne_zero_iff.2 (.inl (Nat.cast_ne_zero.2 Nat.card_pos.ne'))

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- Polynomials in the left translation by `diag(π, …, π, 1, …, 1)` preserve the functions that are
left invariant under upper unitriangular matrices. -/
theorem aeval_funLeft_minusculeDiag_coe_mul (π : Fˣ) (k : Fin (m + 1)) (Q : ℂ[X])
    {f : GL (Fin (m + 1)) F → ℂ}
    (hf : ∀ (u : upperUnitriangularGroup (Fin (m + 1)) F) g, f (u * g) = f g)
    (u : upperUnitriangularGroup (Fin (m + 1)) F) (g : GL (Fin (m + 1)) F) :
    aeval (LinearMap.funLeft ℂ ℂ (minusculeDiag π (m + 1) (k + 1) * ·)) Q f (u * g) =
      aeval (LinearMap.funLeft ℂ ℂ (minusculeDiag π (m + 1) (k + 1) * ·)) Q f g := by
  let I : Submodule ℂ (GL (Fin (m + 1)) F → ℂ) :=
    { carrier := {f | ∀ (u : upperUnitriangularGroup (Fin (m + 1)) F) g, f (u * g) = f g}
      zero_mem' := fun _ _ ↦ rfl
      add_mem' := fun hf hg u g ↦ by simp [hf u g, hg u g]
      smul_mem' := fun c f hf u g ↦ by simp [hf u g] }
  refine aeval_apply_smul_mem_of_le_comap (q := I) hf Q _ (fun f hf u g ↦ ?_) u g
  have hu := (Subgroup.mem_normalizer_iff.1 (UpperUnitriangularGroup.diagGL_mem_normalizer
    fun i : Fin (m + 1) ↦ if (i : ℕ) < k + 1 then π else 1) u).1 u.property
  have := hf ⟨_, hu⟩ (minusculeDiag π (m + 1) (k + 1) * g)
  simpa only [LinearMap.funLeft_apply, minusculeDiag_def, mul_assoc, inv_mul_cancel_left]
    using this

/-- **The left translation by `diag(π, …, π, 1, …, 1)` under the integral.** It acts on the
integrals `∫ f |det| ^ s` over `N \ GLₘ₊₁(F)` as the scalar `c q ^ ((k + 1) s)`, for a constant
`c ≠ 0`. So a polynomial `Q` in this translation acts as `Q(c q ^ ((k + 1) s))`. -/
theorem exists_forall_integral_aeval_funLeft_minusculeDiag [MeasurableSpace (GL (Fin (m + 1)) F)]
    [BorelSpace (GL (Fin (m + 1)) F)] {π : Fˣ} (hπ : IsUniformizer F π)
    (ν : Measure (UpperUnitriangularQuotient (Fin (m + 1)) F)) [IsFiniteMeasureOnCompacts ν]
    [SMulInvariantMeasure (GL (Fin (m + 1)) F)ᵐᵒᵖ (UpperUnitriangularQuotient (Fin (m + 1)) F) ν]
    (k : Fin (m + 1)) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ (Q : ℂ[X]) (f : GL (Fin (m + 1)) F → ℂ),
      (∀ (u : upperUnitriangularGroup (Fin (m + 1)) F) g, f (u * g) = f g) → ∀ s : ℂ,
        Integrable (fun q : UpperUnitriangularQuotient (Fin (m + 1)) F ↦
          f q.out * ((absDet q.out : ℝ) : ℂ) ^ s) ν →
        Integrable (fun q : UpperUnitriangularQuotient (Fin (m + 1)) F ↦
          aeval (LinearMap.funLeft ℂ ℂ (minusculeDiag π (m + 1) (k + 1) * ·)) Q f q.out *
            ((absDet q.out : ℝ) : ℂ) ^ s) ν ∧
        ∫ q : UpperUnitriangularQuotient (Fin (m + 1)) F,
          aeval (LinearMap.funLeft ℂ ℂ (minusculeDiag π (m + 1) (k + 1) * ·)) Q f q.out *
            ((absDet q.out : ℝ) : ℂ) ^ s ∂ν =
          Q.eval (c * (((Nat.card 𝓀[F] : ℂ) ^ (-s)) ^ ((k : ℕ) + 1))⁻¹) *
            ∫ q : UpperUnitriangularQuotient (Fin (m + 1)) F,
              f q.out * ((absDet q.out : ℝ) : ℂ) ^ s ∂ν := by
  have hN : minusculeDiag π (m + 1) (k + 1) ∈
      Subgroup.normalizer (upperUnitriangularGroup (Fin (m + 1)) F : Set (GL (Fin (m + 1)) F)) := by
    rw [minusculeDiag_def]
    exact UpperUnitriangularGroup.diagGL_mem_normalizer _
  obtain ⟨c, hc, h⟩ := Subgroup.exists_forall_integral_normalizer_mul_eq_smul (ρ := ν) _ hN
  refine ⟨c, by exact_mod_cast hc, fun Q f hf s hint ↦ ?_⟩
  set S := LinearMap.funLeft ℂ ℂ (minusculeDiag π (m + 1) (k + 1) * · : GL (Fin (m + 1)) F → _)
  set lam : ℂ := c * (((Nat.card 𝓀[F] : ℂ) ^ (-s)) ^ ((k : ℕ) + 1))⁻¹ with hlam
  have hinv (Q : ℂ[X]) := aeval_funLeft_minusculeDiag_coe_mul π k Q hf
  have hdet (g : GL (Fin (m + 1)) F) : ((absDet g : ℝ) : ℂ) ^ s =
      (((Nat.card 𝓀[F] : ℂ) ^ (-s)) ^ ((k : ℕ) + 1))⁻¹ *
        ((absDet (minusculeDiag π (m + 1) (k + 1) * g) : ℝ) : ℂ) ^ s := by
    have hX : (Nat.card 𝓀[F] : ℂ) ^ (-s) ≠ 0 := natCard_residueField_cpow_ne_zero F _
    have := absDet_mul_cpow (minusculeDiag π (m + 1) (k + 1)) g s
    rw [absDet_minusculeDiag_cpow hπ k.isLt] at this
    exact (eq_inv_mul_iff_mul_eq₀ (pow_ne_zero _ hX)).2 this.symm
  induction Q using Polynomial.induction_on with
  | C a =>
    simp only [aeval_C, Module.algebraMap_end_apply, Pi.smul_apply, smul_eq_mul, mul_assoc, eval_C]
    exact ⟨hint.const_mul a, integral_const_mul _ _⟩
  | add p q hp hq =>
    simp only [map_add, LinearMap.add_apply, Pi.add_apply, add_mul, eval_add]
    exact ⟨hp.1.add hq.1, by rw [integral_add hp.1 hq.1, hp.2, hq.2]⟩
  | monomial n a ih =>
    obtain ⟨ih₁, ih₂⟩ := ih
    have hSa (g) : aeval S (C a * X ^ (n + 1)) f g =
        aeval S (C a * X ^ n) f (minusculeDiag π (m + 1) (k + 1) * g) := by
      rw [pow_succ', ← mul_assoc, mul_right_comm, mul_comm, map_mul, aeval_X, mul_apply_eq_comp]
      rfl
    have hQ := hinv (C a * X ^ n)
    set w := aeval S (C a * X ^ n) f
    obtain ⟨h₁, h₂⟩ := h (f := fun g ↦ w g * ((absDet g : ℝ) : ℂ) ^ s) fun u g ↦ by
      rw [hQ, map_mul, absDet_coe_upperUnitriangularGroup, one_mul]
    have hw (q : UpperUnitriangularQuotient (Fin (m + 1)) F) :
        aeval S (C a * X ^ (n + 1)) f q.out * ((absDet q.out : ℝ) : ℂ) ^ s =
        (((Nat.card 𝓀[F] : ℂ) ^ (-s)) ^ ((k : ℕ) + 1))⁻¹ *
          (w (minusculeDiag π (m + 1) (k + 1) * q.out) *
            ((absDet (minusculeDiag π (m + 1) (k + 1) * q.out) : ℝ) : ℂ) ^ s) := by
      rw [hSa, hdet q.out]
      ring
    simp only [hw]
    refine ⟨(h₁.2 ih₁).const_mul _, ?_⟩
    rw [integral_const_mul]
    refine (congrArg _ h₂).trans ?_
    rw [ih₂, NNReal.smul_def, Complex.real_smul]
    simp only [eval_mul, eval_C, eval_pow, eval_X, pow_succ lam]
    rw [hlam]
    ring

/-! ### Rationality -/

/-- For a monic polynomial `Q`, the function `x ↦ Q(c x⁻ʳ)` is a polynomial with constant term `1`,
up to a monomial. -/
private theorem exists_eval_zero_eq_one_forall_eval_eq {K : Type*} [Field K] {Q : K[X]}
    (hQ : Q.Monic) {c : K} (hc : c ≠ 0) {r : ℕ} (hr : r ≠ 0) :
    ∃ P : K[X], P.eval 0 = 1 ∧ ∃ a N, ∀ x ≠ 0, P.eval x = a * x ^ N * Q.eval (c * (x ^ r)⁻¹) := by
  refine ⟨Q.reverse.comp (C c⁻¹ * X ^ r), ?_, c⁻¹ ^ Q.natDegree, r * Q.natDegree, fun x hx ↦ ?_⟩
  · simp [hr, ← coeff_zero_eq_eval_zero, coeff_zero_reverse, hQ.leadingCoeff]
  · have h := eval₂_inv_reverse_mul_pow Q (RingHom.id K) (x := c * (x ^ r)⁻¹) (by positivity)
    simp only [eval₂_id] at h
    rw [← h]
    simp only [eval_comp, eval_mul, eval_C, eval_pow, eval_X, mul_inv, inv_inv, mul_pow, pow_mul,
      inv_pow]
    field_simp

/-- **Truncation.** Let `f` be finite under the torus. Applying the operators `Q k` for `k` in a
finite set `t` gives a function `h` that vanishes if `eₖ - eₖ₊₁` is large for some `k ∈ t`. Its
integral is that of `f`, multiplied by a function of `s` that does not depend on `f`. -/
private theorem exists_forall_exists_integral_eq_prod_mul [MeasurableSpace (GL (Fin (m + 1)) F)]
    [BorelSpace (GL (Fin (m + 1)) F)] {π : Fˣ} (hπ : IsUniformizer F π)
    (ν : Measure (UpperUnitriangularQuotient (Fin (m + 1)) F)) [IsFiniteMeasureOnCompacts ν]
    [SMulInvariantMeasure (GL (Fin (m + 1)) F)ᵐᵒᵖ (UpperUnitriangularQuotient (Fin (m + 1)) F) ν] :
    ∃ c : Fin (m + 1) → ℂ, (∀ k, c k ≠ 0) ∧
      ∀ (Q : Fin (m + 1) → ℂ[X]) {f : GL (Fin (m + 1)) F → ℂ},
      (∀ (u : upperUnitriangularGroup (Fin (m + 1)) F) g, f (u * g) = f g) →
      (∀ k, ∀ᶠ g in gapFilter π k atBot, f g = 0) →
      (∀ k : Fin (m + 1), ∀ᶠ g in gapFilter π k atTop,
        aeval (LinearMap.funLeft ℂ ℂ (minusculeDiag π (m + 1) (k + 1) * ·)) (Q k) f g = 0) →
      ∀ t : Finset (Fin (m + 1)), ∃ h : GL (Fin (m + 1)) F → ℂ,
        (∀ (u : upperUnitriangularGroup (Fin (m + 1)) F) g, h (u * g) = h g) ∧
        (∀ k, ∀ᶠ g in gapFilter π k atBot, h g = 0) ∧
        (∀ k ∈ t, ∀ᶠ g in gapFilter π k atTop, h g = 0) ∧
        (∀ k : Fin (m + 1), ∀ᶠ g in gapFilter π k atTop,
          aeval (LinearMap.funLeft ℂ ℂ (minusculeDiag π (m + 1) (k + 1) * ·)) (Q k) h g = 0) ∧
        ∀ s : ℂ, Integrable (fun q : UpperUnitriangularQuotient (Fin (m + 1)) F ↦
            f q.out * ((absDet q.out : ℝ) : ℂ) ^ s) ν →
          Integrable (fun q : UpperUnitriangularQuotient (Fin (m + 1)) F ↦
            h q.out * ((absDet q.out : ℝ) : ℂ) ^ s) ν ∧
          ∫ q : UpperUnitriangularQuotient (Fin (m + 1)) F,
            h q.out * ((absDet q.out : ℝ) : ℂ) ^ s ∂ν =
            (∏ k ∈ t, (Q k).eval (c k * (((Nat.card 𝓀[F] : ℂ) ^ (-s)) ^ ((k : ℕ) + 1))⁻¹)) *
              ∫ q : UpperUnitriangularQuotient (Fin (m + 1)) F,
                f q.out * ((absDet q.out : ℝ) : ℂ) ^ s ∂ν := by
  choose c hc htr using exists_forall_integral_aeval_funLeft_minusculeDiag hπ ν
  refine ⟨c, hc, fun Q f hf hbot htop t ↦ ?_⟩
  -- The operators commute and preserve the support conditions, so apply one after the other.
  induction t using Finset.cons_induction with
  | empty => exact ⟨f, hf, hbot, by simp, htop, fun s hs ↦ ⟨hs, by simp⟩⟩
  | cons j t hj ih =>
    obtain ⟨h, h₁, h₂, h₃, h₄, h₅⟩ := ih
    have hT (l : Filter ℤ) (hl : Tendsto (· + 1) l l) (k) (p : ℂ[X]) {w : GL (Fin (m + 1)) F → ℂ}
        (hw : ∀ᶠ g in gapFilter π k l, w g = 0) :=
      eventually_aeval_funLeft_eq_zero (tendsto_minusculeDiag_mul_gapFilter π j k hl) p hw
    have htop1 : Tendsto (· + (1 : ℤ)) atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_id
    have hbot1 : Tendsto (· + (1 : ℤ)) atBot atBot := tendsto_atBot_add_const_right _ _ tendsto_id
    refine ⟨aeval (LinearMap.funLeft ℂ ℂ (minusculeDiag π (m + 1) (j + 1) * ·)) (Q j) h,
      aeval_funLeft_minusculeDiag_coe_mul π j _ h₁, fun k ↦ hT _ hbot1 k _ (h₂ k),
      fun k hk ↦ ?_, fun k ↦ ?_, fun s hs ↦ ?_⟩
    · rcases Finset.mem_cons.1 hk with rfl | hk
      · exact h₄ k
      · exact hT _ htop1 k _ (h₃ k hk)
    · have hcomm : LinearMap.funLeft ℂ ℂ (minusculeDiag π (m + 1) (j + 1) * ·) ∘ₗ
          LinearMap.funLeft ℂ ℂ (minusculeDiag π (m + 1) (k + 1) * ·) =
          LinearMap.funLeft ℂ ℂ (minusculeDiag π (m + 1) (k + 1) * ·) ∘ₗ
            LinearMap.funLeft ℂ ℂ (minusculeDiag π (m + 1) (j + 1) * ·) := by
        ext w g
        simp [LinearMap.funLeft_apply, ← mul_assoc, (commute_minusculeDiag π π _ _ _).eq]
      have hcomm' := LinearMap.congr_fun (Module.End.aeval_comp_of_comp_eq
        (Module.End.aeval_comp_of_comp_eq hcomm (Q j)).symm (Q k)) h
      rw [LinearMap.comp_apply, LinearMap.comp_apply] at hcomm'
      rw [hcomm']
      exact hT _ htop1 k _ (h₄ k)
    · obtain ⟨h₆, h₇⟩ := h₅ s hs
      obtain ⟨h₈, h₉⟩ := htr j (Q j) h h₁ s h₆
      exact ⟨h₈, by rw [h₉, h₇, Finset.prod_cons, mul_assoc]⟩

/-- A left `N`-invariant function that vanishes if some `eₖ - eₖ₊₁` is small or large is supported
on finitely many cells of the Iwasawa decomposition. -/
private theorem exists_finset_forall_notMem_iwasawaCell_eq_zero {π : Fˣ} (hπ : IsUniformizer F π)
    {h : GL (Fin (m + 1)) F → ℂ}
    (hh : ∀ (u : upperUnitriangularGroup (Fin (m + 1)) F) g, h (u * g) = h g)
    (hbot : ∀ k, ∀ᶠ g in gapFilter π k atBot, h g = 0)
    (htop : ∀ k, ∀ᶠ g in gapFilter π k atTop, h g = 0) :
    ∃ E : Finset (Fin (m + 1) → ℤ), ∀ q : UpperUnitriangularQuotient (Fin (m + 1)) F,
      q ∉ ⋃ e ∈ E, iwasawaCell π e → h q.out = 0 := by
  simp only [eventually_gapFilter_atBot_iff] at hbot
  simp only [eventually_gapFilter_atTop_iff] at htop
  choose c hc using hbot
  choose d hd using htop
  have hfin : {e : Fin (m + 1) → ℤ | gap e ∈ Set.Icc c d}.Finite :=
    (Set.finite_Icc c d).preimage gap_injective.injOn
  refine ⟨hfin.toFinset, fun q hq ↦ ?_⟩
  obtain ⟨e, he⟩ := Set.mem_iUnion.1 ((Set.ext_iff.1 (iUnion_iwasawaCell hπ) q).2 trivial)
  obtain ⟨κ, hκ, rfl⟩ := mem_iwasawaCell.1 he
  have hmk : h (Quotient.mk _ (GeneralLinearGroup.diagonal (fun i ↦ π ^ e i) * κ) :
      UpperUnitriangularQuotient (Fin (m + 1)) F).out = _ :=
    QuotientGroup.apply_out_mk_rightRel (fun u hu ↦ hh ⟨u, hu⟩) _
  rw [hmk]
  by_contra hne
  refine hq (Set.mem_iUnion₂.2 ⟨e, hfin.mem_toFinset.2 ⟨fun k ↦ ?_, fun k ↦ ?_⟩, he⟩)
  · by_contra! hlt
    exact hne (hc k e hlt.le κ hκ)
  · by_contra! hlt
    exact hne (hd k e hlt.le κ hκ)

/-- The integral of a function that vanishes outside finitely many cells is a Laurent polynomial in
`q ^ (-s)`, since `|det g| ^ s` is constant on each cell. -/
private theorem exists_forall_integral_mul_absDet_cpow_mul_eq [MeasurableSpace (GL (Fin (m + 1)) F)]
    [BorelSpace (GL (Fin (m + 1)) F)] {π : Fˣ} (hπ : IsUniformizer F π)
    (ν : Measure (UpperUnitriangularQuotient (Fin (m + 1)) F))
    {h : GL (Fin (m + 1)) F → ℂ}
    (hh : ∀ (u : upperUnitriangularGroup (Fin (m + 1)) F) g, h (u * g) = h g)
    (hbot : ∀ k, ∀ᶠ g in gapFilter π k atBot, h g = 0)
    (htop : ∀ k, ∀ᶠ g in gapFilter π k atTop, h g = 0) :
    ∃ (R : ℂ[X]) (M : ℕ), ∀ s : ℂ,
      Integrable (fun q : UpperUnitriangularQuotient (Fin (m + 1)) F ↦
        h q.out * ((absDet q.out : ℝ) : ℂ) ^ s) ν →
      (∫ q : UpperUnitriangularQuotient (Fin (m + 1)) F,
        h q.out * ((absDet q.out : ℝ) : ℂ) ^ s ∂ν) * ((Nat.card 𝓀[F] : ℂ) ^ (-s)) ^ M =
          R.eval ((Nat.card 𝓀[F] : ℂ) ^ (-s)) := by
  obtain ⟨E, hsupp⟩ := exists_finset_forall_notMem_iwasawaCell_eq_zero hπ hh hbot htop
  have hdet (s : ℂ) (g : GL (Fin (m + 1)) F) :
      ((absDet (Quotient.mk _ g : UpperUnitriangularQuotient (Fin (m + 1)) F).out : ℝ) : ℂ) ^ s =
        ((absDet g : ℝ) : ℂ) ^ s :=
    QuotientGroup.apply_out_mk_rightRel (f := fun g ↦ ((absDet g : ℝ) : ℂ) ^ s) (fun u hu g ↦ by
      rw [map_mul, absDet_coe_upperUnitriangularGroup ⟨u, hu⟩, one_mul]) g
  let M : ℕ := ∑ e ∈ E, (∑ i, e i).natAbs
  refine ⟨∑ e ∈ E, C (∫ q in iwasawaCell π e, h q.out ∂ν) * X ^ ((∑ i, e i) + M).toNat, M,
    fun s hs ↦ ?_⟩
  have hX : (Nat.card 𝓀[F] : ℂ) ^ (-s) ≠ 0 := natCard_residueField_cpow_ne_zero F _
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := ⋃ e ∈ E, iwasawaCell π e)
      fun q hq ↦ by rw [hsupp q hq, zero_mul],
    integral_biUnion_finset _ (fun e _ ↦ (isCompact_iwasawaCell π e).measurableSet)
      (fun e _ e' _ hee ↦ pairwise_disjoint_iwasawaCell hπ hee) (fun e _ ↦ hs.integrableOn),
    Finset.sum_mul, eval_finsetSum]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  have hcell : ∫ q in iwasawaCell π e, h q.out * ((absDet q.out : ℝ) : ℂ) ^ s ∂ν =
      ∫ q in iwasawaCell π e, h q.out * ((Nat.card 𝓀[F] : ℂ) ^ (-s)) ^ ∑ i, e i ∂ν := by
    refine setIntegral_congr_fun (isCompact_iwasawaCell π e).measurableSet fun q hq ↦ ?_
    obtain ⟨κ, hκ, rfl⟩ := mem_iwasawaCell.1 hq
    exact congrArg (_ * ·) ((hdet s _).trans (absDet_diagonal_zpow_mul_cpow hπ e hκ s))
  have hM : ((∑ i, e i) + M).toNat = (∑ i, e i) + (M : ℤ) := by
    have := Finset.single_le_sum (f := fun e : Fin (m + 1) → ℤ ↦ (∑ i, e i).natAbs)
      (fun _ _ ↦ Nat.zero_le _) he
    lia
  rw [hcell, integral_mul_const, eval_mul, eval_C, eval_pow, eval_X, mul_assoc, ← zpow_natCast _ M,
    ← zpow_add₀ hX, ← hM, zpow_natCast, Int.toNat_natCast]

/-- **Rationality of integrals of functions that are finite under the torus.** Let `ν` be an
invariant measure on `N \ GLₘ₊₁(F)` and `Q k`, for `k ≤ m`, monic polynomials. There is a polynomial
`P` with constant term `1` such that `P(q ^ (-s)) ∫ f |det| ^ s` is a Laurent polynomial in
`q ^ (-s)`, where the integral converges absolutely, for every left `N`-invariant function `f` with
the following two properties. It vanishes at `diag(π ^ e) κ`, for `κ ∈ GLₘ₊₁(𝒪[F])`, if some
`eₖ - eₖ₊₁` is small; and for each `k` the polynomial `Q k` in the left translation by
`diag(π, …, π, 1, …, 1)`, with `k + 1` entries `π`, maps it to a function that vanishes if
`eₖ - eₖ₊₁` is large. The polynomial `P` depends only on `ν` and the `Q k`. -/
theorem exists_forall_integral_mul_absDet_cpow_mul_eval_eq [MeasurableSpace (GL (Fin (m + 1)) F)]
    [BorelSpace (GL (Fin (m + 1)) F)] {π : Fˣ} (hπ : IsUniformizer F π)
    (ν : Measure (UpperUnitriangularQuotient (Fin (m + 1)) F)) [IsFiniteMeasureOnCompacts ν]
    [SMulInvariantMeasure (GL (Fin (m + 1)) F)ᵐᵒᵖ (UpperUnitriangularQuotient (Fin (m + 1)) F) ν]
    {Q : Fin (m + 1) → ℂ[X]} (hQ : ∀ k, (Q k).Monic) :
    ∃ P : ℂ[X], P.eval 0 = 1 ∧ ∀ f : GL (Fin (m + 1)) F → ℂ,
      (∀ (u : upperUnitriangularGroup (Fin (m + 1)) F) g, f (u * g) = f g) →
      (∀ k, ∀ᶠ g in gapFilter π k atBot, f g = 0) →
      (∀ k : Fin (m + 1), ∀ᶠ g in gapFilter π k atTop,
        aeval (LinearMap.funLeft ℂ ℂ (minusculeDiag π (m + 1) (k + 1) * ·)) (Q k) f g = 0) →
      ∃ (R : ℂ[X]) (N : ℕ), ∀ s : ℂ,
        Integrable (fun q : UpperUnitriangularQuotient (Fin (m + 1)) F ↦
          f q.out * ((absDet q.out : ℝ) : ℂ) ^ s) ν →
        (∫ q : UpperUnitriangularQuotient (Fin (m + 1)) F,
          f q.out * ((absDet q.out : ℝ) : ℂ) ^ s ∂ν) * P.eval ((Nat.card 𝓀[F] : ℂ) ^ (-s)) *
            ((Nat.card 𝓀[F] : ℂ) ^ (-s)) ^ N = R.eval ((Nat.card 𝓀[F] : ℂ) ^ (-s)) := by
  obtain ⟨c, hc, htr⟩ := exists_forall_exists_integral_eq_prod_mul hπ ν
  choose P hP0 a N hP using fun k : Fin (m + 1) ↦
    exists_eval_zero_eq_one_forall_eval_eq (hQ k) (hc k) (k : ℕ).succ_ne_zero
  refine ⟨∏ k, P k, by simp [eval_prod, hP0], fun f hf hbot htop ↦ ?_⟩
  obtain ⟨h, hh, hhbot, hhtop, -, hhint⟩ := htr Q hf hbot htop Finset.univ
  obtain ⟨R, M, hR⟩ := exists_forall_integral_mul_absDet_cpow_mul_eq hπ ν hh hhbot fun k ↦
    hhtop k (Finset.mem_univ k)
  refine ⟨C (∏ k, a k) * X ^ (∑ k, N k) * R, M, fun s hs ↦ ?_⟩
  obtain ⟨h₁, h₂⟩ := hhint s hs
  have hX : (Nat.card 𝓀[F] : ℂ) ^ (-s) ≠ 0 := natCard_residueField_cpow_ne_zero F _
  simp only [eval_mul, eval_C, eval_pow, eval_X, ← hR s h₁, h₂, eval_prod, fun k ↦ hP k _ hX,
    Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  ring

end TauCeti.UpperUnitriangularQuotient
