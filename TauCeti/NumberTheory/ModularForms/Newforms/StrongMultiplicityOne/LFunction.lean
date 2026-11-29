/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.LSeries.DirichletContinuation
public import Mathlib.NumberTheory.ModularForms.LFunction
public import TauCeti.NumberTheory.ModularForms.Newforms.Eigenform
public import TauCeti.NumberTheory.ModularForms.Newforms.Newform
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
import TauCeti.NumberTheory.DirichletCharacter.Basic
import TauCeti.NumberTheory.LSeries.EulerProduct
import TauCeti.NumberTheory.ModularForms.LFunction.Basic
import TauCeti.NumberTheory.ModularForms.Newforms.Coefficient
import TauCeti.NumberTheory.ModularForms.Newforms.FullEigenform
import TauCeti.NumberTheory.ModularForms.Newforms.PeterssonAdjoint

/-!
# The L-functions of eigenforms with the same eigenvalues at almost all primes

Let `f` and `g` be normalized full Hecke eigenforms, for instance newforms, of the same weight `k`
and levels `N`, `M`, with nebentypes `χ` modulo `N` and `χ'` modulo `M`, extended by zero to
Dirichlet characters. Let `Q` be a common multiple of `N` and `M` such that `a_p(f) = a_p(g)` at
every prime `p ∤ Q`, and write `χ_Q`, `χ'_Q` for the nebentypes raised to level `Q`. Nothing is
assumed about the nebentypes. At a prime `p ∤ Q`, with `a = a_p`, `X = p^(-s)`, `w = 2s - k + 1`
and `Y = p^(k-1) X² = p^(-w)`, the Euler factors of `f` and `g` are `1 - a X + χ(p) Y` and
`1 - a X + χ'(p) Y`, and they may differ: when `a ≠ 0` the Petersson adjoint relation
`a = χ(p) conj a` forces `χ(p) = χ'(p)`, but when `a = 0` nothing relates `χ(p)` and `χ'(p)`. In
either case `a (χ(p) - χ'(p)) = 0`, and this is exactly the condition under which

`(1 - a X + χ(p) Y) (1 - χ(p) Y) (1 - χ'(p)² Y²)`
`  = (1 - a X + χ'(p) Y) (1 - χ'(p) Y) (1 - χ(p)² Y²)`.

The two sides are the local factors at `p` of the reciprocals of `L(f, s) L(w, χ_Q) L(2w, χ'_Q²)`
and of `L(g, s) L(w, χ'_Q) L(2w, χ_Q²)`, where `χ_Q(p) = χ(p)` and `χ'_Q(p) = χ'(p)`. Removing the
Euler factors of `f` and `g` at the primes dividing `Q` therefore gives an identity of Euler
products on the half-plane of absolute convergence,

`L(f, s) ∏_{p ∣ Q} E_p(f, s) L(w, χ_Q) L(2w, χ'_Q²)`
`  = L(g, s) ∏_{p ∣ Q} E_p(g, s) L(w, χ'_Q) L(2w, χ_Q²)`,

where `E_p(f, s) = 1 - a_p(f) p^(-s) + χ(p) p^(k-1) p^(-2s)` with the level-`N` character `χ`, so
that `χ(p) = 0` exactly at the primes dividing `N`. All the functions in it are entire, except the
Dirichlet L-functions of trivial characters at their pole, so the identity holds on all of `ℂ`
away from the points where `w = 1` or `2w = 1` and the character involved is trivial.

The identity is the input for separating the nebentypes analytically, which strong multiplicity
one across levels (Miyake, Theorem 4.6.19) needs when only the eigenvalues at the primes are
known. Both sides are products of L-functions with functional equations: Hecke's for
`L(f, s)` and `L(g, s)`, relating them to the conjugate newforms, and the classical ones for the
Dirichlet L-functions. Since `χ(-1) = χ'(-1) = (-1)^k` the gamma factors of the two sides agree.
The reflection `s ↦ k - s` sends `w` to `2 - w`, and the functional equation turns
`L(2 - w, χ_Q)` into `L(w - 1, χ_Q⁻¹)` up to elementary factors at the primes dividing `Q`.
Comparing the coefficients of the resulting Dirichlet series at `ℓ²`, for a prime `ℓ ∤ Q`, then
gives `χ(ℓ) = χ'(ℓ)`.

## Main results

* `HeckeRing.GL2.Eigenform.LSeries_mul_prod_mul_LFunction_mul_LFunction_eq`: the identity of
  Euler products on `Re s > (k + 1) / 2`, for normalized full eigenforms.
* `HeckeRing.GL2.Eigenform.L_mul_prod_mul_LFunction_mul_LFunction_eq`: the identity of the
  continuations, at every `s` where `w ≠ 1` or `χ`, `χ'` are nontrivial, and `2w ≠ 1` or
  `χ²`, `χ'²` are nontrivial.
* `HeckeRing.GL2.Newform.LSeries_mul_prod_mul_LFunction_mul_LFunction_eq` and
  `HeckeRing.GL2.Newform.L_mul_prod_mul_LFunction_mul_LFunction_eq`: the same for newforms.

## References

* [T. Miyake, *Modular forms*][miyake1989], Theorem 4.6.19, and §4.3 for the functional
  equations.
* [F. Diamond and J. Shurman, *A first course in modular forms*][diamondshurman2005], §5.9 for
  the Euler product.
-/

public section

open UpperHalfPlane LSeries DirichletCharacter CongruenceSubgroup Filter Topology

namespace HeckeRing.GL2.Eigenform

variable {N M Q : ℕ} [NeZero N] [NeZero M] [NeZero Q] {k : ℤ}

/-- The Euler product of `L(f, s) ∏_{p ∣ Q} E_p(f, s) L(w, χ_Q) L(2w, ψ²)` for a normalized full
eigenform `f` of nebentypus `χ`, raised to a multiple `Q` of its level, and a Dirichlet character
`ψ` modulo `Q`, where `w = 2s - k + 1`: at a prime `p ∤ Q` its local factor is the product of the
inverses of `E_p(f, s)`, `1 - χ(p) p^(-w)` and `1 - ψ(p)² p^(-2w)`, and at a prime `p ∣ Q` it is
`1`. -/
private theorem hasProd_mul_prod_mul_LFunction (f : Eigenform N k)
    (hf₁ : (qExpansion 1 f.toCuspForm).coeff 1 = 1) (hN : N ∣ Q)
    (ψ : DirichletCharacter ℂ Q) {s : ℂ} (hs : ((k : ℝ) + 1) / 2 < s.re) :
    HasProd (fun p : Nat.Primes ↦
        (if (p : ℕ).Coprime Q then
          (1 - (qExpansion 1 f.toCuspForm).coeff p * (p : ℂ) ^ (-s) +
            (MulChar.ofUnitHom f.χ : DirichletCharacter ℂ N) p * (p : ℂ) ^ (k - 1) *
              (p : ℂ) ^ (-2 * s))⁻¹ else 1) *
          (1 - changeLevel hN (MulChar.ofUnitHom f.χ) p * (p : ℂ) ^ (-(2 * s - k + 1)))⁻¹ *
          (1 - (ψ ^ 2) p * (p : ℂ) ^ (-(2 * (2 * s - k + 1))))⁻¹)
      (LSeries (fun n ↦ (qExpansion 1 f.toCuspForm).coeff n) s *
          (∏ p ∈ Q.primeFactors, (1 - (qExpansion 1 f.toCuspForm).coeff p * (p : ℂ) ^ (-s) +
            (MulChar.ofUnitHom f.χ : DirichletCharacter ℂ N) p * (p : ℂ) ^ (k - 1) *
              (p : ℂ) ^ (-2 * s))) *
          LFunction (changeLevel hN (MulChar.ofUnitHom f.χ)) (2 * s - k + 1) *
          LFunction (ψ ^ 2) (2 * (2 * s - k + 1))) := by
  have hsum := CuspForm.LSeriesSummable_qExpansion_coeff f.toCuspForm hs
  rw [strictWidthInfty_Gamma1] at hsum
  -- the coefficients prime to `Q` are those of `f` twisted by the trivial character modulo `Q`
  have hsumQ : LSeriesSummable
      (fun n ↦ if n.Coprime Q then (qExpansion 1 f.toCuspForm).coeff n else 0) s := by
    convert LSeriesSummable_mul (1 : DirichletCharacter ℂ Q) hsum using 1
    ext n
    simp [one_natCast]
  have hw : 1 < (2 * s - k + 1).re := by
    simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.intCast_re,
      Complex.one_re]
    norm_num
    linarith
  have hw₂ : 1 < (2 * (2 * s - k + 1)).re := by
    simp only [Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero]
    linarith
  -- the coefficients of `f` satisfy the hypotheses of the general Euler product
  have hmul : ∀ {m n : ℕ}, m ≠ 0 → n ≠ 0 → m.Coprime n →
      (qExpansion 1 f.toCuspForm).coeff (m * n) =
        (qExpansion 1 f.toCuspForm).coeff m * (qExpansion 1 f.toCuspForm).coeff n :=
    fun _ _ hmn ↦ f.qExpansion_coeff_mul hf₁ hmn
  have hrec : ∀ p : ℕ, p.Prime → ∀ r : ℕ,
      (qExpansion 1 f.toCuspForm).coeff (p ^ (r + 2)) =
        (qExpansion 1 f.toCuspForm).coeff p * (qExpansion 1 f.toCuspForm).coeff (p ^ (r + 1)) -
          (MulChar.ofUnitHom f.χ : DirichletCharacter ℂ N) p * (p : ℂ) ^ (k - 1) *
            (qExpansion 1 f.toCuspForm).coeff (p ^ r) :=
    fun p hp r ↦ by simpa [mul_assoc] using f.qExpansion_coeff_prime_pow_add_two hf₁ hp r
  rw [← TauCeti.LSeries.LSeries_coprime_eq_mul_prod_of_recurrence
    (c := fun p ↦ (MulChar.ofUnitHom f.χ : DirichletCharacter ℂ N) p * (p : ℂ) ^ (k - 1)) hmul
    (fun p hp r ↦ by simpa only [mul_assoc] using hrec p hp r) hsum (NeZero.ne Q),
    LFunction_eq_LSeries _ hw, LFunction_eq_LSeries _ hw₂]
  exact ((TauCeti.LSeries.LSeries_coprime_eulerProduct_hasProd_of_recurrence
    (c := fun p ↦ (MulChar.ofUnitHom f.χ : DirichletCharacter ℂ N) p * (p : ℂ) ^ (k - 1)) hf₁
    (fun hm hn _ _ hmn ↦ hmul hm hn hmn)
    (fun p hp _ r ↦ by simpa only [mul_assoc] using hrec p hp r) hsumQ).mul
    (DirichletCharacter.LSeries_eulerProduct_hasProd _ hw)).mul
    (DirichletCharacter.LSeries_eulerProduct_hasProd _ hw₂) |>.congr_fun
    fun p ↦ by simp only [mul_assoc]

omit [NeZero Q] in
/-- The local factors of `hasProd_mul_prod_mul_LFunction` for `f` paired with `χ'_Q` and for `g`
paired with `χ_Q` agree at every prime, when `a_p(f) = a_p(g)` at the primes `p ∤ Q`. At a prime
`p ∤ Q` this is the identity
`(1 - a X + u Y) (1 - u Y) (1 - v² Y²) = (1 - a X + v Y) (1 - v Y) (1 - u² Y²)`, where `u`, `v`
are the nebentypus values at `p`, which holds because `a (u - v) = 0`. -/
private theorem localFactor_eq (f : Eigenform N k) (g : Eigenform M k)
    (hf₁ : (qExpansion 1 f.toCuspForm).coeff 1 = 1) (hg₁ : (qExpansion 1 g.toCuspForm).coeff 1 = 1)
    (hN : N ∣ Q) (hM : M ∣ Q)
    (h : ∀ p : ℕ, p.Prime → p.Coprime Q →
      (qExpansion 1 f.toCuspForm).coeff p = (qExpansion 1 g.toCuspForm).coeff p)
    (s : ℂ) (p : Nat.Primes) :
    (if (p : ℕ).Coprime Q then
        (1 - (qExpansion 1 f.toCuspForm).coeff p * (p : ℂ) ^ (-s) +
          (MulChar.ofUnitHom f.χ : DirichletCharacter ℂ N) p * (p : ℂ) ^ (k - 1) *
            (p : ℂ) ^ (-2 * s))⁻¹ else 1) *
        (1 - changeLevel hN (MulChar.ofUnitHom f.χ) p * (p : ℂ) ^ (-(2 * s - k + 1)))⁻¹ *
        (1 - (changeLevel hM (MulChar.ofUnitHom g.χ) ^ 2) p *
          (p : ℂ) ^ (-(2 * (2 * s - k + 1))))⁻¹ =
      (if (p : ℕ).Coprime Q then
        (1 - (qExpansion 1 g.toCuspForm).coeff p * (p : ℂ) ^ (-s) +
          (MulChar.ofUnitHom g.χ : DirichletCharacter ℂ M) p * (p : ℂ) ^ (k - 1) *
            (p : ℂ) ^ (-2 * s))⁻¹ else 1) *
        (1 - changeLevel hM (MulChar.ofUnitHom g.χ) p * (p : ℂ) ^ (-(2 * s - k + 1)))⁻¹ *
        (1 - (changeLevel hN (MulChar.ofUnitHom f.χ) ^ 2) p *
          (p : ℂ) ^ (-(2 * (2 * s - k + 1))))⁻¹ := by
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr p.prop.ne_zero
  by_cases hpQ : (p : ℕ).Coprime Q
  swap
  · -- at a prime dividing `Q` every factor is `1`
    have h0 (χ : DirichletCharacter ℂ Q) : χ p = 0 :=
      MulChar.map_nonunit _ (mt (ZMod.isUnit_iff_coprime _ _).mp hpQ)
    simp only [ite_eq_right hpQ, h0, zero_mul, sub_zero, inv_one]
  -- at a prime `p ∤ Q` write `a = a_p`, `u = χ(p)`, `v = χ'(p)` and `Y = p^(-w)`
  have hpN := hpQ.coprime_dvd_right hN
  have hpM := hpQ.coprime_dvd_right hM
  set a := (qExpansion 1 f.toCuspForm).coeff p
  set u := (MulChar.ofUnitHom f.χ : DirichletCharacter ℂ N) p with hu
  set v := (MulChar.ofUnitHom g.χ : DirichletCharacter ℂ M) p with hv
  set X := (p : ℂ) ^ (-s)
  set Y := (p : ℂ) ^ (-(2 * s - k + 1)) with hY
  have hga : (qExpansion 1 g.toCuspForm).coeff p = a := (h p p.prop hpQ).symm
  have hYX : (p : ℂ) ^ (k - 1) * (p : ℂ) ^ (-2 * s) = Y := by
    rw [hY, ← Complex.cpow_intCast, ← Complex.cpow_add _ _ hp0]
    congr 1
    push_cast
    ring
  have hY2 : (p : ℂ) ^ (-(2 * (2 * s - k + 1))) = Y ^ 2 := by
    rw [hY, ← Complex.cpow_nat_mul]
    congr 1
    push_cast
    ring
  have hsq (χ : DirichletCharacter ℂ Q) : (χ ^ 2) p = χ p ^ 2 := MulChar.pow_apply' χ two_ne_zero _
  -- `a (u - v) = 0`: if `a ≠ 0`, the Petersson adjoint relation gives `u = v`
  have hav : a * (u - v) = 0 := by
    by_cases ha : a = 0
    · rw [ha, zero_mul]
    have hf := f.toEigenformAwayFromLevel.qExpansion_coeff_eq_eigenvalue
      (by rwa [toEigenformAwayFromLevel_toCuspForm]) ⟨p, p.prop.pos⟩ hpN
    have hg := g.toEigenformAwayFromLevel.qExpansion_coeff_eq_eigenvalue
      (by rwa [toEigenformAwayFromLevel_toCuspForm]) ⟨p, p.prop.pos⟩ hpM
    simp only [PNat.mk_coe, toEigenformAwayFromLevel_toCuspForm] at hf hg
    have := f.toEigenformAwayFromLevel.χ_unitOfCoprime_eq_of_eigenvalue_eq
      g.toEigenformAwayFromLevel p.prop hpN hpM (hf.symm.trans (hga.symm.trans hg)) (hf ▸ ha)
    simp only [toEigenformAwayFromLevel_χ] at this
    rw [hu, hv, ← ZMod.coe_unitOfCoprime _ hpN, ← ZMod.coe_unitOfCoprime _ hpM,
      MulChar.ofUnitHom_coe, MulChar.ofUnitHom_coe]
    exact mul_eq_zero_of_right _ (sub_eq_zero.mpr (congrArg Units.val this))
  simp only [ite_eq_left hpQ, changeLevel_natCast_of_coprime _ _ hpQ, hsq, hga, ← hu, ← hv,
    mul_assoc, hYX, hY2, ← mul_inv]
  congr 1
  linear_combination (X * Y * (1 - u * Y) * (1 - v * Y)) * hav

/-- **The Euler-product identity of two eigenforms with the same good eigenvalues.** Let `f`, `g`
be normalized full Hecke eigenforms of weight `k` and levels `N`, `M`, both dividing `Q`, with
`a_p(f) = a_p(g)` at every prime `p ∤ Q`. Let `χ`, `χ'` be their nebentypes, extended by zero to
Dirichlet characters modulo `N` and `M`, and `χ_Q`, `χ'_Q` these characters raised to level `Q`.
With `w = 2s - k + 1` and `E_p(f, s) = 1 - a_p(f) p^(-s) + χ(p) p^(k-1) p^(-2s)`, on
`Re s > (k + 1) / 2`

`L(f, s) ∏_{p ∣ Q} E_p(f, s) L(w, χ_Q) L(2w, χ'_Q²)`
`  = L(g, s) ∏_{p ∣ Q} E_p(g, s) L(w, χ'_Q) L(2w, χ_Q²)`.

No relation between the nebentypes is assumed. -/
theorem LSeries_mul_prod_mul_LFunction_mul_LFunction_eq (f : Eigenform N k) (g : Eigenform M k)
    (hf₁ : (qExpansion 1 f.toCuspForm).coeff 1 = 1) (hg₁ : (qExpansion 1 g.toCuspForm).coeff 1 = 1)
    (hN : N ∣ Q) (hM : M ∣ Q)
    (h : ∀ p : ℕ, p.Prime → p.Coprime Q →
      (qExpansion 1 f.toCuspForm).coeff p = (qExpansion 1 g.toCuspForm).coeff p)
    {s : ℂ} (hs : ((k : ℝ) + 1) / 2 < s.re) :
    LSeries (fun n ↦ (qExpansion 1 f.toCuspForm).coeff n) s *
        (∏ p ∈ Q.primeFactors, (1 - (qExpansion 1 f.toCuspForm).coeff p * (p : ℂ) ^ (-s) +
          (MulChar.ofUnitHom f.χ : DirichletCharacter ℂ N) p * (p : ℂ) ^ (k - 1) *
            (p : ℂ) ^ (-2 * s))) *
        LFunction (changeLevel hN (MulChar.ofUnitHom f.χ)) (2 * s - k + 1) *
        LFunction (changeLevel hM (MulChar.ofUnitHom g.χ) ^ 2) (2 * (2 * s - k + 1)) =
      LSeries (fun n ↦ (qExpansion 1 g.toCuspForm).coeff n) s *
        (∏ p ∈ Q.primeFactors, (1 - (qExpansion 1 g.toCuspForm).coeff p * (p : ℂ) ^ (-s) +
          (MulChar.ofUnitHom g.χ : DirichletCharacter ℂ M) p * (p : ℂ) ^ (k - 1) *
            (p : ℂ) ^ (-2 * s))) *
        LFunction (changeLevel hM (MulChar.ofUnitHom g.χ)) (2 * s - k + 1) *
        LFunction (changeLevel hN (MulChar.ofUnitHom f.χ) ^ 2) (2 * (2 * s - k + 1)) :=
  (hasProd_mul_prod_mul_LFunction f hf₁ hN (changeLevel hM (MulChar.ofUnitHom g.χ)) hs).unique
    ((hasProd_mul_prod_mul_LFunction g hg₁ hM (changeLevel hN (MulChar.ofUnitHom f.χ)) hs).congr_fun
      (localFactor_eq f g hf₁ hg₁ hN hM h s))

/-- The function `L(f, s) ∏_{p ∣ Q} E_p(f, s) L(w, χ) L(2w, ψ)` of
`L_mul_prod_mul_LFunction_mul_LFunction_eq`, with `w = 2s - k + 1`, is analytic wherever `w ≠ 1`
or `χ ≠ 1`, and `2w ≠ 1` or `ψ ≠ 1`. -/
private theorem analyticOnNhd_L_mul_prod_mul_LFunction_mul_LFunction (f : Eigenform N k)
    (hk : 0 < k) (χ ψ : DirichletCharacter ℂ Q) :
    AnalyticOnNhd ℂ (fun z ↦ ModularForm.L hk f.toCuspForm z *
        (∏ p ∈ Q.primeFactors, (1 - (qExpansion 1 f.toCuspForm).coeff p * (p : ℂ) ^ (-z) +
          (MulChar.ofUnitHom f.χ : DirichletCharacter ℂ N) p * (p : ℂ) ^ (k - 1) *
            (p : ℂ) ^ (-2 * z))) *
        LFunction χ (2 * z - k + 1) * LFunction ψ (2 * (2 * z - k + 1)))
      {z | (2 * z - k + 1 ≠ 1 ∨ χ ≠ 1) ∧ (2 * (2 * z - k + 1) ≠ 1 ∨ ψ ≠ 1)} := by
  refine DifferentiableOn.analyticOnNhd (fun z hz ↦ DifferentiableAt.differentiableWithinAt ?_)
    (((isOpen_ne_fun (by fun_prop) (by fun_prop)).union isOpen_const).inter
      ((isOpen_ne_fun (by fun_prop) (by fun_prop)).union isOpen_const))
  refine ((((CuspForm.differentiable_L hk f.toCuspForm) z).fun_mul
    (DifferentiableAt.fun_finsetProd fun p hp ↦ ?_)).fun_mul ?_).fun_mul ?_
  · have : NeZero (p : ℂ) := ⟨Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero⟩
    fun_prop
  · exact (differentiableAt_LFunction χ _ hz.1).comp z (by fun_prop)
  · exact (differentiableAt_LFunction ψ _ hz.2).comp z (by fun_prop)

omit [NeZero N] in
/-- A nontrivial power of a nebentypus stays nontrivial when zero-extended and raised to a
multiple `Q` of the level. -/
private theorem changeLevel_ofUnitHom_pow_ne_one (hN : N ∣ Q) {χ : (ZMod N)ˣ →* ℂˣ} {n : ℕ}
    (h : χ ^ n ≠ 1) : changeLevel hN (MulChar.ofUnitHom χ : DirichletCharacter ℂ N) ^ n ≠ 1 := by
  rwa [← map_pow, Ne, changeLevel_eq_one_iff, MulChar.ofUnitHom_eq,
    ← MulChar.mulEquivToUnitHom_symm_apply, ← map_pow, MulEquiv.map_eq_one_iff]

/-- Every set containing the complement of the two points `w = 1` and `2w = 1`, where
`w = 2z - k + 1`, is preconnected: that complement is connected and dense. -/
private theorem isPreconnected_of_subset (k : ℤ) {V : Set ℂ}
    (hV : {z : ℂ | 2 * z - k + 1 ≠ 1 ∧ 2 * (2 * z - k + 1) ≠ 1} ⊆ V) : IsPreconnected V := by
  set T : Set ℂ := {(k : ℂ) / 2, (2 * (k : ℂ) - 1) / 4}
  have hT : T.Countable := (Set.countable_singleton _).insert _
  have hUT : {z : ℂ | 2 * z - k + 1 ≠ 1 ∧ 2 * (2 * z - k + 1) ≠ 1} = Tᶜ := by
    ext z
    simp only [T, Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_insert_iff,
      Set.mem_singleton_iff, not_or]
    refine and_congr (not_congr ⟨fun h ↦ ?_, fun h ↦ ?_⟩) (not_congr ⟨fun h ↦ ?_, fun h ↦ ?_⟩)
    · linear_combination h / 2
    · rw [h]; ring
    · linear_combination h / 4
    · rw [h]; ring
  rw [hUT] at hV
  refine (hT.isConnected_compl_of_one_lt_rank (by simp)).isPreconnected.subset_closure hV ?_
  rw [(hT.dense_compl ℂ).closure_eq]
  exact Set.subset_univ _

/-- **The Euler-product identity of two eigenforms with the same good eigenvalues, continued to
`ℂ`.** Let `f`, `g` be normalized full Hecke eigenforms of positive weight `k` and levels `N`,
`M`, both dividing `Q`, with `a_p(f) = a_p(g)` at every prime `p ∤ Q`. Let `χ`, `χ'` be their
nebentypes, extended by zero to Dirichlet characters modulo `N` and `M`, and `χ_Q`, `χ'_Q` these
characters raised to level `Q`. With `w = 2s - k + 1` and
`E_p(f, s) = 1 - a_p(f) p^(-s) + χ(p) p^(k-1) p^(-2s)`,

`L(f, s) ∏_{p ∣ Q} E_p(f, s) L(w, χ_Q) L(2w, χ'_Q²)`
`  = L(g, s) ∏_{p ∣ Q} E_p(g, s) L(w, χ'_Q) L(2w, χ_Q²)`

for the entire continuations `ModularForm.L` and the continued Dirichlet L-functions, at every
`s` such that `w ≠ 1` unless both nebentypes are nontrivial, and `2w ≠ 1` unless both of their
squares are nontrivial. -/
theorem L_mul_prod_mul_LFunction_mul_LFunction_eq (f : Eigenform N k) (g : Eigenform M k)
    (hf₁ : (qExpansion 1 f.toCuspForm).coeff 1 = 1) (hg₁ : (qExpansion 1 g.toCuspForm).coeff 1 = 1)
    (hk : 0 < k) (hN : N ∣ Q) (hM : M ∣ Q)
    (h : ∀ p : ℕ, p.Prime → p.Coprime Q →
      (qExpansion 1 f.toCuspForm).coeff p = (qExpansion 1 g.toCuspForm).coeff p)
    {s : ℂ} (hs₁ : 2 * s - k + 1 ≠ 1 ∨ (f.χ ≠ 1 ∧ g.χ ≠ 1))
    (hs₂ : 2 * (2 * s - k + 1) ≠ 1 ∨ (f.χ ^ 2 ≠ 1 ∧ g.χ ^ 2 ≠ 1)) :
    ModularForm.L hk f.toCuspForm s *
        (∏ p ∈ Q.primeFactors, (1 - (qExpansion 1 f.toCuspForm).coeff p * (p : ℂ) ^ (-s) +
          (MulChar.ofUnitHom f.χ : DirichletCharacter ℂ N) p * (p : ℂ) ^ (k - 1) *
            (p : ℂ) ^ (-2 * s))) *
        LFunction (changeLevel hN (MulChar.ofUnitHom f.χ)) (2 * s - k + 1) *
        LFunction (changeLevel hM (MulChar.ofUnitHom g.χ) ^ 2) (2 * (2 * s - k + 1)) =
      ModularForm.L hk g.toCuspForm s *
        (∏ p ∈ Q.primeFactors, (1 - (qExpansion 1 g.toCuspForm).coeff p * (p : ℂ) ^ (-s) +
          (MulChar.ofUnitHom g.χ : DirichletCharacter ℂ M) p * (p : ℂ) ^ (k - 1) *
            (p : ℂ) ^ (-2 * s))) *
        LFunction (changeLevel hM (MulChar.ofUnitHom g.χ)) (2 * s - k + 1) *
        LFunction (changeLevel hN (MulChar.ofUnitHom f.χ) ^ 2) (2 * (2 * s - k + 1)) := by
  -- both sides are analytic off the points `w = 1` and `2w = 1` (at most), and they agree on
  -- the half-plane `Re s > k/2 + 1`
  set U : Set ℂ := {z | 2 * z - k + 1 ≠ 1 ∧ 2 * (2 * z - k + 1) ≠ 1}
  -- a point of the half-plane of absolute convergence
  set z₀ : ℂ := ((k + 2 : ℤ) : ℂ)
  have hz₀ : (k : ℝ) / 2 + 1 < z₀.re := by
    have : (0 : ℝ) < k := mod_cast hk
    rw [Complex.intCast_re]
    push_cast
    linarith
  have hz₀U : z₀ ∈ U := by
    refine ⟨?_, ?_⟩
    · rw [show 2 * z₀ - k + 1 = ((k + 5 : ℤ) : ℂ) by push_cast [z₀]; ring]
      exact_mod_cast (by omega : k + 5 ≠ 1)
    · rw [show 2 * (2 * z₀ - k + 1) = ((2 * k + 10 : ℤ) : ℂ) by push_cast [z₀]; ring]
      exact_mod_cast (by omega : 2 * k + 10 ≠ 1)
  have hne {L R : ℕ} [NeZero R] (hLR : L ∣ R) {χ : (ZMod L)ˣ →* ℂˣ} (hχ : χ ≠ 1) :
      changeLevel hLR (MulChar.ofUnitHom χ : DirichletCharacter ℂ L) ≠ 1 := by
    rwa [Ne, changeLevel_eq_one_iff, MulChar.ofUnitHom_eq, ← MulChar.mulEquivToUnitHom_symm_apply,
      MulEquiv.map_eq_one_iff]
  refine (analyticOnNhd_L_mul_prod_mul_LFunction_mul_LFunction f hk _ _ |>.mono
    Set.inter_subset_left).eqOn_of_preconnected_of_eventuallyEq
    (analyticOnNhd_L_mul_prod_mul_LFunction_mul_LFunction g hk _ _ |>.mono
      Set.inter_subset_right) (z₀ := z₀) ?_ ?_ ?_
    ⟨⟨hs₁.imp_right fun h ↦ hne hN h.1,
        hs₂.imp_right fun h ↦ changeLevel_ofUnitHom_pow_ne_one hM h.2⟩,
      ⟨hs₁.imp_right fun h ↦ hne hM h.2,
        hs₂.imp_right fun h ↦ changeLevel_ofUnitHom_pow_ne_one hN h.1⟩⟩
  · exact isPreconnected_of_subset k fun z hz ↦ ⟨⟨.inl hz.1, .inl hz.2⟩, ⟨.inl hz.1, .inl hz.2⟩⟩
  · exact ⟨⟨.inl hz₀U.1, .inl hz₀U.2⟩, ⟨.inl hz₀U.1, .inl hz₀U.2⟩⟩
  filter_upwards [(Complex.continuous_re.isOpen_preimage _ isOpen_Ioi).mem_nhds hz₀] with z hz
  have hz' : ((k : ℝ) + 1) / 2 < z.re := by
    have : (0 : ℝ) < k := mod_cast hk
    have : (k : ℝ) / 2 + 1 < z.re := hz
    linarith
  have hL {R : ℕ} [NeZero R] (F : Eigenform R k) :
      ModularForm.L hk F.toCuspForm z = LSeries (fun n ↦ (qExpansion 1 F.toCuspForm).coeff n) z :=
    by simpa using (CuspForm.LSeries_qExpansion_coeff_eq hk F.toCuspForm hz).symm
  simp only [hL]
  exact LSeries_mul_prod_mul_LFunction_mul_LFunction_eq f g hf₁ hg₁ hN hM h hz'

end HeckeRing.GL2.Eigenform

namespace HeckeRing.GL2.Newform

variable {N M Q : ℕ} [NeZero N] [NeZero M] [NeZero Q] {k : ℤ}

/-- **The Euler-product identity of two newforms with the same good eigenvalues.** Let `f`, `g`
be newforms of weight `k` and levels `N`, `M`, both dividing `Q`, with `a_p(f) = a_p(g)` at every
prime `p ∤ Q`. Let `χ`, `χ'` be their nebentypes, extended by zero to Dirichlet characters modulo
`N` and `M` (`Newform.dirichletLift`), and `χ_Q`, `χ'_Q` these characters raised to level `Q`.
With `w = 2s - k + 1` and `E_p(f, s) = 1 - a_p(f) p^(-s) + χ(p) p^(k-1) p^(-2s)`, on
`Re s > (k + 1) / 2`

`L(f, s) ∏_{p ∣ Q} E_p(f, s) L(w, χ_Q) L(2w, χ'_Q²)`
`  = L(g, s) ∏_{p ∣ Q} E_p(g, s) L(w, χ'_Q) L(2w, χ_Q²)`.

No relation between the nebentypes is assumed. -/
theorem LSeries_mul_prod_mul_LFunction_mul_LFunction_eq (f : Newform N k) (g : Newform M k)
    (hN : N ∣ Q) (hM : M ∣ Q)
    (h : ∀ p : ℕ, p.Prime → p.Coprime Q →
      (qExpansion 1 f.toCuspForm).coeff p = (qExpansion 1 g.toCuspForm).coeff p)
    {s : ℂ} (hs : ((k : ℝ) + 1) / 2 < s.re) :
    LSeries (fun n ↦ (qExpansion 1 f.toCuspForm).coeff n) s *
        (∏ p ∈ Q.primeFactors, (1 - (qExpansion 1 f.toCuspForm).coeff p * (p : ℂ) ^ (-s) +
          f.dirichletLift p * (p : ℂ) ^ (k - 1) * (p : ℂ) ^ (-2 * s))) *
        LFunction (changeLevel hN f.dirichletLift) (2 * s - k + 1) *
        LFunction (changeLevel hM g.dirichletLift ^ 2) (2 * (2 * s - k + 1)) =
      LSeries (fun n ↦ (qExpansion 1 g.toCuspForm).coeff n) s *
        (∏ p ∈ Q.primeFactors, (1 - (qExpansion 1 g.toCuspForm).coeff p * (p : ℂ) ^ (-s) +
          g.dirichletLift p * (p : ℂ) ^ (k - 1) * (p : ℂ) ^ (-2 * s))) *
        LFunction (changeLevel hM g.dirichletLift) (2 * s - k + 1) *
        LFunction (changeLevel hN f.dirichletLift ^ 2) (2 * (2 * s - k + 1)) := by
  simpa only [dirichletLift_def, toEigenform_toCuspForm, toEigenform_χ] using
    f.toEigenform.LSeries_mul_prod_mul_LFunction_mul_LFunction_eq g.toEigenform
      f.toEigenform_qExpansion_coeff_one g.toEigenform_qExpansion_coeff_one hN hM
      (by simpa only [toEigenform_toCuspForm] using h) hs

/-- **The Euler-product identity of two newforms with the same good eigenvalues, continued to
`ℂ`.** Let `f`, `g` be newforms of positive weight `k` and levels `N`, `M`, both dividing `Q`,
with `a_p(f) = a_p(g)` at every prime `p ∤ Q`. Let `χ`, `χ'` be their nebentypes, extended by zero
to Dirichlet characters modulo `N` and `M` (`Newform.dirichletLift`), and `χ_Q`, `χ'_Q` these
characters raised to level `Q`. With `w = 2s - k + 1` and
`E_p(f, s) = 1 - a_p(f) p^(-s) + χ(p) p^(k-1) p^(-2s)`,

`L(f, s) ∏_{p ∣ Q} E_p(f, s) L(w, χ_Q) L(2w, χ'_Q²)`
`  = L(g, s) ∏_{p ∣ Q} E_p(g, s) L(w, χ'_Q) L(2w, χ_Q²)`

for the entire continuations `ModularForm.L` and the continued Dirichlet L-functions, at every
`s` such that `w ≠ 1` unless both nebentypes are nontrivial, and `2w ≠ 1` unless both of their
squares are nontrivial. -/
theorem L_mul_prod_mul_LFunction_mul_LFunction_eq (f : Newform N k) (g : Newform M k)
    (hk : 0 < k) (hN : N ∣ Q) (hM : M ∣ Q)
    (h : ∀ p : ℕ, p.Prime → p.Coprime Q →
      (qExpansion 1 f.toCuspForm).coeff p = (qExpansion 1 g.toCuspForm).coeff p)
    {s : ℂ} (hs₁ : 2 * s - k + 1 ≠ 1 ∨ (f.χ ≠ 1 ∧ g.χ ≠ 1))
    (hs₂ : 2 * (2 * s - k + 1) ≠ 1 ∨ (f.χ ^ 2 ≠ 1 ∧ g.χ ^ 2 ≠ 1)) :
    ModularForm.L hk f.toCuspForm s *
        (∏ p ∈ Q.primeFactors, (1 - (qExpansion 1 f.toCuspForm).coeff p * (p : ℂ) ^ (-s) +
          f.dirichletLift p * (p : ℂ) ^ (k - 1) * (p : ℂ) ^ (-2 * s))) *
        LFunction (changeLevel hN f.dirichletLift) (2 * s - k + 1) *
        LFunction (changeLevel hM g.dirichletLift ^ 2) (2 * (2 * s - k + 1)) =
      ModularForm.L hk g.toCuspForm s *
        (∏ p ∈ Q.primeFactors, (1 - (qExpansion 1 g.toCuspForm).coeff p * (p : ℂ) ^ (-s) +
          g.dirichletLift p * (p : ℂ) ^ (k - 1) * (p : ℂ) ^ (-2 * s))) *
        LFunction (changeLevel hM g.dirichletLift) (2 * s - k + 1) *
        LFunction (changeLevel hN f.dirichletLift ^ 2) (2 * (2 * s - k + 1)) := by
  simpa only [dirichletLift_def, toEigenform_toCuspForm, toEigenform_χ] using
    f.toEigenform.L_mul_prod_mul_LFunction_mul_LFunction_eq g.toEigenform
      f.toEigenform_qExpansion_coeff_one g.toEigenform_qExpansion_coeff_one hk hN hM
      (by simpa only [toEigenform_toCuspForm] using h)
      (by simpa only [toEigenform_χ] using hs₁) (by simpa only [toEigenform_χ] using hs₂)

end HeckeRing.GL2.Newform
