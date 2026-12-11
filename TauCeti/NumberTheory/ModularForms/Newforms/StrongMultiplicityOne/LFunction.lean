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
public import TauCeti.NumberTheory.ModularForms.LFunction.Reflection
public import TauCeti.NumberTheory.DirichletCharacter.Conductor
public import TauCeti.NumberTheory.LSeries.SmoothFactor
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
import Mathlib.NumberTheory.LSeries.Nonvanishing
import TauCeti.NumberTheory.DirichletCharacter.Basic
import TauCeti.NumberTheory.LSeries.EulerProduct
import TauCeti.NumberTheory.ModularForms.LFunction.Basic
import TauCeti.NumberTheory.ModularForms.LFunction.EulerProduct
import TauCeti.NumberTheory.ModularForms.FiniteDimensional
import TauCeti.NumberTheory.DirichletCharacter.LFunction.Completed.Imprimitive
import TauCeti.Analysis.Analytic.IsolatedZeros
import TauCeti.Analysis.SpecialFunctions.Pow.EulerFactor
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
Dirichlet L-functions. For newforms, the identity at `k - s` and the identity of the conjugate
newforms at `s` are combined through Hecke's functional equations, which relate `L(f, k - s)` to
`L(f.conj, s)` with the factor `λ_f N^(s-k/2)` of the Fricke pseudo-eigenvalue; the newform
L-functions cancel. The reflection `s ↦ k - s` sends `w` to `2 - w`, and the functional equation
turns `L(2 - w, χ_Q)` into `L(w - 1, χ_Q⁻¹)` up to the root number, a power of the conductor and
Euler factors at the primes dividing `Q`; since `χ(-1) = χ'(-1) = (-1)^k` the gamma factors of
the two sides agree and cancel. In the resulting identity every L-function is a Dirichlet
L-function of a character modulo `Q`, given on `Re s > k / 2 + 1` by its absolutely convergent
Euler product over the primes not dividing `Q`, and everything else is a finite product of
Euler factors at the primes dividing `Q`. The coefficient at `ℓ^(-2s)`, for a prime `ℓ ∤ Q`, of
the product of these L-functions is `χ(ℓ)⁻¹ ℓ^k + χ'(ℓ)⁻¹ ℓ^(k-1)` on one side and
`χ'(ℓ)⁻¹ ℓ^k + χ(ℓ)⁻¹ ℓ^(k-1)` on the other, so separating these coefficients from the finitely
many factors at the primes dividing `Q` gives `χ(ℓ) = χ'(ℓ)`; that comparison is not made here.

## Main definitions

* `HeckeRing.GL2.Newform.smoothFactor`: the factor in front of the Dirichlet L-functions in the
  nebentypus identity, collecting constants, powers of the levels and conductors, and Euler
  factors at the primes dividing `Q`.

## Main results

* `HeckeRing.GL2.Eigenform.LSeries_mul_prod_mul_LFunction_mul_LFunction_eq`: the identity of
  Euler products on `Re s > (k + 1) / 2`, for normalized full eigenforms.
* `HeckeRing.GL2.Eigenform.L_mul_prod_mul_LFunction_mul_LFunction_eq`: the identity of the
  continuations, at every `s` where `w ≠ 1` or `χ`, `χ'` are nontrivial, and `2w ≠ 1` or
  `χ²`, `χ'²` are nontrivial.
* `HeckeRing.GL2.Newform.LSeries_mul_prod_mul_LFunction_mul_LFunction_eq` and
  `HeckeRing.GL2.Newform.L_mul_prod_mul_LFunction_mul_LFunction_eq`: the same for newforms.
* `HeckeRing.GL2.Newform.frickePseudoEigenvalue_mul_cpow_mul_prod_mul_prod_mul_LFunction_eq`: for
  newforms, on `Re s > k / 2 + 1`, the identity in which the newform L-functions have cancelled,
  leaving Dirichlet L-functions at `2 - w`, `4 - 2w`, `w` and `2w`.
* `HeckeRing.GL2.Newform.smoothFactor_mul_LFunction_eq`: the same after the functional equations
  of the Dirichlet L-functions at `2 - w` and `4 - 2w`, with every L-function in its half-plane of
  absolute convergence and the remaining factors collected in `Newform.smoothFactor`.
* `HeckeRing.GL2.Newform.isSmoothFactor_smoothFactor`: `Newform.smoothFactor` is `D^s` times a
  nonzero Dirichlet series supported on the `Q`-smooth numbers (`TauCeti.LSeries.IsSmoothFactor`).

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
  refine (analyticOnNhd_L_mul_prod_mul_LFunction_mul_LFunction f hk _ _ |>.mono
    Set.inter_subset_left).eqOn_of_preconnected_of_eventuallyEq
    (analyticOnNhd_L_mul_prod_mul_LFunction_mul_LFunction g hk _ _ |>.mono
      Set.inter_subset_right) (z₀ := z₀) ?_ ?_ ?_
    ⟨⟨hs₁.imp_right fun h ↦ by
          simpa only [pow_one] using (changeLevel_ofUnitHom_pow_eq_one_iff hN (n := 1)).not.mpr
            (by simpa only [pow_one] using h.1),
        hs₂.imp_right fun h ↦ (changeLevel_ofUnitHom_pow_eq_one_iff hM).not.mpr h.2⟩,
      ⟨hs₁.imp_right fun h ↦ by
          simpa only [pow_one] using (changeLevel_ofUnitHom_pow_eq_one_iff hM (n := 1)).not.mpr
            (by simpa only [pow_one] using h.2),
        hs₂.imp_right fun h ↦ (changeLevel_ofUnitHom_pow_eq_one_iff hN).not.mpr h.1⟩⟩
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

/-! ### Cancelling the newform L-functions -/

/-- The arguments of the Dirichlet L-functions in the identities below avoid `1` on the
half-plane `Re s > k / 2 + 1`, and those of the functional equations lie to the left of `0`. -/
private theorem ne_one_of_lt_re {k : ℤ} {s : ℂ} (hs : (k : ℝ) / 2 + 1 < s.re) :
    (k : ℂ) - 2 * s + 1 ≠ 1 ∧ 2 * ((k : ℂ) - 2 * s + 1) ≠ 1 ∧ 2 * s - k + 1 ≠ 1 ∧
      2 * (2 * s - k + 1) ≠ 1 ∧ 2 * s - k ≠ 1 ∧ 4 * s - 2 * k - 1 ≠ 1 ∧
      ((k : ℂ) - 2 * s + 1).re < 0 ∧ (2 * ((k : ℂ) - 2 * s + 1)).re < 0 ∧
      0 < (2 * s - k).re ∧ 0 < (4 * s - 2 * k - 1).re := by
  refine ⟨fun e ↦ ?_, fun e ↦ ?_, fun e ↦ ?_, fun e ↦ ?_, fun e ↦ ?_, fun e ↦ ?_, ?_, ?_, ?_,
    ?_⟩ <;>
  · try have := congrArg Complex.re e
    simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.intCast_re,
      Complex.re_ofNat, Complex.im_ofNat, Complex.one_re, zero_mul, sub_zero] at *
    linarith

/-- The identity of `Newform.frickePseudoEigenvalue_mul_cpow_mul_prod_mul_prod_mul_LFunction_eq`
at a point where `L(g, k - s) ≠ 0`. -/
private theorem frickePseudoEigenvalue_mul_cpow_mul_prod_mul_prod_mul_LFunction_eq_of_L_ne_zero
    (f : Newform N k) (g : Newform M k) (hN : N ∣ Q) (hM : M ∣ Q)
    (h : ∀ p : ℕ, p.Prime → p.Coprime Q →
      (qExpansion 1 f.toCuspForm).coeff p = (qExpansion 1 g.toCuspForm).coeff p) (hk : 0 < k)
    {s : ℂ} (hs : (k : ℝ) / 2 + 1 < s.re) (hgs : ModularForm.L hk g.toCuspForm ((k : ℂ) - s) ≠ 0) :
    f.frickePseudoEigenvalue * (N : ℂ) ^ (s - (k : ℂ) / 2) *
      (∏ p ∈ Q.primeFactors, (1 - (qExpansion 1 f.toCuspForm).coeff p * (p : ℂ) ^ (s - k) +
        f.dirichletLift p * (p : ℂ) ^ (k - 1) * (p : ℂ) ^ (2 * (s - k)))) *
      (∏ p ∈ Q.primeFactors, (1 - (qExpansion 1 g.conj.toCuspForm).coeff p * (p : ℂ) ^ (-s) +
        g.conj.dirichletLift p * (p : ℂ) ^ (k - 1) * (p : ℂ) ^ (-2 * s))) *
      LFunction (changeLevel hN f.dirichletLift) (k - 2 * s + 1) *
      LFunction (changeLevel hM g.dirichletLift ^ 2) (2 * (k - 2 * s + 1)) *
      LFunction (changeLevel hM g.conj.dirichletLift) (2 * s - k + 1) *
      LFunction (changeLevel hN f.conj.dirichletLift ^ 2) (2 * (2 * s - k + 1)) =
      g.frickePseudoEigenvalue * (M : ℂ) ^ (s - (k : ℂ) / 2) *
        (∏ p ∈ Q.primeFactors, (1 - (qExpansion 1 g.toCuspForm).coeff p * (p : ℂ) ^ (s - k) +
          g.dirichletLift p * (p : ℂ) ^ (k - 1) * (p : ℂ) ^ (2 * (s - k)))) *
        (∏ p ∈ Q.primeFactors, (1 - (qExpansion 1 f.conj.toCuspForm).coeff p * (p : ℂ) ^ (-s) +
          f.conj.dirichletLift p * (p : ℂ) ^ (k - 1) * (p : ℂ) ^ (-2 * s))) *
        LFunction (changeLevel hM g.dirichletLift) (k - 2 * s + 1) *
        LFunction (changeLevel hN f.dirichletLift ^ 2) (2 * (k - 2 * s + 1)) *
        LFunction (changeLevel hN f.conj.dirichletLift) (2 * s - k + 1) *
        LFunction (changeLevel hM g.conj.dirichletLift ^ 2) (2 * (2 * s - k + 1)) := by
  obtain ⟨h₁, h₂, h₃, h₄, -⟩ := ne_one_of_lt_re hs
  have e₁ : 2 * ((k : ℂ) - s) - k + 1 = k - 2 * s + 1 := by ring
  have e₂ : -2 * ((k : ℂ) - s) = 2 * (s - k) := by ring
  -- the Euler-product identity of `f`, `g` at `k - s`
  have hI := L_mul_prod_mul_LFunction_mul_LFunction_eq f g hk hN hM h (s := (k : ℂ) - s)
    (.inl (e₁ ▸ h₁)) (.inl (e₁ ▸ h₂))
  rw [e₁, e₂, neg_sub] at hI
  -- that of `g.conj`, `f.conj` at `s`
  have hIII := L_mul_prod_mul_LFunction_mul_LFunction_eq g.conj f.conj hk hM hN
    (fun p hp hpQ ↦ by rw [qExpansion_coeff_conj, qExpansion_coeff_conj, h p hp hpQ]) (s := s)
    (.inl h₃) (.inl h₄)
  -- Hecke's functional equations of `f` and `g` combine them, after cancelling `L(g, k - s)` and
  -- `L(f.conj, s)`
  have hII := f.L_sub_mul_L_conj_eq g hk s
  have alg {a b c d A B X₁ X₂ X₃ Y₁ Y₂ Y₃ Z₁ Z₂ Z₃ W₁ W₂ W₃ : ℂ}
      (hI : a * X₁ * X₂ * X₃ = b * Y₁ * Y₂ * Y₃) (hII : a * d * B = b * c * A)
      (hIII : d * Z₁ * Z₂ * Z₃ = c * W₁ * W₂ * W₃) (hb : b ≠ 0) (hc : c ≠ 0) :
      A * X₁ * Z₁ * X₂ * X₃ * Z₂ * Z₃ = B * Y₁ * W₁ * Y₂ * Y₃ * W₂ * W₃ := by
    refine mul_left_cancel₀ (mul_ne_zero hb hc) ?_
    linear_combination (-(X₁ * X₂ * X₃ * Z₁ * Z₂ * Z₃)) * hII +
      (B * a * X₁ * X₂ * X₃) * hIII + (B * c * W₁ * W₂ * W₃) * hI
  exact alg hI hII hIII hgs (f.conj.L_ne_zero_of_lt_re hk hs)

/-- **The newform L-functions cancel from the reflected Euler-product identity.** Let `f`, `g` be
newforms of weight `k` and levels `N`, `M`, both dividing `Q`, with `a_p(f) = a_p(g)` at every
prime `p ∤ Q`. Write `χ`, `χ'` for their nebentypes, extended by zero to Dirichlet characters
modulo `N` and `M` and raised to level `Q`, `f.conj`, `g.conj` for the conjugate newforms, of
nebentypes `χ⁻¹` and `χ'⁻¹`, `λ_f`, `λ_g` for the Fricke pseudo-eigenvalues, `w = 2s - k + 1`, and
`E_p(f, s) = 1 - a_p(f) p^(-s) + χ(p) p^(k-1) p^(-2s)`. Then on `Re s > k / 2 + 1`

`λ_f N^(s-k/2) ∏_{p ∣ Q} E_p(f, k - s) ∏_{p ∣ Q} E_p(g.conj, s) L(2 - w, χ) L(4 - 2w, χ'²)`
`    · L(w, χ'⁻¹) L(2w, χ⁻²)`
`  = λ_g M^(s-k/2) ∏_{p ∣ Q} E_p(g, k - s) ∏_{p ∣ Q} E_p(f.conj, s) L(2 - w, χ') L(4 - 2w, χ²)`
`    · L(w, χ⁻¹) L(2w, χ'⁻²)`.

Only Dirichlet L-functions and finitely many Euler factors remain: the Euler-product identity at
`k - s` and its conjugate at `s` are combined through Hecke's functional equations of `f` and `g`
(`Newform.L_sub_mul_L_conj_eq`). No relation between the nebentypes is assumed. On this
half-plane the Dirichlet L-functions at `w` and `2w` are given by their absolutely convergent
Euler products, while those at `2 - w` and `4 - 2w` lie to the left of the critical strip. -/
theorem frickePseudoEigenvalue_mul_cpow_mul_prod_mul_prod_mul_LFunction_eq
    (f : Newform N k) (g : Newform M k) (hN : N ∣ Q) (hM : M ∣ Q)
    (h : ∀ p : ℕ, p.Prime → p.Coprime Q →
      (qExpansion 1 f.toCuspForm).coeff p = (qExpansion 1 g.toCuspForm).coeff p)
    {s : ℂ} (hs : (k : ℝ) / 2 + 1 < s.re) :
    f.frickePseudoEigenvalue * (N : ℂ) ^ (s - (k : ℂ) / 2) *
      (∏ p ∈ Q.primeFactors, (1 - (qExpansion 1 f.toCuspForm).coeff p * (p : ℂ) ^ (s - k) +
        f.dirichletLift p * (p : ℂ) ^ (k - 1) * (p : ℂ) ^ (2 * (s - k)))) *
      (∏ p ∈ Q.primeFactors, (1 - (qExpansion 1 g.conj.toCuspForm).coeff p * (p : ℂ) ^ (-s) +
        g.conj.dirichletLift p * (p : ℂ) ^ (k - 1) * (p : ℂ) ^ (-2 * s))) *
      LFunction (changeLevel hN f.dirichletLift) (k - 2 * s + 1) *
      LFunction (changeLevel hM g.dirichletLift ^ 2) (2 * (k - 2 * s + 1)) *
      LFunction (changeLevel hM g.conj.dirichletLift) (2 * s - k + 1) *
      LFunction (changeLevel hN f.conj.dirichletLift ^ 2) (2 * (2 * s - k + 1)) =
      g.frickePseudoEigenvalue * (M : ℂ) ^ (s - (k : ℂ) / 2) *
        (∏ p ∈ Q.primeFactors, (1 - (qExpansion 1 g.toCuspForm).coeff p * (p : ℂ) ^ (s - k) +
          g.dirichletLift p * (p : ℂ) ^ (k - 1) * (p : ℂ) ^ (2 * (s - k)))) *
        (∏ p ∈ Q.primeFactors, (1 - (qExpansion 1 f.conj.toCuspForm).coeff p * (p : ℂ) ^ (-s) +
          f.conj.dirichletLift p * (p : ℂ) ^ (k - 1) * (p : ℂ) ^ (-2 * s))) *
        LFunction (changeLevel hM g.dirichletLift) (k - 2 * s + 1) *
        LFunction (changeLevel hN f.dirichletLift ^ 2) (2 * (k - 2 * s + 1)) *
        LFunction (changeLevel hN f.conj.dirichletLift) (2 * s - k + 1) *
        LFunction (changeLevel hM g.conj.dirichletLift ^ 2) (2 * (2 * s - k + 1)) := by
  -- a newform has positive weight: in weight `k ≤ 0` its first coefficient would vanish
  have hk : 0 < k := lt_of_not_ge fun hk ↦ one_ne_zero <| f.isNorm.symm.trans <|
    ModularForm.qExpansion_coeff_eq_zero_of_weight_nonpos hk f.toCuspForm one_ne_zero
  -- both sides are continuous in `s`, and they agree off the isolated zeros of `L(g, k - s)`
  obtain ⟨h₁, h₂, h₃, h₄, -⟩ := ne_one_of_lt_re hs
  apply tendsto_nhds_unique_of_frequently_eq (l := 𝓝[≠] s)
  case hfg =>
    refine Filter.Eventually.frequently ?_
    obtain ⟨x, hx⟩ := Function.ne_iff.mp (g.L_ne_zero hk)
    have hreflect : AnalyticOnNhd ℂ
        (fun z : ℂ ↦ ModularForm.L hk g.toCuspForm ((k : ℂ) - z)) Set.univ := fun z _ ↦
      ((CuspForm.differentiable_L hk g.toCuspForm).comp
        (differentiable_const _ |>.sub differentiable_id)).analyticAt z
    filter_upwards [hreflect.eventually_ne_zero_nhdsNE_of_preconnected isPreconnected_univ
        (x := (k : ℂ) - x) (Set.mem_univ _) (by simpa using hx) (Set.mem_univ s),
      nhdsWithin_le_nhds ((Complex.continuous_re.isOpen_preimage _ isOpen_Ioi).mem_nhds hs)]
      with z hgz hz
    exact frickePseudoEigenvalue_mul_cpow_mul_prod_mul_prod_mul_LFunction_eq_of_L_ne_zero
      f g hN hM h hk hz hgz
  all_goals
    refine ContinuousAt.tendsto ?_ |>.mono_left nhdsWithin_le_nhds
    refine DifferentiableAt.continuousAt (𝕜 := ℂ) ?_
    refine ((((((DifferentiableAt.mul (by fun_prop) (by fun_prop)).mul
      (Complex.differentiableAt_prod_one_sub_mul_cpow_add_mul_cpow Q.primeFactors
        (fun _ hp ↦ (Nat.prime_of_mem_primeFactors hp).ne_zero) _ _ (by fun_prop)
        (by fun_prop))).mul
        (Complex.differentiableAt_prod_one_sub_mul_cpow_add_mul_cpow Q.primeFactors
          (fun _ hp ↦ (Nat.prime_of_mem_primeFactors hp).ne_zero) _ _ (by fun_prop)
          (by fun_prop))).mul
      ((differentiableAt_LFunction _ _ (.inl h₁)).comp s (by fun_prop))).mul
        ((differentiableAt_LFunction _ _ (.inl h₂)).comp s (by fun_prop))).mul
          ((differentiableAt_LFunction _ _ (.inl h₃)).comp s (by fun_prop))).mul
            ((differentiableAt_LFunction _ _ (.inl h₄)).comp s (by fun_prop))

omit [NeZero Q] in
/-- The nebentypes of two newforms of the same weight have the same parity, so the
archimedean factors of their functional equations agree, and so do those of their inverses,
squares and inverse squares. -/
private theorem gammaFactor_changeLevel_dirichletLift_eq (f : Newform N k) (g : Newform M k)
    (hN : N ∣ Q) (hM : M ∣ Q) :
    (changeLevel hN f.dirichletLift).gammaFactor = (changeLevel hM g.dirichletLift).gammaFactor ∧
      (changeLevel hN f.dirichletLift)⁻¹.gammaFactor =
        (changeLevel hM g.dirichletLift)⁻¹.gammaFactor ∧
      (changeLevel hN f.dirichletLift ^ 2).gammaFactor =
        (changeLevel hM g.dirichletLift ^ 2).gammaFactor ∧
      (changeLevel hN f.dirichletLift ^ 2)⁻¹.gammaFactor =
        (changeLevel hM g.dirichletLift ^ 2)⁻¹.gammaFactor := by
  have hχ : changeLevel hN f.dirichletLift (-1) = changeLevel hM g.dirichletLift (-1) := by
    rw [changeLevel_apply_neg_one, changeLevel_apply_neg_one,
      f.dirichletLift_apply_neg_one, g.dirichletLift_apply_neg_one]
  have hχ₂ : (changeLevel hN f.dirichletLift ^ 2) (-1) =
      (changeLevel hM g.dirichletLift ^ 2) (-1) := by
    rw [MulChar.pow_apply' _ two_ne_zero, MulChar.pow_apply' _ two_ne_zero, hχ]
  exact ⟨gammaFactor_eq_of_apply_neg_one_eq hχ,
    gammaFactor_eq_of_apply_neg_one_eq (by simp only [MulChar.inv_apply_eq_inv', hχ]),
    gammaFactor_eq_of_apply_neg_one_eq hχ₂,
    gammaFactor_eq_of_apply_neg_one_eq (by simp only [MulChar.inv_apply_eq_inv', hχ₂])⟩

/-- **The factor in front of the Dirichlet L-functions in the nebentypus identity.** Keep the
notation of `Newform.frickePseudoEigenvalue_mul_cpow_mul_prod_mul_prod_mul_LFunction_eq`, and for a
Dirichlet character `ψ` modulo `Q` write `ψ₀` for its primitive character, `c(ψ)` for its
conductor, `ε(ψ₀)` for the root number, `P⁺(ψ, z) = ∏_{p ∣ Q} (1 - ψ₀(p) p^(-z))` and
`P⁻(ψ, z) = ∏_{p ∣ Q} (1 - ψ₀⁻¹(p) p^(z-1))`. With `z = 2 - w = k - 2s + 1`, the factor is

`λ_f N^(s-k/2) ∏_{p ∣ Q} E_p(f, k - s) ∏_{p ∣ Q} E_p(g.conj, s)`
`    · ε(χ₀) c(χ)^(1/2-z) P⁺(χ, z) P⁻(χ', z) · ε((χ'²)₀) c(χ'²)^(1/2-2z) P⁺(χ'², 2z) P⁻(χ², 2z)`.

Apart from constants, it is a finite product of powers of `N` and of the conductors, which divide
`Q`, and of Euler factors at the primes dividing `Q` (`Newform.isSmoothFactor_smoothFactor`). -/
noncomputable def smoothFactor (f : Newform N k) (g : Newform M k) (hN : N ∣ Q)
    (hM : M ∣ Q) (s : ℂ) : ℂ :=
  f.frickePseudoEigenvalue * (N : ℂ) ^ (s - (k : ℂ) / 2) *
    (∏ p ∈ Q.primeFactors, (1 - (qExpansion 1 f.toCuspForm).coeff p * (p : ℂ) ^ (s - k) +
      f.dirichletLift p * (p : ℂ) ^ (k - 1) * (p : ℂ) ^ (2 * (s - k)))) *
    (∏ p ∈ Q.primeFactors, (1 - (qExpansion 1 g.conj.toCuspForm).coeff p * (p : ℂ) ^ (-s) +
      g.conj.dirichletLift p * (p : ℂ) ^ (k - 1) * (p : ℂ) ^ (-2 * s))) *
    ((changeLevel hN f.dirichletLift).primitiveCharacter.rootNumber *
      ((changeLevel hN f.dirichletLift).conductor : ℂ) ^ (2 * s - k - 1 / 2) *
      (∏ p ∈ Q.primeFactors, (1 - (changeLevel hN f.dirichletLift).primitiveCharacter p *
        (p : ℂ) ^ (2 * s - k - 1))) *
      ∏ p ∈ Q.primeFactors, (1 - (changeLevel hM g.dirichletLift).primitiveCharacter⁻¹ p *
        (p : ℂ) ^ (k - 2 * s))) *
    ((changeLevel hM g.dirichletLift ^ 2).primitiveCharacter.rootNumber *
      ((changeLevel hM g.dirichletLift ^ 2).conductor : ℂ) ^ (4 * s - 2 * k - 3 / 2) *
      (∏ p ∈ Q.primeFactors, (1 - (changeLevel hM g.dirichletLift ^ 2).primitiveCharacter p *
        (p : ℂ) ^ (4 * s - 2 * k - 2))) *
      ∏ p ∈ Q.primeFactors, (1 - (changeLevel hN f.dirichletLift ^ 2).primitiveCharacter⁻¹ p *
        (p : ℂ) ^ (2 * k - 4 * s + 1)))

/-- The value of `Newform.smoothFactor` at `s`. -/
theorem smoothFactor_def (f : Newform N k) (g : Newform M k) (hN : N ∣ Q) (hM : M ∣ Q) (s : ℂ) :
    smoothFactor f g hN hM s = f.frickePseudoEigenvalue * (N : ℂ) ^ (s - (k : ℂ) / 2) *
      (∏ p ∈ Q.primeFactors, (1 - (qExpansion 1 f.toCuspForm).coeff p * (p : ℂ) ^ (s - k) +
        f.dirichletLift p * (p : ℂ) ^ (k - 1) * (p : ℂ) ^ (2 * (s - k)))) *
      (∏ p ∈ Q.primeFactors, (1 - (qExpansion 1 g.conj.toCuspForm).coeff p * (p : ℂ) ^ (-s) +
        g.conj.dirichletLift p * (p : ℂ) ^ (k - 1) * (p : ℂ) ^ (-2 * s))) *
      ((changeLevel hN f.dirichletLift).primitiveCharacter.rootNumber *
        ((changeLevel hN f.dirichletLift).conductor : ℂ) ^ (2 * s - k - 1 / 2) *
        (∏ p ∈ Q.primeFactors, (1 - (changeLevel hN f.dirichletLift).primitiveCharacter p *
          (p : ℂ) ^ (2 * s - k - 1))) *
        ∏ p ∈ Q.primeFactors, (1 - (changeLevel hM g.dirichletLift).primitiveCharacter⁻¹ p *
          (p : ℂ) ^ (k - 2 * s))) *
      ((changeLevel hM g.dirichletLift ^ 2).primitiveCharacter.rootNumber *
        ((changeLevel hM g.dirichletLift ^ 2).conductor : ℂ) ^ (4 * s - 2 * k - 3 / 2) *
        (∏ p ∈ Q.primeFactors, (1 - (changeLevel hM g.dirichletLift ^ 2).primitiveCharacter p *
          (p : ℂ) ^ (4 * s - 2 * k - 2))) *
        ∏ p ∈ Q.primeFactors, (1 - (changeLevel hN f.dirichletLift ^ 2).primitiveCharacter⁻¹ p *
          (p : ℂ) ^ (2 * k - 4 * s + 1))) := by
  rw [smoothFactor]

open TauCeti.LSeries in
/-- **The factor in front of the Dirichlet L-functions is a smooth factor.** For `Q ≠ 0`,
`Newform.smoothFactor` is `D^s` times a nonzero Dirichlet series that converges absolutely
everywhere and is supported on the `Q`-smooth numbers (`TauCeti.LSeries.IsSmoothFactor`): it is a
product of nonzero constants, of powers `n^(j s + w)` of divisors `n` of `Q`, and of Euler factors
at the prime factors of `Q`. -/
theorem isSmoothFactor_smoothFactor (f : Newform N k) (g : Newform M k) (hN : N ∣ Q)
    (hM : M ∣ Q) : IsSmoothFactor Q (smoothFactor f g hN hM) := by
  have hdvd {n : ℕ} (hn : n ∣ Q) : n ∈ Nat.factoredNumbers Q.primeFactors :=
    Nat.mem_factoredNumbers_iff_primeFactors_subset.mpr
      ⟨ne_zero_of_dvd_ne_zero (NeZero.ne Q) hn, Nat.primeFactors_mono hn (NeZero.ne Q)⟩
  have hsm {p : ℕ} (hp : p ∈ Q.primeFactors) := hdvd (Nat.dvd_of_mem_primeFactors hp)
  have hgt {p : ℕ} (hp : p ∈ Q.primeFactors) := (Nat.prime_of_mem_primeFactors hp).one_lt
  -- the Fricke pseudo-eigenvalue, the power of `N`, and the Euler factors of `f` and `g.conj`
  have hfg : IsSmoothFactor Q fun s ↦ f.frickePseudoEigenvalue * (N : ℂ) ^ (s - (k : ℂ) / 2) *
      (∏ p ∈ Q.primeFactors, (1 - (qExpansion 1 f.toCuspForm).coeff p * (p : ℂ) ^ (s - k) +
        f.dirichletLift p * (p : ℂ) ^ (k - 1) * (p : ℂ) ^ (2 * (s - k)))) *
      ∏ p ∈ Q.primeFactors, (1 - (qExpansion 1 g.conj.toCuspForm).coeff p * (p : ℂ) ^ (-s) +
        g.conj.dirichletLift p * (p : ℂ) ^ (k - 1) * (p : ℂ) ^ (-2 * s)) :=
    .mul (.mul (.mul (isSmoothFactor_const f.frickePseudoEigenvalue_ne_zero)
      (isSmoothFactor_cpow (hdvd hN) 1 (-((k : ℂ) / 2)) fun s ↦ by push_cast; ring))
      (.prod fun p hp ↦ isSmoothFactor_eulerFactor_sub (hsm hp) (hgt hp) _ _ _))
      (.prod fun p hp ↦ isSmoothFactor_eulerFactor (hsm hp) (hgt hp) _ _)
  -- the factor `ε(ψ₀) c(ψ)^(1/2-z) P⁺(ψ, z) P⁻(ψ', z)` of a functional equation, at `z = w - j s`
  have hfe (ψ ψ' : DirichletCharacter ℂ Q) {j : ℕ} (hj : j ≠ 0) (w : ℂ) {e₁ e₂ e₃ : ℂ → ℂ}
      (he₁ : ∀ s, e₁ s = j * s + (1 / 2 - w)) (he₂ : ∀ s, e₂ s = j * s + -w)
      (he₃ : ∀ s, e₃ s = w - 1 - j * s) :
      IsSmoothFactor Q fun s ↦ ψ.primitiveCharacter.rootNumber * (ψ.conductor : ℂ) ^ e₁ s *
        (∏ p ∈ Q.primeFactors, (1 - ψ.primitiveCharacter p * (p : ℂ) ^ e₂ s)) *
        ∏ p ∈ Q.primeFactors, (1 - ψ'.primitiveCharacter⁻¹ p * (p : ℂ) ^ e₃ s) :=
    .mul (.mul (.mul (isSmoothFactor_const (rootNumber_ne_zero ψ.primitiveCharacter_isPrimitive))
      (isSmoothFactor_cpow (hdvd (conductor_dvd_level ψ)) j _ he₁))
      (.prod fun p hp ↦ isSmoothFactor_one_sub_cpow (hsm hp) (hgt hp) _ _ hj he₂))
      (.prod fun p hp ↦ isSmoothFactor_one_sub_cpow_sub (hsm hp) (hgt hp) _ _ hj he₃)
  -- the factors of the functional equations at `z = k - 2s + 1` and at `2z`
  unfold smoothFactor
  exact .mul (.mul hfg (hfe _ _ two_ne_zero (k + 1) (fun s ↦ by push_cast; ring)
    (fun s ↦ by push_cast; ring) fun s ↦ by push_cast; ring))
    (hfe _ _ four_ne_zero (2 * k + 2) (fun s ↦ by push_cast; ring) (fun s ↦ by push_cast; ring)
      fun s ↦ by push_cast; ring)

/-- The identity of `Newform.smoothFactor_mul_LFunction_eq` at a point where the archimedean
factors of the functional equations do not vanish. -/
private theorem smoothFactor_mul_LFunction_eq_of_ne_zero
    (f : Newform N k) (g : Newform M k) (hN : N ∣ Q) (hM : M ∣ Q)
    (h : ∀ p : ℕ, p.Prime → p.Coprime Q →
      (qExpansion 1 f.toCuspForm).coeff p = (qExpansion 1 g.toCuspForm).coeff p)
    {s : ℂ} (hs : (k : ℝ) / 2 + 1 < s.re)
    (hγ₁ : (changeLevel hN f.dirichletLift).gammaFactor (k - 2 * s + 1) ≠ 0)
    (hγ₂ : (changeLevel hM g.dirichletLift ^ 2).gammaFactor (2 * (k - 2 * s + 1)) ≠ 0) :
    smoothFactor f g hN hM s *
      LFunction (changeLevel hN f.dirichletLift)⁻¹ (2 * s - k) *
      LFunction (changeLevel hM g.dirichletLift ^ 2)⁻¹ (4 * s - 2 * k - 1) *
      LFunction (changeLevel hM g.conj.dirichletLift) (2 * s - k + 1) *
      LFunction (changeLevel hN f.conj.dirichletLift ^ 2) (2 * (2 * s - k + 1)) =
      smoothFactor g f hM hN s *
        LFunction (changeLevel hM g.dirichletLift)⁻¹ (2 * s - k) *
        LFunction (changeLevel hN f.dirichletLift ^ 2)⁻¹ (4 * s - 2 * k - 1) *
        LFunction (changeLevel hN f.conj.dirichletLift) (2 * s - k + 1) *
        LFunction (changeLevel hM g.conj.dirichletLift ^ 2) (2 * (2 * s - k + 1)) := by
  unfold smoothFactor
  obtain ⟨-, -, -, -, -, -, h₅, h₆, h₇, h₈⟩ := ne_one_of_lt_re hs
  -- the functional equations at `z = k - 2s + 1` and at `2z`
  have e₁ : (k : ℂ) - 2 * s + 1 - 1 = k - 2 * s := by ring
  have e₂ : (1 : ℂ) / 2 - (k - 2 * s + 1) = 2 * s - k - 1 / 2 := by ring
  have e₃ : (1 : ℂ) - (k - 2 * s + 1) = 2 * s - k := by ring
  have e₄ : -((k : ℂ) - 2 * s + 1) = 2 * s - k - 1 := by ring
  have e₅ : 2 * ((k : ℂ) - 2 * s + 1) - 1 = 2 * k - 4 * s + 1 := by ring
  have e₆ : (1 : ℂ) / 2 - 2 * (k - 2 * s + 1) = 4 * s - 2 * k - 3 / 2 := by ring
  have e₇ : (1 : ℂ) - 2 * (k - 2 * s + 1) = 4 * s - 2 * k - 1 := by ring
  have e₈ : -(2 * ((k : ℂ) - 2 * s + 1)) = 4 * s - 2 * k - 2 := by ring
  have h₅' : (k : ℂ) - 2 * s + 1 ≠ 0 := fun e ↦ by simp [e] at h₅
  have h₆' : 2 * ((k : ℂ) - 2 * s + 1) ≠ 0 := fun e ↦ by simp [e] at h₆
  have hD₁ := (changeLevel hN f.dirichletLift).LFunction_mul_prod_eq_rootNumber_mul_cpow_mul
    (h₅.trans one_pos) (.inl h₅')
  have hD₂ := (changeLevel hM g.dirichletLift).LFunction_mul_prod_eq_rootNumber_mul_cpow_mul
    (h₅.trans one_pos) (.inl h₅')
  have hD₃ := (changeLevel hM g.dirichletLift ^ 2).LFunction_mul_prod_eq_rootNumber_mul_cpow_mul
    (h₆.trans one_pos) (.inl h₆')
  have hD₄ := (changeLevel hN f.dirichletLift ^ 2).LFunction_mul_prod_eq_rootNumber_mul_cpow_mul
    (h₆.trans one_pos) (.inl h₆')
  rw [e₁, e₂, e₃, e₄] at hD₁ hD₂
  rw [e₅, e₆, e₇, e₈] at hD₃ hD₄
  -- the archimedean factors of the two sides agree
  obtain ⟨hΓ₁, hΓ₂, hΓ₃, hΓ₄⟩ := gammaFactor_changeLevel_dirichletLift_eq f g hN hM
  rw [← hΓ₁, ← hΓ₂] at hD₂
  rw [hΓ₃, hΓ₄] at hD₄
  -- substitute them into the identity with the newform L-functions cancelled, and cancel the
  -- common gamma ratios
  have H₀ := frickePseudoEigenvalue_mul_cpow_mul_prod_mul_prod_mul_LFunction_eq f g hN hM h hs
  have alg {A A' E₁ E₂ E₁' E₂' U V U' V' a b a' b' ε₁ ε₂ ε₃ ε₄ C₁ C₂ C₃ C₄ Pp₁ Pp₂ Pp₃ Pp₄
      Pm₁ Pm₂ Pm₃ Pm₄ L₁ L₂ L₃ L₄ G H : ℂ}
      (H₀ : A * E₁ * E₂ * a * b * U * V = A' * E₁' * E₂' * a' * b' * U' * V')
      (hD₁ : a * Pm₁ = ε₁ * C₁ * G * L₁ * Pp₁) (hD₂ : a' * Pm₂ = ε₂ * C₂ * G * L₂ * Pp₂)
      (hD₃ : b * Pm₃ = ε₃ * C₃ * H * L₃ * Pp₃) (hD₄ : b' * Pm₄ = ε₄ * C₄ * H * L₄ * Pp₄)
      (hG : G ≠ 0) (hH : H ≠ 0) :
      A * E₁ * E₂ * (ε₁ * C₁ * Pp₁ * Pm₂) * (ε₃ * C₃ * Pp₃ * Pm₄) * L₁ * L₃ * U * V =
        A' * E₁' * E₂' * (ε₂ * C₂ * Pp₂ * Pm₁) * (ε₄ * C₄ * Pp₄ * Pm₃) * L₂ * L₄ * U' * V' := by
    refine mul_left_cancel₀ (mul_ne_zero hG hH) ?_
    linear_combination (Pm₁ * Pm₂ * Pm₃ * Pm₄) * H₀ -
      (A * E₁ * E₂ * U * V * Pm₂ * Pm₄ * a * Pm₁) * hD₃ -
      (A * E₁ * E₂ * U * V * Pm₂ * Pm₄ * (ε₃ * C₃ * H * L₃ * Pp₃)) * hD₁ +
      (A' * E₁' * E₂' * U' * V' * Pm₁ * Pm₃ * a' * Pm₂) * hD₄ +
      (A' * E₁' * E₂' * U' * V' * Pm₁ * Pm₃ * (ε₄ * C₄ * H * L₄ * Pp₄)) * hD₂
  exact alg H₀ hD₁ hD₂ hD₃ hD₄
    (div_ne_zero ((changeLevel hN f.dirichletLift)⁻¹.gammaFactor_ne_zero_of_re_pos h₇) hγ₁)
    (div_ne_zero ((changeLevel hM g.dirichletLift ^ 2)⁻¹.gammaFactor_ne_zero_of_re_pos h₈) hγ₂)

/-- **The nebentypus identity of two newforms with the same good eigenvalues.** Let `f`, `g` be
newforms of weight `k` and levels `N`, `M`, both dividing `Q`, with `a_p(f) = a_p(g)` at every
prime `p ∤ Q`. Keep the notation of `Newform.smoothFactor`, and write `A_f(s)` for
`Newform.smoothFactor f g hN hM s` and `A_g(s)` for `Newform.smoothFactor g f hM hN s`. Then on
`Re s > k / 2 + 1`

`A_f(s) L(w - 1, χ⁻¹) L(2w - 3, χ'⁻²) L(w, χ'⁻¹) L(2w, χ⁻²)`
`  = A_g(s) L(w - 1, χ'⁻¹) L(2w - 3, χ⁻²) L(w, χ⁻¹) L(2w, χ'⁻²)`.

Every L-function in it is a Dirichlet L-function of a character modulo `Q` at a point of real part
greater than `1`, where it is given by its Euler product over the primes not dividing `Q`; the
factors `A_f` and `A_g` collect finitely many Euler factors at the primes dividing `Q`, together
with constants and powers of the levels and conductors. It comes from
`Newform.frickePseudoEigenvalue_mul_cpow_mul_prod_mul_prod_mul_LFunction_eq` and the functional
equations of the Dirichlet L-functions at `2 - w` and `4 - 2w`
(`DirichletCharacter.LFunction_mul_prod_eq_rootNumber_mul_cpow_mul`), whose archimedean factors
agree on the two sides because the nebentypes of two newforms of the same weight have the same
parity. No other relation between the nebentypes is assumed. -/
theorem smoothFactor_mul_LFunction_eq
    (f : Newform N k) (g : Newform M k) (hN : N ∣ Q) (hM : M ∣ Q)
    (h : ∀ p : ℕ, p.Prime → p.Coprime Q →
      (qExpansion 1 f.toCuspForm).coeff p = (qExpansion 1 g.toCuspForm).coeff p)
    {s : ℂ} (hs : (k : ℝ) / 2 + 1 < s.re) :
    smoothFactor f g hN hM s *
      LFunction (changeLevel hN f.dirichletLift)⁻¹ (2 * s - k) *
      LFunction (changeLevel hM g.dirichletLift ^ 2)⁻¹ (4 * s - 2 * k - 1) *
      LFunction (changeLevel hM g.conj.dirichletLift) (2 * s - k + 1) *
      LFunction (changeLevel hN f.conj.dirichletLift ^ 2) (2 * (2 * s - k + 1)) =
      smoothFactor g f hM hN s *
        LFunction (changeLevel hM g.dirichletLift)⁻¹ (2 * s - k) *
        LFunction (changeLevel hN f.dirichletLift ^ 2)⁻¹ (4 * s - 2 * k - 1) *
        LFunction (changeLevel hN f.conj.dirichletLift) (2 * s - k + 1) *
        LFunction (changeLevel hM g.conj.dirichletLift ^ 2) (2 * (2 * s - k + 1)) := by
  unfold smoothFactor
  -- both sides are continuous in `s`, and they agree off the isolated zeros of the archimedean
  -- factors
  obtain ⟨-, -, h₃, h₄, h₁, h₂, -⟩ := ne_one_of_lt_re hs
  apply tendsto_nhds_unique_of_frequently_eq (l := 𝓝[≠] s)
  case hfg =>
    refine Filter.Eventually.frequently ?_
    have hk₀ : (k : ℂ) - 2 * ((k : ℂ) / 2) + 1 = 1 := by ring
    filter_upwards [(changeLevel hN f.dirichletLift).eventually_gammaFactor_comp_ne_zero
        (e := fun z ↦ (k : ℂ) - 2 * z + 1) (by fun_prop) (z₀ := (k : ℂ) / 2)
        (gammaFactor_ne_zero_of_re_pos _ (by rw [hk₀, Complex.one_re]; exact one_pos)) s,
      (changeLevel hM g.dirichletLift ^ 2).eventually_gammaFactor_comp_ne_zero
        (e := fun z ↦ 2 * ((k : ℂ) - 2 * z + 1)) (by fun_prop) (z₀ := (k : ℂ) / 2)
        (gammaFactor_ne_zero_of_re_pos _ (by rw [hk₀, mul_one, Complex.re_ofNat]; exact two_pos))
        s,
      nhdsWithin_le_nhds ((Complex.continuous_re.isOpen_preimage _ isOpen_Ioi).mem_nhds hs)]
      with z hγ₁ hγ₂ hz
    exact smoothFactor_mul_LFunction_eq_of_ne_zero f g hN hM h hz hγ₁ hγ₂
  all_goals
    refine ContinuousAt.tendsto ?_ |>.mono_left nhdsWithin_le_nhds
    refine DifferentiableAt.continuousAt (𝕜 := ℂ) ?_
    refine ((((((((DifferentiableAt.mul (by fun_prop) (by fun_prop)).mul
      (Complex.differentiableAt_prod_one_sub_mul_cpow_add_mul_cpow Q.primeFactors
        (fun _ hp ↦ (Nat.prime_of_mem_primeFactors hp).ne_zero) _ _ (by fun_prop)
        (by fun_prop))).mul
        (Complex.differentiableAt_prod_one_sub_mul_cpow_add_mul_cpow Q.primeFactors
          (fun _ hp ↦ (Nat.prime_of_mem_primeFactors hp).ne_zero) _ _ (by fun_prop)
          (by fun_prop))).mul
      (((DifferentiableAt.mul (by fun_prop) (by fun_prop)).mul
        (Complex.differentiableAt_prod_one_sub_mul_cpow Q.primeFactors
          (fun _ hp ↦ (Nat.prime_of_mem_primeFactors hp).ne_zero) _ (by fun_prop))).mul
          (Complex.differentiableAt_prod_one_sub_mul_cpow Q.primeFactors
            (fun _ hp ↦ (Nat.prime_of_mem_primeFactors hp).ne_zero) _ (by fun_prop)))).mul
      (((DifferentiableAt.mul (by fun_prop) (by fun_prop)).mul
        (Complex.differentiableAt_prod_one_sub_mul_cpow Q.primeFactors
          (fun _ hp ↦ (Nat.prime_of_mem_primeFactors hp).ne_zero) _ (by fun_prop))).mul
          (Complex.differentiableAt_prod_one_sub_mul_cpow Q.primeFactors
            (fun _ hp ↦ (Nat.prime_of_mem_primeFactors hp).ne_zero) _ (by fun_prop)))).mul
      ((differentiableAt_LFunction _ _ (.inl h₁)).comp s (by fun_prop))).mul
        ((differentiableAt_LFunction _ _ (.inl h₂)).comp s (by fun_prop))).mul
          ((differentiableAt_LFunction _ _ (.inl h₃)).comp s (by fun_prop))).mul
            ((differentiableAt_LFunction _ _ (.inl h₄)).comp s (by fun_prop))

end HeckeRing.GL2.Newform
