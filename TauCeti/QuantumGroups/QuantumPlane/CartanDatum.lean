/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Bialgebra.ModuleAlgebra.Basic
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Hopf
public import TauCeti.QuantumGroups.QuantumInteger.Binomial
public import TauCeti.QuantumGroups.QuantumPlane.Basic

import Mathlib.LinearAlgebra.Basis.Bilinear
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import TauCeti.Algebra.Bialgebra.ModuleAlgebra.Generators
import TauCeti.QuantumGroups.HalfAlgebra.RankOne

/-!
# The quantum plane as a module algebra over a rank-one quantized enveloping algebra

Let `D` be a Cartan datum with one simple root `α = αᵢ` and coroot `h = hᵢ`, let `ω ∈ X` be a
weight with `⟨ω, h⟩ = 1`, and let `q ≠ 0` be an element of a field `K`. Write `d = dᵢ` and
`t = q^d`.
The quantum plane `K⟨x, y⟩ / (x y - t y x)` is a module algebra over
`U = QuantizedEnvelopingAlgebra D q`, with `x` of weight `ω` and `y` of weight `ω - α`:

* `K_μ (y^j x^k) = q^⟨kω + j(ω - α), μ⟩ y^j x^k` for `μ ∈ Y`, so that `K_(dh)` acts by `t^(k - j)`;
* `E (y^j x^k) = [j]_t y^(j - 1) x^(k + 1)`;
* `F (y^j x^k) = [k]_t y^(j + 1) x^(k - 1)`.

For the simply connected datum of `sl₂`, where `α = 2ω`, the weight of `y` is `-ω`. Data with
central directions are allowed: for the standard datum of `GL₂` and `ω = (1, 0)`, the weights
`(1, 0)` of `x` and `(0, 1)` of `y` are those of the vector representation. Since the pairing is
perfect, such an `ω` exists unless `h` is divisible by `2` in `Y`, as it is for the adjoint datum.

The parameter `q` may be a root of unity. The relations of `U` include the radical of Lusztig's
form, which can then contain powers of the generators:

* when `t²` has finite order `ℓ > 1`, it contains `E^r` and `F^r` for `r ≥ ℓ`; these act by zero, as
  `E^r (y^j x^k) = [r]_t! [j choose r]_t y^(j - r) x^(k + r)`, similarly for `F`, and `[r]_t! = 0`;
* when `t² = 1`, it need not contain any power, and over `ℂ` it contains none. Here `[r]_t = 0` for
  every `r`, by the convention for division by `t - t⁻¹ = 0`, so `E` and `F` act by zero.

## Main definitions

* `TauCeti.QuantumPlane.datumModuleAlgebra`: the module algebra structure.

## Main results

* `TauCeti.QuantumPlane.datumModuleAlgebra_k_basis`, `datumModuleAlgebra_e_pow_basis`,
  `datumModuleAlgebra_f_pow_basis`: the action on the monomial basis.
* `TauCeti.QuantumPlane.datumModuleAlgebra_e_mul`, `datumModuleAlgebra_f_mul`,
  `datumModuleAlgebra_k_mul`: the twisted Leibniz rules.

## References

* C. Kassel, *Quantum Groups*, Graduate Texts in Mathematics 155, Chapter VII, Section 3.
-/

public section

noncomputable section

open scoped TensorProduct

namespace TauCeti.QuantumPlane

/-! ### The operators -/

section Operators

variable {K : Type*} [Field K] (t : K)

/-- The operator `y^j x^k ↦ [j]_t y^(j - 1) x^(k + 1)`. -/
private def raise : Module.End K (QuantumPlane t) :=
  (basis t).constr K fun p => quantumInteger t p.1 • basis t (p.1 - 1, p.2 + 1)

/-- The operator `y^j x^k ↦ [k]_t y^(j + 1) x^(k - 1)`. -/
private def lower : Module.End K (QuantumPlane t) :=
  (basis t).constr K fun p => quantumInteger t p.2 • basis t (p.1 + 1, p.2 - 1)

/-- The diagonal operator scaling `y^j x^k` by `c (j, k)`. -/
private def diag (c : ℕ × ℕ → K) : Module.End K (QuantumPlane t) :=
  (basis t).constr K fun p => c p • basis t p

variable {t}

private theorem raise_basis (j k : ℕ) :
    raise t (basis t (j, k)) = quantumInteger t j • basis t (j - 1, k + 1) :=
  (basis t).constr_basis K _ (j, k)

private theorem lower_basis (j k : ℕ) :
    lower t (basis t (j, k)) = quantumInteger t k • basis t (j + 1, k - 1) :=
  (basis t).constr_basis K _ (j, k)

private theorem diag_basis (c : ℕ × ℕ → K) (p : ℕ × ℕ) :
    diag t c (basis t p) = c p • basis t p :=
  (basis t).constr_basis K _ p

/-- One step of the formulas for powers: `[r]! [j choose r] [j - r] = [r + 1]! [j choose r + 1]`. -/
private theorem quantumFactorial_mul_quantumBinomial_mul (j r : ℕ) :
    quantumFactorial t r * quantumBinomial t j r * quantumInteger t ((j - r : ℕ) : ℤ) =
      quantumFactorial t (r + 1) * quantumBinomial t j (r + 1) := by
  rcases lt_or_ge j r with h | h
  · simp [quantumBinomial_eq_zero_of_lt t h,
      quantumBinomial_eq_zero_of_lt t (h.trans r.lt_succ_self)]
  rw [Nat.cast_sub h, quantumFactorial_succ]
  linear_combination -quantumFactorial t r * quantumBinomial_succ_right_eq t j r

private theorem raise_pow_basis (r j k : ℕ) :
    (raise t ^ r) (basis t (j, k)) =
      (quantumFactorial t r * quantumBinomial t j r) • basis t (j - r, k + r) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, map_smul, raise_basis, smul_smul,
      quantumFactorial_mul_quantumBinomial_mul, Nat.sub_sub, add_assoc]

private theorem lower_pow_basis (r j k : ℕ) :
    (lower t ^ r) (basis t (j, k)) =
      (quantumFactorial t r * quantumBinomial t k r) • basis t (j + r, k - r) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, map_smul, lower_basis, smul_smul,
      quantumFactorial_mul_quantumBinomial_mul, Nat.sub_sub, add_assoc]

private theorem raise_lower_basis (j k : ℕ) :
    raise t (lower t (basis t (j, k))) =
      (quantumInteger t k * quantumInteger t (j + 1)) • basis t (j, k) := by
  rcases k with _ | k <;> simp [raise_basis, lower_basis, smul_smul]

private theorem lower_raise_basis (j k : ℕ) :
    lower t (raise t (basis t (j, k))) =
      (quantumInteger t j * quantumInteger t (k + 1)) • basis t (j, k) := by
  rcases j with _ | j <;> simp [raise_basis, lower_basis, smul_smul]

/-- `[E, F]` acts on `y^j x^k` by `[k - j]_t`. -/
private theorem raise_lower_sub_basis (j k : ℕ) :
    (raise t * lower t - lower t * raise t) (basis t (j, k)) =
      quantumInteger t ((k : ℤ) - j) • basis t (j, k) := by
  rw [LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp, raise_lower_basis,
    lower_raise_basis, ← sub_smul, quantumInteger_sub]
  congr 1
  ring

/-- A bilinear identity of the shape of a twisted Leibniz rule holds once it holds on monomials. -/
private theorem apply_mul_of_basis (u A B C G : Module.End K (QuantumPlane t))
    (h : ∀ p p', u (basis t p * basis t p') =
      A (basis t p) * B (basis t p') + C (basis t p) * G (basis t p')) (a b : QuantumPlane t) :
    u (a * b) = A a * B b + C a * G b := by
  have hext : (LinearMap.mul K _).compr₂ u =
      (LinearMap.mul K _).compl₁₂ A B + (LinearMap.mul K _).compl₁₂ C G :=
    LinearMap.ext_basis (basis t) (basis t) fun p p' => by simpa using h p p'
  simpa using LinearMap.congr_fun₂ hext a b

private theorem diag_mul {c : ℕ × ℕ → K} (hc : ∀ p p', c (p + p') = c p * c p')
    (a b : QuantumPlane t) : diag t c (a * b) = diag t c a * diag t c b := by
  simpa using apply_mul_of_basis (diag t c) (diag t c) (diag t c) 0 0 (fun ⟨j, k⟩ ⟨m, n⟩ => by
    have := hc (j, k) (m, n)
    rw [Prod.mk_add_mk] at this
    simp only [basis_mul_basis, map_smul, diag_basis, this, smul_mul_smul_comm, smul_smul,
      LinearMap.zero_apply, mul_zero, add_zero]
    congr 1
    ring) a b

/-- Multiples of monomials agree when their coefficients and exponents do. -/
private theorem smul_basis_congr {c c' : K} {j k j' k' : ℕ} (hc : c = c') (hj : j = j')
    (hk : k = k') : c • basis t (j, k) = c' • basis t (j', k') := by
  rw [hc, hj, hk]

private theorem raise_mul (ht : t ≠ 0) {c : ℕ × ℕ → K}
    (hc : ∀ j k : ℕ, c (j, k) = t ^ ((k : ℤ) - j)) (a b : QuantumPlane t) :
    raise t (a * b) = raise t a * b + diag t c a * raise t b := by
  refine apply_mul_of_basis (raise t) (raise t) LinearMap.id (diag t c) (raise t)
    (fun ⟨j, k⟩ ⟨m, n⟩ => ?_) a b
  -- On monomials this is `[j + m] = t^m [j] + t^(-j) [m]`, with the powers of `t` from reordering.
  have h₁ : quantumInteger t j • (basis t (j - 1, k + 1) * basis t (m, n)) =
      (t ^ (k * m) * (t ^ m * quantumInteger t j)) • basis t (j + m - 1, k + n + 1) := by
    rcases j with _ | j
    · simp
    rw [basis_mul_basis, smul_smul]
    exact smul_basis_congr (by ring) (by omega) (by omega)
  have h₂ : (t ^ ((k : ℤ) - j) * quantumInteger t m) •
        (basis t (j, k) * basis t (m - 1, n + 1)) =
      (t ^ (k * m) * (t ^ (-(j : ℤ)) * quantumInteger t m)) •
        basis t (j + m - 1, k + n + 1) := by
    rcases m with _ | m
    · simp
    rw [basis_mul_basis, smul_smul]
    refine smul_basis_congr ?_ (by omega) (by omega)
    rw [sub_eq_add_neg, zpow_add₀ ht, zpow_natCast, Nat.add_sub_cancel]
    ring
  rw [basis_mul_basis, map_smul, raise_basis, raise_basis, raise_basis, diag_basis, hc,
    LinearMap.id_apply, smul_mul_assoc, smul_mul_smul_comm, h₁, h₂, ← add_smul, smul_smul]
  congr 1
  rw [← mul_add, Nat.cast_add, add_comm (j : ℤ), quantumInteger_add, zpow_natCast]

private theorem lower_mul (ht : t ≠ 0) {c : ℕ × ℕ → K}
    (hc : ∀ j k : ℕ, c (j, k) = t ^ ((j : ℤ) - k)) (a b : QuantumPlane t) :
    lower t (a * b) = lower t a * diag t c b + a * lower t b := by
  refine apply_mul_of_basis (lower t) (lower t) (diag t c) LinearMap.id (lower t)
    (fun ⟨j, k⟩ ⟨m, n⟩ => ?_) a b
  -- On monomials this is `[k + n] = t^(-n) [k] + t^k [n]`, with the powers of `t` from reordering.
  have h₁ : (quantumInteger t k * t ^ ((m : ℤ) - n)) •
        (basis t (j + 1, k - 1) * basis t (m, n)) =
      (t ^ (k * m) * (t ^ (-(n : ℤ)) * quantumInteger t k)) •
        basis t (j + m + 1, k + n - 1) := by
    rcases k with _ | k
    · simp
    rw [basis_mul_basis, smul_smul]
    refine smul_basis_congr ?_ (by omega) (by omega)
    rw [sub_eq_add_neg, zpow_add₀ ht, zpow_natCast, Nat.add_sub_cancel]
    ring
  have h₂ : quantumInteger t n • (basis t (j, k) * basis t (m + 1, n - 1)) =
      (t ^ (k * m) * (t ^ k * quantumInteger t n)) • basis t (j + m + 1, k + n - 1) := by
    rcases n with _ | n
    · simp
    rw [basis_mul_basis, smul_smul]
    exact smul_basis_congr (by ring) (by omega) (by omega)
  rw [basis_mul_basis, map_smul, lower_basis, lower_basis, lower_basis, diag_basis, hc,
    LinearMap.id_apply, smul_mul_smul_comm, mul_smul_comm, h₁, h₂, ← add_smul, smul_smul]
  congr 1
  rw [← mul_add, Nat.cast_add, quantumInteger_add, zpow_natCast]
  ring

end Operators

/-! ### The action of the quantized enveloping algebra -/

open QuantizedEnvelopingAlgebra

variable {ι X Y K : Type*} [AddCommGroup X] [AddCommGroup Y] [Field K]
  {D : CartanDatum ι X Y} {q : K} {i : ι} {ω : X}

variable (D i ω) in
/-- The weight `kω + j(ω - αᵢ)` of the monomial `y^j x^k`, indexed by `(j, k)`. -/
def monomialWeight (p : ℕ × ℕ) : X := p.2 • ω + p.1 • (ω - D.root i)

theorem monomialWeight_def (p : ℕ × ℕ) :
    monomialWeight D i ω p = p.2 • ω + p.1 • (ω - D.root i) := (rfl)

/-- Weights of monomials are additive in the exponents. -/
theorem monomialWeight_add (p p' : ℕ × ℕ) :
    monomialWeight D i ω (p + p') = monomialWeight D i ω p + monomialWeight D i ω p' := by
  simp only [monomialWeight_def, Prod.fst_add, Prod.snd_add, add_smul]
  abel

/-- When `⟨ω, hᵢ⟩ = 1`, the weight of `y^j x^k` pairs with `dᵢhᵢ` to `dᵢ(k - j)`. -/
theorem pairing_monomialWeight_simpleTorus (hω : D.coweight ω i = 1) (j k : ℕ) :
    D.pairing (monomialWeight D i ω (j, k)) (D.simpleTorus i) =
      D.symmetrizer i * ((k : ℤ) - j) := by
  have h : D.pairing ω (D.simpleTorus i) = D.symmetrizer i := by
    rw [D.simpleTorus_def, map_nsmul, ← D.coweight_def, hω, nsmul_one]
  simp only [monomialWeight_def, map_add, map_nsmul, map_sub, LinearMap.add_apply,
    LinearMap.smul_apply, LinearMap.sub_apply, h, D.pairing_root_simpleTorus_self]
  simp only [nsmul_eq_mul]
  ring

variable (D q i ω) in
/-- The operator of `K_μ`. -/
private def torusOp (μ : Y) : Module.End K (QuantumPlane (q ^ D.symmetrizer i)) :=
  diag _ fun p => q ^ D.pairing (monomialWeight D i ω p) μ

private theorem torusOp_basis (μ : Y) (p : ℕ × ℕ) :
    torusOp D q i ω μ (basis _ p) = q ^ D.pairing (monomialWeight D i ω p) μ • basis _ p :=
  diag_basis _ p

private theorem torusOp_mul (hq : q ≠ 0) (μ : Y) (a b : QuantumPlane (q ^ D.symmetrizer i)) :
    torusOp D q i ω μ (a * b) = torusOp D q i ω μ a * torusOp D q i ω μ b :=
  diag_mul (fun p p' => by
    rw [monomialWeight_add, map_add, LinearMap.add_apply, zpow_add₀ hq]) a b

private theorem zpow_pairing_simpleTorus (hω : D.coweight ω i = 1) (j k : ℕ) :
    q ^ D.pairing (monomialWeight D i ω (j, k)) (D.simpleTorus i) =
      (q ^ D.symmetrizer i) ^ ((k : ℤ) - j) := by
  rw [pairing_monomialWeight_simpleTorus hω, zpow_mul, zpow_natCast]

private theorem zpow_pairing_neg_simpleTorus (hω : D.coweight ω i = 1) (j k : ℕ) :
    q ^ D.pairing (monomialWeight D i ω (j, k)) (-D.simpleTorus i) =
      (q ^ D.symmetrizer i) ^ ((j : ℤ) - k) := by
  rw [map_neg, pairing_monomialWeight_simpleTorus hω, ← mul_neg, neg_sub, zpow_mul, zpow_natCast]

private theorem torusOp_mul_torusOp (hq : q ≠ 0) (μ ν : Y) :
    torusOp D q i ω μ * torusOp D q i ω ν = torusOp D q i ω (μ + ν) :=
  (basis _).ext fun p => by
    rw [mul_apply_eq_comp, torusOp_basis, map_smul, torusOp_basis, torusOp_basis, smul_smul,
      map_add, zpow_add₀ hq, mul_comm]

private theorem torusOp_conj_raise (hq : q ≠ 0) (μ : Y) :
    torusOp D q i ω μ * raise _ * torusOp D q i ω (-μ) =
      q ^ D.pairing (D.root i) μ • raise (q ^ D.symmetrizer i) :=
  (basis _).ext fun ⟨j, k⟩ => by
    rw [mul_apply_eq_comp, mul_apply_eq_comp, torusOp_basis, map_smul, map_smul, raise_basis,
      map_smul, torusOp_basis, LinearMap.smul_apply, raise_basis, smul_comm _ (quantumInteger _ _),
      smul_comm _ (quantumInteger _ _), smul_smul (q ^ _), ← zpow_add₀ hq]
    rcases j with _ | j
    · simp
    congr 3
    simp only [monomialWeight_def, map_neg, map_add, map_nsmul, map_sub, LinearMap.add_apply,
      LinearMap.smul_apply, LinearMap.sub_apply, nsmul_eq_mul, Nat.add_sub_cancel]
    push_cast
    ring

private theorem torusOp_conj_lower (hq : q ≠ 0) (μ : Y) :
    torusOp D q i ω μ * lower _ * torusOp D q i ω (-μ) =
      q ^ (-D.pairing (D.root i) μ) • lower (q ^ D.symmetrizer i) :=
  (basis _).ext fun ⟨j, k⟩ => by
    rw [mul_apply_eq_comp, mul_apply_eq_comp, torusOp_basis, map_smul, map_smul, lower_basis,
      map_smul, torusOp_basis, LinearMap.smul_apply, lower_basis, smul_comm _ (quantumInteger _ _),
      smul_comm _ (quantumInteger _ _), smul_smul (q ^ _), ← zpow_add₀ hq]
    rcases k with _ | k
    · simp
    congr 3
    simp only [monomialWeight_def, map_neg, map_add, map_nsmul, map_sub, LinearMap.add_apply,
      LinearMap.smul_apply, LinearMap.sub_apply, nsmul_eq_mul, Nat.add_sub_cancel]
    push_cast
    ring

private theorem commutator_eq (hω : D.coweight ω i = 1) :
    raise (q ^ D.symmetrizer i) * lower _ - lower _ * raise _ =
      (q ^ D.symmetrizer i - (q ^ D.symmetrizer i)⁻¹)⁻¹ •
        (torusOp D q i ω (D.simpleTorus i) - torusOp D q i ω (-D.simpleTorus i)) :=
  (basis _).ext fun ⟨j, k⟩ => by
    rw [raise_lower_sub_basis, LinearMap.smul_apply, LinearMap.sub_apply, torusOp_basis,
      torusOp_basis, zpow_pairing_simpleTorus hω, zpow_pairing_neg_simpleTorus hω, ← sub_smul,
      smul_smul, quantumInteger_def, neg_sub, div_eq_inv_mul]

variable [DecidableEq ι]

/-- When the `n`th power of a simple generator has norm zero, `[n]! = 0` at `qᵢ`. -/
private theorem quantumFactorial_eq_zero_of_freePairing_eq_zero (hq : q ≠ 0) (i : ι) {n : ℕ}
    (h : freePairing (cartanBraiding D q) (FreeAlgebra.ι K i ^ n) (FreeAlgebra.ι K i ^ n) = 0) :
    quantumFactorial (q ^ D.symmetrizer i) n = 0 := by
  have ht : q ^ D.symmetrizer i ≠ 0 := pow_ne_zero _ hq
  by_cases h1 : q ^ D.symmetrizer i - (q ^ D.symmetrizer i)⁻¹ = 0
  · rcases n with _ | n
    · simp at h
    · rw [quantumFactorial_succ, quantumInteger_def, h1, div_zero, mul_zero]
  · rw [freePairing_ι_pow_ι_pow_quantumFactorial _ i h1 (cartanBraiding_self D q i)] at h
    exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ ht)

private theorem raise_pow_eq_zero {t : K} {n : ℕ} (h : quantumFactorial t n = 0) :
    raise t ^ n = 0 :=
  (basis t).ext fun ⟨j, k⟩ => by simp [raise_pow_basis, h]

private theorem lower_pow_eq_zero {t : K} {n : ℕ} (h : quantumFactorial t n = 0) :
    lower t ^ n = 0 :=
  (basis t).ext fun ⟨j, k⟩ => by simp [lower_pow_basis, h]

variable [Subsingleton ι]

/-- The operators satisfy the relations of the quantized enveloping algebra. -/
private def datumTuple (hq : q ≠ 0) (hω : D.coweight ω i = 1) :
    GeneratorTuple D q (Module.End K (QuantumPlane (q ^ D.symmetrizer i))) where
  e _ := raise _
  f _ := lower _
  k := torusOp D q i ω
  k_zero := (basis _).ext fun p => by simp [torusOp_basis]
  k_mul_k := torusOp_mul_torusOp hq
  conjugate_e μ j := by rw [Subsingleton.elim j i, torusOp_conj_raise hq]
  conjugate_f μ j := by rw [Subsingleton.elim j i, torusOp_conj_lower hq]
  commutator_self j := by rw [Subsingleton.elim j i, commutator_eq hω]
  commutator_ne hjk := (hjk (Subsingleton.elim _ _)).elim
  radical_e _ hx := lift_eq_zero_of_mem_halfRadical_of_subsingleton _ (fun j n hn =>
    raise_pow_eq_zero (Subsingleton.elim j i ▸
      quantumFactorial_eq_zero_of_freePairing_eq_zero hq j hn)) hx
  radical_f _ hx := lift_eq_zero_of_mem_halfRadical_of_subsingleton _ (fun j n hn =>
    lower_pow_eq_zero (Subsingleton.elim j i ▸
      quantumFactorial_eq_zero_of_freePairing_eq_zero hq j hn)) hx

/-- **The quantum plane as a module algebra**: for a Cartan datum with one simple root `αᵢ`, a
weight `ω` with `⟨ω, hᵢ⟩ = 1` and `q ≠ 0`, the algebra `U = QuantizedEnvelopingAlgebra D q` acts on
the quantum plane with parameter `q^(dᵢ)`, with `x` of weight `ω` and `y` of weight `ω - αᵢ`, by
`E (y^j x^k) = [j] y^(j - 1) x^(k + 1)` and `F (y^j x^k) = [k] y^(j + 1) x^(k - 1)`. -/
def datumModuleAlgebra (hq : q ≠ 0) (hω : D.coweight ω i = 1) :
    LeftModuleAlgebra K (QuantizedEnvelopingAlgebra D q) (QuantumPlane (q ^ D.symmetrizer i)) :=
  .ofAdjoinEqTop (QuantizedEnvelopingAlgebra.lift (datumTuple hq hω)) (adjoin_range_generator D q)
    (by
      rintro _ ⟨j | j | μ, rfl⟩
      · simp [datumTuple, ← basis_zero_zero, raise_basis]
      · simp [datumTuple, ← basis_zero_zero, lower_basis]
      · simp [datumTuple, ← basis_zero_zero, torusOp_basis, monomialWeight_def])
    (by
      have ht : q ^ D.symmetrizer i ≠ 0 := pow_ne_zero _ hq
      rintro _ ⟨j | j | μ, rfl⟩ a b
      · obtain rfl := Subsingleton.elim i j
        simpa [datumTuple, torusOp, Module.endTensorEndAlgHom_apply] using
          raise_mul ht (zpow_pairing_simpleTorus hω) a b
      · obtain rfl := Subsingleton.elim i j
        have h := lower_mul ht (c := fun p => q ^ D.pairing (monomialWeight D i ω p)
          (-D.simpleTorus i)) (zpow_pairing_neg_simpleTorus hω) a b
        simpa [datumTuple, torusOp, Module.endTensorEndAlgHom_apply] using h
      · simpa [datumTuple, Module.endTensorEndAlgHom_apply] using torusOp_mul hq μ a b)

variable (hq : q ≠ 0) (hω : D.coweight ω i = 1)

private theorem datumModuleAlgebra_e (j : ι) :
    (datumModuleAlgebra hq hω).action (e D q j) = raise _ := by
  simp [datumModuleAlgebra, datumTuple]

private theorem datumModuleAlgebra_f (j : ι) :
    (datumModuleAlgebra hq hω).action (f D q j) = lower _ := by
  simp [datumModuleAlgebra, datumTuple]

private theorem datumModuleAlgebra_k (μ : Y) :
    (datumModuleAlgebra hq hω).action (k D q μ) = torusOp D q i ω μ := by
  simp [datumModuleAlgebra, datumTuple]

/-- `K_μ` scales `y^j x^k` by `q^⟨kω + j(ω - αᵢ), μ⟩`. -/
@[simp]
theorem datumModuleAlgebra_k_basis (μ : Y) (p : ℕ × ℕ) :
    (datumModuleAlgebra hq hω).action (k D q μ) (basis _ p) =
      q ^ D.pairing (monomialWeight D i ω p) μ • basis _ p := by
  rw [datumModuleAlgebra_k, torusOp_basis]

/-- `Kᵢ (y^j x^k) = qᵢ^(k - j) y^j x^k`. -/
@[simp]
theorem datumModuleAlgebra_simpleK_basis (l : ι) (j k : ℕ) :
    (datumModuleAlgebra hq hω).action (simpleK D q l) (basis _ (j, k)) =
      (q ^ D.symmetrizer i) ^ ((k : ℤ) - j) • basis _ (j, k) := by
  rw [Subsingleton.elim l i, simpleK_def, datumModuleAlgebra_k_basis, zpow_pairing_simpleTorus hω]

/-- `E (y^j x^k) = [j] y^(j - 1) x^(k + 1)`; this vanishes when `j = 0`. -/
@[simp]
theorem datumModuleAlgebra_e_basis (l : ι) (j k : ℕ) :
    (datumModuleAlgebra hq hω).action (e D q l) (basis _ (j, k)) =
      quantumInteger (q ^ D.symmetrizer i) j • basis _ (j - 1, k + 1) := by
  rw [datumModuleAlgebra_e, raise_basis]

/-- `F (y^j x^k) = [k] y^(j + 1) x^(k - 1)`; this vanishes when `k = 0`. -/
@[simp]
theorem datumModuleAlgebra_f_basis (l : ι) (j k : ℕ) :
    (datumModuleAlgebra hq hω).action (f D q l) (basis _ (j, k)) =
      quantumInteger (q ^ D.symmetrizer i) k • basis _ (j + 1, k - 1) := by
  rw [datumModuleAlgebra_f, lower_basis]

/-- `E x = 0`. -/
@[simp]
theorem datumModuleAlgebra_e_x (l : ι) :
    (datumModuleAlgebra hq hω).action (e D q l) (x _) = 0 := by
  simp [x_eq_basis]

/-- `E y = x`, when `[1] = 1` at `q^(dᵢ)`. -/
theorem datumModuleAlgebra_e_y (h : q ^ D.symmetrizer i - (q ^ D.symmetrizer i)⁻¹ ≠ 0) (l : ι) :
    (datumModuleAlgebra hq hω).action (e D q l) (y _) = x _ := by
  simp [x_eq_basis, y_eq_basis, h]

/-- `F x = y`, when `[1] = 1` at `q^(dᵢ)`. -/
theorem datumModuleAlgebra_f_x (h : q ^ D.symmetrizer i - (q ^ D.symmetrizer i)⁻¹ ≠ 0) (l : ι) :
    (datumModuleAlgebra hq hω).action (f D q l) (x _) = y _ := by
  simp [x_eq_basis, y_eq_basis, h]

/-- `F y = 0`. -/
@[simp]
theorem datumModuleAlgebra_f_y (l : ι) :
    (datumModuleAlgebra hq hω).action (f D q l) (y _) = 0 := by
  simp [y_eq_basis]

/-- `E^r (y^j x^k) = [r]! [j choose r] y^(j - r) x^(k + r)`. -/
theorem datumModuleAlgebra_e_pow_basis (l : ι) (r j k : ℕ) :
    (datumModuleAlgebra hq hω).action (e D q l ^ r) (basis _ (j, k)) =
      (quantumFactorial (q ^ D.symmetrizer i) r * quantumBinomial (q ^ D.symmetrizer i) j r) •
        basis _ (j - r, k + r) := by
  rw [map_pow, datumModuleAlgebra_e, raise_pow_basis]

/-- `F^r (y^j x^k) = [r]! [k choose r] y^(j + r) x^(k - r)`. -/
theorem datumModuleAlgebra_f_pow_basis (l : ι) (r j k : ℕ) :
    (datumModuleAlgebra hq hω).action (f D q l ^ r) (basis _ (j, k)) =
      (quantumFactorial (q ^ D.symmetrizer i) r * quantumBinomial (q ^ D.symmetrizer i) k r) •
        basis _ (j + r, k - r) := by
  rw [map_pow, datumModuleAlgebra_f, lower_pow_basis]

/-- The divided power `E^(r)` sends `y^j x^k` to `[j choose r] y^(j - r) x^(k + r)`, when
`[r]! ≠ 0`. -/
theorem datumModuleAlgebra_quantumDividedPower_e_basis (l : ι) {r : ℕ}
    (hr : quantumFactorial (q ^ D.symmetrizer i) r ≠ 0) (j k : ℕ) :
    (datumModuleAlgebra hq hω).action (quantumDividedPower (q ^ D.symmetrizer i) (e D q l) r)
        (basis _ (j, k)) =
      quantumBinomial (q ^ D.symmetrizer i) j r • basis _ (j - r, k + r) := by
  rw [quantumDividedPower_def, map_smul, LinearMap.smul_apply, datumModuleAlgebra_e_pow_basis,
    smul_smul, inv_mul_cancel_left₀ hr]

/-- The divided power `F^(r)` sends `y^j x^k` to `[k choose r] y^(j + r) x^(k - r)`, when
`[r]! ≠ 0`. -/
theorem datumModuleAlgebra_quantumDividedPower_f_basis (l : ι) {r : ℕ}
    (hr : quantumFactorial (q ^ D.symmetrizer i) r ≠ 0) (j k : ℕ) :
    (datumModuleAlgebra hq hω).action (quantumDividedPower (q ^ D.symmetrizer i) (f D q l) r)
        (basis _ (j, k)) =
      quantumBinomial (q ^ D.symmetrizer i) k r • basis _ (j + r, k - r) := by
  rw [quantumDividedPower_def, map_smul, LinearMap.smul_apply, datumModuleAlgebra_f_pow_basis,
    smul_smul, inv_mul_cancel_left₀ hr]

/-! ### The twisted Leibniz rules -/

/-- `K_μ` acts by algebra automorphisms. -/
theorem datumModuleAlgebra_k_mul (μ : Y) (a b : QuantumPlane (q ^ D.symmetrizer i)) :
    (datumModuleAlgebra hq hω).action (k D q μ) (a * b) =
      (datumModuleAlgebra hq hω).action (k D q μ) a *
        (datumModuleAlgebra hq hω).action (k D q μ) b := by
  simp [LeftModuleAlgebra.action_mul, Module.endTensorEndAlgHom_apply]

/-- The twisted Leibniz rule `E (a b) = E(a) b + Kᵢ(a) E(b)`. -/
theorem datumModuleAlgebra_e_mul (l : ι) (a b : QuantumPlane (q ^ D.symmetrizer i)) :
    (datumModuleAlgebra hq hω).action (e D q l) (a * b) =
      (datumModuleAlgebra hq hω).action (e D q l) a * b +
        (datumModuleAlgebra hq hω).action (simpleK D q l) a *
          (datumModuleAlgebra hq hω).action (e D q l) b := by
  simp [LeftModuleAlgebra.action_mul, Module.endTensorEndAlgHom_apply]

/-- The twisted Leibniz rule `F (a b) = F(a) Kᵢ⁻¹(b) + a F(b)`. -/
theorem datumModuleAlgebra_f_mul (l : ι) (a b : QuantumPlane (q ^ D.symmetrizer i)) :
    (datumModuleAlgebra hq hω).action (f D q l) (a * b) =
      (datumModuleAlgebra hq hω).action (f D q l) a *
          (datumModuleAlgebra hq hω).action (simpleKInv D q l) b +
        a * (datumModuleAlgebra hq hω).action (f D q l) b := by
  simp [LeftModuleAlgebra.action_mul, Module.endTensorEndAlgHom_apply]

end TauCeti.QuantumPlane
