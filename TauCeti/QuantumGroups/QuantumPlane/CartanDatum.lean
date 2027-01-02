/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Bialgebra.ModuleAlgebra.Basic
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Hopf
public import TauCeti.QuantumGroups.QuantumInteger.Binomial
public import TauCeti.QuantumGroups.QuantumPlane.Operators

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
  (basis _).scale (fun p => q ^ D.pairing (monomialWeight D i ω p) μ) id

private theorem torusOp_basis (μ : Y) (p : ℕ × ℕ) :
    torusOp D q i ω μ (basis _ p) = q ^ D.pairing (monomialWeight D i ω p) μ • basis _ p :=
  (basis _).scale_apply_basis _ id p

private theorem torusOp_mul (hq : q ≠ 0) (μ : Y) (a b : QuantumPlane (q ^ D.symmetrizer i)) :
    torusOp D q i ω μ (a * b) = torusOp D q i ω μ a * torusOp D q i ω μ b :=
  scale_zpow_mul hq (fun p p' => by rw [monomialWeight_add, map_add, LinearMap.add_apply]) a b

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
    simp only [mul_apply_eq_comp, torusOp_basis, map_smul, smul_smul, map_add, zpow_add₀ hq]
    rw [mul_comm]

private theorem torusOp_mul_torusOp_neg (hq : q ≠ 0) (μ : Y) :
    torusOp D q i ω μ * torusOp D q i ω (-μ) = 1 := by
  rw [torusOp_mul_torusOp hq, add_neg_cancel]
  exact (basis _).ext fun p => by simp [torusOp_basis]

private theorem torusOp_conj_raise (hq : q ≠ 0) (μ : Y) :
    torusOp D q i ω μ * raise _ * torusOp D q i ω (-μ) =
      q ^ D.pairing (D.root i) μ • raise (q ^ D.symmetrizer i) := by
  have hw (j k : ℕ) :
      monomialWeight D i ω (j, k + 1) = D.root i + monomialWeight D i ω (j + 1, k) := by
    simp only [monomialWeight_def, add_smul, one_smul]
    abel
  rw [torusOp, scale_mul_raise fun j k => by
      rw [hw, map_add, LinearMap.add_apply, zpow_add₀ hq], ← torusOp, smul_mul_assoc, mul_assoc,
    torusOp_mul_torusOp_neg hq, mul_one]

private theorem torusOp_conj_lower (hq : q ≠ 0) (μ : Y) :
    torusOp D q i ω μ * lower _ * torusOp D q i ω (-μ) =
      q ^ (-D.pairing (D.root i) μ) • lower (q ^ D.symmetrizer i) := by
  have hw (j k : ℕ) :
      monomialWeight D i ω (j + 1, k) = -D.root i + monomialWeight D i ω (j, k + 1) := by
    simp only [monomialWeight_def, add_smul, one_smul]
    abel
  rw [torusOp, scale_mul_lower fun j k => by
      rw [hw, map_add, map_neg, LinearMap.add_apply, LinearMap.neg_apply, zpow_add₀ hq], ← torusOp,
    smul_mul_assoc, mul_assoc, torusOp_mul_torusOp_neg hq, mul_one]

/-- The twisted Leibniz rule for `E`, in terms of the operator of `Kᵢ`. -/
private theorem raise_mul_torusOp (hω : D.coweight ω i = 1)
    (a b : QuantumPlane (q ^ D.symmetrizer i)) :
    raise _ (a * b) = raise _ a * b + torusOp D q i ω (D.simpleTorus i) a * raise _ b :=
  raise_mul (zpow_pairing_simpleTorus hω) a b

/-- The twisted Leibniz rule for `F`, in terms of the operator of `Kᵢ⁻¹`. -/
private theorem lower_mul_torusOp (hω : D.coweight ω i = 1)
    (a b : QuantumPlane (q ^ D.symmetrizer i)) :
    lower _ (a * b) = lower _ a * torusOp D q i ω (-D.simpleTorus i) b + a * lower _ b :=
  lower_mul (zpow_pairing_neg_simpleTorus hω) a b

variable [DecidableEq ι] [Subsingleton ι]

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
  commutator_self j := by
    rw [Subsingleton.elim j i]
    exact raise_mul_lower_sub_lower_mul_raise (zpow_pairing_simpleTorus hω)
      (zpow_pairing_neg_simpleTorus hω)
  commutator_ne hjk := (hjk (Subsingleton.elim _ _)).elim
  radical_e _ hx := lift_eq_zero_of_mem_halfRadical_of_subsingleton _ (fun j n hn =>
    raise_pow_eq_zero (Subsingleton.elim j i ▸
      quantumFactorial_eq_zero_of_freePairing_ι_pow_eq_zero _ (cartanBraiding_self D q j) hn)) hx
  radical_f _ hx := lift_eq_zero_of_mem_halfRadical_of_subsingleton _ (fun j n hn =>
    lower_pow_eq_zero (Subsingleton.elim j i ▸
      quantumFactorial_eq_zero_of_freePairing_ι_pow_eq_zero _ (cartanBraiding_self D q j) hn)) hx

private theorem datumTuple_e (hq : q ≠ 0) (hω : D.coweight ω i = 1) (j : ι) :
    (datumTuple hq hω).e j = raise _ := (rfl)

private theorem datumTuple_f (hq : q ≠ 0) (hω : D.coweight ω i = 1) (j : ι) :
    (datumTuple hq hω).f j = lower _ := (rfl)

private theorem datumTuple_k (hq : q ≠ 0) (hω : D.coweight ω i = 1) (μ : Y) :
    (datumTuple hq hω).k μ = torusOp D q i ω μ := (rfl)

/-- **The quantum plane as a module algebra**: for a Cartan datum with one simple root `αᵢ`, a
weight `ω` with `⟨ω, hᵢ⟩ = 1` and `q ≠ 0`, the algebra `U = QuantizedEnvelopingAlgebra D q` acts on
the quantum plane with parameter `q^(dᵢ)`, with `x` of weight `ω` and `y` of weight `ω - αᵢ`, by
`E (y^j x^k) = [j] y^(j - 1) x^(k + 1)` and `F (y^j x^k) = [k] y^(j + 1) x^(k - 1)`. -/
def datumModuleAlgebra (hq : q ≠ 0) (hω : D.coweight ω i = 1) :
    LeftModuleAlgebra K (QuantizedEnvelopingAlgebra D q) (QuantumPlane (q ^ D.symmetrizer i)) :=
  .ofAdjoinEqTop (QuantizedEnvelopingAlgebra.lift (datumTuple hq hω)) (adjoin_range_generator D q)
    (by
      rintro _ ⟨j | j | μ, rfl⟩
      · simp [datumTuple_e, ← basis_zero_zero, raise_basis]
      · simp [datumTuple_f, ← basis_zero_zero, lower_basis]
      · simp [datumTuple_k, ← basis_zero_zero, torusOp_basis, monomialWeight_def])
    (by
      rintro _ ⟨j | j | μ, rfl⟩ a b
      · obtain rfl := Subsingleton.elim i j
        simpa [datumTuple_e, datumTuple_k, Module.endTensorEndAlgHom_apply] using
          raise_mul_torusOp hω a b
      · obtain rfl := Subsingleton.elim i j
        simpa [datumTuple_f, datumTuple_k, Module.endTensorEndAlgHom_apply] using
          lower_mul_torusOp hω a b
      · simpa [datumTuple_k, Module.endTensorEndAlgHom_apply] using torusOp_mul hq μ a b)

variable (hq : q ≠ 0) (hω : D.coweight ω i = 1)

/-- `E` acts by the operator `raise`. -/
theorem datumModuleAlgebra_e (j : ι) :
    (datumModuleAlgebra hq hω).action (e D q j) = raise _ := by
  simp [datumModuleAlgebra, datumTuple_e]

/-- `F` acts by the operator `lower`. -/
theorem datumModuleAlgebra_f (j : ι) :
    (datumModuleAlgebra hq hω).action (f D q j) = lower _ := by
  simp [datumModuleAlgebra, datumTuple_f]

private theorem datumModuleAlgebra_k (μ : Y) :
    (datumModuleAlgebra hq hω).action (k D q μ) = torusOp D q i ω μ := by
  simp [datumModuleAlgebra, datumTuple_k]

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

/-- `Kᵢ⁻¹ (y^j x^k) = qᵢ^(j - k) y^j x^k`. -/
@[simp]
theorem datumModuleAlgebra_simpleKInv_basis (l : ι) (j k : ℕ) :
    (datumModuleAlgebra hq hω).action (simpleKInv D q l) (basis _ (j, k)) =
      (q ^ D.symmetrizer i) ^ ((j : ℤ) - k) • basis _ (j, k) := by
  rw [Subsingleton.elim l i, simpleKInv_def, datumModuleAlgebra_k_basis,
    zpow_pairing_neg_simpleTorus hω]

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

/-- `Kᵢ x = qᵢ x`. -/
@[simp]
theorem datumModuleAlgebra_simpleK_x (l : ι) :
    (datumModuleAlgebra hq hω).action (simpleK D q l) (x _) = q ^ D.symmetrizer i • x _ := by
  simp [x_eq_basis]

/-- `Kᵢ y = qᵢ⁻¹ y`. -/
@[simp]
theorem datumModuleAlgebra_simpleK_y (l : ι) :
    (datumModuleAlgebra hq hω).action (simpleK D q l) (y _) = (q ^ D.symmetrizer i)⁻¹ • y _ := by
  simp [y_eq_basis]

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

/-- `K_μ` preserves multiplication: `K_μ (a b) = K_μ(a) K_μ(b)`. -/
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
