/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Eigenspace.Scale
public import TauCeti.QuantumGroups.QuantumInteger.Factorial
public import TauCeti.QuantumGroups.QuantumPlane.Basic

import Mathlib.LinearAlgebra.Basis.Bilinear
import Mathlib.Tactic.Ring

/-!
# The operators `E`, `F` and `K` on the quantum plane

Let `t` be an element of a field `K`. On the quantum plane `K⟨x, y⟩ / (x y - t y x)`, with monomial
basis `y^j x^k`, this file defines the operators

* `E (y^j x^k) = [j]_t y^(j - 1) x^(k + 1)` (`TauCeti.QuantumPlane.raise`);
* `F (y^j x^k) = [k]_t y^(j + 1) x^(k - 1)` (`TauCeti.QuantumPlane.lower`),

where `[r]_t` is the symmetric quantum integer, and compares them with the operators
`(basis t).scale c id` scaling the monomial `y^j x^k` by `c (j, k)`. These identities give the
actions of rank-one quantum groups on the quantum plane: of `UqSl2 q` in
`TauCeti.QuantumGroups.QuantumPlane.ModuleAlgebra`, and of the quantized enveloping algebra of a
Cartan datum with one simple root in `TauCeti.QuantumGroups.QuantumPlane.CartanDatum`.

## Main results

* `TauCeti.QuantumPlane.raise_pow_basis`, `TauCeti.QuantumPlane.lower_pow_basis`: the powers of `E`
  and `F` on monomials; they vanish when `[r]_t! = 0` (`TauCeti.QuantumPlane.raise_pow_eq_zero`,
  `TauCeti.QuantumPlane.lower_pow_eq_zero`).
* `TauCeti.QuantumPlane.scale_mul_raise`, `TauCeti.QuantumPlane.scale_mul_lower`,
  `TauCeti.QuantumPlane.raise_mul_lower_sub_lower_mul_raise`: the commutation relations.
* `TauCeti.QuantumPlane.scale_mul`, `TauCeti.QuantumPlane.raise_mul`,
  `TauCeti.QuantumPlane.lower_mul`: the action on products.

## References

* C. Kassel, *Quantum Groups*, Graduate Texts in Mathematics 155, Chapter VII, Section 3.
-/

public section

noncomputable section

namespace TauCeti.QuantumPlane

variable {K : Type*} [Field K] (t : K)

/-- The operator `E`: `y^j x^k ↦ [j]_t y^(j - 1) x^(k + 1)`. -/
def raise : Module.End K (QuantumPlane t) :=
  (basis t).constr K fun p => quantumInteger t p.1 • basis t (p.1 - 1, p.2 + 1)

/-- The operator `F`: `y^j x^k ↦ [k]_t y^(j + 1) x^(k - 1)`. -/
def lower : Module.End K (QuantumPlane t) :=
  (basis t).constr K fun p => quantumInteger t p.2 • basis t (p.1 + 1, p.2 - 1)

variable {t}

/-- `E (y^j x^k) = [j]_t y^(j - 1) x^(k + 1)`; this vanishes when `j = 0`. -/
@[simp]
theorem raise_basis (j k : ℕ) :
    raise t (basis t (j, k)) = quantumInteger t j • basis t (j - 1, k + 1) :=
  (basis t).constr_basis K _ (j, k)

/-- `F (y^j x^k) = [k]_t y^(j + 1) x^(k - 1)`; this vanishes when `k = 0`. -/
@[simp]
theorem lower_basis (j k : ℕ) :
    lower t (basis t (j, k)) = quantumInteger t k • basis t (j + 1, k - 1) :=
  (basis t).constr_basis K _ (j, k)

private theorem scale_basis (c : ℕ × ℕ → K) (p : ℕ × ℕ) :
    (basis t).scale c id (basis t p) = c p • basis t p :=
  (basis t).scale_apply_basis c id p

/-! ### Powers -/

/-- `E^r (y^j x^k) = [r]! [j choose r] y^(j - r) x^(k + r)`. -/
theorem raise_pow_basis (r j k : ℕ) :
    (raise t ^ r) (basis t (j, k)) =
      (quantumFactorial t r * quantumBinomial t j r) • basis t (j - r, k + r) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, map_smul, raise_basis, smul_smul,
      quantumFactorial_mul_quantumBinomial_mul_quantumInteger, Nat.sub_sub, add_assoc]

/-- `F^r (y^j x^k) = [r]! [k choose r] y^(j + r) x^(k - r)`. -/
theorem lower_pow_basis (r j k : ℕ) :
    (lower t ^ r) (basis t (j, k)) =
      (quantumFactorial t r * quantumBinomial t k r) • basis t (j + r, k - r) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, map_smul, lower_basis, smul_smul,
      quantumFactorial_mul_quantumBinomial_mul_quantumInteger, Nat.sub_sub, add_assoc]

/-- `E^r = 0` when `[r]_t! = 0`, for instance for `r ≥ ℓ` when `t²` has finite order `ℓ > 1`. -/
theorem raise_pow_eq_zero {r : ℕ} (h : quantumFactorial t r = 0) : raise t ^ r = 0 :=
  (basis t).ext fun ⟨j, k⟩ => by simp [raise_pow_basis, h]

/-- `F^r = 0` when `[r]_t! = 0`, for instance for `r ≥ ℓ` when `t²` has finite order `ℓ > 1`. -/
theorem lower_pow_eq_zero {r : ℕ} (h : quantumFactorial t r = 0) : lower t ^ r = 0 :=
  (basis t).ext fun ⟨j, k⟩ => by simp [lower_pow_basis, h]

/-! ### Commutation relations -/

/-- If `c (j, k + 1) = a c (j + 1, k)`, then the operator `S` scaling `y^j x^k` by `c (j, k)`
satisfies `S E = a E S`. -/
theorem scale_mul_raise {c : ℕ × ℕ → K} {a : K}
    (hc : ∀ j k : ℕ, c (j, k + 1) = a * c (j + 1, k)) :
    (basis t).scale c id * raise t = a • (raise t * (basis t).scale c id) :=
  (basis t).ext fun ⟨j, k⟩ => by
    rcases j with _ | j
    · simp
    · simp only [mul_apply_eq_comp, LinearMap.smul_apply, raise_basis, scale_basis, map_smul,
        smul_smul, Nat.add_sub_cancel, hc]
      congr 1
      ring

/-- If `c (j + 1, k) = a c (j, k + 1)`, then the operator `S` scaling `y^j x^k` by `c (j, k)`
satisfies `S F = a F S`. -/
theorem scale_mul_lower {c : ℕ × ℕ → K} {a : K}
    (hc : ∀ j k : ℕ, c (j + 1, k) = a * c (j, k + 1)) :
    (basis t).scale c id * lower t = a • (lower t * (basis t).scale c id) :=
  (basis t).ext fun ⟨j, k⟩ => by
    rcases k with _ | k
    · simp
    · simp only [mul_apply_eq_comp, LinearMap.smul_apply, lower_basis, scale_basis, map_smul,
        smul_smul, Nat.add_sub_cancel, hc]
      congr 1
      ring

private theorem raise_lower_basis (j k : ℕ) :
    raise t (lower t (basis t (j, k))) =
      (quantumInteger t k * quantumInteger t (j + 1)) • basis t (j, k) := by
  rcases k with _ | k <;> simp [smul_smul]

private theorem lower_raise_basis (j k : ℕ) :
    lower t (raise t (basis t (j, k))) =
      (quantumInteger t j * quantumInteger t (k + 1)) • basis t (j, k) := by
  rcases j with _ | j <;> simp [smul_smul]

/-- The commutator relation `E F - F E = (t - t⁻¹)⁻¹ (K₊ - K₋)`, where `K₊` and `K₋` scale
`y^j x^k` by `t^(k - j)` and `t^(j - k)`. For `t ≠ 0` they are inverse to each other. -/
theorem raise_mul_lower_sub_lower_mul_raise {c c' : ℕ × ℕ → K}
    (hc : ∀ j k : ℕ, c (j, k) = t ^ ((k : ℤ) - j))
    (hc' : ∀ j k : ℕ, c' (j, k) = t ^ ((j : ℤ) - k)) :
    raise t * lower t - lower t * raise t =
      (t - t⁻¹)⁻¹ • ((basis t).scale c id - (basis t).scale c' id) :=
  (basis t).ext fun ⟨j, k⟩ => by
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, mul_apply_eq_comp, raise_lower_basis,
      lower_raise_basis, scale_basis, hc, hc', ← sub_smul, smul_smul]
    congr 1
    -- The scalar identity is `[k] [j + 1] - [j] [k + 1] = [k - j]`.
    have h := quantumInteger_sub t k j
    rw [quantumInteger_def, show -((k : ℤ) - j) = j - k by ring, div_eq_inv_mul] at h
    rw [h]
    ring

/-! ### Products -/

/-- A bilinear identity of the shape of a twisted Leibniz rule holds once it holds on monomials. -/
private theorem apply_mul_of_basis (u A B C G : Module.End K (QuantumPlane t))
    (h : ∀ p p', u (basis t p * basis t p') =
      A (basis t p) * B (basis t p') + C (basis t p) * G (basis t p')) (a b : QuantumPlane t) :
    u (a * b) = A a * B b + C a * G b := by
  have hext : (LinearMap.mul K _).compr₂ u =
      (LinearMap.mul K _).compl₁₂ A B + (LinearMap.mul K _).compl₁₂ C G :=
    LinearMap.ext_basis (basis t) (basis t) fun p p' => by simpa using h p p'
  simpa using LinearMap.congr_fun₂ hext a b

/-- An operator scaling the monomials by a character of the exponents is multiplicative. -/
theorem scale_mul {c : ℕ × ℕ → K} (hc : ∀ p p', c (p + p') = c p * c p') (a b : QuantumPlane t) :
    (basis t).scale c id (a * b) = (basis t).scale c id a * (basis t).scale c id b := by
  simpa using apply_mul_of_basis ((basis t).scale c id) ((basis t).scale c id)
    ((basis t).scale c id) 0 0 (fun ⟨j, k⟩ ⟨m, n⟩ => by
      have := hc (j, k) (m, n)
      rw [Prod.mk_add_mk] at this
      simp only [basis_mul_basis, map_smul, scale_basis, this, smul_mul_smul_comm, smul_smul,
        LinearMap.zero_apply, mul_zero, add_zero]
      congr 1
      ring) a b

/-- The operator scaling a monomial of exponents `p` by `c ^ w p`, for an additive weight `w`, is
multiplicative. -/
theorem scale_zpow_mul {c : K} (hc : c ≠ 0) {w : ℕ × ℕ → ℤ} (hw : ∀ p p', w (p + p') = w p + w p')
    (a b : QuantumPlane t) :
    (basis t).scale (fun p => c ^ w p) id (a * b) =
      (basis t).scale (fun p => c ^ w p) id a * (basis t).scale (fun p => c ^ w p) id b :=
  scale_mul (fun p p' => by rw [hw, zpow_add₀ hc]) a b

/-- Multiples of monomials agree when their coefficients and exponents do. -/
private theorem smul_basis_congr {c c' : K} {j k j' k' : ℕ} (hc : c = c') (hj : j = j')
    (hk : k = k') : c • basis t (j, k) = c' • basis t (j', k') := by
  rw [hc, hj, hk]

/-- At `t = 0` every quantum integer is zero, and so is `E`. -/
private theorem raise_zero : raise (0 : K) = 0 :=
  (basis 0).ext fun ⟨j, k⟩ => by simp [quantumInteger_def]

/-- At `t = 0` every quantum integer is zero, and so is `F`. -/
private theorem lower_zero : lower (0 : K) = 0 :=
  (basis 0).ext fun ⟨j, k⟩ => by simp [quantumInteger_def]

/-- The twisted Leibniz rule `E (a b) = E(a) b + K₊(a) E(b)`, where `K₊` scales `y^j x^k` by
`t^(k - j)`. -/
theorem raise_mul {c : ℕ × ℕ → K} (hc : ∀ j k : ℕ, c (j, k) = t ^ ((k : ℤ) - j))
    (a b : QuantumPlane t) :
    raise t (a * b) = raise t a * b + (basis t).scale c id a * raise t b := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp [raise_zero]
  refine apply_mul_of_basis (raise t) (raise t) LinearMap.id ((basis t).scale c id) (raise t)
    (fun ⟨j, k⟩ ⟨m, n⟩ => ?_) a b
  -- On monomials this is `[j + m] = t^m [j] + t^(-j) [m]`, with the powers of `t` from reordering.
  have h₀ : raise t (basis t (j, k) * basis t (m, n)) =
      (t ^ (k * m) * quantumInteger t (j + m : ℕ)) • basis t (j + m - 1, k + n + 1) := by
    simp only [basis_mul_basis, map_smul, raise_basis, smul_smul]
  have h₁ : raise t (basis t (j, k)) * basis t (m, n) =
      (t ^ (k * m) * (t ^ m * quantumInteger t j)) • basis t (j + m - 1, k + n + 1) := by
    rcases j with _ | j
    · simp
    simp only [raise_basis, smul_mul_assoc, basis_mul_basis, smul_smul]
    exact smul_basis_congr (by ring) (by omega) (by omega)
  have h₂ : (basis t).scale c id (basis t (j, k)) * raise t (basis t (m, n)) =
      (t ^ (k * m) * (t ^ (-(j : ℤ)) * quantumInteger t m)) •
        basis t (j + m - 1, k + n + 1) := by
    rcases m with _ | m
    · simp
    simp only [scale_basis, hc, raise_basis, smul_mul_smul_comm, basis_mul_basis, smul_smul,
      Nat.add_sub_cancel]
    refine smul_basis_congr ?_ (by omega) (by omega)
    rw [sub_eq_add_neg, zpow_add₀ ht, zpow_natCast]
    ring
  rw [LinearMap.id_apply, h₀, h₁, h₂, ← add_smul, ← mul_add, Nat.cast_add, add_comm (j : ℤ),
    quantumInteger_add, zpow_natCast]

/-- The twisted Leibniz rule `F (a b) = F(a) K₋(b) + a F(b)`, where `K₋` scales `y^j x^k` by
`t^(j - k)`. -/
theorem lower_mul {c : ℕ × ℕ → K} (hc : ∀ j k : ℕ, c (j, k) = t ^ ((j : ℤ) - k))
    (a b : QuantumPlane t) :
    lower t (a * b) = lower t a * (basis t).scale c id b + a * lower t b := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp [lower_zero]
  refine apply_mul_of_basis (lower t) (lower t) ((basis t).scale c id) LinearMap.id (lower t)
    (fun ⟨j, k⟩ ⟨m, n⟩ => ?_) a b
  -- On monomials this is `[k + n] = t^(-n) [k] + t^k [n]`, with the powers of `t` from reordering.
  have h₀ : lower t (basis t (j, k) * basis t (m, n)) =
      (t ^ (k * m) * quantumInteger t (k + n : ℕ)) • basis t (j + m + 1, k + n - 1) := by
    simp only [basis_mul_basis, map_smul, lower_basis, smul_smul]
  have h₁ : lower t (basis t (j, k)) * (basis t).scale c id (basis t (m, n)) =
      (t ^ (k * m) * (t ^ (-(n : ℤ)) * quantumInteger t k)) •
        basis t (j + m + 1, k + n - 1) := by
    rcases k with _ | k
    · simp
    simp only [scale_basis, hc, lower_basis, smul_mul_smul_comm, basis_mul_basis, smul_smul,
      Nat.add_sub_cancel]
    refine smul_basis_congr ?_ (by omega) (by omega)
    rw [sub_eq_add_neg, zpow_add₀ ht, zpow_natCast]
    ring
  have h₂ : basis t (j, k) * lower t (basis t (m, n)) =
      (t ^ (k * m) * (t ^ k * quantumInteger t n)) • basis t (j + m + 1, k + n - 1) := by
    rcases n with _ | n
    · simp
    simp only [lower_basis, mul_smul_comm, basis_mul_basis, smul_smul]
    exact smul_basis_congr (by ring) (by omega) (by omega)
  rw [LinearMap.id_apply, h₀, h₁, h₂, ← add_smul, ← mul_add, Nat.cast_add, quantumInteger_add,
    zpow_natCast]
  congr 2
  ring

end TauCeti.QuantumPlane
