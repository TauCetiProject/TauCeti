/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.BilinearMap
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Antipode
public import TauCeti.QuantumGroups.QuantumPlane.HomogeneousModule
import Mathlib.LinearAlgebra.Basis.Bilinear
import Mathlib.Tactic.Ring

/-!
# The invariant form on the homogeneous parts of the quantum plane

Let `t ∈ K` and let `w_j = y^j x^(n - j)`, `0 ≤ j ≤ n`, be the monomials of degree `n` in the
quantum plane with parameter `t`. This file defines the bilinear form on the degree-`n` part with

`(w_j, w_(n - j)) = (-1)^j t^(j (j + 1 - n)) [j]! [n - j]!`

and all other values `(w_j, w_k)` equal to `0`. For `t = q^(dᵢ)` the degree-`n` part is a module
over the quantized enveloping algebra `U` of a datum with one simple root `αᵢ` and a weight `ω` with
`⟨ω, hᵢ⟩ = 1`. If `αᵢ = 2ω`, the form is invariant: `(u a, b) = (a, S(u) b)` for the antipode `S` of
`U` and every `u ∈ U`. This holds for every `q ≠ 0`, roots of unity included.

The condition `αᵢ = 2ω` holds for the simply connected datum of rank one. For the `Eᵢ` and `Fᵢ` it
is not needed, but `K_y` acts on `w_j` and `w_(n - j)` by powers of `q` whose exponents add up to
`n ⟨2ω - αᵢ, y⟩`.

## Main definitions

* `TauCeti.QuantumPlane.homogeneousForm`: the form.

## Main results

* `TauCeti.QuantumPlane.homogeneousForm_homogeneousAction_left`: the form is invariant.

## References

* H. H. Andersen, P. Polo, K. Wen, *Representations of quantum algebras*, Invent. Math. 104
  (1991), 1–59, Proposition 3.3.
-/

public section

noncomputable section

open _root_.Module

namespace TauCeti.QuantumPlane

open QuantizedEnvelopingAlgebra

section Form

variable {K : Type*} [Field K] (t : K) (n : ℕ)

/-- The bilinear form on the degree-`n` part of the quantum plane with
`(w_j, w_(n - j)) = (-1)^j t^(j (j + 1 - n)) [j]! [n - j]!` and all other values on monomials equal
to `0`. -/
def homogeneousForm : homogeneousSubmodule t n →ₗ[K] homogeneousSubmodule t n →ₗ[K] K :=
  (homogeneousBasis t n).constr K fun j =>
    ((-1) ^ (j : ℕ) * t ^ ((j : ℤ) * (j + 1 - n)) *
      (quantumFactorial t j * quantumFactorial t (n - j))) • (homogeneousBasis t n).coord j.rev

/-- The values of the form on monomials. -/
@[simp]
theorem homogeneousForm_basis (j k : Fin (n + 1)) :
    homogeneousForm t n (homogeneousBasis t n j) (homogeneousBasis t n k) =
      if (j : ℕ) + k = n then (-1) ^ (j : ℕ) * t ^ ((j : ℤ) * (j + 1 - n)) *
        (quantumFactorial t j * quantumFactorial t (n - j)) else 0 := by
  have h : j.rev = k ↔ (j : ℕ) + k = n := by
    rw [Fin.ext_iff, Fin.val_rev]
    omega
  simp [homogeneousForm, Finsupp.single_apply, h]

end Form

variable {ι X Y K : Type*} [AddCommGroup X] [AddCommGroup Y] [Field K] [DecidableEq ι]
  [Subsingleton ι] {D : CartanDatum ι X Y} {q : K} {i : ι} {ω : X}
  (hq : q ≠ 0) (hω : D.coweight ω i = 1) {n : ℕ}

/-- The form is invariant under `Fᵢ`: `(F a, b) = (a, S(F) b)` on monomials. -/
private theorem homogeneousForm_f_basis (l : ι) (j k : Fin (n + 1)) :
    homogeneousForm _ n (homogeneousAction hq hω n (f D q l) (homogeneousBasis _ n j))
        (homogeneousBasis _ n k) =
      homogeneousForm _ n (homogeneousBasis _ n j) (homogeneousAction hq hω n
        (antipodeLinearEquiv D q (f D q l)) (homogeneousBasis _ n k)) := by
  have ht : q ^ D.symmetrizer i ≠ 0 := pow_ne_zero _ hq
  rw [antipodeLinearEquiv_f, ← neg_one_smul K, map_smul, map_mul, LinearMap.smul_apply,
    mul_apply_eq_comp, homogeneousAction_simpleK_basis]
  -- `F w_n = 0`, and `F` never reaches `w_0`.
  rcases j.is_le.eq_or_lt with hj | hj
  · obtain rfl : j = Fin.last n := Fin.ext hj
    rcases k.is_le.eq_or_lt with hk | hk
    · obtain rfl : k = Fin.last n := Fin.ext hk
      simp
    · have hF := homogeneousAction_f_basis hq hω l hk
      simp [hF, homogeneousForm_basis]
  have hFj := homogeneousAction_f_basis hq hω l hj
  rcases k.is_le.eq_or_lt with hk | hk
  · obtain rfl : k = Fin.last n := Fin.ext hk
    simp [hFj, homogeneousForm_basis]
  have hFk := homogeneousAction_f_basis hq hω l hk
  simp only [Fin.eta] at hFj hFk
  simp only [hFj, hFk, map_smul, LinearMap.smul_apply, homogeneousForm_basis, smul_eq_mul]
  obtain ⟨j, _⟩ := j
  obtain ⟨k, _⟩ := k
  dsimp only
  by_cases h : j + 1 + k = n
  · subst h
    rw [ite_eq_left rfl, ite_eq_left (by omega), show j + 1 + k - j = k + 1 by omega,
      show j + 1 + k - (j + 1) = k by omega, show j + 1 + k - k = j + 1 by omega,
      quantumFactorial_succ, quantumFactorial_succ,
      show ((j + 1 : ℕ) : ℤ) * ((j + 1 : ℕ) + 1 - (j + 1 + k : ℕ)) =
        ((j + 1 + k : ℕ) - 2 * (k : ℤ)) + j * (j + 1 - (j + 1 + k : ℕ)) by push_cast; ring,
      zpow_add₀ ht]
    push_cast
    ring
  · simp [h, show ¬ j + (k + 1) = n by omega]

/-- The form is invariant under `Eᵢ`: `(E a, b) = (a, S(E) b)` on monomials. -/
private theorem homogeneousForm_e_basis (l : ι) (j k : Fin (n + 1)) :
    homogeneousForm _ n (homogeneousAction hq hω n (e D q l) (homogeneousBasis _ n j))
        (homogeneousBasis _ n k) =
      homogeneousForm _ n (homogeneousBasis _ n j) (homogeneousAction hq hω n
        (antipodeLinearEquiv D q (e D q l)) (homogeneousBasis _ n k)) := by
  have ht : q ^ D.symmetrizer i ≠ 0 := pow_ne_zero _ hq
  rw [antipodeLinearEquiv_e, ← neg_one_smul K, map_smul, map_mul, LinearMap.smul_apply,
    mul_apply_eq_comp]
  simp only [homogeneousAction_e_basis, homogeneousAction_simpleKInv_basis, map_smul,
    LinearMap.smul_apply, homogeneousForm_basis, smul_eq_mul]
  obtain ⟨j, hj⟩ := j
  obtain ⟨k, hk⟩ := k
  -- `E w_0 = 0`, and `E` never reaches `w_n`.
  rcases j with _ | j
  · rcases k with _ | k
    · simp
    · simp [show k ≠ n by omega]
  rcases k with _ | k
  · simp [show j ≠ n by omega]
  simp only [Nat.add_sub_cancel]
  by_cases h : j + (k + 1) = n
  · subst h
    rw [ite_eq_left rfl, ite_eq_left (by omega), show j + (k + 1) - j = k + 1 by omega,
      show j + (k + 1) - (j + 1) = k by omega, quantumFactorial_succ, quantumFactorial_succ,
      show (j : ℤ) * (j + 1 - (j + (k + 1) : ℕ)) = (2 * (k : ℤ) - (j + (k + 1) : ℕ)) +
        (j + 1 : ℕ) * ((j + 1 : ℕ) + 1 - (j + (k + 1) : ℕ)) by push_cast; ring, zpow_add₀ ht]
    push_cast
    ring
  · simp [h, show ¬ j + 1 + k = n by omega]

/-- **The form is invariant**: `(u a, b) = (a, S(u) b)` for every `u` in the quantized enveloping
algebra, with `S` the antipode, when `αᵢ = 2ω`. -/
theorem homogeneousForm_homogeneousAction_left (hα : D.root i = 2 • ω)
    (u : QuantizedEnvelopingAlgebra D q) (a b : homogeneousSubmodule (q ^ D.symmetrizer i) n) :
    homogeneousForm _ n (homogeneousAction hq hω n u a) b =
      homogeneousForm _ n a (homogeneousAction hq hω n (antipodeLinearEquiv D q u) b) := by
  -- Both sides are bilinear in `a` and `b`, so it is enough to take monomials.
  have hbasis {u u' : QuantizedEnvelopingAlgebra D q}
      (h : ∀ j k, homogeneousForm _ n (homogeneousAction hq hω n u (homogeneousBasis _ n j))
          (homogeneousBasis _ n k) = homogeneousForm _ n (homogeneousBasis _ n j)
            (homogeneousAction hq hω n u' (homogeneousBasis _ n k)))
      (a b : homogeneousSubmodule (q ^ D.symmetrizer i) n) :
      homogeneousForm _ n (homogeneousAction hq hω n u a) b =
        homogeneousForm _ n a (homogeneousAction hq hω n u' b) := by
    have H : homogeneousForm _ n ∘ₗ homogeneousAction hq hω n u =
        (homogeneousForm _ n).compl₂ (homogeneousAction hq hω n u') :=
      LinearMap.ext_basis (homogeneousBasis _ n) (homogeneousBasis _ n) h
    exact LinearMap.congr_fun (LinearMap.congr_fun H a) b
  induction u using QuantizedEnvelopingAlgebra.induction generalizing a b with
  | algebraMap' c => simp [Algebra.algebraMap_eq_smul_one]
  | e l => exact hbasis (homogeneousForm_e_basis hq hω l) a b
  | f l => exact hbasis (homogeneousForm_f_basis hq hω l) a b
  | k y =>
    refine hbasis (fun j k => ?_) a b
    rw [antipodeLinearEquiv_k, homogeneousAction_k_basis, homogeneousAction_k_basis, map_smul,
      map_smul, LinearMap.smul_apply, homogeneousForm_basis]
    split_ifs with h
    · congr 2
      simp only [hα, map_neg, map_sub, map_nsmul, LinearMap.sub_apply, LinearMap.smul_apply,
        nsmul_eq_mul, ← h]
      push_cast
      ring
    · simp
  | add u u' hu hu' => simp only [map_add, LinearMap.add_apply, hu, hu']
  | mul u u' hu hu' =>
    rw [antipodeLinearEquiv_mul, map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp, hu,
      hu']

end TauCeti.QuantumPlane
