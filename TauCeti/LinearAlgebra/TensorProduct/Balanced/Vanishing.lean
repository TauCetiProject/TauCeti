/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.TensorProduct.Balanced.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Vanishing of balanced tensors

Let `A` be a ring, not necessarily commutative, `N` a right `A`-module and `M` a left `A`-module.
Every element of `N ⊗_A M` is a finite sum `∑ j, x j ⊗ m j`
(`TauCeti.BalancedTensorProduct.exists_eq_sum_tmul`). If the `m j` generate `M`, such a sum vanishes
exactly when it vanishes for a trivial reason: `x j = ∑ i, z i · b i j` for some `z i ∈ N` and
relations `∑ j, b i j • m j = 0` between the `m j`
(`TauCeti.BalancedTensorProduct.sum_tmul_eq_zero_iff`). For a commutative ring this is Mathlib's
`TensorProduct.vanishesTrivially_iff_sum_tmul_eq_zero`.

## References

* T. Y. Lam, *Lectures on modules and rings*, Graduate Texts in Mathematics 189, Springer, 1999,
  §4.
-/

public section

open MulOpposite

namespace TauCeti.BalancedTensorProduct

variable {A M N : Type*} [Ring A] [AddCommGroup M] [Module A M] [AddCommGroup N] [Module Aᵐᵒᵖ N]

/-- Every element of a balanced tensor product is a finite sum of pure tensors. -/
theorem exists_eq_sum_tmul (z : BalancedTensorProduct ℤ A N M) :
    ∃ (n : ℕ) (x : Fin n → N) (m : Fin n → M), z = ∑ j, tmul ℤ A (x j) (m j) := by
  induction z using induction_on with
  | ht x m => exact ⟨1, fun _ ↦ x, fun _ ↦ m, by simp⟩
  | ha z z' hz hz' =>
    obtain ⟨n, x, m, rfl⟩ := hz
    obtain ⟨n', x', m', rfl⟩ := hz'
    exact ⟨n + n', Fin.append x x', Fin.append m m', by simp [Fin.sum_univ_add]⟩

variable {ι : Type*} [Fintype ι] {m : ι → M} {x : ι → N}

/-- A sum `∑ j, x j ⊗ m j` whose left entries are combinations of relations between the `m j` is
zero. -/
theorem sum_tmul_eq_zero_of_eq_sum {κ : Type*} [Fintype κ] {b : κ → ι → A} {z : κ → N}
    (hx : ∀ j, x j = ∑ i, op (b i j) • z i) (hb : ∀ i, ∑ j, b i j • m j = 0) :
    ∑ j, tmul ℤ A (x j) (m j) = 0 := by
  simp only [hx, sum_tmul, balance]
  rw [Finset.sum_comm]
  exact Finset.sum_eq_zero fun i _ ↦ by rw [← tmul_sum, hb, tmul_zero]

variable (N m) in
/-- The additive span in `N ^ ι` of the vectors `(z · b j)_j` with `∑ j, b j • m j = 0`. -/
private def trivialVectors : Submodule ℤ (ι → N) :=
  Submodule.span ℤ {v | ∃ (b : ι → A) (z : N), ∑ j, b j • m j = 0 ∧ v = fun j ↦ op (b j) • z}

variable (N) in
/-- The class of `(z · b j)_j` modulo trivial vectors depends only on `∑ j, b j • m j`. -/
private theorem mkQ_eq_of_sum_smul_eq {b b' : ι → A} (h : ∑ j, b j • m j = ∑ j, b' j • m j)
    (z : N) : (trivialVectors (A := A) N m).mkQ (fun j ↦ op (b j) • z) =
      (trivialVectors (A := A) N m).mkQ (fun j ↦ op (b' j) • z) := by
  rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
  refine Submodule.subset_span ⟨b - b', z, ?_, ?_⟩
  · simp [sub_smul, h]
  · ext j
    simp [sub_smul]

variable (N) in
/-- If the `m j` generate `M`, then `z ⊗ ∑ j, b j • m j ↦ [(z · b j)_j]` is well defined on
`N ⊗_A M`. -/
private theorem exists_addMonoidHom_trivialVectors
    (hm : Submodule.span A (Set.range m) = ⊤) :
    ∃ φ : BalancedTensorProduct ℤ A N M →+ (ι → N) ⧸ trivialVectors (A := A) N m,
      ∀ (z : N) (b : ι → A), φ (tmul ℤ A z (∑ j, b j • m j)) =
        (trivialVectors N m).mkQ fun j ↦ op (b j) • z := by
  have hs (y : M) : ∃ b : ι → A, ∑ j, b j • m j = y :=
    (Submodule.mem_span_range_iff_exists_fun A).mp (hm ▸ Submodule.mem_top)
  choose s hs using hs
  let ψ (z : N) : M →+ (ι → N) ⧸ trivialVectors (A := A) N m :=
    AddMonoidHom.mk' (fun y ↦ (trivialVectors N m).mkQ fun j ↦ op (s y j) • z) fun y y' ↦ by
      rw [← map_add, mkQ_eq_of_sum_smul_eq N (b' := s y + s y') (by
        simp [add_smul, Finset.sum_add_distrib, hs])]
      congr 1
      ext j
      simp [add_smul]
  let Ψ : N →+ M →+ (ι → N) ⧸ trivialVectors (A := A) N m :=
    AddMonoidHom.mk' ψ fun z z' ↦ AddMonoidHom.ext fun y ↦ by
      simp only [ψ, AddMonoidHom.mk'_apply, add_apply, ← map_add]
      congr 1
      ext j
      simp
  have hΨ (z : N) (y : M) : Ψ z y = (trivialVectors N m).mkQ fun j ↦ op (s y j) • z := rfl
  refine ⟨liftAddHom Ψ fun a z y ↦ ?_, fun z b ↦ ?_⟩
  · have h : ∑ j, (a * s y j) • m j = ∑ j, s (a • y) j • m j := by
      simp only [mul_smul, ← Finset.smul_sum, hs]
    simpa only [hΨ, op_mul, mul_smul] using mkQ_eq_of_sum_smul_eq N h z
  · rw [liftAddHom_tmul, hΨ]
    exact mkQ_eq_of_sum_smul_eq N (hs _) z

/-- **Vanishing criterion for balanced tensors.** If the `m j` generate the left module `M`, then
`∑ j, x j ⊗ m j = 0` in `N ⊗_A M` if and only if `x j = ∑ i, z i · b i j` for some `z i ∈ N` and
coefficients with `∑ j, b i j • m j = 0` for every `i`. -/
theorem sum_tmul_eq_zero_iff (hm : Submodule.span A (Set.range m) = ⊤) :
    ∑ j, tmul ℤ A (x j) (m j) = 0 ↔ ∃ (r : ℕ) (b : Fin r → ι → A) (z : Fin r → N),
      (∀ j, x j = ∑ i, op (b i j) • z i) ∧ ∀ i, ∑ j, b i j • m j = 0 := by
  classical
  refine ⟨fun h ↦ ?_, fun ⟨_, _, _, hx, hb⟩ ↦ sum_tmul_eq_zero_of_eq_sum hx hb⟩
  obtain ⟨φ, hφ⟩ := exists_addMonoidHom_trivialVectors N hm
  have hsingle (j : ι) : φ (tmul ℤ A (x j) (m j)) =
      (trivialVectors N m).mkQ (Pi.single j (x j)) := by
    have hj : m j = ∑ k, (Pi.single j 1 : ι → A) k • m k := by
      simp [Pi.single_apply, ite_smul]
    rw [hj, hφ]
    congr 1
    ext k
    rcases eq_or_ne k j with rfl | hk <;> simp [*]
  have hmem : x ∈ trivialVectors (A := A) N m := by
    rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, ← Finset.univ_sum_single x,
      map_sum]
    simpa only [map_sum, hsingle, map_zero] using congrArg φ h
  obtain ⟨r, c, v, rfl⟩ := Submodule.mem_span_set'.mp hmem
  choose b z hb hv using fun i ↦ (v i).property
  refine ⟨r, b, fun i ↦ c i • z i, fun j ↦ ?_, hb⟩
  simp only [Finset.sum_apply, Pi.smul_apply, hv, smul_comm (c _) (op _)]

end TauCeti.BalancedTensorProduct
