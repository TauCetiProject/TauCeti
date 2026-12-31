/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.TensorProduct.Balanced.Basic

import Mathlib.Algebra.Module.BigOperators
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Vanishing of balanced tensors

Let `A` be a ring, not necessarily commutative, `N` a right `A`-module and `M` a left `A`-module.
Every element of `N ⊗_A M` is a finite sum `∑ j, x j ⊗ m j`
(`TauCeti.BalancedTensorProduct.exists_sum_tmul_eq`). If the `m j` generate `M`, such a sum vanishes
exactly when it vanishes for a trivial reason: `x j = ∑ i, z i · b i j` for some `z i ∈ N` and
relations `∑ j, b i j • m j = 0` between the `m j`
(`TauCeti.BalancedTensorProduct.sum_tmul_eq_zero_iff`). For a commutative ring this is Mathlib's
`TensorProduct.vanishesTrivially_iff_sum_tmul_eq_zero`. If the `m j` do not generate `M`, the
criterion holds as soon as `N ⊗_A -` preserves the inclusion of their span
(`TauCeti.BalancedTensorProduct.sum_tmul_eq_zero_iff_of_injective_lTensor`).

The rows `b i` may be replaced by any finite family of rows whose span contains them
(`TauCeti.exists_forall_eq_sum_op_smul_of_mem_span`).

## References

* T. Y. Lam, *Lectures on modules and rings*, Graduate Texts in Mathematics 189, Springer, 1999,
  §4.
-/

public section

open MulOpposite

namespace TauCeti

/-- Let `x j = ∑ t, y t · b t j` in a right module `N`, where every row `b t` lies in the left span
of finitely many rows `k s`. Then `x j = ∑ s, z s · k s j` for some `z s ∈ N`. -/
theorem exists_forall_eq_sum_op_smul_of_mem_span {A N ι κ τ : Type*} [Semiring A]
    [AddCommMonoid N] [Module Aᵐᵒᵖ N] [Fintype κ] [Fintype τ] {k : κ → ι → A} {b : τ → ι → A}
    {x : ι → N} {y : τ → N} (hx : ∀ j, x j = ∑ t, op (b t j) • y t)
    (hb : ∀ t, b t ∈ Submodule.span A (Set.range k)) :
    ∃ z : κ → N, ∀ j, x j = ∑ s, op (k s j) • z s := by
  choose d hd using fun t ↦ (Submodule.mem_span_range_iff_exists_fun A).mp (hb t)
  refine ⟨fun s ↦ ∑ t, op (d t s) • y t, fun j ↦ ?_⟩
  have hbd (t : τ) : b t j = ∑ s, d t s * k s j := by simp [← hd t]
  simp only [hx, hbd, Finset.op_sum, op_mul, Finset.sum_smul, mul_smul, Finset.smul_sum]
  exact Finset.sum_comm

namespace BalancedTensorProduct

section Semiring

variable {k A M N ι κ : Type*} [CommRing k] [Semiring A] [AddCommGroup M] [Module k M] [Module A M]
  [AddCommGroup N] [Module k N] [Module Aᵐᵒᵖ N] [Fintype ι] [Fintype κ] {m : ι → M} {x : ι → N}

/-- A sum `∑ j, x j ⊗ m j` whose left entries are combinations of relations between the `m j` is
zero. -/
theorem sum_tmul_eq_zero_of_eq_sum {b : κ → ι → A} {z : κ → N}
    (hx : ∀ j, x j = ∑ i, op (b i j) • z i) (hb : ∀ i, ∑ j, b i j • m j = 0) :
    ∑ j, tmul k A (x j) (m j) = 0 := by
  simp only [hx, sum_tmul, balance]
  rw [Finset.sum_comm]
  exact Finset.sum_eq_zero fun i _ ↦ by rw [← tmul_sum, hb, tmul_zero]

end Semiring

variable {k A M N : Type*} [CommRing k] [Ring A] [AddCommGroup M] [Module A M] [AddCommGroup N]
  [Module Aᵐᵒᵖ N] {ι : Type*} [Fintype ι] {m : ι → M} {x : ι → N}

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

variable [Module k M] [Module k N] [SMul k A] [IsScalarTower k Aᵐᵒᵖ N] [IsScalarTower k A M]

variable (k N) in
/-- If the `m j` generate `M`, then `z ⊗ ∑ j, b j • m j ↦ [(z · b j)_j]` is well defined on
`N ⊗_A M`. -/
private theorem exists_addMonoidHom_trivialVectors
    (hm : Submodule.span A (Set.range m) = ⊤) :
    ∃ φ : BalancedTensorProduct k A N M →+ (ι → N) ⧸ trivialVectors (A := A) N m,
      ∀ (z : N) (b : ι → A), φ (tmul k A z (∑ j, b j • m j)) =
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
    ∑ j, tmul k A (x j) (m j) = 0 ↔ ∃ (r : ℕ) (b : Fin r → ι → A) (z : Fin r → N),
      (∀ j, x j = ∑ i, op (b i j) • z i) ∧ ∀ i, ∑ j, b i j • m j = 0 := by
  classical
  refine ⟨fun h ↦ ?_, fun ⟨_, _, _, hx, hb⟩ ↦ sum_tmul_eq_zero_of_eq_sum hx hb⟩
  obtain ⟨φ, hφ⟩ := exists_addMonoidHom_trivialVectors k N hm
  have hsingle (j : ι) : φ (tmul k A (x j) (m j)) =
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

/-- **Vanishing criterion for balanced tensors, without generators.** If `N ⊗_A -` preserves
injectivity of the inclusion into `M` of the span of the `m j`, then `∑ j, x j ⊗ m j = 0` in
`N ⊗_A M` if and only if `x j = ∑ i, z i · b i j` for some `z i ∈ N` and coefficients with
`∑ j, b i j • m j = 0` for every `i`. -/
theorem sum_tmul_eq_zero_iff_of_injective_lTensor
    (h : Function.Injective (lTensor k N (Submodule.span A (Set.range m)).subtype)) :
    ∑ j, tmul k A (x j) (m j) = 0 ↔ ∃ (r : ℕ) (b : Fin r → ι → A) (z : Fin r → N),
      (∀ j, x j = ∑ i, op (b i j) • z i) ∧ ∀ i, ∑ j, b i j • m j = 0 := by
  let m' (j : ι) : Submodule.span A (Set.range m) := ⟨m j, Submodule.subset_span ⟨j, rfl⟩⟩
  have hm' : Submodule.span A (Set.range m') = ⊤ :=
    (Submodule.span_range_subtype_eq_top_iff _ _).mpr rfl
  have hsum : lTensor k N (Submodule.span A (Set.range m)).subtype (∑ j, tmul k A (x j) (m' j)) =
      ∑ j, tmul k A (x j) (m j) := by
    simp only [map_sum, lTensor_tmul, Submodule.subtype_apply, m']
  rw [← hsum, map_eq_zero_iff _ h, sum_tmul_eq_zero_iff hm']
  simp only [← Subtype.coe_inj, m', Submodule.coe_sum, Submodule.coe_smul, Submodule.coe_zero]

end BalancedTensorProduct

end TauCeti
