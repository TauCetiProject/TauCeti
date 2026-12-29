/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.CharP.Frobenius
public import Mathlib.Algebra.DualNumber
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Basic

/-!
# Failure of non-flat Frobenius base change on cohomology

For any prime `p`, let `A = 𝔽_p[ε]/(ε²)` be the ring of dual numbers over `𝔽_p`, and consider the
two-term complex `K = [A —ε→ A]` in degrees `0, 1`. Its `0`-th cohomology is `ker (· * ε) = (ε)`.
Pulling back along the non-flat Frobenius endomorphism `F_A : A →+* A` sends `ε` to `ε^p = 0`, so
`F_A^* K = [A —0→ A]` has `H⁰(F_A^* K) = F_A^* A ≅ A`, whereas the canonical base-change map
`F_A^* H⁰(K) → H⁰(F_A^* K)` is identically zero and therefore not surjective (not an isomorphism).

## Main results

* `baseChangeDiff_eq_zero`: the pulled-back differential `F_A^* (· * ε)` vanishes.
* `baseChangeKerMap_eq_zero` and `not_surjective_baseChangeKerMap`: the canonical map
  `F_A^* ker(· * ε) → F_A^* A` is zero and not surjective (hence not an isomorphism).
-/

public section
open scoped TensorProduct
namespace TauCeti.Examples.NonFlatFrobeniusBaseChange
variable (p : ℕ) [Fact p.Prime]

/-- `A = 𝔽_p[ε]/(ε²)` as the dual numbers over `ZMod p`. -/
abbrev A := DualNumber (ZMod p)
instance : CharP (A p) p := ⟨fun n ↦ by
  rw [← map_natCast (TrivSqZeroExt.inlHom (ZMod p) (ZMod p)),
    map_eq_zero_iff _ TrivSqZeroExt.inl_injective, ZMod.natCast_eq_zero_iff]⟩
/-- Multiplication by `ε` on `A = 𝔽_p[ε]/(ε²)`. -/
def epsDiff : A p →ₗ[A p] A p := LinearMap.mulLeft (A p) DualNumber.eps
/-- In `A = 𝔽_p[ε]/(ε²)`, `frobenius (A p) p ε = 0` for every prime `p`. -/
theorem frobenius_eps : frobenius (A p) p (DualNumber.eps : A p) = 0 := by
  rw [frobenius_def]
  have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hp
  rw [pow_add, sq, DualNumber.eps_mul_eps, mul_zero]

omit [Fact p.Prime] in
private theorem eq_eps_mul_inl_of_mem_ker {y : A p} (hy : y ∈ LinearMap.ker (epsDiff p)) :
    y = DualNumber.eps * TrivSqZeroExt.inl y.snd := by
  have h0 : (DualNumber.eps * y : A p) = 0 := hy
  have hfst : y.fst = 0 := by
    have hs := congrArg TrivSqZeroExt.snd h0
    rw [DualNumber.eps, TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_inr, TrivSqZeroExt.snd_inr,
      zero_smul, zero_add, op_smul_eq_mul, one_mul, TrivSqZeroExt.snd_zero] at hs
    exact hs
  apply TrivSqZeroExt.ext
  · rw [hfst, DualNumber.eps, TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_inr, zero_mul]
  · rw [DualNumber.eps, TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_inr, TrivSqZeroExt.snd_inr,
      TrivSqZeroExt.fst_inl, TrivSqZeroExt.snd_inl, smul_zero, zero_add, op_smul_eq_mul, one_mul]

/-- `A` viewed as an `A`-algebra via `frobenius (A p) p`. -/
@[expose] def FrobBase : Type := A p
instance : CommRing (FrobBase p) := inferInstanceAs (CommRing (A p))
instance : Nontrivial (FrobBase p) := inferInstanceAs (Nontrivial (A p))
instance frobAlgebra : Algebra (A p) (FrobBase p) := (frobenius (A p) p).toAlgebra

private theorem tmul_eps_mul (x : FrobBase p) (y : A p) :
    x ⊗ₜ[A p] (DualNumber.eps * y) = 0 := by
  rw [← smul_eq_mul, ← TensorProduct.smul_tmul (R := A p) (DualNumber.eps : A p) x y,
    Algebra.smul_def]
  have hfe : algebraMap (A p) (FrobBase p) DualNumber.eps = 0 := frobenius_eps p
  rw [hfe, zero_mul, TensorProduct.zero_tmul]

/-- The pulled-back differential `id ⊗ (· * ε)` on `F_A^* A = FrobBase p ⊗_A A` is zero. -/
theorem baseChangeDiff_eq_zero : (epsDiff p).lTensor (FrobBase p) = 0 := by
  apply TensorProduct.ext'; intro x y
  rw [LinearMap.lTensor_tmul, LinearMap.zero_apply]; exact tmul_eps_mul p x y
/-- The canonical base-change map `F_A^* (ker epsDiff) → F_A^* A`. -/
noncomputable def baseChangeKerMap :
    FrobBase p ⊗[A p] LinearMap.ker (epsDiff p) →ₗ[A p] FrobBase p ⊗[A p] A p :=
  (LinearMap.ker (epsDiff p)).subtype.lTensor (FrobBase p)

/-- Every element of `ker (· * ε)` is a multiple of `ε`, so `F_A^* (ker epsDiff) → F_A^* A` is `0`.
-/
theorem baseChangeKerMap_eq_zero : baseChangeKerMap p = 0 := by
  apply TensorProduct.ext'; intro x y
  rw [baseChangeKerMap, LinearMap.lTensor_tmul, Submodule.coe_subtype, LinearMap.zero_apply,
    eq_eps_mul_inl_of_mem_ker p y.property]
  exact tmul_eps_mul p x _
/-- The canonical base-change map `F_A^* H⁰(K) → H⁰(F_A^* K)` is not surjective. -/
theorem not_surjective_baseChangeKerMap : ¬Function.Surjective (baseChangeKerMap p) := by
  intro hsurj
  obtain ⟨z, hz⟩ := hsurj ((1 : FrobBase p) ⊗ₜ[A p] (1 : A p))
  rw [baseChangeKerMap_eq_zero, LinearMap.zero_apply] at hz
  let μ : FrobBase p ⊗[A p] A p →ₗ[A p] FrobBase p :=
    TensorProduct.lift (LinearMap.lsmul (A p) (FrobBase p)).flip
  have h1 : (1 : FrobBase p) = 0 := by simpa [μ] using congrArg μ hz.symm
  exact one_ne_zero h1
end TauCeti.Examples.NonFlatFrobeniusBaseChange
