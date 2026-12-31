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
import Mathlib.LinearAlgebra.TensorProduct.Associator
import Mathlib.RingTheory.DualNumber

/-!
# Failure of non-flat Frobenius base change on cohomology

For any prime `p`, let `A = 𝔽_p[ε]/(ε²)` be the ring of dual numbers over `𝔽_p`, and consider the
two-term complex `K = [A —ε→ A]` in degrees `0, 1`. Its `0`-th cohomology is `ker (· * ε) = (ε)`.
Pulling back along the non-flat Frobenius endomorphism `F_A : A →+* A` sends `ε` to `ε^p = 0`, so
`F_A^* K = [A —0→ A]` has `H⁰(F_A^* K) = F_A^* A ≅ A`. The map from
`F_A^* ker(· * ε)` to the degree-zero term `F_A^* A` is zero and not surjective; this term
identifies with `H⁰(F_A^* K)` because the pulled-back differential vanishes.

## Main results

* `lTensor_epsDiff_eq_zero`: the pulled-back differential `F_A^* (· * ε)` vanishes.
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

omit [Fact p.Prime] in
/-- Multiplication by the distinguished square-zero element evaluated at a dual number. -/
@[simp] theorem epsDiff_apply (y : A p) : epsDiff p y = DualNumber.eps * y := (rfl)

/-- In `A = 𝔽_p[ε]/(ε²)`, `frobenius (A p) p ε = 0` for every prime `p`. -/
@[simp] theorem frobenius_eps : frobenius (A p) p (DualNumber.eps : A p) = 0 := by
  rw [frobenius_def]
  exact pow_eq_zero_of_le (Fact.out : p.Prime).two_le DualNumber.eps_pow_two

omit [Fact p.Prime] in
private theorem eps_dvd_of_mem_ker {y : A p} (hy : y ∈ LinearMap.ker (epsDiff p)) :
    DualNumber.eps ∣ y := by
  rw [LinearMap.mem_ker, epsDiff_apply] at hy
  apply DualNumber.fst_eq_zero_iff_eps_dvd.mp
  have hs := congrArg TrivSqZeroExt.snd hy
  simpa only [DualNumber.eps, TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_inr,
    TrivSqZeroExt.snd_inr, zero_smul, zero_add, op_smul_eq_mul, one_mul,
    TrivSqZeroExt.snd_zero] using hs

/-- `A` viewed as an `A`-algebra via `frobenius (A p) p`. -/
@[expose] def FrobBase : Type := A p
instance : CommRing (FrobBase p) := inferInstanceAs (CommRing (A p))
instance : Nontrivial (FrobBase p) := inferInstanceAs (Nontrivial (A p))
instance frobAlgebra : Algebra (A p) (FrobBase p) := (frobenius (A p) p).toAlgebra

/-- The structure map of the Frobenius-twisted algebra is Frobenius. -/
theorem algebraMap_frobBase_apply (a : A p) :
    algebraMap (A p) (FrobBase p) a = frobenius (A p) p a := (rfl)

private theorem tmul_eps_mul (x : FrobBase p) (y : A p) :
    x ⊗ₜ[A p] (DualNumber.eps * y) = 0 := by
  rw [← smul_eq_mul, ← TensorProduct.smul_tmul (R := A p) (DualNumber.eps : A p) x y,
    Algebra.smul_def]
  have hfe : algebraMap (A p) (FrobBase p) DualNumber.eps = 0 := by
    rw [algebraMap_frobBase_apply, frobenius_eps]
    rfl
  rw [hfe, zero_mul, TensorProduct.zero_tmul]

/-- The pulled-back differential `id ⊗ (· * ε)` on `F_A^* A = FrobBase p ⊗_A A` is zero. -/
@[simp] theorem lTensor_epsDiff_eq_zero : (epsDiff p).lTensor (FrobBase p) = 0 := by
  apply TensorProduct.ext'
  intro x y
  rw [LinearMap.lTensor_tmul, LinearMap.zero_apply, epsDiff_apply]
  exact tmul_eps_mul p x y
/-- The canonical base-change map `F_A^* (ker epsDiff) → F_A^* A`. -/
noncomputable def baseChangeKerMap :
    FrobBase p ⊗[A p] LinearMap.ker (epsDiff p) →ₗ[A p] FrobBase p ⊗[A p] A p :=
  (LinearMap.ker (epsDiff p)).subtype.lTensor (FrobBase p)

/-- The base-change map evaluated on a pure tensor. -/
theorem baseChangeKerMap_tmul (x : FrobBase p) (y : LinearMap.ker (epsDiff p)) :
    baseChangeKerMap p (x ⊗ₜ y) = x ⊗ₜ (y : A p) := by
  rw [baseChangeKerMap, LinearMap.lTensor_tmul, Submodule.coe_subtype]

/-- The base-change map from `F_A^* (ker epsDiff)` to `F_A^* A` is zero. -/
@[simp] theorem baseChangeKerMap_eq_zero : baseChangeKerMap p = 0 := by
  apply TensorProduct.ext'; intro x y
  obtain ⟨z, hz⟩ := eps_dvd_of_mem_ker p y.property
  rw [baseChangeKerMap, LinearMap.lTensor_tmul, Submodule.coe_subtype, LinearMap.zero_apply, hz]
  exact tmul_eps_mul p x z
/-- The base-change map into the degree-zero term `F_A^* A` is not surjective.
That term identifies with `H⁰(F_A^* K)` because the pulled-back differential vanishes. -/
theorem not_surjective_baseChangeKerMap : ¬Function.Surjective (baseChangeKerMap p) := by
  intro hsurj
  obtain ⟨z, hz⟩ := hsurj ((1 : FrobBase p) ⊗ₜ[A p] (1 : A p))
  rw [baseChangeKerMap_eq_zero, LinearMap.zero_apply] at hz
  have h1 : (1 : FrobBase p) = 0 := by
    simpa using congrArg (TensorProduct.rid (A p) (FrobBase p)) hz.symm
  exact one_ne_zero h1
end TauCeti.Examples.NonFlatFrobeniusBaseChange
