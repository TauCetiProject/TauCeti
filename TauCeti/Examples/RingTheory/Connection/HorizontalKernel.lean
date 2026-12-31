/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.AdjoinRoot
public import TauCeti.RingTheory.Connection.Quotient
import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.Module.Torsion.Basic
import TauCeti.LinearAlgebra.TensorProduct.Torsion
import TauCeti.RingTheory.AdjoinRoot.Basic
import TauCeti.RingTheory.Derivation.Basic
import TauCeti.RingTheory.Derivation.TrivSqZeroExt

/-!
# The kernel of a horizontal map need not admit a connection

Let `p ≠ 0`, let `k` be a nontrivial commutative ring of characteristic `p`, for example `𝔽_p`, and
let `B = k[x] / (x ^ (p + 1))`. As `d (x ^ p) = 0`, the connection `d` of `B` descends to
`B ⧸ (x ^ p)`, and the quotient map is horizontal. Its kernel `(x ^ p)` admits no connection.
Indeed `x • x ^ p = 0`, and `x` kills `(x ^ p) ⊗ Ω[B⁄k]`, so the Leibniz rule would give
`x ^ p ⊗ dx = 0`, which is false.

So the kernel of a horizontal map carries an induced connection only under a further hypothesis,
such as flatness of the module of differentials, which holds for smooth algebras.
-/

namespace TauCeti.Examples.HorizontalKernel

open Polynomial TensorProduct KaehlerDifferential

variable (k : Type*) [CommRing k] (n : ℕ)

/-- The ring `B = k[x] / (x ^ (n + 1))`. -/
public noncomputable abbrev B : Type _ := AdjoinRoot (X ^ (n + 1) : k[X])

/-- The class of the variable in `B`. -/
public noncomputable abbrev x : B k n := AdjoinRoot.root _

/-- The ideal `(x ^ n)` of `B`. -/
public noncomputable abbrev I : Ideal (B k n) := Ideal.span {x k n ^ n}

/-- The variable kills the ideal `(x ^ n)`. -/
private theorem x_smul_eq_zero (m : I k n) : x k n • m = 0 := by
  have h := (AdjoinRoot.root_X_pow_pow_mul_eq_zero_iff (n := n + 1) (i := 1) (m : B k n)).2
    (by simpa using Ideal.mem_span_singleton.mp m.property)
  exact Subtype.ext (by simpa using h)

/-- An element of `B` that kills `x ^ n` is a multiple of `x`. -/
private theorem x_dvd_of_mem_torsionOf {b : B k n}
    (hb : b ∈ Ideal.torsionOf (B k n) (B k n) (x k n ^ n)) : x k n ∣ b := by
  rw [Ideal.mem_torsionOf_iff, smul_eq_mul, mul_comm] at hb
  simpa using (AdjoinRoot.root_X_pow_pow_mul_eq_zero_iff (n := n + 1) (i := n) b).1 hb

/-- For `n ≠ 0`, the `k`-algebra map from `B` to the dual numbers of `k` that sends `x` to `ε`. -/
private noncomputable def toDualNumber (hn : n ≠ 0) : B k n →ₐ[k] DualNumber k :=
  AdjoinRoot.liftAlgHom _ (Algebra.ofId k _) DualNumber.eps <| by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    simp [pow_succ, mul_assoc]

private theorem toDualNumber_x (hn : n ≠ 0) : toDualNumber k n hn (x k n) = DualNumber.eps :=
  AdjoinRoot.liftAlgHom_root ..

/-- For `k` nontrivial and `n ≠ 0`, the tensor `x ^ n ⊗ dx` in `(x ^ n) ⊗ Ω[B⁄k]` is not zero. -/
private theorem tmul_D_ne_zero [Nontrivial k] (hn : n ≠ 0) :
    (⟨x k n ^ n, Ideal.mem_span_singleton_self _⟩ : I k n) ⊗ₜ[B k n] D k (B k n) (x k n) ≠ 0 := by
  let φ := toDualNumber k n hn
  let v : B k n →ₐ[k] k := (TrivSqZeroExt.fstHom k k k).comp φ
  let : Algebra (B k n) k := v.toAlgebra
  have : IsScalarTower k (B k n) k := .of_algebraMap_eq fun a ↦ (v.commutes a).symm
  have hv (b : B k n) (y : k) : b • y = (φ b).fst * y := by
    rw [Algebra.smul_def, RingHom.algebraMap_toAlgebra]
    simp [v]
  -- the derivative at `0`, a derivation from `B` to `k`, on which `x` acts as zero
  let D₀ : Derivation k (B k n) k :=
    (derivationToTrivSqZeroExtEquivLift k (B k n) k).symm ⟨φ, AlgHom.ext fun _ ↦ rfl⟩
  let ψ := D₀.liftKaehlerDifferential
  have hψ : ψ (D k (B k n) (x k n)) = 1 := by
    rw [Derivation.liftKaehlerDifferential_comp_D]
    simp [D₀, derivationToTrivSqZeroExtEquivLift_symm_apply, φ, toDualNumber_x]
  -- `b x ^ n ⊗ ω ↦ b ψ(ω)` is well defined
  have hle : Ideal.torsionOf (B k n) (B k n) (x k n ^ n) ≤
      LinearMap.ker (LinearMap.toSpanSingleton (B k n) _ ψ) := by
    intro b hb
    obtain ⟨c, rfl⟩ := x_dvd_of_mem_torsionOf k n hb
    refine LinearMap.mem_ker.mpr (LinearMap.ext fun ω ↦ ?_)
    simp [hv, φ, toDualNumber_x]
  let e := Ideal.quotTorsionOfEquivSpanSingleton (B k n) (B k n) (x k n ^ n)
  have he : e.symm ⟨x k n ^ n, Ideal.mem_span_singleton_self _⟩ = Submodule.Quotient.mk 1 := by
    rw [LinearEquiv.symm_apply_eq, Ideal.quotTorsionOfEquivSpanSingleton_apply_mk]
    exact Subtype.ext (one_smul _ _).symm
  intro h
  have h1 := congrArg (TensorProduct.lift (Submodule.liftQ _ _ hle ∘ₗ e.symm.toLinearMap)) h
  rw [TensorProduct.lift.tmul, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, he,
    Submodule.liftQ_apply, LinearMap.toSpanSingleton_apply, one_smul, hψ, map_zero] at h1
  exact one_ne_zero h1

/-- For a nontrivial commutative ring `k` and `n ≠ 0`, the ideal `(x ^ n)` of
`k[x] / (x ^ (n + 1))` admits no connection. -/
public theorem isEmpty_moduleConnection [Nontrivial k] (hn : n ≠ 0) :
    IsEmpty (ModuleConnection (D k (B k n)) (I k n)) := by
  refine ⟨fun c ↦ tmul_D_ne_zero k n hn ?_⟩
  have h0 : Module.IsTorsionBy (B k n) (I k n ⊗[B k n] Ω[B k n⁄k]) (x k n) :=
    isTorsionBy_tensorProduct_left fun m ↦ x_smul_eq_zero k n m
  have h := c.leibniz (x k n) ⟨x k n ^ n, Ideal.mem_span_singleton_self _⟩
  rwa [x_smul_eq_zero, h0, map_zero, zero_add, eq_comm] at h

variable (p : ℕ) [CharP k p]

/-- In characteristic `p` the class of `d (b x ^ p) = x ^ p db` vanishes modulo `(x ^ p)`. -/
private theorem rTensor_mkQ_moduleConnection_eq_zero (m : B k p) (hm : m ∈ I k p) :
    (I k p).mkQ.rTensor Ω[B k p⁄k] ((D k (B k p)).moduleConnection m) = 0 := by
  obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.mp hm
  have h : D k (B k p) (x k p ^ p) = 0 :=
    (D k (B k p)).map_pow_eq_zero_of_natCast_eq_zero
      (by rw [← map_natCast (algebraMap k (B k p)), CharP.cast_eq_zero, map_zero]) _
  have h' : (I k p).mkQ (x k p ^ p) = 0 := by simp
  rw [Derivation.moduleConnection_apply, LinearMap.rTensor_tmul, Derivation.leibniz, h, smul_zero,
    zero_add, ← smul_tmul, ← map_smul, smul_eq_mul, mul_one, h', zero_tmul]

-- The quotient map `(B, d) → (B ⧸ (x ^ p), d)` is horizontal.
example : (D k (B k p)).moduleConnection.IsHorizontal
    ((D k (B k p)).moduleConnection.quotient (I k p)
      (rTensor_mkQ_moduleConnection_eq_zero k p)) (I k p).mkQ :=
  ModuleConnection.isHorizontal_mkQ _ _ _

-- Its kernel `(x ^ p)` has no connection at all.
example [Nontrivial k] (hp : p ≠ 0) :
    IsEmpty (ModuleConnection (D k (B k p)) (LinearMap.ker (I k p).mkQ)) := by
  rw [Submodule.ker_mkQ]
  exact isEmpty_moduleConnection k p hp

end TauCeti.Examples.HorizontalKernel
