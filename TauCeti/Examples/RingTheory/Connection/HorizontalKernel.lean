/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.Algebra.Polynomial.Derivation
import Mathlib.Algebra.Polynomial.Div
public import Mathlib.RingTheory.Kaehler.Basic
public import TauCeti.RingTheory.Connection.Quotient
import TauCeti.RingTheory.Derivation.Quotient.Basic

/-!
# The kernel of a horizontal map need not admit a connection

Let `k` be a commutative ring of prime characteristic `p` and `B = k[x] / (x ^ (p + 1))`. As
`d (x ^ p) = 0`, the connection `d` of `B` descends to `B ⧸ (x ^ p)`, and the quotient map is
horizontal. Its kernel `(x ^ p)` admits no connection. Indeed `x • x ^ p = 0`, and `x` kills
`(x ^ p) ⊗ Ω[B⁄k]`, so the Leibniz rule would give `x ^ p ⊗ dx = 0`, which is false.

So the kernel of a horizontal map carries an induced connection only under a further hypothesis,
such as flatness of the module of differentials, which holds for smooth algebras.
-/

namespace TauCeti.Examples.HorizontalKernel

open Polynomial TensorProduct KaehlerDifferential

variable (k : Type*) [CommRing k] (n : ℕ)

/-- The ring `B = k[x] / (x ^ (n + 1))`. -/
public noncomputable abbrev B : Type _ := k[X] ⧸ Ideal.span {(X : k[X]) ^ (n + 1)}

/-- The class of the variable in `B`. -/
public noncomputable abbrev x : B k n := Ideal.Quotient.mk _ X

/-- The ideal `(x ^ n)` of `B`. -/
public noncomputable abbrev I : Ideal (B k n) := Ideal.span {x k n ^ n}

/-- The ideal `(x)` of `B`. -/
private noncomputable abbrev I₁ : Ideal (B k n) := Ideal.span {x k n}

/-- The variable kills the ideal `(x ^ n)`. -/
private theorem x_mul_eq_zero (m : I k n) : x k n • m = 0 := by
  obtain ⟨_, hm⟩ := m
  obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.mp hm
  refine Subtype.ext ?_
  have h : x k n ^ (n + 1) = 0 := by
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_span_singleton_self _
  rw [Submodule.coe_smul, smul_eq_mul, mul_left_comm, ← pow_succ', h, mul_zero,
    ZeroMemClass.coe_zero]

/-- An element of `B` that kills `x ^ n` is a multiple of `x`. -/
private theorem torsionOf_le :
    Ideal.torsionOf (B k n) (B k n) (x k n ^ n) ≤ Ideal.span {x k n} := by
  intro b hb
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective b
  rw [Ideal.mem_torsionOf_iff, smul_eq_mul, ← map_pow, ← map_mul,
    Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, X_pow_dvd_iff] at hb
  have hf : X ∣ f := X_dvd_iff.mpr (by simpa [coeff_mul_X_pow'] using hb n n.lt_succ_self)
  exact Ideal.mem_span_singleton.mpr (map_dvd _ hf)

/-- For `n ≠ 0` there is a linear map `Ω[B⁄k] → B ⧸ (x)` sending `dx` to the class of `1`, given by
the value of the derivative at `0`. -/
private theorem exists_derivative (hn : n ≠ 0) : ∃ ψ : Ω[B k n⁄k] →ₗ[B k n] B k n ⧸ I₁ k n,
    ψ (D k (B k n) (x k n)) = (I₁ k n).mkQ 1 := by
  let q : k[X] →ₗ[k[X]] B k n ⧸ I₁ k n :=
    ((I₁ k n).mkQ.restrictScalars k[X]) ∘ₗ (Algebra.linearMap k[X] (B k n))
  let D₀ : Derivation k k[X] (B k n ⧸ I₁ k n) := q.compDer derivative'
  have hX (m : ℕ) (hm : m ≠ 0) (y : B k n ⧸ I₁ k n) : (X : k[X]) ^ m • y = 0 := by
    obtain ⟨c, rfl⟩ := (I₁ k n).mkQ_surjective y
    obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective c
    refine (Submodule.Quotient.mk_eq_zero _).mpr (Ideal.mem_span_singleton.mpr ?_)
    exact map_dvd (Ideal.Quotient.mk _) ((dvd_pow_self X hm).mul_right c)
  have hD (f : k[X]) (hf : f ∈ Ideal.span {(X : k[X]) ^ (n + 1)}) : D₀ f = 0 := by
    obtain ⟨g, rfl⟩ := Ideal.mem_span_singleton'.mp hf
    rw [Derivation.leibniz, Derivation.leibniz_pow, Nat.add_sub_cancel, hX n hn,
      hX _ n.succ_ne_zero, smul_zero, smul_zero, add_zero]
  refine ⟨(D₀.liftQuotient _ hD).liftKaehlerDifferential, ?_⟩
  rw [Derivation.liftKaehlerDifferential_comp_D, Derivation.liftQuotient_mk]
  simp [D₀, q]

/-- The tensor `x ^ n ⊗ dx` in `(x ^ n) ⊗ Ω[B⁄k]` is not zero. -/
private theorem tmul_D_ne_zero [Nontrivial k] (hn : n ≠ 0) :
    (⟨x k n ^ n, Ideal.mem_span_singleton_self _⟩ : I k n) ⊗ₜ[B k n] D k (B k n) (x k n) ≠ 0 := by
  obtain ⟨ψ, hψ⟩ := exists_derivative k n hn
  -- `b x ^ n ⊗ ω ↦ b ψ(ω)` is well defined, since `x` kills `B ⧸ (x)`
  have hle : Ideal.torsionOf (B k n) (B k n) (x k n ^ n) ≤
      LinearMap.ker (LinearMap.toSpanSingleton (B k n) _ ψ) := by
    intro b hb
    refine LinearMap.mem_ker.mpr (LinearMap.ext fun ω ↦ ?_)
    obtain ⟨c, hc⟩ := (I₁ k n).mkQ_surjective (ψ ω)
    rw [LinearMap.toSpanSingleton_apply, LinearMap.smul_apply, ← hc, ← map_smul]
    exact (Submodule.Quotient.mk_eq_zero _).mpr (Ideal.mul_mem_right _ _ (torsionOf_le k n hb))
  let e := Ideal.quotTorsionOfEquivSpanSingleton (B k n) (B k n) (x k n ^ n)
  have he : e.symm ⟨x k n ^ n, Ideal.mem_span_singleton_self _⟩ = Submodule.Quotient.mk 1 := by
    rw [LinearEquiv.symm_apply_eq, Ideal.quotTorsionOfEquivSpanSingleton_apply_mk]
    exact Subtype.ext (one_mul _).symm
  intro h
  have h1 := congrArg (TensorProduct.lift (Submodule.liftQ _ _ hle ∘ₗ e.symm.toLinearMap)) h
  rw [TensorProduct.lift.tmul, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, he,
    Submodule.liftQ_apply, LinearMap.toSpanSingleton_apply, one_smul, hψ, map_zero,
    Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h1
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp h1
  -- evaluation at `0` sends `c x = 1` to `0 = 1`
  let v : B k n →+* k := Ideal.Quotient.lift _ (evalRingHom 0) fun f hf ↦ by
    obtain ⟨g, rfl⟩ := Ideal.mem_span_singleton'.mp hf
    simp
  simpa [v] using congrArg v hc

/-- The ideal `(x ^ n)` of `k[x] / (x ^ (n + 1))` admits no connection: `x` kills the ideal, so the
Leibniz rule for `x • x ^ n = 0` would give `x ^ n ⊗ dx = 0`. -/
public theorem isEmpty_connection [Nontrivial k] (hn : n ≠ 0) :
    IsEmpty (ModuleConnection (D k (B k n)) (I k n)) := by
  refine ⟨fun c ↦ tmul_D_ne_zero k n hn ?_⟩
  have h0 (z : I k n ⊗[B k n] Ω[B k n⁄k]) : x k n • z = 0 := by
    induction z with
    | add a b ha hb => rw [smul_add, ha, hb, add_zero]
    | tmul a b => rw [smul_tmul', x_mul_eq_zero, zero_tmul]
  have h := c.leibniz (x k n) ⟨x k n ^ n, Ideal.mem_span_singleton_self _⟩
  rwa [x_mul_eq_zero, h0, map_zero, zero_add, eq_comm] at h

variable (p : ℕ) [CharP k p]

/-- In characteristic `p` the class of `d (b x ^ p) = x ^ p db` vanishes modulo `(x ^ p)`. -/
private theorem hI (m : B k p) (hm : m ∈ I k p) : (I k p).mkQ.rTensor Ω[B k p⁄k]
    ((D k (B k p)).moduleConnection m) = 0 := by
  obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.mp hm
  have h : D k (B k p) (x k p ^ p) = 0 := by
    rw [Derivation.leibniz_pow, ← Nat.cast_smul_eq_nsmul k, CharP.cast_eq_zero, zero_smul]
  have h' : (I k p).mkQ (x k p ^ p) = 0 := by simp
  rw [Derivation.moduleConnection_apply, LinearMap.rTensor_tmul, Derivation.leibniz, h, smul_zero,
    zero_add, ← smul_tmul, ← map_smul, smul_eq_mul, mul_one, h', zero_tmul]

variable [Fact p.Prime]

-- The quotient map `(B, d) → (B ⧸ (x ^ p), d)` is horizontal.
example : (D k (B k p)).moduleConnection.IsHorizontal
    ((D k (B k p)).moduleConnection.quotient (I k p) (hI k p)) (I k p).mkQ :=
  ModuleConnection.isHorizontal_mkQ _ _ _

-- Its kernel `(x ^ p)` has no connection at all.
example : IsEmpty (ModuleConnection (D k (B k p)) (LinearMap.ker (I k p).mkQ)) := by
  have := CharP.nontrivial_of_char_ne_one (R := k) (Fact.out : p.Prime).ne_one
  rw [Submodule.ker_mkQ]
  exact isEmpty_connection k p (Fact.out : p.Prime).ne_zero

end TauCeti.Examples.HorizontalKernel
