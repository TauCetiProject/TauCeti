/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.FieldTheory.Finiteness
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Matrix.Dual
public import TauCeti.RepresentationTheory.ArthurParameter.DeterminantSignKernel
import TauCeti.LinearAlgebra.Quotient.Basic

/-!
# Central signs for unitary Arthur parameters

Index the orthogonal factors of the centralizer by `I`, with multiplicity spaces of dimensions
`m i`. In determinant coordinates the central scalar `-1` has sign `(-1) ^ m i` on each factor.
Thus its image in the additive sign group is the multiplicity vector modulo two. We compute
the order of the quotient and characterize the linear characters that descend to it.

This treats the finite group calculation after the centralizer decomposition in
Gan–Gross–Prasad, *Symplectic local root numbers, central critical L-values, and restriction
problems in the representation theory of classical groups*, Theorem 8.1.
-/

namespace TauCeti

open Submodule

variable {I : Type*}

/-- The reduced sign group for a unitary parameter, in coordinates indexed by the orthogonal
factors. The central relation vanishes when every multiplicity is even. -/
public abbrev UnitarySignQuotient (m : I → ℕ) :=
  (I → ZMod 2) ⧸ span (ZMod 2) {(fun i ↦ (m i : ZMod 2))}

variable [Fintype I]

/-- The central quotient removes one binary coordinate exactly when some multiplicity is odd.
In particular a single constituent of multiplicity two gives a group of order two. -/
public theorem card_unitarySignQuotient (m : I → ℕ) :
    Nat.card (UnitarySignQuotient m) =
      2 ^ (Fintype.card I - if ∀ i, Even (m i) then 0 else 1) := by
  let z : I → ZMod 2 := fun i ↦ m i
  have hz : z = 0 ↔ ∀ i, Even (m i) := by
    simp [funext_iff, z, ZMod.natCast_eq_zero_iff_even]
  have h := (span (ZMod 2) {z}).finrank_quotient_add_finrank
  rw [Module.finrank_pi] at h
  rw [Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod, ← h]
  split
  next he =>
    have hr : Module.finrank (ZMod 2) (span (ZMod 2) {z}) = 0 := by simp [hz.mpr he]
    rw [hr, Nat.add_zero, Nat.sub_zero]
  next he => rw [finrank_span_singleton (mt hz.mp he), Nat.add_sub_cancel]

private noncomputable def signCharacter (m : I → ℕ) (s : determinantSignKernel m) :
    Module.Dual (ZMod 2) (UnitarySignQuotient m) :=
  liftQSpanSingleton (fun i ↦ (m i : ZMod 2)) (Fintype.linearCombination (ZMod 2) s.val)
    (by simpa only [Fintype.linearCombination_apply, smul_eq_mul] using
      mem_determinantSignKernel_iff.mp s.property)

private theorem signCharacter_mk (m : I → ℕ) (s : determinantSignKernel m) (x : I → ZMod 2) :
    signCharacter m s (Submodule.Quotient.mk x) = ∑ i, x i * s.val i := by
  simp only [signCharacter, liftQSpanSingleton_apply, Fintype.linearCombination_apply, smul_eq_mul]

private theorem signCharacter_bijective (m : I → ℕ) :
    Function.Bijective (signCharacter m) := by
  classical
  let e := dotProductEquiv (ZMod 2) I
  have he (s : I → ZMod 2) (x : I → ZMod 2) : e s x = ∑ i, x i * s i := by
    simp [e, dotProduct, mul_comm]
  constructor
  · intro s t h
    apply Subtype.ext
    apply e.injective
    apply LinearMap.ext
    intro x
    rw [he, he, ← signCharacter_mk, ← signCharacter_mk, h]
  · intro χ
    let z : I → ZMod 2 := fun i ↦ m i
    obtain ⟨s, hs⟩ := e.surjective (χ.comp (span (ZMod 2) {z}).mkQ)
    have hs' (x : I → ZMod 2) : ∑ i, x i * s i = χ (Submodule.Quotient.mk x) := by
      rw [← he, hs, LinearMap.comp_apply, mkQ_apply]
    have h : s ∈ determinantSignKernel m := by
      rw [mem_determinantSignKernel_iff, hs', Submodule.Quotient.mk_span_singleton_self, map_zero]
    refine ⟨⟨s, h⟩, ?_⟩
    apply LinearMap.ext
    intro q
    induction q using Submodule.Quotient.induction_on with | _ x
    rw [signCharacter_mk]
    exact hs' x

/-- Binary characters of the central quotient correspond to sign vectors satisfying
the determinant constraint weighted by the multiplicities. -/
public noncomputable def unitarySignCharacterEquiv (m : I → ℕ) :
    determinantSignKernel m ≃+ Module.Dual (ZMod 2) (UnitarySignQuotient m) :=
  ⟨Equiv.ofBijective _ (signCharacter_bijective m), fun s t ↦ by
    apply LinearMap.ext
    intro q
    induction q using Submodule.Quotient.induction_on with | _ x
    simp [signCharacter_mk, mul_add, Finset.sum_add_distrib]⟩

/-- Evaluate the character on a representative by pairing its coordinates with the signs. -/
@[simp] public theorem unitarySignCharacterEquiv_apply_mk (m : I → ℕ)
    (s : determinantSignKernel m) (x : I → ZMod 2) :
    unitarySignCharacterEquiv m s (Submodule.Quotient.mk x) = ∑ i, x i * s.val i :=
  signCharacter_mk m s x

end TauCeti
