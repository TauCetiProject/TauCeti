/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Hom.Defs
public import Mathlib.Basic.Finite.Defs
public import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Algebra.Module.ZMod
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Eigenspace.Minpoly

/-!
# Eigenvectors in commutative groups of prime exponent

A commutative group `V` of prime exponent `p` is a vector space over `ZMod p`, written
multiplicatively, and its endomorphisms are linear. An eigenvector is an element `x ≠ 1` that is
mapped to a power of itself.

## Main results

* `TauCeti.exists_ne_one_apply_eq_pow_of_iterate_eq`: an endomorphism `φ` of a nontrivial finite
  commutative group of exponent `p` with `φ^[p] = φ` maps some `x ≠ 1` to a power of itself.
-/

public section

namespace TauCeti

open Polynomial in
/-- An endomorphism `φ` of a nontrivial finite commutative group killed by a prime `p` that
satisfies `φ^[p] = φ` has an eigenvector over `ZMod p`: some `x ≠ 1` is mapped to a power of
itself. -/
theorem exists_ne_one_apply_eq_pow_of_iterate_eq {V : Type*} [CommGroup V] [Finite V]
    [Nontrivial V] {p : ℕ} [Fact p.Prime] (hV : ∀ x : V, x ^ p = 1) (φ : V →* V)
    (hφ : ∀ x, φ^[p] x = φ x) : ∃ x ≠ 1, ∃ m : ℕ, φ x = x ^ m := by
  let _ : Module (ZMod p) (Additive V) := AddCommGroup.zmodModule (n := p) fun x ↦ hV x.toMul
  let T : Module.End (ZMod p) (Additive V) := (MonoidHom.toAdditive φ).toZModLinearMap p
  have hTφ (x : Additive V) : (T x).toMul = φ x.toMul := by simp [T]
  have hsemi : Function.Semiconj Additive.toMul T φ := hTφ
  have hT : T ^ p = T := by
    ext x
    refine Additive.toMul.injective ?_
    rw [pow_apply_eq_iterate, hsemi.iterate_right p x, hφ, hTφ]
  -- The minimal polynomial of `T` divides `X ^ p - X`, so it splits and has a root.
  have hdvd : minpoly (ZMod p) T ∣ X ^ p - X := minpoly.dvd _ _ (by simp [hT])
  have hne : (X ^ p - X : (ZMod p)[X]) ≠ 0 :=
    X_pow_sub_X_ne_zero (Fact.out : p.Prime).one_lt
  obtain ⟨μ, hμ⟩ := ((splits_X_pow_char_sub_X (ZMod p) p).of_dvd hne hdvd).exists_eval_eq_zero
    (minpoly.degree_pos (IsIntegral.of_finite (ZMod p) T)).ne'
  obtain ⟨v, hv⟩ := (Module.End.hasEigenvalue_of_isRoot hμ).exists_hasEigenvector
  refine ⟨v.toMul, fun h ↦ hv.2 (congrArg Additive.ofMul h), μ.val, ?_⟩
  have h : T v = μ.val • v := by
    rw [hv.apply_eq_smul, ← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_zmod_val]
  rw [← hTφ, h, toMul_nsmul]

end TauCeti
