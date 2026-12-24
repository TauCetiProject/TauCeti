/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.GeneralLinearGroup.AlgEquiv
public import Mathlib.RingTheory.Finiteness.Defs
public import Mathlib.RingTheory.LocalRing.Defs
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.RingTheory.LocalRing.Module
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.InnerAut

/-!
# Isomorphisms of endomorphism algebras over a local ring are inner

Over a semifield, every algebra isomorphism `End_K(V) ≃ End_K(W)` of endomorphism algebras of
projective modules is conjugation by a linear isomorphism `V ≃ W`
(`AlgEquiv.eq_linearEquivConjAlgEquiv`). This file proves the same over a commutative local ring
`A`, for finitely generated projective modules. Such modules are free, so this is the basis-free
form of the Skolem–Noether theorem for matrix algebras over a local ring
(`AlgEquiv.exists_forall_eq_mul_mul_inv`), from which it is deduced.

The locality hypothesis cannot simply be dropped. Over a Dedekind domain `A` with a nonprincipal
ideal `𝔞` whose square is principal, `𝔞 ⊕ 𝔞 ≅ A ⊕ A`, and transporting along this isomorphism the
action of `M_2(A)` on `𝔞 ⊕ 𝔞` gives an automorphism of `M_2(A)` that is not inner.

## Main results

* `AlgEquiv.eq_linearEquivConjAlgEquiv_of_isLocalRing`: over a local ring, every algebra
  isomorphism of endomorphism algebras of finitely generated projective modules is conjugation by
  a linear isomorphism.
-/

public section

open Module LinearMap

variable {A V W : Type*} [CommRing A] [IsLocalRing A]
  [AddCommGroup V] [Module A V] [Projective A V] [Module.Finite A V]
  [AddCommGroup W] [Module A W] [Projective A W] [Module.Finite A W]

/-- **Isomorphisms of endomorphism algebras over a local ring are inner.** Over a commutative
local ring `A`, every `A`-algebra isomorphism `End_A(V) ≃ End_A(W)` of the endomorphism algebras
of finitely generated projective modules is conjugation by a linear isomorphism `V ≃ W`. For
matrix algebras, see `AlgEquiv.exists_forall_eq_mul_mul_inv`. -/
theorem AlgEquiv.eq_linearEquivConjAlgEquiv_of_isLocalRing (f : End A V ≃ₐ[A] End A W) :
    ∃ T : V ≃ₗ[A] W, f = T.conjAlgEquiv A := by
  -- finitely generated projective modules over a local ring are free
  have := free_of_flat_of_isLocalRing (R := A) (P := V)
  have := free_of_flat_of_isLocalRing (R := A) (P := W)
  -- comparing the ranks of the endomorphism algebras, `V` and `W` have the same rank
  have h : finrank A W = finrank A V :=
    Nat.mul_self_inj.1 (by simpa [finrank_linearMap] using f.toLinearEquiv.finrank_eq.symm)
  let b := finBasis A V
  let S : W ≃ₗ[A] V := (finBasisOfFinrankEq A W h).equiv b (.refl _)
  -- after identifying `W` with `V` along `S`, apply the theorem for matrix algebras
  let e := algEquivMatrix b
  obtain ⟨g, hg⟩ := e.exists_forall_eq_mul_mul_inv ((f.trans (S.conjAlgEquiv A)).trans e)
  let U : V ≃ₗ[A] V := GeneralLinearGroup.toLinearEquiv (Units.map e.symm.toMonoidHom g)
  refine ⟨U.trans S.symm, AlgEquiv.ext fun x ↦ (S.conjAlgEquiv A).injective (e.injective ?_)⟩
  refine (hg x).trans (e.symm.injective ?_)
  ext v
  simp [U, -Matrix.coe_units_inv]
  rfl
