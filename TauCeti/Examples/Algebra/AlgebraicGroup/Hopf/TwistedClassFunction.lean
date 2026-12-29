/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.Algebra.AlgebraicGroup.Hopf.ClassFunction.Restriction
import TauCeti.Algebra.AlgebraicGroup.Hopf.ClassFunction.Twisted.Restriction

/-!
# Tests for twisted class functions

These checks fix the conventions of `TauCeti.HopfAlgebra.twistedClassFunctions` and of its
restriction to a diagonalizable subgroup.
-/

open MonoidAlgebra TauCeti TauCeti.HopfAlgebra TauCeti.DiagonalizableGroup WithConv

section General

variable {k H : Type*} [CommSemiring k] [CommSemiring H] [HopfAlgebra k H] {σ : H →ₐc[k] H}

/-- *scalars*: constant functions are twisted class functions. -/
example (r : k) : algebraMap k H r ∈ twistedClassFunctions σ :=
  Subalgebra.algebraMap_mem _ r

/-- *separation*: a function that separates two twisted conjugate points is not a twisted class
function. -/
example {A : Type*} [CommSemiring A] [Algebra k A] {f : H} {g x : WithConv (H →ₐ[k] A)}
    (h : (g * x * (σ.mapDomain g)⁻¹).ofConv f ≠ x.ofConv f) : f ∉ twistedClassFunctions σ :=
  fun hf ↦ h (apply_mul_mul_inv_of_mem_twistedClassFunctions hf g x)

end General

section Torus

variable {R X : Type*} [CommSemiring R] [CommGroup X]

/-- *split_torus*: if `σ` acts trivially on a torus, then every function is a twisted class
function. -/
example : twistedClassFunctions (mapDomainBialgHom R (.id X)) = ⊤ :=
  eq_top_iff.mpr fun _ _ ↦ mem_twistedClassFunctions_iff_forall_coeff.mpr fun _ _ ↦ rfl

/-- *zero_weight*: the trivial character is a twisted class function for every `f`. -/
example (f : X →* X) (r : R) : single 1 r ∈ twistedClassFunctions (mapDomainBialgHom R f) := by
  classical
  refine mem_twistedClassFunctions_iff_forall_coeff.mpr fun x hx ↦ ?_
  obtain rfl : x = 1 := by
    by_contra h
    exact hx (by simp [Ne.symm h])
  exact map_one f

/-- *nonfixed_character*: a character that `f` moves is not a twisted class function. -/
example [Nontrivial R] {f : X →* X} {x : X} (hx : f x ≠ x) :
    single x (1 : R) ∉ twistedClassFunctions (mapDomainBialgHom R f) :=
  fun h ↦ hx ((single_mem_twistedClassFunctions_iff one_ne_zero).mp h)

/-- *swap*: for the exchange of the factors of `T × T`, the character `(x, y)` is a twisted class
function exactly when `x = y`. -/
example [Nontrivial R] (x y : X) :
    single (x, y) (1 : R) ∈ twistedClassFunctions
      (mapDomainBialgHom R (MulEquiv.prodComm : X × X ≃* X × X).toMonoidHom) ↔ x = y := by
  rw [single_mem_twistedClassFunctions_iff one_ne_zero]
  simp [Prod.ext_iff, eq_comm]

/-- *inversion*: for the inversion of `𝔾ₘ`, the only twisted class functions are the constants. -/
example (p : MonoidAlgebra R (Multiplicative ℤ)) :
    p ∈ twistedClassFunctions (mapDomainBialgHom R (invMonoidHom : Multiplicative ℤ →* _)) ↔
      ∀ n, n ≠ 1 → p.coeff n = 0 := by
  rw [mem_twistedClassFunctions_iff_forall_coeff]
  refine forall_congr' fun n ↦ ?_
  have : invMonoidHom n = n ↔ n = 1 := by
    rw [invMonoidHom_apply, ← ofAdd_toAdd n, ← ofAdd_neg, ← ofAdd_zero]
    simp only [EmbeddingLike.apply_eq_iff_eq]
    lia
  rw [this]
  exact not_imp_comm

end Torus

section Untwisted

variable {R H X : Type*} [CommRing R] [CommRing H] [HopfAlgebra R H] [CommGroup X]
  [ConnectedSpace (PrimeSpectrum R)] (π : H →ₐc[R] MonoidAlgebra R X) (hπ : Function.Surjective π)

/-- *untwisted*: for `σ = 1` the twisted restriction map is the Chevalley restriction map. -/
example (h : π.comp (.id R H) = (mapDomainBialgHom R (.id X)).comp π)
    (p : twistedClassFunctions (.id R H)) :
    mapDomain Subtype.val (BialgHom.twistedClassFunctionsRestrict π hπ h p).val =
      BialgHom.classFunctionsRestrict π hπ ⟨p, twistedClassFunctions_id R H ▸ p.property⟩ := by
  simp

end Untwisted
