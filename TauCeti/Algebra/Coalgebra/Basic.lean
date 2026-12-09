/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Coalgebra.Basic

/-!
# Coalgebra extensionality and counit identities

Coalgebra structures are determined by their comultiplication and counit.
The counit recovers an element from either leg of a finite representation of its coproduct.

If the comultiplication of an element `a` of a coalgebra is a pure tensor `b ⊗ c`, then the
counit law `(ε ⊗ id) ∘ Δ = id` determines `a` from it: applying it to `Δ a = b ⊗ c` gives
`a = ε(b) • c`. In particular `Δ a = a ⊗ c` gives `a = ε(a) • c`, so in a bialgebra an element
fixed by the regular coaction, `Δ a = a ⊗ 1`, is the scalar multiple `ε(a) • 1` of the identity.

## Main declarations

* `Coalgebra.ext`: equality of coalgebras from equality of comultiplication and counit.
* `Coalgebra.sum_smul_counit`: the right counit identity in a finite coproduct representation.
* `Coalgebra.map_comul_sub_counit`: the coproduct after subtracting the counit term in each factor.
* `TauCeti.Coalgebra.eq_counit_smul_of_comul_eq_tmul`: `Δ a = b ⊗ c` implies `a = ε(b) • c`.

## References

* M. E. Sweedler, *Hopf Algebras*, Chapter 1.
-/

public section

open scoped TensorProduct

namespace Coalgebra

section Semiring

variable {R A ι : Type*} [CommSemiring R] [AddCommMonoid A] [Module R A] [Coalgebra R A]

omit [Coalgebra R A] in
/-- Coalgebra structures with the same comultiplication and counit are equal. -/
@[ext] theorem ext {c d : Coalgebra R A} (hcomul : c.comul = d.comul)
    (hcounit : c.counit = d.counit) : c = d := by
  cases c with
  | @mk cs _ _ _ =>
    cases d with
    | @mk ds _ _ _ =>
      cases cs
      cases ds
      cases hcomul
      cases hcounit
      rfl

/-- Applying the counit to the second leg of a finite coproduct representation recovers
its represented element. -/
lemma sum_smul_counit {a : A} (𝓡 : Repr R a ι) :
    ∑ i ∈ 𝓡.index, counit (R := R) (𝓡.right i) • 𝓡.left i = a := by
  simpa only [map_sum, TensorProduct.rid_tmul, one_smul] using
    congrArg (TensorProduct.rid R A) (sum_tmul_counit_eq 𝓡)

end Semiring

/-- Applying `a ↦ a - counit a • g` to both factors of the coproduct gives the reduced
coproduct formula relative to `g`. -/
theorem map_comul_sub_counit {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]
    [Coalgebra R A] (g x : A) :
    TensorProduct.map (LinearMap.id - (counit (R := R)).smulRight g)
        (LinearMap.id - counit.smulRight g) (comul x) =
      comul x - g ⊗ₜ[R] x - x ⊗ₜ[R] g + counit (R := R) x • (g ⊗ₜ[R] g) := by
  let η : R →ₗ[R] A := (LinearMap.id : R →ₗ[R] R).smulRight g
  set q : A →ₗ[R] A := counit.smulRight g with hq
  have hη : q = η ∘ₗ counit := LinearMap.ext fun a => by simp [q, η]
  have hleft : q.rTensor A (comul x) = g ⊗ₜ[R] x := by
    rw [hη, LinearMap.rTensor_comp, LinearMap.comp_apply, rTensor_counit_comul,
      LinearMap.rTensor_tmul]
    simp [η]
  have hright : q.lTensor A (comul x) = x ⊗ₜ[R] g := by
    rw [hη, LinearMap.lTensor_comp, LinearMap.comp_apply, lTensor_counit_comul,
      LinearMap.lTensor_tmul]
    simp [η]
  rw [← LinearMap.lTensor_comp_rTensor]
  simp only [LinearMap.comp_apply, LinearMap.rTensor_sub, LinearMap.lTensor_sub,
    LinearMap.rTensor_id, LinearMap.lTensor_id, LinearMap.sub_apply, LinearMap.id_apply,
    hleft, map_sub, hright, LinearMap.lTensor_tmul]
  rw [hq, LinearMap.smulRight_apply, TensorProduct.tmul_smul]
  abel

end Coalgebra

namespace TauCeti.Coalgebra

universe u v

variable {R : Type u} {A : Type v}
variable [CommSemiring R] [AddCommMonoid A] [Module R A] [Coalgebra R A]

/-- An element whose comultiplication is the pure tensor `b ⊗ c` is the scalar multiple of `c` by
the counit of `b`. -/
theorem eq_counit_smul_of_comul_eq_tmul {a b c : A}
    (h : Coalgebra.comul (R := R) a = b ⊗ₜ[R] c) :
    a = Coalgebra.counit (R := R) b • c := by
  simpa [h] using congr(TensorProduct.lid R A $(Coalgebra.rTensor_counit_comul (R := R) a)).symm

end TauCeti.Coalgebra
