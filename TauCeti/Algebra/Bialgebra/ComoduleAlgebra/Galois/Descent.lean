/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.BaseChange
public import TauCeti.RepresentationTheory.GaloisDescent.FixedSubalgebra

/-!
# Galois descent of the Galois property of a comodule algebra

Let `L/k` be a finite Galois extension, let `H` be a `k`-bialgebra and let `A` be a commutative
right `H`-comodule algebra over `L` whose Galois map over `L` is bijective. Let `L ≃ₐ[k] L` act
semilinearly on `A`. A comodule algebra `S` over `k` that maps isomorphically to the fixed points
of this action then has a bijective Galois map over `k`: a torsor over `L` with descent datum
descends to a torsor over `k`.

The coaction on `S` can be obtained from `TauCeti.ComoduleAlgebra.ofInjective` and
`TauCeti.ComoduleAlgebra.coact_mem_range_map_of_forall_apply_eq`.

## Main declarations

* `TauCeti.ComoduleAlgebra.galoisMap_bijective_of_fixedPoints`: Galois descent of bijectivity of
  the Galois map.

## References

* J. S. Milne, *Algebraic Groups* (2017), Proposition 3.50.
-/

public section

open scoped TensorProduct

namespace TauCeti.ComoduleAlgebra

/-- **Galois descent of the Galois property.** Let `L/k` be finite Galois, let `A` be a comodule
algebra over an `L`-algebra structure by coinvariants, and let `act` be a semilinear action of
`L ≃ₐ[k] L` on `A`. Let `i : S → A` be an injective map of comodule algebras over `k` whose range
is the fixed points of `act`. If the Galois map of `A` over `L` is bijective, then so is the Galois
map of `S` over `k`. -/
theorem galoisMap_bijective_of_fixedPoints {k L H A S : Type*} [Field k] [Field L] [Algebra k L]
    [FiniteDimensional k L] [IsGalois k L] [Semiring H] [Bialgebra k H] [CommRing A]
    [Algebra k A] [Algebra L A] [IsScalarTower k L A] [ComoduleAlgebra k H A] [CommRing S]
    [Algebra k S] [ComoduleAlgebra k H S]
    (hL : ∀ b : L, algebraMap L A b ∈ coinvariants k H A)
    (act : (L ≃ₐ[k] L) →* (A ≃ₐ[k] A))
    (hact : ∀ σ (a : L) x, act σ (a • x) = σ a • act σ x)
    (i : S →ₐ[k] A) (hi : Function.Injective i)
    (hS : ∀ a, a ∈ i.range ↔ ∀ σ, act σ a = a)
    (hcoact : ∀ s, Comodule.coact (R := k) (C := H) (i s) =
      Algebra.TensorProduct.map i (AlgHom.id k H) (Comodule.coact (R := k) (C := H) s))
    (hA : Function.Bijective (galoisMap L hL)) :
    Function.Bijective (galoisMap (R := k) (H := H) (A := S) k fun r ↦
      (coinvariants k H S).algebraMap_mem r) := by
  refine (galoisMap_bijective_iff_of_isBaseChange (B' := L) _ hL i hcoact ?_).mp hA
  have h := act.isBaseChange_fixedSubalgebra hact i.range hS
  refine IsBaseChange.of_equiv
    (((AlgEquiv.ofInjective i hi).toLinearEquiv.baseChange k L S i.range).trans h.equiv)
    fun s ↦ ?_
  simp [h.equiv_tmul]

end TauCeti.ComoduleAlgebra
