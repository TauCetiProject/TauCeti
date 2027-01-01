/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Kernel.Exact
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Kernel.Tensor
import TauCeti.RingTheory.Flat.Rank.Basic

/-!
# The order of an extension of affine groups

The order of a finite group scheme over a field is the dimension of its coordinate algebra. This
file proves that the order is multiplicative in short exact sequences `1 → N → G → Q → 1`.

The coordinate algebra `O(G)` is flat over `O(Q)`, and `O(G) ⊗[O(Q)] O(G) ≃ O(G) ⊗ O(N)` over
`O(G)`. So the rank of `O(G)` over `O(Q)` is the order of `N` at every point of `Q`.

## Main declarations

* `TauCeti.CommHopfAlgCat.IsShortExact.finrank_mul_finrank`: the order of `G` is the product of the
  orders of `Q` and `N`.

## References

* J. S. Milne, *Algebraic Groups* (2017), §5.c.
-/

public section

open _root_.CommHopfAlgCat

namespace TauCeti.CommHopfAlgCat

universe u v

/-- **The order is multiplicative in short exact sequences.** If `1 → N → G → Q → 1` is a short
exact sequence of affine groups over a field, then the order of `G` is the product of the orders of
`Q` and `N`. If one of `Q` and `N` is infinite, then so is `G`, and both sides are `0`. -/
theorem IsShortExact.finrank_mul_finrank {k : Type u} [Field k]
    {Q G N : _root_.CommHopfAlgCat.{v} k} {p : Q ⟶ G} {i : G ⟶ N} (h : IsShortExact p i) :
    Module.finrank k Q * Module.finrank k N = Module.finrank k G := by
  by_cases hQ : Module.Finite k Q
  swap
  · have hG : ¬Module.Finite k G := fun _ ↦
      hQ (.of_injective p.hom.toAlgHom.toLinearMap (by simpa using h.faithfullyFlat.injective))
    rw [Module.finrank_of_not_finite hQ, Module.finrank_of_not_finite hG, zero_mul]
  by_cases hN : Module.Finite k N
  swap
  · have hG : ¬Module.Finite k G := fun _ ↦
      hN (.of_surjective i.hom.toAlgHom.toLinearMap (by simpa using h.surjective))
    rw [Module.finrank_of_not_finite hN, Module.finrank_of_not_finite hG, mul_zero]
  let := p.hom.toAlgHom.toAlgebra
  have : IsScalarTower k Q G :=
    IsScalarTower.of_algebraMap_eq fun r ↦ (p.hom.toAlgHom.commutes r).symm
  have : Module.FaithfullyFlat Q G := by
    rw [← RingHom.faithfullyFlat_algebraMap_iff, RingHom.algebraMap_toAlgebra]
    exact h.faithfullyFlat
  have : Module.Finite Q G := (h.isIsogeny_iff_moduleFinite.mpr hN).finite
  have : Nontrivial G := Bialgebra.nontrivial k
  rw [mul_comm]
  refine (Module.finrank_eq_mul_finrank_of_rankAtStalk_eq (A := Q) fun q ↦ ?_).symm
  obtain ⟨y, rfl⟩ := PrimeSpectrum.comap_surjective_of_faithfullyFlat (A := Q) (B := G) q
  rw [← Module.rankAtStalk_baseChange,
    Module.rankAtStalk_eq_of_equiv (kernelPairTensorEquiv p).toLinearEquiv,
    Module.rankAtStalk_eq_finrank_of_free]
  simp [(ofIso h.kernelIso).toAlgEquiv.toLinearEquiv.finrank_eq]

end TauCeti.CommHopfAlgCat
