/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.FiniteProjective.BassK1
public import TauCeti.Algebra.Category.ModuleCat.FiniteProjective.Free.ScalarChange

/-!
# Naturality of the comparison of Bass's `K₁` with algebraic `K₁`

Let `f : R →+* S` be a homomorphism of possibly noncommutative rings, and let
`T_f : P ↦ P ⊗_R S` be extension of scalars on finitely generated projective right modules,
`(RingHom.op f).finiteProjectiveModulesExtendScalars`. Under the identification `T_f(R^ι) ≅ S^ι`
of `TauCeti.FiniteProjectiveRight.extendScalarsFreeIso`, extension of scalars sends the action of
an invertible matrix `u` over `R` to the action of `f(u)`
(`TauCeti.FiniteProjectiveRight.autFreeEquiv_unitsMap_mapMatrix`). Hence the isomorphism
`TauCeti.FiniteProjectiveRight.bassK1Equiv` between Bass's `K₁` of finitely generated projective
right modules and the algebraic `K₁` of invertible matrices is natural in `f`: it intertwines
`TauCeti.BassK1.map T_f` with `TauCeti.AlgebraicK1.map f`.

## Main results

* `TauCeti.FiniteProjectiveRight.bassK1Equiv_bassK1Map`: the comparison `K₁ᴮ ≅ K₁` intertwines
  `TauCeti.BassK1.map T_f` with `TauCeti.AlgebraicK1.map f`.

## References

* Charles A. Weibel, *The K-book: An Introduction to Algebraic K-theory*, Chapter III, Lemma 1.6
  and Corollary 1.6.3.
-/

public noncomputable section

open CategoryTheory

namespace TauCeti

universe u

variable {R S : Type u} [Ring R] [Ring S] (f : R →+* S)

namespace FiniteProjectiveRight

/-- **Naturality of `K₁ᴮ ≅ K₁` in the ring.** The isomorphism between Bass's `K₁` of finitely
generated projective right modules and algebraic `K₁` intertwines the map induced by extension of
scalars along `f` with `TauCeti.AlgebraicK1.map f`. -/
theorem bassK1Equiv_bassK1Map (x : BassK1 (FiniteProjectiveRight R)) :
    bassK1Equiv S (BassK1.map (RingHom.op f).finiteProjectiveModulesExtendScalars x) =
      (AlgebraicK1.map f).toAdditive (bassK1Equiv R x) := by
  obtain ⟨n, u, hx⟩ := AlgebraicK1.exists_mk (bassK1Equiv R x).toMul
  obtain rfl : x = BassK1.of (autFreeEquiv R (Fin n) u).asIso := by
    rw [← bassK1Equiv_symm_ofMul_mk, hx, ofMul_toMul, AddEquiv.symm_apply_apply]
  rw [BassK1.map_of, ← BassK1.of_conjugate (extendScalarsFreeIso f (Fin n)),
    ← autFreeEquiv_unitsMap_mapMatrix]
  simp

/-- `TauCeti.FiniteProjectiveRight.bassK1Equiv_bassK1Map` for the inverse isomorphism, on the
class of `x ∈ K₁(R)`. -/
@[simp]
theorem bassK1Map_bassK1Equiv_symm_ofMul (x : AlgebraicK1 R) :
    BassK1.map (RingHom.op f).finiteProjectiveModulesExtendScalars
        ((bassK1Equiv R).symm (.ofMul x)) =
      (bassK1Equiv S).symm (.ofMul (AlgebraicK1.map f x)) := by
  rw [AddEquiv.eq_symm_apply, bassK1Equiv_bassK1Map, AddEquiv.apply_symm_apply,
    MonoidHom.toAdditive_apply_apply, toMul_ofMul]

end FiniteProjectiveRight

end TauCeti
