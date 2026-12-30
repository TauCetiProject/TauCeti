/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Normal.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.Induced.Trivial
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Coinvariants.Basic
import TauCeti.Algebra.Coalgebra.Comodule.Induced.LeftRegular

/-!
# A normal subgroup acts trivially on the functions on the quotient

Let `C` be a commutative flat Hopf algebra over a commutative ring `R`, the coordinate ring of an
affine group `G`, and let `I` be a normal Hopf ideal of `C` with flat quotient, which cuts out a
normal subgroup `H`. The functions on `G` which are invariant under left translation by `H` are then
also invariant under right translation. So `H` acts trivially on the comodule `O(G/H)` induced from
the trivial representation of `H` (`TauCeti.Comodule.inducedTrivial`).

## Main results

* `TauCeti.HopfIdeal.IsNormal.fixedSubcomodule_corestrict_inducedTrivial_eq_top`: a normal subgroup
  `H` acts trivially on `O(G/H)`.

## References

* J. C. Jantzen, *Representations of Algebraic Groups*, 2nd ed., I.3.3.
-/

public section

open TauCeti.Comodule

namespace TauCeti.HopfIdeal.IsNormal

universe u v

variable {R : Type u} [CommRing R] {C : Type v} [CommRing C] [HopfAlgebra R C] [Module.Flat R C]

/-- **A normal subgroup acts trivially on the functions on the quotient.** If `I` is a normal Hopf
ideal of `C` with flat quotient, then the comodule induced from the trivial `C ⧸ I`-comodule has
trivial coaction of `C ⧸ I`. -/
theorem fixedSubcomodule_corestrict_inducedTrivial_eq_top
    {I : HopfIdeal R C} (hI : I.IsNormal) [Module.Flat R (C ⧸ I.toIdeal)] :
    letI := Corestrict (M := inducedTrivial (Bialgebra.Quotient.mkBialgHom (R := R) I.toIdeal))
      (Bialgebra.Quotient.mkBialgHom (R := R) I.toIdeal).toCoalgHom
    fixedSubcomodule R (C ⧸ I.toIdeal)
      (inducedTrivial (Bialgebra.Quotient.mkBialgHom (R := R) I.toIdeal)) = ⊤ := by
  let q := Bialgebra.Quotient.mkBialgHom (R := R) I.toIdeal
  refine Comodule.fixedSubcomodule_corestrict_inducedTrivial_eq_top q fun c hc ↦ ?_
  have hmem (x : C) : x ∈ (1 : GroupLike R (C ⧸ I.toIdeal)).rightWeightSubcomodule q ↔
      x ∈ I.coinvariants := by
    have hq : (q : C →ₐ[R] C ⧸ I.toIdeal) = Ideal.Quotient.mkₐ R I.toIdeal :=
      AlgHom.ext fun a ↦ Bialgebra.Quotient.mkBialgHom_apply (R := R) I.toIdeal a
    rw [GroupLike.mem_rightWeightSubcomodule_iff_map_comul, HopfIdeal.mem_coinvariants_iff,
      GroupLike.val_one, hq]
  have h₁ : HopfAlgebra.antipode R c ∈ I.coinvariants := by
    rw [← hmem, GroupLike.antipode_mem_rightWeightSubcomodule_iff, inv_one,
      GroupLike.mem_leftWeightSubcomodule, GroupLike.val_one]
    exact hc
  have h₂ := HopfIdeal.IsNormal.antipode_mem_coinvariants (H := .of R C) (I := I) hI h₁
  rw [TauCeti.HopfAlgebra.antipode_antipode, ← hmem, GroupLike.mem_rightWeightSubcomodule,
    GroupLike.val_one] at h₂
  exact h₂

end TauCeti.HopfIdeal.IsNormal
