/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.BaseChange
import TauCeti.Algebra.Coalgebra.BaseChange
import TauCeti.Algebra.Coalgebra.Cocommutative

/-!
# Commutative closed subgroups

A closed subgroup of an affine group `Spec H`, cut out by a Hopf ideal `I`, is commutative when its
coordinate Hopf algebra `H ⧸ I` is cocommutative. This property passes to smaller closed subgroups
and to every base change. It descends along an injective map of rings when `H ⧸ I` is flat.

## Main results

* `TauCeti.HopfIdeal.isCocomm_quotient_of_surjective`: a closed subgroup of a commutative closed
  subgroup is commutative.
* `TauCeti.CommHopfAlgCat.isCocomm_quotient_baseChangeHopfIdeal`: the base change of a commutative
  closed subgroup is commutative.
* `TauCeti.CommHopfAlgCat.isCocomm_quotient_of_baseChangeHopfIdeal`: commutativity of a flat closed
  subgroup descends along an injective map of rings.

## References

* J. S. Milne, *Algebraic Groups* (2017), Chapters 2 and 3.
-/

public section

open CategoryTheory _root_.CommHopfAlgCat
open scoped TensorProduct

namespace TauCeti

/-- Let `φ : H → K` be the coordinate map of a closed immersion `Spec K → Spec H` that maps the
closed subgroup cut out by `J` into the one cut out by `I`. If the latter is commutative, then so is
the former. -/
theorem HopfIdeal.isCocomm_quotient_of_surjective {R H K : Type*} [CommRing R] [CommRing H]
    [CommRing K] [HopfAlgebra R H] [HopfAlgebra R K] {I : HopfIdeal R H} {J : HopfIdeal R K}
    (φ : H →ₐc[R] K) (hφ : Function.Surjective φ) (hIJ : ∀ x ∈ I, φ x ∈ J)
    [Coalgebra.IsCocomm R (H ⧸ I.toIdeal)] : Coalgebra.IsCocomm R (K ⧸ J.toIdeal) := by
  refine Coalgebra.IsCocomm.of_surjective (Bialgebra.Quotient.liftBialgHom I.toIdeal
    ((Bialgebra.Quotient.mkBialgHom (R := R) J.toIdeal).comp φ)
    fun x hx ↦ Ideal.Quotient.eq_zero_iff_mem.mpr (hIJ x hx)) fun y ↦ ?_
  obtain ⟨y, rfl⟩ := Bialgebra.Quotient.mkBialgHom_surjective (R := R) _ y
  obtain ⟨x, rfl⟩ := hφ y
  exact ⟨_, Bialgebra.Quotient.liftBialgHom_mk ..⟩

namespace CommHopfAlgCat

universe u v w

variable {R : Type u} [CommRing R] {H : _root_.CommHopfAlgCat.{v} R} (I : HopfIdeal R H)
  (S : Type w) [CommRing S] [Algebra R S]

/-- The base change of a commutative closed subgroup is commutative. -/
theorem isCocomm_quotient_baseChangeHopfIdeal [Coalgebra.IsCocomm R (quotient H I)] :
    Coalgebra.IsCocomm S (quotient (baseChange (K := S) H) (baseChangeHopfIdeal (K := S) I)) := by
  let e := quotientBaseChangeIso (K := S) I
  have : Coalgebra.IsCocomm S (baseChange (K := S) (quotient H I)) :=
    inferInstanceAs (Coalgebra.IsCocomm S (S ⊗[R] quotient H I))
  exact Coalgebra.IsCocomm.of_surjective e.inv.hom (ConcreteCategory.bijective_of_isIso e.inv).2

/-- A flat closed subgroup is commutative if its base change along an injective map of rings is. -/
theorem isCocomm_quotient_of_baseChangeHopfIdeal [FaithfulSMul R S]
    [Module.Flat R (quotient H I)] [Coalgebra.IsCocomm S
      (quotient (baseChange (K := S) H) (baseChangeHopfIdeal (K := S) I))] :
    Coalgebra.IsCocomm R (quotient H I) := by
  let e := quotientBaseChangeIso (K := S) I
  have : Coalgebra.IsCocomm S (S ⊗[R] quotient H I) :=
    Coalgebra.IsCocomm.of_surjective e.hom.hom (ConcreteCategory.bijective_of_isIso e.hom).2
  exact Coalgebra.IsCocomm.of_baseChange_of_flat (K := S)

end CommHopfAlgCat

end TauCeti
