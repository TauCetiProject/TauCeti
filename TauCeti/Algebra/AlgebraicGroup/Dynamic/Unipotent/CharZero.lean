/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Unipotent.Representability
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Cotangent
public import TauCeti.Algebra.AlgebraicGroup.Unipotent.Comodule
import TauCeti.Algebra.AlgebraicGroup.Dynamic.ClosedImmersion.Ideals
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Smooth
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Tangent.Weights
import TauCeti.Algebra.AlgebraicGroup.Smooth.CharZero
import TauCeti.Algebra.AlgebraicGroup.Unipotent.GeometricPoints
import TauCeti.Algebra.AlgebraicGroup.Unipotent.Logarithm

/-!
# The dynamic unipotent subgroup in characteristic zero

Let `G` be an affine group of finite type over a field `k` of characteristic zero, and let `λ` be a
cocharacter of `G`. The dynamic subgroup `U_G(λ)` is unipotent: `G` is smooth by Cartier's theorem,
so `U_G(λ)` is smooth, and its geometric points are unipotent. The exponential therefore identifies
the points of `U_G(λ)` in every `k`-algebra `B` with the `B`-valued tangent vectors.

Let `φ : G → G'` be a homomorphism with bijective differential, for instance an isogeny
(`TauCeti.CommHopfAlgCat.IsIsogeny.dualCotangentMap_bijective_of_charZero`). The differential
respects the weights of `λ`, so it maps the Lie algebra of `U_G(λ)` bijectively onto that of
`U_{G'}(φ ∘ λ)`. Consequently `U_G(λ)(B) → U_{G'}(φ ∘ λ)(B)` is bijective for every `B`. In
particular the unipotent radical of a Borel subgroup does not change along a central isogeny.

## Main results

* `BialgHom.unipotentCommHopfAlgProperty_quotient_unipotentDefiningHopfIdeal`: `U_G(λ)` is
  unipotent.
* `BialgHom.bijOn_mapDomain_unipotent`: a homomorphism with bijective differential is bijective on
  the points of the dynamic unipotent subgroups.

## References

* B. Conrad, O. Gabber, G. Prasad, *Pseudo-reductive Groups*, §2.1.
* J. S. Milne, *Algebraic Groups* (2017), Proposition 14.32 and §13.d.
-/

public section

open TauCeti TensorProduct

universe u w

namespace BialgHom

variable {k : Type u} [Field k] [CharZero k] {H H' : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [CommRing H'] [HopfAlgebra k H'] [Algebra.FiniteType k H']

/-- **The dynamic unipotent subgroup is unipotent** in an affine group of finite type over a field
of characteristic zero. -/
theorem unipotentCommHopfAlgProperty_quotient_unipotentDefiningHopfIdeal
    (l : H →ₐc[k] LaurentPolynomial k) :
    unipotentCommHopfAlgProperty k
      (CommHopfAlgCat.of k (H ⧸ l.unipotentDefiningHopfIdeal.toIdeal)) := by
  have hsm : Algebra.Smooth k (FiniteTypeCommHopfAlgCat.of k H) :=
    (smoothCommHopfAlgProperty_iff _).mp (smoothCommHopfAlgProperty_of_charZero k (.of k H))
  exact ((smoothUnipotentCommHopfAlgProperty_iff_smooth_and_unipotent _).mp
    (smoothUnipotentCommHopfAlgProperty_quotient_unipotentDefiningHopfIdeal (H := .of k H) l)).2

/-- **The dynamic unipotent subgroups do not change along a homomorphism with bijective
differential**, such as an isogeny: for affine groups of finite type over a field of characteristic
zero, the homomorphism `G → G'` given by `φ` restricts to a bijection from the points of `U_G(λ)`
onto the points of `U_{G'}(φ ∘ λ)`, with values in every algebra `B`. -/
theorem bijOn_mapDomain_unipotent {φ : H' →ₐc[k] H}
    (hφ : Function.Bijective (Derivation.dualCotangentMap φ)) (l : H →ₐc[k] LaurentPolynomial k)
    (B : Type w) [CommRing B] [Algebra k B] :
    Set.BijOn (BialgHom.mapDomain (A := B) φ) (Cocharacter.unipotent B l)
      (Cocharacter.unipotent B (l.comp φ)) := by
  have hd := φ.derivationComp_bijective_of_dualCotangentMap_bijective B hφ
  have hmem {A : Derivation k H (Bialgebra.CounitAlgebra k H B)} :=
    derivationComp_mem_lieSubalgebra_unipotentDefiningHopfIdeal_iff hd.injective l (A := A)
  simp only [← quotientPointsSubgroup_unipotentDefiningHopfIdeal]
  let : Algebra ℚ (B ⊗[k] (H ⧸ l.unipotentDefiningHopfIdeal.toIdeal)) :=
    ((algebraMap k _).comp (algebraMap ℚ k)).toAlgebra
  let : Algebra ℚ (B ⊗[k] (H' ⧸ (l.comp φ).unipotentDefiningHopfIdeal.toIdeal)) :=
    ((algebraMap k _).comp (algebraMap ℚ k)).toAlgebra
  refine unipotentCommHopfAlgProperty.bijOn_mapDomain_quotientPointsSubgroup
    (unipotentCommHopfAlgProperty_quotient_unipotentDefiningHopfIdeal l)
    (unipotentCommHopfAlgProperty_quotient_unipotentDefiningHopfIdeal (l.comp φ))
    (HopfIdeal.map_le_iff.mpr fun _ ↦ φ.map_mem_unipotentDefiningHopfIdeal l)
    ⟨fun A hA ↦ hmem.mpr hA, hd.injective.injOn, fun A' hA' ↦ ?_⟩
  obtain ⟨A, rfl⟩ := hd.surjective A'
  exact ⟨A, hmem.mp hA', rfl⟩

end BialgHom
