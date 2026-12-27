/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Conjugation
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Adjoint.Points
import TauCeti.Algebra.AlgebraicGroup.MultiplicativeGroup.Connected
import TauCeti.Algebra.AlgebraicGroup.Tangent.Conjugation
import TauCeti.Algebra.AlgebraicGroup.Tangent.Rigidity

/-!
# A cocharacter is determined by its differential

Let `G` be an affine group over a field `k` of characteristic zero. Since `𝔾ₘ` is connected, a
cocharacter `λ : 𝔾ₘ → G` is determined by its differential. Consequently a rational point of `G`
centralizes `λ` as soon as its adjoint action fixes the image of the differential of `λ`.

In characteristic `p` both statements fail: the `p`-th power of any cocharacter has zero
differential.

## Main results

* `BialgHom.eq_of_derivationComp_eq`: cocharacters with the same differential are equal.
* `BialgHom.derivationComp_conjCocharacter`: the differential of `g λ g⁻¹` is `Ad(g)` composed with
  that of `λ`, over any commutative ring.
* `BialgHom.conjCocharacter_eq_self_iff_forall_adjointRepresentation`: `g λ g⁻¹ = λ` exactly when
  `Ad(g)` fixes the image of the differential of `λ`.

## References

* J. S. Milne, *Algebraic Groups* (2017), §10.e.
-/

public section

open TauCeti WithConv

namespace BialgHom

universe u

/-- The differential of the conjugate cocharacter `g λ g⁻¹` is `Ad(g)` composed with the
differential of `λ`. -/
theorem derivationComp_conjCocharacter {R H : Type*} [CommRing R] [CommRing H] [HopfAlgebra R H]
    (l : H →ₐc[R] LaurentPolynomial R) (g : WithConv (H →ₐ[R] R))
    (d : Derivation R (LaurentPolynomial R)
      (Bialgebra.CounitAlgebra R (LaurentPolynomial R) R)) :
    derivationComp (B := R) (l.conjCocharacter g) d =
      Derivation.adjointRepresentation R H R g (derivationComp (B := R) l d) := by
  rw [conjCocharacter_def, derivationComp_comp, LinearMap.comp_apply,
    derivationComp_pointConjugationBialgEquiv,
    Derivation.mapValue_ofId_eq_pointInCounitAlgebra, Derivation.adjointRepresentation_apply]

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]

/-- In characteristic zero, two cocharacters with the same differential are equal. -/
theorem eq_of_derivationComp_eq {l l' : H →ₐc[k] LaurentPolynomial k}
    (h : ∀ d, derivationComp (B := k) l d = derivationComp (B := k) l' d) : l = l' := by
  have hhom : _root_.CommHopfAlgCat.ofHom l = _root_.CommHopfAlgCat.ofHom l' := by
    apply CommHopfAlgCat.Hom.eq_of_derivationCompLieHom_eq_of_geometricallyConnected
      (MultiplicativeGroup.geometricallyConnectedCommHopfAlgProperty_laurentPolynomial k)
    refine LieHom.ext fun d ↦ ?_
    rw [_root_.CommHopfAlgCat.hom_ofHom, _root_.CommHopfAlgCat.hom_ofHom,
      derivationCompLieHom_apply, derivationCompLieHom_apply, h]
  exact congrArg _root_.CommHopfAlgCat.Hom.hom hhom

/-- In characteristic zero, a rational point centralizes a cocharacter exactly when its adjoint
action fixes the image of the differential of the cocharacter. -/
theorem conjCocharacter_eq_self_iff_forall_adjointRepresentation
    {l : H →ₐc[k] LaurentPolynomial k} {g : WithConv (H →ₐ[k] k)} :
    l.conjCocharacter g = l ↔ ∀ d, Derivation.adjointRepresentation k H k g
      (derivationComp (B := k) l d) = derivationComp (B := k) l d := by
  refine ⟨fun h d ↦ ?_, fun h ↦ eq_of_derivationComp_eq fun d ↦ ?_⟩
  · rw [← derivationComp_conjCocharacter, h]
  · rw [derivationComp_conjCocharacter, h]

end BialgHom
