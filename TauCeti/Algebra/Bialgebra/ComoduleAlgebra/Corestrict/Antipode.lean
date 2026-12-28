/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.Corestrict
public import TauCeti.Algebra.HopfAlgebra.Antipode

/-!
# Corestriction of comodule algebras along the antipode

The antipode of a commutative and cocommutative Hopf algebra `H` is a bialgebra endomorphism, and
it is an involution. So corestriction along the antipode is an involution on the comodule algebra
structures over `H` on an algebra `A`. For the commutative group represented by `H`, this replaces
an action `x · g` by the action `x · g⁻¹`.

## Main definitions

* `TauCeti.ComoduleAlgebra.corestrictAntipodeEquiv`: the involution on comodule algebra structures.
-/

public section

namespace TauCeti.ComoduleAlgebra

variable {R H A : Type*} [CommSemiring R] [CommSemiring H] [HopfAlgebra R H]
  [Coalgebra.IsCocomm R H] [Semiring A] [Algebra R A]

/-- Corestricting a comodule algebra twice along the antipode gives the same comodule algebra. -/
@[simp]
theorem corestrict_antipode_corestrict (c : ComoduleAlgebra R H A) :
    (letI := c
     letI := Corestrict (A := A) (HopfAlgebra.antipodeBialgHom (R := R) (A := H))
     Corestrict (A := A) (HopfAlgebra.antipodeBialgHom (R := R) (A := H))) = c := by
  let c' : ComoduleAlgebra R H A :=
    letI := c
    Corestrict (HopfAlgebra.antipodeBialgHom (R := R) (A := H))
  refine ComoduleAlgebra.ext <| Comodule.ext <| LinearMap.ext fun a ↦ ?_
  have h := letI := c; corestrict_coact_apply (HopfAlgebra.antipodeBialgHom (R := R) (A := H)) a
  have h' := letI := c'; corestrict_coact_apply (HopfAlgebra.antipodeBialgHom (R := R) (A := H)) a
  refine h'.trans ((congrArg (Algebra.TensorProduct.map (AlgHom.id R A)
    (HopfAlgebra.antipodeBialgHom (R := R) (A := H)).toAlgHom) h).trans ?_)
  rw [HopfAlgebra.antipodeBialgHom_toAlgHom, TensorProduct.map_antipode_map_antipode]

variable (R H A) in
/-- **Corestriction along the antipode is an involution** on the comodule algebra structures over a
commutative and cocommutative Hopf algebra. -/
noncomputable def corestrictAntipodeEquiv : ComoduleAlgebra R H A ≃ ComoduleAlgebra R H A :=
  Function.Involutive.toPerm
    (fun c ↦ letI := c; Corestrict (HopfAlgebra.antipodeBialgHom (R := R) (A := H)))
    corestrict_antipode_corestrict

@[simp]
theorem corestrictAntipodeEquiv_apply (c : ComoduleAlgebra R H A) :
    corestrictAntipodeEquiv R H A c =
      letI := c; Corestrict (HopfAlgebra.antipodeBialgHom (R := R) (A := H)) :=
  (rfl)

@[simp]
theorem corestrictAntipodeEquiv_symm :
    (corestrictAntipodeEquiv R H A).symm = corestrictAntipodeEquiv R H A :=
  (rfl)

end TauCeti.ComoduleAlgebra
