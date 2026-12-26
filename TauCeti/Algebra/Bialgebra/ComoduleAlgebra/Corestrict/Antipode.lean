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

open scoped TensorProduct

namespace TauCeti.ComoduleAlgebra

variable {R H A : Type*} [CommSemiring R] [CommSemiring H] [HopfAlgebra R H]
  [Coalgebra.IsCocomm R H] [Semiring A] [Algebra R A]

/-- The antipode of a commutative Hopf algebra, applied twice to the second factor of `A ⊗ H`, is
the identity. -/
theorem map_antipode_map_antipode (t : A ⊗[R] H) :
    Algebra.TensorProduct.map (AlgHom.id R A) (HopfAlgebra.antipodeBialgHom (R := R)).toAlgHom
      (Algebra.TensorProduct.map (AlgHom.id R A)
        (HopfAlgebra.antipodeBialgHom (R := R)).toAlgHom t) = t := by
  induction t with
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | tmul a h => simp

/-- Corestricting a comodule algebra twice along the antipode gives the same comodule algebra. -/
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
  exact h'.trans ((congrArg _ h).trans (map_antipode_map_antipode _))

variable (R H A) in
/-- **Corestriction along the antipode is an involution** on the comodule algebra structures over a
commutative and cocommutative Hopf algebra. -/
noncomputable def corestrictAntipodeEquiv : ComoduleAlgebra R H A ≃ ComoduleAlgebra R H A where
  toFun _ := Corestrict (HopfAlgebra.antipodeBialgHom (R := R) (A := H))
  invFun _ := Corestrict (HopfAlgebra.antipodeBialgHom (R := R) (A := H))
  left_inv c := corestrict_antipode_corestrict c
  right_inv c := corestrict_antipode_corestrict c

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
