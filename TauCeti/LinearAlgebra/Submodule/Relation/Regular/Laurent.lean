/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Submodule.Relation.Regular.Prod
public import TauCeti.LinearAlgebra.Submodule.Relation.Regular.Shift
public import TauCeti.Algebra.Polynomial.Laurent.Basic
public import Mathlib.LinearAlgebra.GeneralLinearGroup.Basic
import TauCeti.Algebra.Algebra.Tower

/-!
# Laurent modules of linear relations

For a periodic word the regular quotient C♯/C♭ remembers the monodromy of one period.
We make the quotient itself a Laurent module by evaluating at `Submodule.relRegularEquiv`.
Thus the variable acts in the direction of the relation. Maps of relations, the binary
direct sum comparison and cyclic shifts are Laurent-linear. By
`Submodule.relRegularShift_relRegularShift` and `Submodule.T_one_smul_relRegular`,
moving the cut through both pieces acts by the Laurent variable. Reversing the relation
is semilinear for the substitution T ↦ T⁻¹.

This gives the linear relation part of the periodic filtration functor in
W. Crawley-Boevey, *Classification of modules for infinite-dimensional string algebras*,
§§4, 6–7. We use `TauCeti.laurentEval` and `TauCeti.map_smul_eq_laurentEval_smul`
to extend the comparisons from the generator to all Laurent polynomials.
-/

public section

open LaurentPolynomial TauCeti

namespace Submodule

variable {R M N P : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P]
  (C : Submodule R (M × M)) (D : Submodule R (N × N))

/-- The Laurent variable acts on the regular quotient by one forward step. -/
noncomputable instance : Module R[T;T⁻¹] C.RelRegular :=
  Module.compHom _
    (laurentEval (LinearMap.GeneralLinearGroup.ofLinearEquiv C.relRegularEquiv)).toRingHom

/-- Evaluate any Laurent polynomial at the monodromy of the relation. -/
theorem relRegular_smul_def (p : R[T;T⁻¹]) (x : C.RelRegular) :
    p • x = laurentEval (LinearMap.GeneralLinearGroup.ofLinearEquiv C.relRegularEquiv) p x :=
  (rfl)

/-- Restricting Laurent scalars along `algebraMap` recovers the coefficient-ring action
on the regular quotient. -/
instance : IsScalarTower R R[T;T⁻¹] C.RelRegular :=
  (laurentEval (LinearMap.GeneralLinearGroup.ofLinearEquiv C.relRegularEquiv)).isScalarTower_compHom

/-- On the regular quotient, multiplication by the variable is the monodromy. -/
@[simp]
theorem T_one_smul_relRegular (x : C.RelRegular) :
    (T 1 : R[T;T⁻¹]) • x = C.relRegularEquiv x := by
  rw [relRegular_smul_def, laurentEval_T_one]
  exact congrFun (LinearMap.GeneralLinearGroup.coe_ofLinearEquiv C.relRegularEquiv) x

/-- The inverse variable takes one backward step. -/
@[simp]
theorem T_neg_one_smul_relRegular (x : C.RelRegular) :
    (T (-1) : R[T;T⁻¹]) • x = C.relRegularEquiv.symm x := by
  rw [relRegular_smul_def, laurentEval_T, zpow_neg_one,
    ← LinearMap.GeneralLinearGroup.ofLinearEquiv_inv]
  exact congrFun (LinearMap.GeneralLinearGroup.coe_ofLinearEquiv C.relRegularEquiv.symm) x

/-- A map from the regular quotient respects Laurent scalars through a substitution
as soon as it intertwines the monodromy with the substituted variable. -/
theorem map_smul_of_map_relRegularEquiv {V : Type*} [AddCommMonoid V] [Module R V]
    [Module R[T;T⁻¹] V] [IsScalarTower R R[T;T⁻¹] V]
    (φ : R[T;T⁻¹] →ₐ[R] R[T;T⁻¹]) (f : C.RelRegular →ₗ[R] V)
    (hf : ∀ x, f (C.relRegularEquiv x) = φ (T 1) • f x) (p : R[T;T⁻¹]) (x : C.RelRegular) :
    f (p • x) = φ p • f x := by
  let u := ((isUnit_T (R := R) 1).map φ).unit
  have hu : φ (T 1) = ↑u := ((isUnit_T 1).map φ).unit_spec.symm
  rw [map_smul_eq_laurentEval_smul u f (fun y => by rw [T_one_smul_relRegular, hf, hu]),
    ← laurentEval_unique u φ hu]

/-- The Laurent-linear map on regular quotients induced by a map of relations. -/
noncomputable def relRegularLaurentMap (f : M →ₗ[R] N) (h : C.RelMapsTo D f f) :
    C.RelRegular →ₗ[R[T;T⁻¹]] D.RelRegular where
  toAddHom := (C.relRegularMap D f h).toAddHom
  map_smul' := C.map_smul_of_map_relRegularEquiv (AlgHom.id R _)
    (C.relRegularMap D f h) (fun x => by simp [relRegularMap_relRegularEquiv])

@[simp]
theorem relRegularLaurentMap_apply (f : M →ₗ[R] N) (h : C.RelMapsTo D f f)
    (x : C.RelRegular) :
    C.relRegularLaurentMap D f h x = C.relRegularMap D f h x := (rfl)

/-- The Laurent action on morphisms preserves identities. -/
@[simp]
theorem relRegularLaurentMap_id :
    C.relRegularLaurentMap C LinearMap.id (RelMapsTo.id C) = LinearMap.id := by
  apply LinearMap.ext
  intro x
  simp

/-- The Laurent action on morphisms preserves composition. -/
theorem relRegularLaurentMap_comp {C : Submodule R (M × M)} {D : Submodule R (N × N)}
    {E : Submodule R (P × P)} {f : M →ₗ[R] N} {g : N →ₗ[R] P}
    (hg : D.RelMapsTo E g g) (hf : C.RelMapsTo D f f) :
    C.relRegularLaurentMap E (g.comp f) (hg.comp hf) =
      (D.relRegularLaurentMap E g hg).comp (C.relRegularLaurentMap D f hf) := by
  apply LinearMap.ext
  intro x
  simp only [relRegularLaurentMap_apply, LinearMap.comp_apply]
  rw [relRegularMap_comp hg hf, LinearMap.comp_apply]

/-- The regular quotient of a binary direct sum splits over the Laurent ring. -/
noncomputable def relProdRegularLaurentEquiv :
    (C.relProd D).RelRegular ≃ₗ[R[T;T⁻¹]] C.RelRegular × D.RelRegular where
  toAddEquiv := (C.relProdRegularEquiv D).toAddEquiv
  map_smul' := (C.relProd D).map_smul_of_map_relRegularEquiv (AlgHom.id R _)
    (C.relProdRegularEquiv D).toLinearMap (fun x => by
      apply Prod.ext <;> simp [relProdRegularEquiv_relRegularEquiv])

@[simp]
theorem relProdRegularLaurentEquiv_apply (x : (C.relProd D).RelRegular) :
    C.relProdRegularLaurentEquiv D x = C.relProdRegularEquiv D x := (rfl)

@[simp]
theorem relProdRegularLaurentEquiv_symm_apply (x : C.RelRegular × D.RelRegular) :
    (C.relProdRegularLaurentEquiv D).symm x = (C.relProdRegularEquiv D).symm x := (rfl)

/-- Reversing the relation twists scalars by Laurent inversion. -/
noncomputable def relInvRegularLaurentEquiv :
    C.relInv.RelRegular ≃ₛₗ[(invert (R := R)).toRingEquiv.toRingHom] C.RelRegular where
  toAddEquiv := C.relInvRegularEquiv.toAddEquiv
  map_smul' := C.relInv.map_smul_of_map_relRegularEquiv invert.toAlgHom
    C.relInvRegularEquiv.toLinearMap (fun x => by
      simp only [LinearEquiv.coe_toLinearMap, AlgEquiv.coe_toAlgHom, invert_T,
        T_neg_one_smul_relRegular]
      rw [← C.conj_relRegularEquiv_relInv_eq_symm]
      simp)

@[simp]
theorem relInvRegularLaurentEquiv_apply (x : C.relInv.RelRegular) :
    C.relInvRegularLaurentEquiv x = C.relInvRegularEquiv x := (rfl)

@[simp]
theorem relInvRegularLaurentEquiv_symm_apply (x : C.RelRegular) :
    C.relInvRegularLaurentEquiv.symm x = C.relInvRegularEquiv.symm x := (rfl)

variable (A : Submodule R (M × N)) (B : Submodule R (N × M))

/-- Moving the cut of a period is a Laurent-linear equivalence. -/
noncomputable def relRegularLaurentShift :
    (A.relComp B).RelRegular ≃ₗ[R[T;T⁻¹]] (B.relComp A).RelRegular where
  toAddEquiv := (A.relRegularShift B).toAddEquiv
  map_smul' := (A.relComp B).map_smul_of_map_relRegularEquiv (AlgHom.id R _)
    (A.relRegularShift B).toLinearMap (fun x => by simp [relRegularShift_relRegularEquiv])

@[simp]
theorem relRegularLaurentShift_apply (x : (A.relComp B).RelRegular) :
    A.relRegularLaurentShift B x = A.relRegularShift B x := (rfl)

@[simp]
theorem relRegularLaurentShift_symm_apply (x : (B.relComp A).RelRegular) :
    (A.relRegularLaurentShift B).symm x = (A.relRegularShift B).symm x := (rfl)

end Submodule
