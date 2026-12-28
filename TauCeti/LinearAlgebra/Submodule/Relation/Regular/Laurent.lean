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
import TauCeti.LinearAlgebra.LinearEquiv.Basic

/-!
# Laurent modules of linear relations

For a periodic word the regular quotient C♯/C♭ remembers the monodromy of one period.
We make the quotient itself a Laurent module by evaluating at `Submodule.relRegularEquiv`.
Thus the variable acts in the direction of the relation. Maps of relations, the binary
direct sum comparison and cyclic shifts are Laurent-linear. Moving the cut through both
pieces acts by the Laurent variable. Reversing the relation is semilinear for the
substitution T ↦ T⁻¹.

This gives the linear relation part of the periodic filtration functor in
W. Crawley-Boevey, *Classification of modules for infinite-dimensional string algebras*,
§§4, 6–7. We use `TauCeti.laurentEval` and `LinearMap.map_smul_of_map_T_one_smul`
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
  exact (congrFun (LinearMap.GeneralLinearGroup.coe_ofLinearEquiv C.relRegularEquiv⁻¹) x).trans
    (congrFun (LinearEquiv.coe_inv _) x)

/-- The Laurent-linear map on regular quotients induced by a map of relations. -/
noncomputable def relRegularLaurentMap (f : M →ₗ[R] N) (h : C.RelMapsTo D f f) :
    C.RelRegular →ₗ[R[T;T⁻¹]] D.RelRegular where
  toAddHom := (C.relRegularMap D f h).toAddHom
  map_smul' := (C.relRegularMap D f h).map_smul_of_map_T_one_smul
    (AlgHom.id R R[T;T⁻¹]) (fun x => by simp [relRegularMap_relRegularEquiv])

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

/-- The zero map induces the zero Laurent-linear map on regular quotients. -/
@[simp]
theorem relRegularLaurentMap_zero :
    C.relRegularLaurentMap D 0 (RelMapsTo.zero C D) = 0 := by
  apply LinearMap.ext
  intro x
  simp

/-- The Laurent action on morphisms preserves addition. -/
theorem relRegularLaurentMap_add {C : Submodule R (M × M)} {D : Submodule R (N × N)}
    {f g : M →ₗ[R] N} (hf : C.RelMapsTo D f f) (hg : C.RelMapsTo D g g) :
    C.relRegularLaurentMap D (f + g) (hf.add hg) =
      C.relRegularLaurentMap D f hf + C.relRegularLaurentMap D g hg := by
  apply LinearMap.ext
  intro x
  simpa only [relRegularLaurentMap_apply, LinearMap.add_apply] using
    DFunLike.congr_fun (relRegularMap_add hf hg) x

/-- The regular quotient of a binary direct sum splits over the Laurent ring. -/
noncomputable def relProdRegularLaurentEquiv :
    (C.relProd D).RelRegular ≃ₗ[R[T;T⁻¹]] C.RelRegular × D.RelRegular where
  toAddEquiv := (C.relProdRegularEquiv D).toAddEquiv
  map_smul' := (C.relProdRegularEquiv D).toLinearMap.map_smul_of_map_T_one_smul
    (AlgHom.id R R[T;T⁻¹]) (fun x => by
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
  map_smul' := C.relInvRegularEquiv.toLinearMap.map_smul_of_map_T_one_smul
    invert.toAlgHom (fun x => by
      simp only [T_one_smul_relRegular, LinearEquiv.coe_toLinearMap, AlgEquiv.coe_toAlgHom,
        invert_T, T_neg_one_smul_relRegular]
      rw [← C.conj_relRegularEquiv_relInv_eq_symm]
      simp)

@[simp]
theorem relInvRegularLaurentEquiv_apply (x : C.relInv.RelRegular) :
    C.relInvRegularLaurentEquiv x = C.relInvRegularEquiv x := (rfl)

@[simp]
theorem relInvRegularLaurentEquiv_symm_apply (x : C.RelRegular) :
    C.relInvRegularLaurentEquiv.symm x = C.relInvRegularEquiv.symm x := (rfl)

/-- The semilinear reversal of a relation commutes with the Laurent-linear quotient maps. -/
theorem relInvRegularLaurentEquiv_relRegularLaurentMap (f : M →ₗ[R] N)
    (h : C.RelMapsTo D f f) (x : C.relInv.RelRegular) :
    D.relInvRegularLaurentEquiv (C.relInv.relRegularLaurentMap D.relInv f h.relInv x) =
      C.relRegularLaurentMap D f h (C.relInvRegularLaurentEquiv x) := by
  simpa only [relInvRegularLaurentEquiv_apply, relRegularLaurentMap_apply] using
    relInvRegularEquiv_relRegularMap C D f h x

variable (A : Submodule R (M × N)) (B : Submodule R (N × M))

/-- Moving the cut of a period is a Laurent-linear equivalence. -/
noncomputable def relRegularLaurentShift :
    (A.relComp B).RelRegular ≃ₗ[R[T;T⁻¹]] (B.relComp A).RelRegular where
  toAddEquiv := (A.relRegularShift B).toAddEquiv
  map_smul' := (A.relRegularShift B).toLinearMap.map_smul_of_map_T_one_smul
    (AlgHom.id R R[T;T⁻¹]) (fun x => by simp [relRegularShift_relRegularEquiv])

@[simp]
theorem relRegularLaurentShift_apply (x : (A.relComp B).RelRegular) :
    A.relRegularLaurentShift B x = A.relRegularShift B x := (rfl)

@[simp]
theorem relRegularLaurentShift_symm_apply (x : (B.relComp A).RelRegular) :
    (A.relRegularLaurentShift B).symm x = (A.relRegularShift B).symm x := (rfl)

/-- Moving the cut through both pieces of the period multiplies by the Laurent variable. -/
theorem relRegularLaurentShift_relRegularLaurentShift (x : (A.relComp B).RelRegular) :
    B.relRegularLaurentShift A (A.relRegularLaurentShift B x) = (T 1 : R[T;T⁻¹]) • x := by
  simpa only [relRegularLaurentShift_apply, T_one_smul_relRegular] using
    A.relRegularShift_relRegularShift B x

/-- The Laurent-linear shift commutes with maps preserving the two pieces. -/
theorem relRegularLaurentShift_relRegularLaurentMap
    {M' N' : Type*} [AddCommGroup M'] [Module R M'] [AddCommGroup N'] [Module R N']
    {A' : Submodule R (M' × N')} {B' : Submodule R (N' × M')}
    {f : M →ₗ[R] M'} {g : N →ₗ[R] N'} (hA : A.RelMapsTo A' f g) (hB : B.RelMapsTo B' g f)
    (x : (A.relComp B).RelRegular) :
    A'.relRegularLaurentShift B' ((A.relComp B).relRegularLaurentMap (A'.relComp B') f
      (hA.relComp hB) x) =
      (B.relComp A).relRegularLaurentMap (B'.relComp A') g (hB.relComp hA)
        (A.relRegularLaurentShift B x) := by
  simpa only [relRegularLaurentShift_apply, relRegularLaurentMap_apply] using
    relRegularShift_relRegularMap A B hA hB x

variable {X : Type*} {Y : Type*}
  [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y]

/-- Transport the Laurent module of a regular quotient along equality of relations. -/
noncomputable def relRegularLaurentCongr
    {C D : Submodule R (X × X)} (h : C = D) :
    C.RelRegular ≃ₗ[R[T;T⁻¹]] D.RelRegular :=
  LinearEquiv.cast (R := R[T;T⁻¹]) (M := fun C : Submodule R (X × X) ↦ C.RelRegular) h

@[simp]
theorem relRegularLaurentCongr_apply {C D : Submodule R (X × X)} (h : C = D)
    (x : C.RelRegular) : relRegularLaurentCongr h x = relRegularCongr h x := by
  subst D
  rw [relRegularLaurentCongr, LinearEquiv.cast_refl, relRegularCongr_refl]
  rfl

/-- Transport along reflexivity is the identity on the Laurent module. -/
@[simp]
theorem relRegularLaurentCongr_refl (C : Submodule R (X × X)) :
    relRegularLaurentCongr (rfl : C = C) = LinearEquiv.refl R[T;T⁻¹] C.RelRegular :=
  LinearEquiv.cast_refl (R := R[T;T⁻¹]) (M := fun C : Submodule R (X × X) ↦ C.RelRegular) rfl

/-- Successive transports agree with transport along the composite equality. -/
@[simp]
theorem relRegularLaurentCongr_trans {C D E : Submodule R (X × X)} (h : C = D) (h' : D = E) :
    (relRegularLaurentCongr h).trans (relRegularLaurentCongr h') =
      relRegularLaurentCongr (h.trans h') :=
  LinearEquiv.cast_trans (R := R[T;T⁻¹]) (M := fun C : Submodule R (X × X) ↦ C.RelRegular) h h'

/-- Reversing the equality reverses transport of the Laurent module. -/
@[simp]
theorem relRegularLaurentCongr_symm {C D : Submodule R (X × X)} (h : C = D) :
    (relRegularLaurentCongr h).symm = relRegularLaurentCongr h.symm :=
  LinearEquiv.cast_symm (R := R[T;T⁻¹]) (M := fun C : Submodule R (X × X) ↦ C.RelRegular) h

/-- Transport commutes with the map on regular quotients. -/
theorem relRegularLaurentCongr_relRegularLaurentMap
    {C D : Submodule R (X × X)} {C' D' : Submodule R (Y × Y)}
    (e : C = D) (e' : C' = D') {f : X →ₗ[R] Y}
    (h : C.RelMapsTo C' f f) (x : C.RelRegular) :
    relRegularLaurentCongr e' (C.relRegularLaurentMap C' f h x) =
      D.relRegularLaurentMap D' f (by subst D D'; exact h) (relRegularLaurentCongr e x) := by
  subst D D'
  rfl

end Submodule
