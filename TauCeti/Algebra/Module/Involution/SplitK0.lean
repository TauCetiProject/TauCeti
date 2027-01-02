/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.CartanMap.Basic
public import TauCeti.Algebra.Module.Involution.FormDual
public import TauCeti.CategoryTheory.GrothendieckGroup.Split
import TauCeti.Algebra.Category.ModuleCat.FiniteProjective.StableEquivalent

/-!
# The duality involution on the split `K₀` of a ring

Let `J` be an invertible module with involution on `M` over a ring `R`, and write
`D P = Hom_R(P, M)` for the coefficient dual of a left module. The dual of a finitely generated
projective left module is again one, and `P ≃ DDP`. So duality induces an involution `[P] ↦ [DP]` of
the group `K₀(R)` of finitely generated projective left `R`-modules, here the split Grothendieck
group `TauCeti.SplitK0` of `TauCeti.finiteProjectiveModules R`.

The ring and the coefficient module live in the same universe, as they do in
`TauCeti.finiteProjectiveModules`.

## Main definitions

* `TauCeti.ModuleWithInvolution.IsInvertible.formDualObj`: the coefficient dual of a finitely
  generated projective module, as a finitely generated projective module.
* `TauCeti.ModuleWithInvolution.IsInvertible.splitK0Involution`: the involution `[P] ↦ [DP]`.

## References

* B. Calmès, E. Dotto, Y. Harpaz, F. Hebestreit, M. Land, K. Moi, D. Nardin, T. Nikolaus and
  W. Steimle, *Hermitian K-theory for stable ∞-categories III: Grothendieck–Witt groups of
  rings*, arXiv:2009.07225v4, Theorem 1.
-/

public section

noncomputable section

universe u

namespace TauCeti.ModuleWithInvolution.IsInvertible

open CategoryTheory

variable {R : Type u} [Ring R] {M : Type u} [AddCommGroup M] [Module R M]
  {J : ModuleWithInvolution R M} (hJ : J.IsInvertible)

/-- The coefficient dual `DP` of a finitely generated projective module `P`, as a finitely generated
projective module. -/
-- The body is exposed so that elements of the dual are functionals on `P`.
@[expose] def formDualObj (P : (finiteProjectiveModules R).FullSubcategory) :
    (finiteProjectiveModules R).FullSubcategory :=
  letI := hJ.finite
  letI := hJ.projective
  FiniteProjectiveModules.of R (J.FormDual P.obj)

/-- The underlying module of the dual object is the coefficient dual. -/
@[simp]
theorem formDualObj_obj (P : (finiteProjectiveModules R).FullSubcategory) :
    (hJ.formDualObj P).obj = .of R (J.FormDual P.obj) :=
  rfl

/-- The homomorphism `[P] ↦ [DP]` of `K₀(R)`. -/
private def splitK0Dual : SplitK0.{u} (finiteProjectiveModules R).FullSubcategory →+
    SplitK0.{u} (finiteProjectiveModules R).FullSubcategory :=
  -- By definition, the module underlying `hJ.formDualObj P` is `J.FormDual P.obj`.
  SplitK0.lift
    { obj P := .of (hJ.formDualObj P)
      map_iso _ _ e := SplitK0.of_eq_of_linearEquiv <| .ofBijective _ <|
        J.formDualMap_bijective_of_bijective
          ((finiteProjectiveModules R).ι.mapIso e).symm.toLinearEquiv.bijective
      map_biprod P Q := SplitK0.of_eq_add_of_linearEquiv_prod <|
        (LinearEquiv.ofBijective _ (J.formDualMap_bijective_of_bijective
          (FiniteProjectiveModules.biprodLinearEquiv P Q).symm.bijective)).trans
            (J.formDualProdEquiv P.obj Q.obj).symm }

/-- The defining formula of `splitK0Dual`. -/
private theorem splitK0Dual_of (P : (finiteProjectiveModules R).FullSubcategory) :
    hJ.splitK0Dual (.of P) = .of (hJ.formDualObj P) :=
  SplitK0.lift_of.{u} _ P

/-- **The duality involution** `[P] ↦ [DP]` on the group `K₀(R)` of finitely generated projective
left modules, for an invertible coefficient. -/
def splitK0Involution :
    ModuleWithInvolution ℤ (SplitK0.{u} (finiteProjectiveModules R).FullSubcategory) where
  toAddMonoidHom := hJ.splitK0Dual
  involutive' x := by
    suffices hJ.splitK0Dual.comp hJ.splitK0Dual = .id _ from DFunLike.congr_fun this x
    ext P
    rw [AddMonoidHom.comp_apply, splitK0Dual_of, splitK0Dual_of, AddMonoidHom.id_apply]
    -- By definition, the module underlying the double dual object is the double dual of `P.obj`.
    exact SplitK0.of_eq_of_linearEquiv (J.formDualEvalEquiv hJ.bijective_secondAction).symm
  smul_comm' r s x := by
    rw [map_zsmul, map_zsmul, map_zsmul, map_zsmul, smul_comm]

/-- The duality involution sends the class of `P` to the class of `DP`. -/
@[simp]
theorem splitK0Involution_of (P : (finiteProjectiveModules R).FullSubcategory) :
    hJ.splitK0Involution (.of P) = .of (hJ.formDualObj P) :=
  hJ.splitK0Dual_of P

end TauCeti.ModuleWithInvolution.IsInvertible
