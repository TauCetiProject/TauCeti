/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.Cofree.Fixed
public import TauCeti.Algebra.Coalgebra.Comodule.Hochschild.Resolution

/-!
# Invariants of the cobar resolution

The cofree-invariants identification sends a Hochschild cochain `x` to `x ⊗ 1`.
It identifies the Hochschild complex with the invariants of the cobar resolution.
-/

public section

open CategoryTheory
open scoped TensorProduct

namespace TauCeti.Comodule.Cohomology

universe u v w

/-! ### The invariants of the cobar resolution -/

section CobarResolution

variable (R : Type u) [CommRing R] (H : Type v) [Semiring H] [Bialgebra R H]

attribute [local instance] cofree

variable (M : Type (max v w)) [AddCommGroup M] [Module R M] [Comodule R H M]

/-- The invariants of the cobar resolution of `M` are the Hochschild complex of `M`: in degree
`n`, a Hochschild cochain `x` corresponds to the invariant `x ⊗ 1` of the cofree comodule on
the cochains (`TauCeti.Comodule.cofreeFixedEquiv`). -/
noncomputable def hochschildComplexIsoFixedCobarResolution :
    hochschildComplex.{u, v, max v w} R H M ≅
      ((ComoduleCat.fixedFunctor R H).mapHomologicalComplex _).obj
        (cobarResolution.{u, v, max v w} R H M) :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n ↦ ComoduleCat.fixedFunctorObjCofreeIso R H (hochschildCochains.{u, v, max v w} R H M n))
    (by
      rintro n _ rfl
      refine ModuleCat.hom_ext (LinearMap.ext fun (x : hochschildCochains.{u, v, max v w} R H M n) ↦
        Subtype.ext ?_)
      -- The cobar differential of `x ⊗ 1` is `d' x ⊗ 1 + (-1)ⁿ⁺¹ (x ⊗ 1 ⊗ 1)`, and the
      -- Hochschild differential of `x` is `d' x + (-1)ⁿ⁺¹ (x ⊗ 1)`.
      refine (ComoduleCat.coe_fixedFunctor_map_hom_apply R H _ _).trans ?_
      refine (congrArg _ (ComoduleCat.coe_fixedFunctorObjCofreeIso_hom_apply R H _ x)).trans
        (Eq.trans ?_ (ComoduleCat.coe_fixedFunctorObjCofreeIso_hom_apply R H _ _).symm)
      rw [cobarResolution_d_apply, hochschildComplex_d]
      -- Identify the Hochschild complex objects with their cochain modules.
      change cobarDifferential.{u, v, max v w} R H M (n + 1) (x ⊗ₜ[R] (1 : H)) =
        (hochschildDifferential.{u, v, max v w} R H M n x ⊗ₜ[R] (1 : H) :
          hochschildCochains.{u, v, max v w} R H M (n + 2))
      rw [cobarDifferential_succ_tmul_one, hochschildDifferential_apply_eq_cobarDifferential_add,
        TensorProduct.add_tmul, TensorProduct.smul_tmul'])

/-- The comparison in degree `n` is the cofree-invariants identification. -/
@[simp]
theorem hochschildComplexIsoFixedCobarResolution_hom_f (n : ℕ) :
    (hochschildComplexIsoFixedCobarResolution R H M).hom.f n =
      (ComoduleCat.fixedFunctorObjCofreeIso R H (hochschildCochains.{u, v, max v w} R H M n)).hom :=
  (rfl)

/-- The inverse comparison in degree `n` is the inverse cofree-invariants identification. -/
@[simp]
theorem hochschildComplexIsoFixedCobarResolution_inv_f (n : ℕ) :
    (hochschildComplexIsoFixedCobarResolution R H M).inv.f n =
      (ComoduleCat.fixedFunctorObjCofreeIso R H (hochschildCochains.{u, v, max v w} R H M n)).inv :=
  (rfl)

end CobarResolution

end TauCeti.Comodule.Cohomology
