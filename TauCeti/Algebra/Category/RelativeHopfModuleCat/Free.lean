/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.RelativeHopfModuleCat.Monoidal
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.Monoidal
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.Preadditive
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.Symmetric
import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.HopfModule.FreeTensor
import TauCeti.LinearAlgebra.TensorProduct.Tower

/-!
# Free relative Hopf modules on finite comodules

Let `A` be a commutative comodule algebra over a commutative bialgebra `H`. Each finitely generated
`H`-comodule `V` gives the relative Hopf module `A ⊗[R] V` with the diagonal coaction. This file
shows that `V ↦ A ⊗[R] V` is a linear symmetric monoidal functor to the category of relative Hopf
modules.

For the affine monoid scheme `G = Spec H` that acts on `X = Spec A`, this functor sends a
representation of `G` to the equivariant bundle on `X` that it defines.

## Main definitions

* `TauCeti.RelativeHopfModuleCat.free`: the functor `V ↦ A ⊗[R] V`.
* `TauCeti.RelativeHopfModuleCat.freeMonoidal`: the functor is monoidal.
* `TauCeti.RelativeHopfModuleCat.freeBraided`: the functor is braided.
-/

public section

open CategoryTheory MonoidalCategory
open scoped TensorProduct
open TensorProduct.AlgebraTensorModule

universe u v

namespace TauCeti.RelativeHopfModuleCat

-- The diagonal coactions are not global instances; see `TauCeti.Comodule.tensor`.
attribute [local instance] Comodule.tensor IsRelativeHopfModule.tensor

section Functor

variable {R : Type u} {H : Type v} (A : Type u) [CommRing R] [Semiring H] [Bialgebra R H]
  [Ring A] [Algebra R A] [ComoduleAlgebra R H A]

/-- The functor that sends a finitely generated comodule `V` to the relative Hopf module `A ⊗[R] V`
with the diagonal coaction. -/
-- Exposed: the structure maps in this file need that `(free A).obj V` unfolds to `A ⊗[R] V`.
@[expose]
noncomputable def free : FGComoduleCat.{u, v, u} R H ⥤ RelativeHopfModuleCat.{u} R H A where
  obj V := of R H A (A ⊗[R] V)
  map f := ofHom (f.hom.toLinearMap.baseChange A) fun x ↦ by
    exact (LinearMap.congr_fun
      (Comodule.Hom.tensorMap (Comodule.Hom.id R H A) f.hom).map_coact x).symm
  map_id V := hom_ext (LinearMap.baseChange_id ..)
  map_comp f g := hom_ext (LinearMap.baseChange_comp ..)

/-- The linear map under `(free A).map f` is the base change of `f`. -/
@[simp]
theorem free_map_hom {V W : FGComoduleCat.{u, v, u} R H} (f : V ⟶ W) :
    ((free A).map f).hom = f.hom.toLinearMap.baseChange A :=
  (rfl)

/-- The functor `free A` is additive. -/
instance : (free.{u, v} (R := R) (H := H) A).Additive where
  map_add {_ _} f g := hom_ext (LinearMap.baseChange_add f.hom.toLinearMap g.hom.toLinearMap)

/-- The functor `free A` is `R`-linear. -/
instance : (free.{u, v} (R := R) (H := H) A).Linear R where
  map_smul {_ _} f c := hom_ext (LinearMap.baseChange_smul c f.hom.toLinearMap)

end Functor

section Monoidal

attribute [local instance] IsRelativeHopfModule.baseTensor
  IsRelativeHopfModule.isRelativeHopfModule_baseTensor

variable {R : Type u} {H : Type v} (A : Type u) [CommRing R] [CommSemiring H] [Bialgebra R H]
  [CommRing A] [Algebra R A] [ComoduleAlgebra R H A]

/-- The isomorphism `A ≅ A ⊗[R] R` for the trivial comodule `R`. -/
noncomputable def freeUnitIso : 𝟙_ (RelativeHopfModuleCat.{u} R H A) ≅ (free A).obj (𝟙_ _) :=
  letI : Comodule R H R := .trivial
  isoMk (R := R) (H := H) (M := A) (N := A ⊗[R] R)
    (TensorProduct.AlgebraTensorModule.rid R A A).symm fun a ↦ by
      have h := LinearMap.congr_fun (IsRelativeHopfModule.freeUnit R H A).map_coact a
      rw [IsRelativeHopfModule.freeUnit_toLinearMap] at h
      exact h.symm

/-- The isomorphism `(A ⊗[R] V) ⊗[A] (A ⊗[R] W) ≅ A ⊗[R] (V ⊗[R] W)`. -/
noncomputable def freeTensorIso (V W : FGComoduleCat.{u, v, u} R H) :
    (free A).obj V ⊗ (free A).obj W ≅ (free A).obj (V ⊗ W) :=
  isoMk (R := R) (H := H) (M := (free A).obj V ⊗[A] (free A).obj W)
    (N := A ⊗[R] (V ⊗ W : FGComoduleCat.{u, v, u} R H))
    (distribBaseChange R A V W).symm fun z ↦ by
      have h := LinearMap.congr_fun (IsRelativeHopfModule.freeTensor R H A V W).map_coact z
      rw [IsRelativeHopfModule.freeTensor_toLinearMap] at h
      exact h.symm

/-- The linear map under `freeUnitIso` is `a ↦ a ⊗ 1`. -/
@[simp]
theorem freeUnitIso_hom_hom : (freeUnitIso (R := R) (H := H) A).hom.hom =
    (TensorProduct.AlgebraTensorModule.rid R A A).symm.toLinearMap :=
  letI : Comodule R H R := .trivial
  isoMk_hom_hom (R := R) (H := H) (M := A) (N := A ⊗[R] R) _ _

/-- The linear map under `freeTensorIso` is the inverse of `distribBaseChange`. -/
@[simp]
theorem freeTensorIso_hom_hom (V W : FGComoduleCat.{u, v, u} R H) :
    (freeTensorIso A V W).hom.hom = (distribBaseChange R A V W).symm.toLinearMap :=
  isoMk_hom_hom (R := R) (H := H) (M := (free A).obj V ⊗[A] (free A).obj W)
    (N := A ⊗[R] (V ⊗ W : FGComoduleCat.{u, v, u} R H)) _ _

/-- The functor `V ↦ A ⊗[R] V` is monoidal. -/
noncomputable instance freeMonoidal : (free.{u, v} (R := R) (H := H) A).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := freeUnitIso A
      μIso := freeTensorIso A
      μIso_hom_natural_left {V V'} f W := by
        refine hom_ext ?_
        have h := distribBaseChange_symm_comp_map_baseChange (A := A) (M := V) (N := W)
          (P := V') (Q := W) f.hom.toLinearMap LinearMap.id
        rw [LinearMap.baseChange_id] at h
        rw [hom_comp, hom_comp, whiskerRight_hom, freeTensorIso_hom_hom, freeTensorIso_hom_hom]
        exact h
      μIso_hom_natural_right {W W'} V f := by
        refine hom_ext ?_
        have h := distribBaseChange_symm_comp_map_baseChange (A := A) (M := V) (N := W)
          (P := V) (Q := W') LinearMap.id f.hom.toLinearMap
        rw [LinearMap.baseChange_id] at h
        rw [hom_comp, hom_comp, whiskerLeft_hom, freeTensorIso_hom_hom, freeTensorIso_hom_hom]
        exact h
      associativity V W U := by
        refine hom_ext ?_
        simp only [hom_comp, whiskerRight_hom, whiskerLeft_hom, associator_hom_hom, free_map_hom,
          FGComoduleCat.associator_hom_toLinearMap, freeTensorIso_hom_hom]
        exact TensorProduct.ext_threefold fun x y z ↦
          baseChange_assoc_distribBaseChange_symm_tmul (R := R) (A := A) (M := V) (N := W) (P := U)
            x y z
      left_unitality V := by
        refine hom_ext ?_
        simp only [hom_comp, whiskerRight_hom, leftUnitor_hom_hom, free_map_hom,
          FGComoduleCat.leftUnitor_hom_toLinearMap, freeUnitIso_hom_hom, freeTensorIso_hom_hom]
        exact TensorProduct.ext <| LinearMap.ext_ring <| LinearMap.ext fun x ↦
          (one_smul A x).trans
            (baseChange_lid_distribBaseChange_symm_one_tmul (R := R) (A := A) (M := V) x).symm
      right_unitality V := by
        refine hom_ext ?_
        simp only [hom_comp, whiskerLeft_hom, rightUnitor_hom_hom, free_map_hom,
          FGComoduleCat.rightUnitor_hom_toLinearMap, freeUnitIso_hom_hom, freeTensorIso_hom_hom]
        exact TensorProduct.ext <| LinearMap.ext fun x ↦ LinearMap.ext_ring <|
          (one_smul A x).trans
            (baseChange_rid_distribBaseChange_symm_tmul_one (R := R) (A := A) (M := V) x).symm }

/-- The unit comparison of `free A` is `a ↦ a ⊗ 1`. -/
@[simp]
theorem free_ε_hom : (Functor.LaxMonoidal.ε (free.{u, v} (R := R) (H := H) A)).hom =
    (TensorProduct.AlgebraTensorModule.rid R A A).symm.toLinearMap :=
  freeUnitIso_hom_hom A

/-- The tensor comparison of `free A` is the inverse of `distribBaseChange`. -/
@[simp]
theorem free_μ_hom (V W : FGComoduleCat.{u, v, u} R H) :
    (Functor.LaxMonoidal.μ (free A) V W).hom = (distribBaseChange R A V W).symm.toLinearMap :=
  freeTensorIso_hom_hom A V W

/-- The functor `V ↦ A ⊗[R] V` is braided. -/
noncomputable instance freeBraided : (free.{u, v} (R := R) (H := H) A).Braided where
  braided V W := by
    have h : (β_ V W).hom.hom.toLinearMap = (TensorProduct.comm R V W).toLinearMap :=
      TensorProduct.ext' FGComoduleCat.braiding_hom_apply
    refine hom_ext ?_
    rw [hom_comp, hom_comp, braiding_hom_hom, free_μ_hom, free_μ_hom, free_map_hom, h]
    exact TensorProduct.ext' fun x y ↦
      baseChange_comm_distribBaseChange_symm_tmul (R := R) (A := A) (M := V) (N := W) x y

end Monoidal

end TauCeti.RelativeHopfModuleCat
