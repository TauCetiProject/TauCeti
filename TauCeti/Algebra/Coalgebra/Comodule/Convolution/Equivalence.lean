/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import TauCeti.Algebra.Coalgebra.Comodule.Convolution.Finite
public import TauCeti.Algebra.Coalgebra.Comodule.Convolution.Module
public import TauCeti.Algebra.Coalgebra.Comodule.Preadditive
import TauCeti.LinearAlgebra.TensorProduct.Basis

/-!
# Comodules over a finite coalgebra as modules over its convolution dual

For a finite projective coalgebra `C` over a commutative ring `R`, right `C`-comodules
are equivalent to left modules over `WithConv (Module.Dual R C)`. The forward functor
contracts the coaction against a functional. Its inverse reconstructs the coaction,
which in a finite basis `b` is `m ↦ ∑ i, b.coord i • m ⊗ b i`, with the coordinate
functionals understood in the convolution dual. Neither the comodule nor the dual module
needs to be finite.

The equivalence preserves the underlying `R`-module up to the identity on elements.
In particular it applies to the homogeneous matrix-coordinate coalgebras, whose
convolution duals are the Schur algebras.

The reconstruction and comparison of morphisms reuse `Comodule.ofConvolutionAction`
and `Comodule.Hom.toConvolutionLinearMap`. The categorical packaging follows the
existing dual-algebra comparison in
`TauCeti.Algebra.Coalgebra.Comodule.Convolution.DualCoalgebra`.

## References

* M. Sweedler, *Hopf Algebras*, Chapter 2.
* J. A. Green, *Polynomial Representations of GLₙ*, §2.
-/

public noncomputable section

open CategoryTheory
open scoped TensorProduct

namespace TauCeti.ComoduleCat

universe u v w

variable (R : Type u) [CommRing R] (C : Type v) [AddCommMonoid C] [Module R C]
  [Coalgebra R C]

/-- A right comodule as a left module over the convolution dual. -/
-- Consumers compute the carrier of these functors when stating the evaluation formulas.
@[expose] def toConvolutionModuleCat :
    ComoduleCat.{u, v, w} R C ⥤ ModuleCat.{w} (WithConv (Module.Dual R C)) where
  obj M :=
    letI := Module.addCommMonoidToAddCommGroup R (M := M)
    letI := Comodule.convolutionModule (R := R) (C := C) (M := M)
    ModuleCat.of _ M
  map {M N} f :=
    letI := Comodule.convolutionModule (R := R) (C := C) (M := M)
    letI := Comodule.convolutionModule (R := R) (C := C) (M := N)
    ModuleCat.ofHom f.toConvolutionLinearMap
  map_id M := by
    let := Comodule.convolutionModule (R := R) (C := C) (M := M)
    apply ModuleCat.hom_ext
    ext m
    simp only [ModuleCat.hom_ofHom, ModuleCat.hom_id, LinearMap.id_apply,
      Comodule.Hom.toConvolutionLinearMap_apply]
    exact ComoduleCat.id_apply R C M m
  map_comp {M N P} f g := by
    let := Comodule.convolutionModule (R := R) (C := C) (M := M)
    let := Comodule.convolutionModule (R := R) (C := C) (M := N)
    let := Comodule.convolutionModule (R := R) (C := C) (M := P)
    apply ModuleCat.hom_ext
    ext m
    simp only [ModuleCat.hom_ofHom, ModuleCat.hom_comp, LinearMap.comp_apply,
      Comodule.Hom.toConvolutionLinearMap_apply]
    exact ComoduleCat.comp_apply R C f g m

/-- The convolution-dual module acts by contracting the original coaction. -/
@[simp]
theorem toConvolutionModuleCat_obj_smul (M : ComoduleCat.{u, v, w} R C)
    (φ : WithConv (Module.Dual R C)) (m : (toConvolutionModuleCat R C).obj M) :
    φ • m = LinearMap.tensorComponent φ.ofConv (Comodule.coact (R := R) (C := C) (M := M) m) :=
  Comodule.convolutionModule_smul (M := M) φ m

/-- The convolution functor keeps the values of morphisms. -/
@[simp]
theorem toConvolutionModuleCat_map_apply {M N : ComoduleCat.{u, v, w} R C}
    (f : M ⟶ N) (m : M) :
    ((toConvolutionModuleCat R C).map f).hom m = f m :=
  Comodule.Hom.toConvolutionLinearMap_apply f m

variable [Module.Finite R C] [Module.Projective R C]

/-- Reconstruct a right coaction from a module over the convolution dual, restricting the
module's scalars to `R`. -/
@[expose] def ofConvolutionModuleCat :
    ModuleCat.{w} (WithConv (Module.Dual R C)) ⥤ ComoduleCat.{u, v, w} R C where
  obj M :=
    let N := (ModuleCat.restrictScalars (algebraMap R (WithConv (Module.Dual R C)))).obj M
    letI : IsScalarTower R (WithConv (Module.Dual R C)) N :=
      .of_algebraMap_smul fun _ _ => rfl
    letI := Comodule.ofConvolutionAction (R := R) (C := C)
      (Algebra.lsmul (A := WithConv (Module.Dual R C)) R R N)
    of R C N
  map {M N} f :=
    let M' := (ModuleCat.restrictScalars (algebraMap R (WithConv (Module.Dual R C)))).obj M
    let N' := (ModuleCat.restrictScalars (algebraMap R (WithConv (Module.Dual R C)))).obj N
    letI : IsScalarTower R (WithConv (Module.Dual R C)) M' :=
      .of_algebraMap_smul fun _ _ => rfl
    letI : IsScalarTower R (WithConv (Module.Dual R C)) N' :=
      .of_algebraMap_smul fun _ _ => rfl
    letI := Comodule.ofConvolutionAction (R := R) (C := C)
      (Algebra.lsmul (A := WithConv (Module.Dual R C)) R R M')
    letI := Comodule.ofConvolutionAction (R := R) (C := C)
      (Algebra.lsmul (A := WithConv (Module.Dual R C)) R R N')
    ofHom (M := M') (N := N') R C
      { toLinearMap := ((ModuleCat.restrictScalars
          (algebraMap R (WithConv (Module.Dual R C)))).map f).hom
        map_coact := by
          ext m
          apply TensorProduct.tensor_eq_of_forall_tensorComponent_eq
          intro φ
          simp only [LinearMap.comp_apply, LinearMap.tensorComponent_map,
            LinearMap.comp_id, Comodule.tensorComponent_ofConvolutionAction]
          exact f.hom.map_smul (WithConv.toConv φ) m }

-- The `show M` annotations select the original dual-module action. In the tensor formula,
-- the first factor instead carries the reconstructed ground-ring module structure.

/-- Ground-ring scalars on the reconstructed comodule act through the convolution algebra. -/
theorem ofConvolutionModuleCat_obj_smul (M : ModuleCat.{w} (WithConv (Module.Dual R C)))
    (r : R) (m : (ofConvolutionModuleCat R C).obj M) :
    r • m = algebraMap R (WithConv (Module.Dual R C)) r • (show M from m) := (rfl)

/-- Contraction of the reconstructed coaction is the original module action. -/
@[simp]
theorem tensorComponent_coact_ofConvolutionModuleCat_obj
    (M : ModuleCat.{w} (WithConv (Module.Dual R C))) (φ : Module.Dual R C)
    (m : (ofConvolutionModuleCat R C).obj M) :
    LinearMap.tensorComponent φ (Comodule.coact (R := R) (C := C) m) =
      WithConv.toConv φ • (show M from m) :=
  Comodule.tensorComponent_ofConvolutionAction _ φ m

/-- In a finite basis, reconstruction tensors each dual-basis action with its basis vector. -/
theorem ofConvolutionModuleCat_obj_coact_eq_sum {ι : Type*} [Fintype ι]
    (M : ModuleCat.{w} (WithConv (Module.Dual R C))) (b : Module.Basis ι R C)
    (m : (ofConvolutionModuleCat R C).obj M) :
    Comodule.coact (R := R) (C := C) m =
      ∑ i, (show (ofConvolutionModuleCat R C).obj M from
        WithConv.toConv (b.coord i) • (show M from m)) ⊗ₜ[R] b i :=
  Comodule.coact_ofConvolutionAction_eq_sum b b.coord b.sum_dual_apply_smul_coord _ m

/-- Reconstruction keeps the values of morphisms. -/
@[simp]
theorem ofConvolutionModuleCat_map_apply
    {M N : ModuleCat.{w} (WithConv (Module.Dual R C))} (f : M ⟶ N)
    (m : (ofConvolutionModuleCat R C).obj M) :
    dsimp% (ofConvolutionModuleCat R C).map f m = f m := (rfl)

private def convolutionUnitLinearEquiv (M : ComoduleCat.{u, v, w} R C) :
    M ≃ₗ[R] (ofConvolutionModuleCat R C).obj ((toConvolutionModuleCat R C).obj M) where
  toFun m := m
  invFun m := m
  map_add' _ _ := rfl
  map_smul' r m := by
    let := Comodule.convolutionModule (R := R) (C := C) (M := M)
    exact (algebraMap_smul (WithConv (Module.Dual R C)) r m).symm
  left_inv _ := rfl
  right_inv _ := rfl

/-- The canonical comodule isomorphism to the reconstruction of its dual module.
Its underlying function is the identity. -/
def convolutionUnitIso (M : ComoduleCat.{u, v, w} R C) :
    M ≅ (ofConvolutionModuleCat R C).obj ((toConvolutionModuleCat R C).obj M) :=
  isoOfLinearEquiv R C (convolutionUnitLinearEquiv R C M) (by
    ext m
    apply TensorProduct.tensor_eq_of_forall_tensorComponent_eq
    intro φ
    simp only [LinearMap.comp_apply, LinearMap.tensorComponent_map, LinearMap.comp_id,
      tensorComponent_coact_ofConvolutionModuleCat_obj]
    exact (Comodule.convolutionModule_smul (WithConv.toConv φ) m).symm)

private def convolutionCounitLinearEquiv (M : ModuleCat.{w} (WithConv (Module.Dual R C))) :
    (toConvolutionModuleCat R C).obj ((ofConvolutionModuleCat R C).obj M) ≃ₗ[
      WithConv (Module.Dual R C)] M where
  toFun m := m
  invFun m := m
  map_add' _ _ := rfl
  map_smul' φ m :=
    (toConvolutionModuleCat_obj_smul R C _ φ m).trans
      ((tensorComponent_coact_ofConvolutionModuleCat_obj R C M φ.ofConv m).trans
        (congrArg (fun ψ : WithConv (Module.Dual R C) => ψ • (show M from m))
          (WithConv.toConv_ofConv φ)))
  left_inv _ := rfl
  right_inv _ := rfl

/-- The canonical module isomorphism from the dual module of its reconstructed comodule.
Its underlying function is the identity. -/
def convolutionCounitIso (M : ModuleCat.{w} (WithConv (Module.Dual R C))) :
    (toConvolutionModuleCat R C).obj ((ofConvolutionModuleCat R C).obj M) ≅ M :=
  (convolutionCounitLinearEquiv R C M).toModuleIso

/-- The unit comparison is the identity on elements. -/
@[simp]
theorem convolutionUnitIso_hom_apply (M : ComoduleCat.{u, v, w} R C) (m : M) :
    dsimp% (convolutionUnitIso R C M).hom m = m :=
  isoOfLinearEquiv_hom_apply R C _ _ m

/-- The inverse unit comparison is the identity on elements. -/
@[simp]
theorem convolutionUnitIso_inv_apply (M : ComoduleCat.{u, v, w} R C)
    (m : (ofConvolutionModuleCat R C).obj ((toConvolutionModuleCat R C).obj M)) :
    dsimp% (convolutionUnitIso R C M).inv m = m :=
  isoOfLinearEquiv_inv_apply R C _ _ m

/-- The counit comparison is the identity on elements. -/
@[simp]
theorem convolutionCounitIso_hom_apply (M : ModuleCat.{w} (WithConv (Module.Dual R C)))
    (m : (toConvolutionModuleCat R C).obj ((ofConvolutionModuleCat R C).obj M)) :
    (convolutionCounitIso R C M).hom.hom m = m := (rfl)

/-- The inverse counit comparison is the identity on elements. -/
@[simp]
theorem convolutionCounitIso_inv_apply (M : ModuleCat.{w} (WithConv (Module.Dual R C)))
    (m : M) : (convolutionCounitIso R C M).inv.hom m = m := (rfl)

/-- Right comodules over a finite projective coalgebra are equivalent to arbitrary left
modules over its convolution dual. The unit and counit are the identity on elements. -/
@[expose] def convolutionModuleEquivalence :
    ComoduleCat.{u, v, w} R C ≌ ModuleCat.{w} (WithConv (Module.Dual R C)) where
  functor := toConvolutionModuleCat R C
  inverse := ofConvolutionModuleCat R C
  unitIso := NatIso.ofComponents (convolutionUnitIso R C) fun f => by
    ext m
    simp only [Functor.id_map, Functor.comp_map, ComoduleCat.comp_apply]
    exact (convolutionUnitIso_hom_apply R C _ (f m)).trans
      ((ofConvolutionModuleCat_map_apply R C _ _).trans
        (toConvolutionModuleCat_map_apply R C f _)).symm
  counitIso := NatIso.ofComponents (convolutionCounitIso R C) fun f => by
    ext m
    simp only [Functor.comp_map, Functor.id_map, ModuleCat.hom_comp, LinearMap.comp_apply]
    exact (convolutionCounitIso_hom_apply R C _ _).trans
      ((toConvolutionModuleCat_map_apply R C _ _).trans
        (ofConvolutionModuleCat_map_apply R C f _))
  functor_unitIso_comp M := by
    ext m
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, NatIso.ofComponents_hom_app,
      ModuleCat.hom_id, LinearMap.id_apply]
    exact (convolutionCounitIso_hom_apply R C _ _).trans
      ((toConvolutionModuleCat_map_apply R C _ _).trans
        (convolutionUnitIso_hom_apply R C M m))

/-- The equivalence sends a comodule to its convolution-dual module. -/
@[simp]
theorem convolutionModuleEquivalence_functor :
    (convolutionModuleEquivalence.{u, v, w} R C).functor = toConvolutionModuleCat R C := (rfl)

/-- The inverse equivalence reconstructs the right coaction. -/
@[simp]
theorem convolutionModuleEquivalence_inverse :
    (convolutionModuleEquivalence.{u, v, w} R C).inverse = ofConvolutionModuleCat R C := (rfl)

/-- The unit of the equivalence is the identity on elements. -/
@[simp]
theorem convolutionModuleEquivalence_unitIso_hom_app_apply (M : ComoduleCat.{u, v, w} R C)
    (m : M) :
    dsimp% ((convolutionModuleEquivalence R C).unitIso.hom.app M) m = m := (rfl)

/-- The inverse unit of the equivalence is the identity on elements. -/
@[simp]
theorem convolutionModuleEquivalence_unitIso_inv_app_apply (M : ComoduleCat.{u, v, w} R C)
    (m : (ofConvolutionModuleCat R C).obj ((toConvolutionModuleCat R C).obj M)) :
    dsimp% ((convolutionModuleEquivalence R C).unitIso.inv.app M) m = m := (rfl)

/-- The counit of the equivalence is the identity on elements. -/
@[simp]
theorem convolutionModuleEquivalence_counitIso_hom_app_apply
    (M : ModuleCat.{w} (WithConv (Module.Dual R C)))
    (m : (toConvolutionModuleCat R C).obj ((ofConvolutionModuleCat R C).obj M)) :
    dsimp% ((convolutionModuleEquivalence R C).counitIso.hom.app M).hom m = m := (rfl)

/-- The inverse counit of the equivalence is the identity on elements. -/
@[simp]
theorem convolutionModuleEquivalence_counitIso_inv_app_apply
    (M : ModuleCat.{w} (WithConv (Module.Dual R C))) (m : M) :
    dsimp% ((convolutionModuleEquivalence R C).counitIso.inv.app M).hom m = m := (rfl)

/-- The reconstructed comodule has the original dual module's restriction of scalars as its
underlying `R`-module. The comparison is the identity on elements. -/
def ofConvolutionModuleCatCompForget₂Iso :
    ofConvolutionModuleCat R C ⋙ forget₂ (ComoduleCat.{u, v, w} R C) (ModuleCat.{w} R) ≅
      ModuleCat.restrictScalars.{w} (algebraMap R (WithConv (Module.Dual R C))) :=
  NatIso.ofComponents (fun _ =>
    { hom := ModuleCat.homEquiv.symm LinearMap.id
      inv := ModuleCat.homEquiv.symm LinearMap.id }) fun f => by ext m; rfl

/-- Forgetting the reconstructed coaction keeps each element unchanged. -/
@[simp]
theorem ofConvolutionModuleCatCompForget₂Iso_hom_app_apply
    (M : ModuleCat.{w} (WithConv (Module.Dual R C)))
    (m : (ofConvolutionModuleCat R C ⋙
      forget₂ (ComoduleCat.{u, v, w} R C) (ModuleCat.{w} R)).obj M) :
    dsimp% ((ofConvolutionModuleCatCompForget₂Iso R C).hom.app M).hom m = m := (rfl)

/-- The inverse comparison with restriction of scalars keeps each element unchanged. -/
@[simp]
theorem ofConvolutionModuleCatCompForget₂Iso_inv_app_apply
    (M : ModuleCat.{w} (WithConv (Module.Dual R C)))
    (m : (ModuleCat.restrictScalars.{w} (algebraMap R (WithConv (Module.Dual R C)))).obj M) :
    dsimp% ((ofConvolutionModuleCatCompForget₂Iso R C).inv.app M).hom m = m := (rfl)

end TauCeti.ComoduleCat
