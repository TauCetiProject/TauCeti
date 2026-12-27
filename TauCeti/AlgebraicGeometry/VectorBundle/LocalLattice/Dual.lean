/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.InternalHom.FinitePresentation
public import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Bidual
public import TauCeti.AlgebraicGeometry.VectorBundle.LocalLattice.Basic
public import TauCeti.LinearAlgebra.Dual.Lattice

/-!
# Local lattices of dual bundles

For a finite locally free sheaf on an integral scheme, the generic fiber of its dual
identifies with the linear dual of the generic fiber. Under this identification
`map_localLattice_dual` takes the lattice of the dual at a point to the integral dual:
the functionals whose values on the original lattice belong to the local ring.

For a generic isomorphism `g`, the target lattice pulled back along the inverse transpose
is the integral dual of the target lattice pulled back along `g`
(`map_modifiedLattice_contragredientGenericIso`).

The comparison rules run before simplification expands the generic maps and lattice membership.
-/

public noncomputable section

open CategoryTheory MonoidalCategory Opposite TopologicalSpace
open scoped AlgebraicGeometry
namespace TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf
open _root_.AlgebraicGeometry
universe u
variable {X : Scheme.{u}} [IsIntegral X] (E : FiniteLocallyFreeSheaf X)

/-- Dualization commutes with the generic fiber via the stalk at the generic point. -/
def dualGenericFiberEquiv :
    ((genericFiber X).obj (dual E)).obj ≃ₗ[X.functionField]
      Module.Dual X.functionField ((genericFiber X).obj E).obj :=
  (dual E).genericStalkEquiv.symm.trans
    ((Scheme.Modules.dualStalkLinearEquiv E.obj (genericPoint X)).trans
      E.genericStalkEquiv.symm.dualMap)

/-- Evaluation on generic values of sections is the generic value of their evaluation. -/
@[simp↓] theorem dualGenericFiberEquiv_sectionsToGenericFiber (U : X.Opens) [Nonempty U]
    (s : Γ((dual E).obj, U)) (m : Γ(E.obj, U)) :
    E.dualGenericFiberEquiv ((dual E).sectionsToGenericFiber U s)
        (E.sectionsToGenericFiber U m) =
      X.germToFunctionField U
        (((E.obj.ihomObjEquiv (𝟙_ X.Modules) U s).val.app (op (Over.mk (𝟙 U)))) m) := by
  rw [← genericStalkEquiv_germ, ← genericStalkEquiv_germ, dualGenericFiberEquiv,
    LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply, LinearEquiv.trans_apply,
    LinearEquiv.dualMap_apply, LinearEquiv.symm_apply_apply]
  exact Scheme.Modules.dualStalkLinearEquiv_germ_apply E.obj _ U (Scheme.genericPoint_mem U) s m

/-- The generic value of the stalk pairing is the pairing of the generic values. -/
@[simp↓] theorem dualGenericFiberEquiv_stalkToGenericFiber (x : X)
    (s : (dual E).obj.presheaf.stalk x) (m : E.obj.presheaf.stalk x) :
    E.dualGenericFiberEquiv ((dual E).stalkToGenericFiber x s)
        (E.stalkToGenericFiber x m) =
      (X.stalkSubringEquiv x (Scheme.Modules.dualStalkLinearEquiv E.obj x s m) :
        X.functionField) := by
  obtain ⟨U, hx, s, rfl⟩ := (dual E).obj.presheaf.exists_germ_eq s
  obtain ⟨V, hy, m, rfl⟩ := E.obj.presheaf.exists_germ_eq m
  let W : X.Opens := U ⊓ V
  have h : x ∈ W := ⟨hx, hy⟩
  have : Nonempty W := ⟨⟨x, h⟩⟩
  rw [← (dual E).obj.presheaf.germ_res_apply (homOfLE inf_le_left) x h s,
    ← E.obj.presheaf.germ_res_apply (homOfLE inf_le_right) x h m,
    stalkToGenericFiber_germ, stalkToGenericFiber_germ,
    dualGenericFiberEquiv_sectionsToGenericFiber]
  -- The underlying sheaf of the dual unfolds to the internal Hom into the unit.
  erw [Scheme.Modules.dualStalkLinearEquiv_germ_apply, X.coe_stalkSubringEquiv_germ]

attribute [local instance] RingHomInvPair.of_ringEquiv in
/-- The local lattice of the dual bundle maps onto the integral dual of the local lattice. -/
theorem map_localLattice_dual (x : X) :
    ((dual E).localLattice x).map
        (E.dualGenericFiberEquiv.toLinearMap.restrictScalars (X.stalkSubring x)) =
      (E.localLattice x).dualLattice X.functionField := by
  ext φ
  rw [Submodule.mem_map, Submodule.mem_dualLattice]
  constructor
  · rintro ⟨_, hs, rfl⟩ v hv
    obtain ⟨s, rfl⟩ := ((dual E).mem_localLattice_iff x _).mp hs
    obtain ⟨m, rfl⟩ := (E.mem_localLattice_iff x _).mp hv
    exact Submodule.mem_one.mpr
      ⟨X.stalkSubringEquiv x (Scheme.Modules.dualStalkLinearEquiv E.obj x s m),
        (E.dualGenericFiberEquiv_stalkToGenericFiber x s m).symm⟩
  · intro h
    -- Restrict the integral functional to the stalk and transport its values to the local ring.
    let p := (E.localLattice x).dualLatticePairing X.functionField
      ⟨φ, (Submodule.mem_dualLattice _ _).mpr h⟩
    let i : E.obj.presheaf.stalk x →ₛₗ[
        (X.stalkSubringEquiv x : X.presheaf.stalk x →+* X.stalkSubring x)]
        E.localLattice x := (E.stalkToGenericFiber x).codRestrict _ fun m ↦
          (E.mem_localLattice_iff x _).mpr ⟨m, rfl⟩
    let l : Module.Dual (X.presheaf.stalk x) (E.obj.presheaf.stalk x) :=
      ((X.stalkSubringEquiv x).symm : X.stalkSubring x →+*
        X.presheaf.stalk x).toSemilinearMap ∘ₛₗ (p ∘ₛₗ i)
    obtain ⟨s, hs⟩ := (Scheme.Modules.dualStalkLinearEquiv E.obj x).surjective l
    refine ⟨_, ((dual E).mem_localLattice_iff x _).mpr ⟨s, rfl⟩, ?_⟩
    apply LinearMap.ext_on_range (E.span_range_stalkToGenericFiber_eq_top x)
    intro m
    refine (E.dualGenericFiberEquiv_stalkToGenericFiber x s m).trans ?_
    rw [hs]
    -- Unfold the transported functional to cancel the scalar equivalence.
    change (X.stalkSubringEquiv x ((X.stalkSubringEquiv x).symm
      (p (i m))) : X.functionField) = _
    rw [RingEquiv.apply_symm_apply]
    exact Submodule.algebraMap_dualLatticePairing (K := X.functionField) (E.localLattice x)
      ⟨φ, (Submodule.mem_dualLattice _ _).mpr h⟩ (i m)

/-- A functional on the generic fiber comes from a germ of the dual bundle at `x` precisely
when it is integral on the lattice at `x`. -/
@[simp↓] theorem dualGenericFiberEquiv_symm_mem_localLattice_iff (x : X)
    (φ : Module.Dual X.functionField ((genericFiber X).obj E).obj) :
    E.dualGenericFiberEquiv.symm φ ∈ (dual E).localLattice x ↔
      φ ∈ (E.localLattice x).dualLattice X.functionField := by
  rw [← map_localLattice_dual, Submodule.mem_map]
  simp only [LinearMap.restrictScalars_apply, LinearEquiv.coe_toLinearMap,
    ← LinearEquiv.eq_symm_apply, exists_eq_right]

/-- The generic fiber of the dual morphism acts by precomposition with the generic map. -/
@[simp↓] theorem dualGenericFiberEquiv_naturality {E F : FiniteLocallyFreeSheaf X} (f : E ⟶ F)
    (s : ((genericFiber X).obj (dual F)).obj) :
    E.dualGenericFiberEquiv (((genericFiber X).map (dualFunctor.map f.op)).hom s) =
      ((genericFiber X).map f).hom.hom.dualMap (F.dualGenericFiberEquiv s) := by
  let d : dual F ⟶ dual E := dualFunctor.map f.op
  obtain ⟨s, rfl⟩ := (dual F).genericStalkEquiv.surjective s
  apply LinearMap.ext
  intro m
  obtain ⟨m, rfl⟩ := E.genericStalkEquiv.surjective m
  rw [LinearMap.dualMap_apply, genericStalkEquiv_apply, genericStalkEquiv_apply]
  -- Present the dual morphism between the explicit dual bundles for stalk naturality.
  change E.dualGenericFiberEquiv (((genericFiber X).map d).hom
    ((dual F).stalkToGenericFiber (genericPoint X) s)) _ = _
  rw [← stalkToGenericFiber_naturality d,
    ← stalkToGenericFiber_naturality f, dualGenericFiberEquiv_stalkToGenericFiber,
    dualGenericFiberEquiv_stalkToGenericFiber]
  exact congrArg (fun r ↦ (X.stalkSubringEquiv (genericPoint X) r : X.functionField))
    (Scheme.Modules.dualStalkLinearEquiv_stalkₗ_pre_apply f.hom _ s m)


/-- Dualization commutes with the generic fiber as an isomorphism of finite projective
modules over the function field. -/
def dualGenericFiberIso :
    (genericFiber X).obj (dual E) ≅
      FiniteProjectiveModules.dual X.functionField ((genericFiber X).obj E) :=
  ObjectProperty.isoMk _ E.dualGenericFiberEquiv.toModuleIso

@[simp↓] theorem dualGenericFiberIso_hom_apply (v : ((genericFiber X).obj (dual E)).obj) :
    E.dualGenericFiberIso.hom.hom v = E.dualGenericFiberEquiv v :=
  (rfl)

@[simp↓] theorem dualGenericFiberIso_inv_apply
    (φ : (FiniteProjectiveModules.dual X.functionField ((genericFiber X).obj E)).obj) :
    E.dualGenericFiberIso.inv.hom φ = E.dualGenericFiberEquiv.symm φ :=
  (rfl)

section Contragredient

variable {E F H : FiniteLocallyFreeSheaf X}
    (g : (genericFiber X).obj E ≅ (genericFiber X).obj F)

/-- The inverse transpose of a rational bundle isomorphism, in the same direction as
the original map. In particular this is the dual gauge acting on the dual bundles. -/
def contragredientGenericIso :
    (genericFiber X).obj (dual E) ≅ (genericFiber X).obj (dual F) :=
  E.dualGenericFiberIso ≪≫
    (FiniteProjectiveModules.dualFunctor X.functionField).mapIso g.symm.op ≪≫
    F.dualGenericFiberIso.symm

@[simp↓] theorem dualGenericFiberEquiv_contragredientGenericIso_hom
    (v : ((genericFiber X).obj (dual E)).obj) :
    F.dualGenericFiberEquiv ((contragredientGenericIso g).hom.hom v) =
      g.inv.hom.hom.dualMap (E.dualGenericFiberEquiv v) := by
  have hm : (contragredientGenericIso g).hom = E.dualGenericFiberIso.hom ≫
      FiniteProjectiveModules.dualMap X.functionField g.inv ≫ F.dualGenericFiberIso.inv := by
    rw [contragredientGenericIso, Iso.trans_hom]
    -- The intermediate dual is presented as dualFunctor.obj in the composite.
    erw [Iso.trans_hom]
    rw [Iso.symm_hom, Functor.mapIso_hom, Iso.op_hom, Iso.symm_hom,
      FiniteProjectiveModules.dualFunctor_map, Quiver.Hom.unop_op]
    -- The endpoints of dualMap are duals of the unop of an opposite object.
    rfl
  simp only [hm, ObjectProperty.FullSubcategory.comp_hom, ModuleCat.comp_apply]
  rw [dualGenericFiberIso_inv_apply, dualGenericFiberIso_hom_apply,
    FiniteProjectiveModules.dualMap_hom]
  exact F.dualGenericFiberEquiv.apply_symm_apply (g.inv.hom.hom.dualMap (E.dualGenericFiberEquiv v))

@[simp] theorem contragredientGenericIso_refl (E : FiniteLocallyFreeSheaf X) :
    contragredientGenericIso (Iso.refl ((genericFiber X).obj E)) = Iso.refl _ := by
  simp [contragredientGenericIso]

@[simp] theorem contragredientGenericIso_symm :
    contragredientGenericIso g.symm = (contragredientGenericIso g).symm := by
  simp only [contragredientGenericIso, FiniteProjectiveModules.dualFunctor_obj,
    Iso.symm_symm_eq, Iso.op_symm, Functor.mapIso_symm, Iso.trans_symm, Iso.trans_assoc]
  -- The mapIso endpoints are dualFunctor.obj, while the comparison uses dual directly.
  erw [Iso.symm_symm_eq]

@[simp↓] theorem dualGenericFiberEquiv_contragredientGenericIso_inv
    (v : ((genericFiber X).obj (dual F)).obj) :
    E.dualGenericFiberEquiv ((contragredientGenericIso g).inv.hom v) =
      g.hom.hom.hom.dualMap (F.dualGenericFiberEquiv v) := by
  simpa only [contragredientGenericIso_symm, Iso.symm_hom, Iso.symm_inv] using
    dualGenericFiberEquiv_contragredientGenericIso_hom g.symm v

@[simp] theorem contragredientGenericIso_trans
    (h : (genericFiber X).obj F ≅ (genericFiber X).obj H) :
    contragredientGenericIso (g ≪≫ h) =
      contragredientGenericIso g ≪≫ contragredientGenericIso h := by
  simp [contragredientGenericIso, Iso.trans_assoc]

@[simp] theorem contragredientGenericIso_mapIso (e : E ≅ F) :
    contragredientGenericIso ((genericFiber X).mapIso e) =
      (genericFiber X).mapIso (dualIsoOfIso e.symm) := by
  apply Iso.ext
  apply ObjectProperty.hom_ext
  ext v
  apply F.dualGenericFiberEquiv.injective
  rw [dualGenericFiberEquiv_contragredientGenericIso_hom, Functor.mapIso_hom,
    dualIsoOfIso_hom, Iso.symm_hom, Functor.mapIso_inv]
  exact (dualGenericFiberEquiv_naturality e.inv v).symm

/-- Under inverse transpose the modified lattice becomes the integral dual of the
modified lattice of the original map. -/
theorem map_modifiedLattice_contragredientGenericIso (x : X) :
    (modifiedLattice (contragredientGenericIso g) x).map
        (E.dualGenericFiberEquiv.toLinearMap.restrictScalars (X.stalkSubring x)) =
      (modifiedLattice g x).dualLattice X.functionField := by
  ext φ
  rw [Submodule.mem_map, modifiedLattice_def g, Submodule.dualLattice_map, Submodule.mem_comap]
  simp only [LinearMap.restrictScalars_apply, LinearEquiv.coe_toLinearMap,
    ← LinearEquiv.eq_symm_apply, exists_eq_right, mem_modifiedLattice_iff]
  rw [← F.dualGenericFiberEquiv_symm_mem_localLattice_iff]
  suffices (contragredientGenericIso g).hom.hom (E.dualGenericFiberEquiv.symm φ) =
      F.dualGenericFiberEquiv.symm (g.inv.hom.hom.dualMap φ) by rw [this]
  apply F.dualGenericFiberEquiv.injective
  simp only [dualGenericFiberEquiv_contragredientGenericIso_hom, LinearEquiv.apply_symm_apply]

end Contragredient

end TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf
