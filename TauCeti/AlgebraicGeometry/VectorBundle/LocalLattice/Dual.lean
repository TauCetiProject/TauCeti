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
      { toFun := fun m ↦ (X.stalkSubringEquiv x).symm (p (i m))
        map_add' := by intros; simp only [map_add]
        map_smul' := by
          intro r m
          rw [map_smulₛₗ, map_smul, smul_eq_mul, map_mul, RingHom.id_apply, smul_eq_mul]
          simp }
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

end TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf
