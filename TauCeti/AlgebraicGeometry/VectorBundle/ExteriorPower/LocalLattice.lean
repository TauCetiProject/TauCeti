/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.Topology.Sheaves.Stalks.FiniteFamilies
public import TauCeti.LinearAlgebra.ExteriorPower.Basis
public import TauCeti.LinearAlgebra.Determinant.LatticeNorm
public import TauCeti.AlgebraicGeometry.VectorBundle.LocalLattice.Basic
public import TauCeti.AlgebraicGeometry.VectorBundle.ExteriorPower.Basic

/-!
# Local lattices of exterior powers

For a vector bundle on an integral scheme, its stalk at the generic point identifies
with its generic fiber. Under this identification the generic fiber of an exterior
power is the exterior power of the generic fiber.

The comparison carries a wedge of sections to the wedge of their generic values.
At any point the local lattice of the exterior power is spanned over the local ring
by wedges of vectors in the original local lattice. In top degree this describes the
lattice of the determinant line as the determinant norm of the original lattice.
-/

public noncomputable section

open CategoryTheory TopologicalSpace
open scoped AlgebraicGeometry
namespace TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf
open _root_.AlgebraicGeometry
universe u
variable {X : Scheme.{u}} [IsIntegral X] (E : FiniteLocallyFreeSheaf X)

/-- Taking the generic fiber commutes with exterior powers of vector bundles. -/
def exteriorPowerGenericFiberEquiv (n : ℕ) :
    ((genericFiber X).obj ((exteriorPower X n).obj E)).obj ≃ₗ[X.functionField]
      ⋀[X.functionField]^n ((genericFiber X).obj E).obj :=
  (((exteriorPower X n).obj E).genericStalkEquiv.symm.trans
    (E.exteriorPowerStalkEquiv (genericPoint X) n)).trans
      (E.genericStalkEquiv.exteriorPower n)

/-- A wedge of sections maps to the wedge of their values in the generic fiber. -/
@[simp] theorem exteriorPowerGenericFiberEquiv_sectionsToGenericFiber
    (n : ℕ) (U : X.Opens) [Nonempty U]
    (s : Fin n → Γ(E.obj, U)) :
    E.exteriorPowerGenericFiberEquiv n (((exteriorPower X n).obj E).sectionsToGenericFiber U
        (E.exteriorPowerMk n U s)) =
      _root_.exteriorPower.ιMulti X.functionField n (fun i ↦ E.sectionsToGenericFiber U (s i)) := by
  rw [← genericStalkEquiv_germ ((exteriorPower X n).obj E) U]
  simp only [exteriorPowerGenericFiberEquiv, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply,
    E.exteriorPowerStalkEquiv_germ_mk _ n U (Scheme.genericPoint_mem U) s,
    LinearEquiv.exteriorPower_apply_ιMulti,
    Function.comp_def]
  simp only [genericStalkEquiv_germ]

/-- The inverse comparison sends the wedge of generic values to the generic value
of the wedge of the sections. -/
@[simp] theorem exteriorPowerGenericFiberEquiv_symm_sectionsToGenericFiber
    (n : ℕ) (U : X.Opens) [Nonempty U] (s : Fin n → Γ(E.obj, U)) :
    (E.exteriorPowerGenericFiberEquiv n).symm
        (_root_.exteriorPower.ιMulti X.functionField n (fun i ↦ E.sectionsToGenericFiber U (s i))) =
      ((exteriorPower X n).obj E).sectionsToGenericFiber U (E.exteriorPowerMk n U s) := by
  rw [LinearEquiv.symm_apply_eq, exteriorPowerGenericFiberEquiv_sectionsToGenericFiber]

/-- Express naturality at the generic point over the function field. The stalk of the
structure sheaf there is definitionally the function field. -/
private theorem exteriorPower_generic_stalk_naturality {E F : FiniteLocallyFreeSheaf X}
    (f : E ⟶ F) (n : ℕ) :
    ((F.exteriorPowerStalkEquiv (genericPoint X) n).toLinearMap :
      _ →ₗ[X.functionField] _) ∘ₗ
        PresheafOfModules.stalkMapCommRing (S := X.presheaf) (genericPoint X)
          ((exteriorPower X n).map f).hom.val =
      _root_.exteriorPower.map (R := X.functionField) n
        (PresheafOfModules.stalkMapCommRing (S := X.presheaf) (genericPoint X) f.hom.val) ∘ₗ
          (E.exteriorPowerStalkEquiv (genericPoint X) n).toLinearMap :=
  exteriorPowerStalkEquiv_naturality f (genericPoint X) n

/-- The generic fiber comparison commutes with the exterior power of a bundle map. -/
theorem exteriorPowerGenericFiberEquiv_naturality {E F : FiniteLocallyFreeSheaf X}
    (f : E ⟶ F) (n : ℕ) :
    (F.exteriorPowerGenericFiberEquiv n).toLinearMap ∘ₗ
        ((genericFiber X).map ((exteriorPower X n).map f)).hom.hom =
      _root_.exteriorPower.map n ((genericFiber X).map f).hom.hom ∘ₗ
        (E.exteriorPowerGenericFiberEquiv n).toLinearMap := by
  apply (LinearMap.cancel_right ((exteriorPower X n).obj E).genericStalkEquiv.surjective).mp
  simp only [exteriorPowerGenericFiberEquiv, LinearEquiv.coe_trans,
    LinearEquiv.exteriorPower_toLinearMap, LinearMap.comp_assoc, genericStalkEquiv_naturality,
    LinearEquiv.symm_comp, LinearMap.comp_id]
  conv_rhs =>
    rw [← LinearMap.comp_assoc, ← _root_.exteriorPower.map_comp, genericStalkEquiv_naturality]
    -- The stalk map uses the structure sheaf stalk as scalars. Matching map_comp
    -- over X.functionField also unfolds X.Modules to SheafOfModules.
    erw [_root_.exteriorPower.map_comp, LinearMap.comp_assoc]
  -- The inverse comparison acts over X.functionField, while the stalk map acts
  -- over the generic stalk. Reassociating requires unfolding this identification.
  erw [← LinearMap.comp_assoc _ _ ((exteriorPower X n).obj F).genericStalkEquiv.symm.toLinearMap,
    LinearEquiv.symm_comp, LinearMap.id_comp]
  exact congrArg (fun g ↦ _root_.exteriorPower.map n F.genericStalkEquiv.toLinearMap ∘ₗ g)
    (exteriorPower_generic_stalk_naturality f n)

/-- The exterior power comparison is compatible with every stalk embedding. -/
@[simp] theorem exteriorPowerGenericFiberEquiv_stalkToGenericFiber (n : ℕ) (x : X)
    (v : Fin n → E.obj.presheaf.stalk x) :
    E.exteriorPowerGenericFiberEquiv n (((exteriorPower X n).obj E).stalkToGenericFiber x
      ((E.exteriorPowerStalkEquiv x n).symm
        (_root_.exteriorPower.ιMulti (X.presheaf.stalk x) n v))) =
      _root_.exteriorPower.ιMulti X.functionField n (fun i ↦ E.stalkToGenericFiber x (v i)) := by
  obtain ⟨U, _, hx, s, hs⟩ := E.obj.presheaf.exists_le_germ_eq_family v
    (show x ∈ (⊤ : X.Opens) from trivial)
  have : Nonempty U := ⟨⟨x, hx⟩⟩
  rw [← funext hs]
  have he := E.exteriorPowerStalkEquiv_symm_ιMulti_germ x n U hx s
  rw [he, stalkToGenericFiber_germ, exteriorPowerGenericFiberEquiv_sectionsToGenericFiber]
  congr 1
  funext i
  exact (E.stalkToGenericFiber_germ x U hx (s i)).symm

/-- The inverse comparison sends a wedge of stalk vectors into the generic fiber
through the stalk of the exterior power. -/
@[simp] theorem exteriorPowerGenericFiberEquiv_symm_stalkToGenericFiber (n : ℕ) (x : X)
    (v : Fin n → E.obj.presheaf.stalk x) :
    (E.exteriorPowerGenericFiberEquiv n).symm
        (_root_.exteriorPower.ιMulti X.functionField n (fun i ↦ E.stalkToGenericFiber x (v i))) =
      ((exteriorPower X n).obj E).stalkToGenericFiber x
        ((E.exteriorPowerStalkEquiv x n).symm
          (_root_.exteriorPower.ιMulti (X.presheaf.stalk x) n v)) := by
  rw [LinearEquiv.symm_apply_eq, exteriorPowerGenericFiberEquiv_stalkToGenericFiber]

/-- The local lattice of an exterior power is spanned by wedges of local vectors. -/
theorem map_localLattice_exteriorPower_eq_span (n : ℕ) (x : X) :
    (((exteriorPower X n).obj E).localLattice x).map
        ((E.exteriorPowerGenericFiberEquiv n).toLinearMap.restrictScalars (X.stalkSubring x)) =
      Submodule.span (X.stalkSubring x) (_root_.exteriorPower.ιMulti X.functionField n ''
        {v : Fin n → ((genericFiber X).obj E).obj | ∀ i, v i ∈ E.localLattice x}) := by
  let e : ⋀[X.presheaf.stalk x]^n (E.obj.presheaf.stalk x) ≃ₗ[X.presheaf.stalk x]
      ((exteriorPower X n).obj E).obj.presheaf.stalk x :=
    (E.exteriorPowerStalkEquiv x n).symm
  have ht := LinearMap.range_eq_top.mpr e.surjective
  rw [localLattice_def, LinearMap.range_eq_map, ← ht, LinearMap.range_eq_map,
    ← _root_.exteriorPower.ιMulti_span]
  simp only [Submodule.map_span, ← Set.range_comp]
  congr 1
  let f := fun _ : Fin n ↦ ⇑(E.stalkToGenericFiber x)
  have he :
      ⇑((E.exteriorPowerGenericFiberEquiv n).toLinearMap.restrictScalars (X.stalkSubring x)) ∘
        ⇑(((exteriorPower X n).obj E).stalkToGenericFiber x) ∘
          ⇑e.toLinearMap ∘ ⇑(_root_.exteriorPower.ιMulti (X.presheaf.stalk x) n) =
      _root_.exteriorPower.ιMulti X.functionField n ∘ Pi.map f := by
    funext v
    simp only [Function.comp_apply, LinearMap.restrictScalars_apply, LinearEquiv.coe_toLinearMap,
      e, exteriorPowerGenericFiberEquiv_stalkToGenericFiber]
    unfold f Pi.map
    congr 1
  rw [he, Set.range_comp, Set.range_piMap]
  congr 1
  ext v
  simp only [Set.mem_pi, Set.mem_univ, forall_const, Set.mem_ofPred_eq, f, localLattice_def,
    LinearMap.mem_range, Set.mem_range]

/-- In the scalar coordinates given by a generic basis, the local lattice of the top
exterior power is the determinant norm of the original local lattice. -/
theorem map_localLattice_exteriorPowerTop_eq_detNorm {n : ℕ} (x : X)
    (b : Module.Basis (Fin n) X.functionField ((genericFiber X).obj E).obj) :
    (((exteriorPower X n).obj E).localLattice x).map
      (((E.exteriorPowerGenericFiberEquiv n).trans b.exteriorPowerTopEquiv).toLinearMap
        |>.restrictScalars (X.stalkSubring x)) = (E.localLattice x).detNorm b := by
  rw [LinearEquiv.coe_trans, LinearMap.restrictScalars_comp, Submodule.map_comp,
    E.map_localLattice_exteriorPower_eq_span, Submodule.map_span, Set.image_image,
    Submodule.detNorm_def]
  have h : (fun v ↦ b.exteriorPowerTopEquiv.toLinearMap.restrictScalars (X.stalkSubring x)
      (_root_.exteriorPower.ιMulti X.functionField n v)) = ⇑b.det := by
    funext v
    rw [LinearMap.restrictScalars_apply, LinearEquiv.coe_toLinearMap,
      b.exteriorPowerTopEquiv_apply_ιMulti]
  rw [h]
  congr 2
  ext
  simp [Set.mem_pi]

end TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf
