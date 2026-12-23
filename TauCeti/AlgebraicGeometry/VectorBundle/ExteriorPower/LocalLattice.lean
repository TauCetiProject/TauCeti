/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.Topology.Sheaves.Stalks.FiniteFamilies
public import TauCeti.LinearAlgebra.ExteriorPower.Basis
public import TauCeti.LinearAlgebra.Determinant.LatticeNorm
public import TauCeti.AlgebraicGeometry.VectorBundle.LocalLattice
public import TauCeti.AlgebraicGeometry.VectorBundle.ExteriorPower.Basic
import TauCeti.AlgebraicGeometry.Scheme.GenericPoint.Basic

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

private def genericStalkLinear :
    E.obj.presheaf.stalk (genericPoint X) →ₗ[X.functionField] ((genericFiber X).obj E).obj where
  toFun := E.stalkToGenericFiber (genericPoint X)
  map_add' := map_add _
  map_smul' a v := by
    change E.stalkToGenericFiber (genericPoint X) ((a : X.presheaf.stalk (genericPoint X)) • v) = _
    rw [map_smulₛₗ]
    change ((X.stalkSubringEquiv (genericPoint X) a : X.stalkSubring _) : X.functionField) •
      E.stalkToGenericFiber (genericPoint X) v = _
    obtain ⟨U, hU, s, hs⟩ := X.presheaf.exists_germ_eq (x := genericPoint X) a
    have : Nonempty U := ⟨⟨_, hU⟩⟩
    rw [← hs, Scheme.coe_stalkSubringEquiv_germ]
    rfl

/-- The generic stalk as a vector space over the function field identifies with
the generic fiber defined by pullback. -/
def genericStalkEquiv :
    E.obj.presheaf.stalk (genericPoint X) ≃ₗ[X.functionField] ((genericFiber X).obj E).obj :=
  LinearEquiv.ofBijective (genericStalkLinear E) ⟨E.stalkToGenericFiber_injective _, by
    intro v
    exact (E.mem_localLattice_iff _ _).mp (by
      rw [E.localLattice_eq_top_of_coheight_eq_zero (Order.coheight_eq_zero.mpr
        TauCeti.AlgebraicGeometry.Scheme.isMax_genericPoint)]
      exact Submodule.mem_top)⟩

/-- The comparison at the generic point with the function field as scalar ring. -/
private def genericStalkExteriorPowerEquiv (n : ℕ) :
    ((exteriorPower X n).obj E).obj.presheaf.stalk (genericPoint X) ≃ₗ[X.functionField]
      ⋀[X.functionField]^n (E.obj.presheaf.stalk (genericPoint X)) :=
  E.exteriorPowerStalkEquiv (genericPoint X) n

/-- Taking the generic fiber commutes with exterior powers of vector bundles. -/
def genericFiberExteriorPowerEquiv (n : ℕ) :
    ((genericFiber X).obj ((exteriorPower X n).obj E)).obj ≃ₗ[X.functionField]
      ⋀[X.functionField]^n ((genericFiber X).obj E).obj :=
  (((exteriorPower X n).obj E).genericStalkEquiv.symm.trans
    (E.genericStalkExteriorPowerEquiv n)).trans
      (E.genericStalkEquiv.exteriorPower n)

@[simp] theorem genericStalkEquiv_germ (U : X.Opens) [Nonempty U] (h : genericPoint X ∈ U)
    (s : Γ(E.obj, U)) :
    E.genericStalkEquiv (E.obj.presheaf.germ U _ h s) = E.sectionsToGenericFiber U s :=
  E.stalkToGenericFiber_germ _ U h s

/-- A wedge of sections maps to the wedge of their values in the generic fiber. -/
@[simp] theorem genericFiberExteriorPowerEquiv_mk (n : ℕ) (U : X.Opens) [Nonempty U]
    (s : Fin n → Γ(E.obj, U)) :
    E.genericFiberExteriorPowerEquiv n (((exteriorPower X n).obj E).sectionsToGenericFiber U
        (E.exteriorPowerMk n U s)) =
      _root_.exteriorPower.ιMulti X.functionField n (fun i ↦ E.sectionsToGenericFiber U (s i)) := by
  have h : genericPoint X ∈ U := Scheme.genericPoint_mem U
  -- The ring of the generic stalk is definitionally the function field.
  erw [← genericStalkEquiv_germ ((exteriorPower X n).obj E) U h, genericFiberExteriorPowerEquiv,
    LinearEquiv.trans_apply, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
  have he := E.exteriorPowerStalkEquiv_symm_ιMulti_germ (genericPoint X) n U h s
  unfold genericStalkExteriorPowerEquiv
  erw [← he, LinearEquiv.apply_symm_apply, LinearEquiv.exteriorPower_apply_ιMulti]
  congr 1
  funext i
  exact E.genericStalkEquiv_germ U h (s i)
/-- The exterior power comparison is compatible with every stalk embedding. -/
theorem genericFiberExteriorPowerEquiv_stalkToGenericFiber (n : ℕ) (x : X)
    (v : Fin n → E.obj.presheaf.stalk x) :
    E.genericFiberExteriorPowerEquiv n (((exteriorPower X n).obj E).stalkToGenericFiber x
      ((E.exteriorPowerStalkEquiv x n).symm
        (_root_.exteriorPower.ιMulti (X.presheaf.stalk x) n v))) =
      _root_.exteriorPower.ιMulti X.functionField n (fun i ↦ E.stalkToGenericFiber x (v i)) := by
  obtain ⟨U, _, hx, s, hs⟩ := E.obj.presheaf.exists_le_germ_eq_family v
    (show x ∈ (⊤ : X.Opens) from trivial)
  have : Nonempty U := ⟨⟨x, hx⟩⟩
  rw [← funext hs]
  have he := E.exteriorPowerStalkEquiv_symm_ιMulti_germ x n U hx s
  rw [he, stalkToGenericFiber_germ, genericFiberExteriorPowerEquiv_mk]
  congr 1
  funext i
  exact (E.stalkToGenericFiber_germ x U hx (s i)).symm

/-- The local lattice of an exterior power is spanned by wedges of local vectors. -/
theorem map_localLattice_exteriorPower (n : ℕ) (x : X) :
    (((exteriorPower X n).obj E).localLattice x).map
        ((E.genericFiberExteriorPowerEquiv n).toLinearMap.restrictScalars (X.stalkSubring x)) =
      Submodule.span (X.stalkSubring x) (_root_.exteriorPower.ιMulti X.functionField n ''
        {v : Fin n → ((genericFiber X).obj E).obj | ∀ i, v i ∈ E.localLattice x}) := by
  let e : ⋀[X.presheaf.stalk x]^n (E.obj.presheaf.stalk x) ≃ₗ[X.presheaf.stalk x]
      ((exteriorPower X n).obj E).obj.presheaf.stalk x :=
    (E.exteriorPowerStalkEquiv x n).symm
  have ht := LinearMap.range_eq_top.mpr e.surjective
  rw [localLattice_def, LinearMap.range_eq_map, ← ht, LinearMap.range_eq_map,
    ← _root_.exteriorPower.ιMulti_span, Submodule.map_span, Submodule.map_span,
    Submodule.map_span]
  congr 1
  ext z
  constructor
  · rintro ⟨_, ⟨_, ⟨_, ⟨v, rfl⟩, rfl⟩, rfl⟩, rfl⟩
    exact ⟨_, fun i ↦ (E.mem_localLattice_iff x _).mpr ⟨v i, rfl⟩,
      (E.genericFiberExteriorPowerEquiv_stalkToGenericFiber n x v).symm⟩
  · rintro ⟨v, hv, rfl⟩
    choose w hw using fun i ↦ (E.mem_localLattice_iff x _).mp (hv i)
    refine ⟨_, ⟨_, ⟨_, ⟨w, rfl⟩, rfl⟩, rfl⟩, ?_⟩
    rw [← funext hw]
    exact E.genericFiberExteriorPowerEquiv_stalkToGenericFiber n x w

/-- In the scalar coordinates given by a generic basis, the local lattice of the top
exterior power is the determinant norm of the original local lattice. -/
theorem map_localLattice_exteriorPowerTop {n : ℕ} (x : X)
    (b : Module.Basis (Fin n) X.functionField ((genericFiber X).obj E).obj) :
    (((exteriorPower X n).obj E).localLattice x).map
      (((E.genericFiberExteriorPowerEquiv n).trans b.exteriorPowerTopEquiv).toLinearMap
        |>.restrictScalars (X.stalkSubring x)) = (E.localLattice x).detNorm b := by
  let R := X.stalkSubring x
  let e := (E.genericFiberExteriorPowerEquiv n).toLinearMap.restrictScalars R
  let d := b.exteriorPowerTopEquiv.toLinearMap.restrictScalars R
  change Submodule.map (d.comp e) _ = _
  unfold e
  rw [Submodule.map_comp, E.map_localLattice_exteriorPower, Submodule.map_span,
    Set.image_image, Submodule.detNorm_def]
  have h : (fun v ↦ d (_root_.exteriorPower.ιMulti X.functionField n v)) = ⇑b.det :=
    funext b.exteriorPowerTopEquiv_apply_ιMulti
  rw [h]
  congr 2
  ext
  simp [Set.mem_pi]

end TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf
