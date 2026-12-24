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

/-- The comparison at the generic point with the function field as scalar ring. -/
private def exteriorPowerGenericStalkEquiv (n : ℕ) :
    ((exteriorPower X n).obj E).obj.presheaf.stalk (genericPoint X) ≃ₗ[X.functionField]
      ⋀[X.functionField]^n (E.obj.presheaf.stalk (genericPoint X)) :=
  E.exteriorPowerStalkEquiv (genericPoint X) n

private theorem exteriorPowerGenericStalkEquiv_germ_mk (n : ℕ) (U : X.Opens)
    [Nonempty U] (s : Fin n → Γ(E.obj, U)) :
    E.exteriorPowerGenericStalkEquiv n
      (((exteriorPower X n).obj E).obj.presheaf.germ U _ (Scheme.genericPoint_mem U)
        (E.exteriorPowerMk n U s)) =
      _root_.exteriorPower.ιMulti X.functionField n
        (fun i ↦ E.obj.presheaf.germ U _ (Scheme.genericPoint_mem U) (s i)) :=
  E.exteriorPowerStalkEquiv_germ_mk _ n U (Scheme.genericPoint_mem U) s

/-- Taking the generic fiber commutes with exterior powers of vector bundles. -/
def exteriorPowerGenericFiberEquiv (n : ℕ) :
    ((genericFiber X).obj ((exteriorPower X n).obj E)).obj ≃ₗ[X.functionField]
      ⋀[X.functionField]^n ((genericFiber X).obj E).obj :=
  (((exteriorPower X n).obj E).genericStalkEquiv.symm.trans
    (E.exteriorPowerGenericStalkEquiv n)).trans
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
    exteriorPowerGenericStalkEquiv_germ_mk, LinearEquiv.exteriorPower_apply_ιMulti,
    Function.comp_def]
  simp only [genericStalkEquiv_germ]

/-- The generic fiber comparison commutes with the exterior power of a bundle map. -/
theorem exteriorPowerGenericFiberEquiv_naturality {E F : FiniteLocallyFreeSheaf X}
    (f : E ⟶ F) (n : ℕ) :
    (F.exteriorPowerGenericFiberEquiv n).toLinearMap ∘ₗ
        ((genericFiber X).map ((exteriorPower X n).map f)).hom.hom =
      _root_.exteriorPower.map n ((genericFiber X).map f).hom.hom ∘ₗ
        (E.exteriorPowerGenericFiberEquiv n).toLinearMap := by
  let e := E.exteriorPowerGenericFiberEquiv n
  apply LinearMap.ext_on_range (show Submodule.span X.functionField (Set.range
    (e.symm ∘ _root_.exteriorPower.ιMulti X.functionField n)) = ⊤ by
      rw [Set.range_comp, ← LinearEquiv.coe_toLinearMap, ← Submodule.map_span,
        _root_.exteriorPower.ιMulti_span, Submodule.map_top, LinearEquiv.range])
  intro v
  obtain ⟨U, _, hx, s, hs⟩ := E.obj.presheaf.exists_le_germ_eq_family
    (fun i ↦ E.genericStalkEquiv.symm (v i))
    (show genericPoint X ∈ (⊤ : X.Opens) from trivial)
  have : Nonempty U := ⟨⟨_, hx⟩⟩
  have hv : v = fun i ↦ E.sectionsToGenericFiber U (s i) := by
    funext i
    rw [← genericStalkEquiv_germ, hs, LinearEquiv.apply_symm_apply]
  rw [hv, Function.comp_apply, ← exteriorPowerGenericFiberEquiv_sectionsToGenericFiber,
    show e = E.exteriorPowerGenericFiberEquiv n from rfl, LinearEquiv.symm_apply_apply]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    ← sectionsToGenericFiber_naturality, exteriorPower_map_app_exteriorPowerMk,
    exteriorPowerGenericFiberEquiv_sectionsToGenericFiber, _root_.exteriorPower.map_apply_ιMulti,
    Function.comp_def]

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
  ext z
  constructor
  · rintro ⟨v, rfl⟩
    exact ⟨_, fun i ↦ (E.mem_localLattice_iff x _).mpr ⟨v i, rfl⟩,
      (E.exteriorPowerGenericFiberEquiv_stalkToGenericFiber n x v).symm⟩
  · rintro ⟨v, hv, rfl⟩
    choose w hw using fun i ↦ (E.mem_localLattice_iff x _).mp (hv i)
    refine ⟨w, ?_⟩
    rw [← funext hw]
    exact E.exteriorPowerGenericFiberEquiv_stalkToGenericFiber n x w

/-- In the scalar coordinates given by a generic basis, the local lattice of the top
exterior power is the determinant norm of the original local lattice. -/
theorem map_localLattice_exteriorPowerTop_eq_detNorm {n : ℕ} (x : X)
    (b : Module.Basis (Fin n) X.functionField ((genericFiber X).obj E).obj) :
    (((exteriorPower X n).obj E).localLattice x).map
      (((E.exteriorPowerGenericFiberEquiv n).trans b.exteriorPowerTopEquiv).toLinearMap
        |>.restrictScalars (X.stalkSubring x)) = (E.localLattice x).detNorm b := by
  let R := X.stalkSubring x
  let e := (E.exteriorPowerGenericFiberEquiv n).toLinearMap.restrictScalars R
  let d := b.exteriorPowerTopEquiv.toLinearMap.restrictScalars R
  -- Restricting scalars of the composite equivalence gives the composite of the
  -- restricted linear maps by definition. Expand e to match the lattice formula.
  change Submodule.map (d.comp e) _ = _
  unfold e
  rw [Submodule.map_comp, E.map_localLattice_exteriorPower_eq_span, Submodule.map_span,
    Set.image_image, Submodule.detNorm_def]
  have h : (fun v ↦ d (_root_.exteriorPower.ιMulti X.functionField n v)) = ⇑b.det :=
    funext b.exteriorPowerTopEquiv_apply_ιMulti
  rw [h]
  congr 2
  ext
  simp [Set.mem_pi]

end TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf
