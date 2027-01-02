/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.DifferenceConnection.Modification
import TauCeti.AlgebraicGeometry.Scheme.GenericPoint.Basic
import TauCeti.AlgebraicGeometry.VectorBundle.LocalLattice.RegularLocus

/-!
# Singular support under modification

The singular support `D` consists of points `x` where Frobenius does not carry the
lattice at `σ x` onto the lattice at `x`. It is closed, finite on Noetherian curves,
and invariant under regular horizontal isomorphisms.

Replace each lattice on `S` by the inverse image of the target lattice under the
original connection. A point `x` has predecessor `σ⁻¹ x`. If every predecessor
of a point in `D ∩ S` is either in `S` or nonsingular, the new support is
`(D \ S) ∪ σ⁻¹(D ∩ S)`. This allows adjacent singularities to move simultaneously.

## References

* A. Knizel, *Moduli spaces of q-connections and gap probabilities*, IMRN **2016**,
  6921–6954, Definitions 1.6 and 1.7 and Remark 1.8 (arXiv:1506.06718v2).
  Here the support formula is generalized to arbitrary sets of replacement points.
-/

public section

open CategoryTheory TopologicalSpace

namespace TauCeti.AlgebraicGeometry.RationalDifferenceConnection

open _root_.AlgebraicGeometry FiniteLocallyFreeSheaf

universe u

variable {X : Scheme.{u}} [IsIntegral X] {σ : X ≅ X} (A : RationalDifferenceConnection σ)
    {F : FiniteLocallyFreeSheaf X}
    (g : (genericFiber X).obj A.bundle ≅ (genericFiber X).obj F)

/-- Points where the connection fails to identify the two local lattices. -/
def singularSupport : Set X :=
  {x | A.toFrobeniusModule.obj.frobenius '' (A.bundle.localLattice (σ.hom x) : Set _) ≠
    (A.bundle.localLattice x : Set _)}

/-- Singularity means that the shifted lattice has the wrong Frobenius image. -/
theorem mem_singularSupport_iff (x : X) :
    x ∈ A.singularSupport ↔
      A.toFrobeniusModule.obj.frobenius '' (A.bundle.localLattice (σ.hom x) : Set _) ≠
        (A.bundle.localLattice x : Set _) :=
  Iff.rfl

/-- Off the singular support, Frobenius carries the shifted lattice onto the local one. -/
theorem notMem_singularSupport_iff (x : X) :
    x ∉ A.singularSupport ↔
      A.toFrobeniusModule.obj.frobenius '' (A.bundle.localLattice (σ.hom x) : Set _) =
        (A.bundle.localLattice x : Set _) :=
  not_not

/-- Test the modified connection using only the two replacement lattices in the
original generic fibre. -/
theorem mem_singularSupport_modify_iff (x : X) :
    x ∈ (A.modify g).singularSupport ↔
      A.toFrobeniusModule.obj.frobenius '' (modifiedLattice g (σ.hom x) : Set _) ≠
        (modifiedLattice g x : Set _) := by
  have hi : Function.Injective g.inv.hom :=
    (show Function.LeftInverse g.hom.hom g.inv.hom from Iso.inv_hom_id_apply g).injective
  -- The carrier of the modified Frobenius module is the generic fiber of F.
  -- State both image sets over F before composing their underlying functions.
  let φ : ((genericFiber X).obj F).obj → ((genericFiber X).obj F).obj :=
    (A.modify g).toFrobeniusModule.obj.frobenius
  have he : g.inv.hom ∘ φ = A.toFrobeniusModule.obj.frobenius ∘ g.inv.hom := by
    funext v
    have h := FrobeniusModuleCat.map_frobenius (A.modifyIso g).inv.hom.hom v
    rw [← WithRationalHom.fiberMap_hom, ← WithRationalHom.fiberIso_inv, fiberIso_modifyIso] at h
    exact h
  rw [mem_singularSupport_iff, coe_modifiedLattice, coe_modifiedLattice]
  apply not_congr
  refine (Set.image_injective.mpr hi).eq_iff.symm.trans ?_
  change g.inv.hom '' (φ ''
      (F.localLattice (σ.hom x) : Set _)) = g.inv.hom '' (F.localLattice x : Set _) ↔ _
  rw [← Set.image_comp, he, Set.image_comp]

/-- At a singular point the inverse image of the pullback lattice under the
connection differs from the original lattice. -/
theorem mem_singularSupport_iff_modifiedLattice_ne (x : X) :
    x ∈ A.singularSupport ↔ modifiedLattice A.connectionIso x ≠ A.bundle.localLattice x := by
  apply not_congr
  rw [← A.coe_modifiedLattice_connectionIso, SetLike.coe_set_eq]

/-- At a nonsingular point the inverse image of the pullback lattice is the local lattice. -/
theorem notMem_singularSupport_iff_modifiedLattice_eq (x : X) :
    x ∉ A.singularSupport ↔ modifiedLattice A.connectionIso x = A.bundle.localLattice x := by
  rw [mem_singularSupport_iff_modifiedLattice_ne, not_ne_iff]

/-- A simple zero lies in the singular support. -/
theorem mem_singularSupport_of_covBy_modifiedLattice {x : X}
    (h : A.bundle.localLattice x ⋖ modifiedLattice A.connectionIso x) :
    x ∈ A.singularSupport :=
  (A.mem_singularSupport_iff_modifiedLattice_ne x).mpr h.ne'

/-- A simple pole lies in the singular support. -/
theorem mem_singularSupport_of_modifiedLattice_covBy {x : X}
    (h : modifiedLattice A.connectionIso x ⋖ A.bundle.localLattice x) :
    x ∈ A.singularSupport :=
  (A.mem_singularSupport_iff_modifiedLattice_ne x).mpr h.ne

/-- Singular support is closed on any integral scheme. -/
theorem isClosed_singularSupport : IsClosed A.singularSupport := by
  let F := (FiniteLocallyFreeSheaf.pullback σ.hom).obj A.bundle
  let e := ((finiteProjectiveModules _).ι.mapIso A.connectionIso.symm).toLinearEquiv
  have he : ⇑e = ⇑A.connectionIso.inv.hom := by
    funext v
    rw [Iso.toLinearEquiv_apply, Functor.mapIso_hom, Iso.symm_hom, ObjectProperty.ι_map]
  convert (F.isOpen_setOfPred_image_localLattice_eq A.bundle e).isClosed_compl using 1
  ext x
  rw [mem_singularSupport_iff_modifiedLattice_ne, Set.mem_compl_iff, Set.mem_ofPred]
  apply not_congr
  rw [← SetLike.coe_set_eq, coe_modifiedLattice, he]

/-- The connection identifies the two generic lattices. -/
theorem genericPoint_notMem_singularSupport : genericPoint X ∉ A.singularSupport := by
  have h := Order.coheight_eq_zero.mpr (Scheme.isMax_genericPoint (X := X))
  rw [notMem_singularSupport_iff, ← connectionIso_map_localLattice_eq_iff_image_frobenius_eq,
    localLattice_eq_top_of_coheight_eq_zero _ h, localLattice_eq_top_of_coheight_eq_zero _ h,
    Submodule.map_top, LinearMap.range_eq_top]
  exact fun y ↦ ⟨A.connectionIso.inv.hom y, Iso.inv_hom_id_apply A.connectionIso y⟩

/-- Only finitely many codimension-one points of a Noetherian space are singular. -/
theorem finite_preimage_singularSupport [NoetherianSpace X] :
    ((Subtype.val : CodimensionOnePoint X → X) ⁻¹' A.singularSupport).Finite := by
  simpa only [not_not] using! CodimensionOnePoint.finite_setOfPred_not_of_isOpen
    (p := fun x ↦ x ∉ A.singularSupport) A.isClosed_singularSupport.isOpen_compl
    A.genericPoint_notMem_singularSupport

/-- On a Noetherian integral curve the singular support is finite. -/
theorem finite_singularSupport [NoetherianSpace X] (hX : topologicalKrullDim X ≤ 1) :
    A.singularSupport.Finite :=
  Scheme.finite_of_isClosed_of_genericPoint_notMem hX A.isClosed_singularSupport
    A.genericPoint_notMem_singularSupport

/-- Away from the changed lattices and their predecessors, singularity is unchanged. -/
theorem mem_singularSupport_modify_iff_of_eq (x : X)
    (hx : modifiedLattice g x = A.bundle.localLattice x)
    (hy : modifiedLattice g (σ.hom x) = A.bundle.localLattice (σ.hom x)) :
    x ∈ (A.modify g).singularSupport ↔ x ∈ A.singularSupport := by
  rw [mem_singularSupport_modify_iff, hx, hy]
  rfl

/-- A regular horizontal isomorphism preserves singular support. -/
theorem singularSupport_eq_of_iso {E B : RationalDifferenceConnection σ} (e : E ≅ B) :
    E.singularSupport = B.singularSupport := by
  let f := (toWithRationalHom σ).mapIso e
  obtain ⟨i, hi, -⟩ :=
    (existsUnique_toWithRationalHom_mapIso_eq_iff_existsUnique_genericFiber_mapIso_eq f).mp
      ((toWithRationalHom σ).mapIso_injective.existsUnique_iff_exists.mpr ⟨e, rfl⟩)
  ext x
  rw [← modify_fiberIso f, ← hi]
  exact (E.mem_singularSupport_modify_iff_of_eq _ x (modifiedLattice_mapIso i x)
    (modifiedLattice_mapIso i _)).symm

/-- If the lattice at `σ x` is unchanged, the modified connection is nonsingular at
`x` exactly when the new lattice there is the inverse image under the original
connection of the pullback lattice at `x`. -/
theorem notMem_singularSupport_modify_iff_modifiedLattice_eq_of_eq (x : X)
    (hy : modifiedLattice g (σ.hom x) = A.bundle.localLattice (σ.hom x)) :
    x ∉ (A.modify g).singularSupport ↔
      modifiedLattice g x = modifiedLattice A.connectionIso x := by
  rw [mem_singularSupport_modify_iff, hy, not_ne_iff, ← coe_modifiedLattice_connectionIso,
    SetLike.coe_set_eq, eq_comm]

/-- After replacing the lattice at `x` by the inverse image of the target lattice,
the modified connection is singular there exactly when the successor lattice changes. -/
theorem mem_singularSupport_modify_iff_of_eq_modifiedLattice (x : X)
    (hx : modifiedLattice g x = modifiedLattice A.connectionIso x) :
    x ∈ (A.modify g).singularSupport ↔
      modifiedLattice g (σ.hom x) ≠ A.bundle.localLattice (σ.hom x) := by
  rw [mem_singularSupport_modify_iff, hx, coe_modifiedLattice_connectionIso]
  exact ((Set.image_injective.mpr A.frobenius_bijective.injective).eq_iff.trans
    SetLike.coe_set_eq).not

/-- Replacing lattices on `S` by the inverse images of their target lattices moves
the singularities in `S` to their predecessors, provided every such predecessor outside
`S` was nonsingular. Predecessors in `S` may themselves be singular. -/
theorem singularSupport_modify {S : Set X}
    (hr : ∀ x ∉ S, σ.hom x ∈ A.singularSupport ∩ S → x ∉ A.singularSupport)
    (hon : ∀ x ∈ S, modifiedLattice g x = modifiedLattice A.connectionIso x)
    (hoff : ∀ x ∉ S, modifiedLattice g x = A.bundle.localLattice x) :
    (A.modify g).singularSupport =
      (A.singularSupport \ S) ∪ σ.hom ⁻¹' (A.singularSupport ∩ S) := by
  have unchanged (x : X) (hx : x ∉ A.singularSupport ∩ S) :
      modifiedLattice g x = A.bundle.localLattice x := by
    by_cases h : x ∈ S
    · rw [hon x h, ← not_ne_iff, ← mem_singularSupport_iff_modifiedLattice_ne]
      exact fun he ↦ hx ⟨he, h⟩
    exact hoff x h
  ext x
  rw [Set.mem_union, Set.mem_preimage]
  by_cases hy : σ.hom x ∈ A.singularSupport ∩ S
  · have hx : modifiedLattice g x = modifiedLattice A.connectionIso x := by
      by_cases h : x ∈ S
      · exact hon x h
      rw [hoff x h, eq_comm, ← not_ne_iff, ← mem_singularSupport_iff_modifiedLattice_ne]
      exact hr x h hy
    rw [mem_singularSupport_modify_iff_of_eq_modifiedLattice _ _ _ hx, hon _ hy.2,
      ← mem_singularSupport_iff_modifiedLattice_ne]
    exact iff_of_true hy.1 (.inr hy)
  rw [or_iff_left hy]
  by_cases hx : x ∈ S
  · have h := (A.notMem_singularSupport_modify_iff_modifiedLattice_eq_of_eq g x
      (unchanged _ hy)).mpr (hon x hx)
    simp [h, hx]
  rw [mem_singularSupport_modify_iff_of_eq _ _ _ (hoff _ hx) (unchanged _ hy)]
  simp [hx]

end TauCeti.AlgebraicGeometry.RationalDifferenceConnection
