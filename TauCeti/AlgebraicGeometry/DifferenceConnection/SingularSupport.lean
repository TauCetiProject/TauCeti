/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.DifferenceConnection.Modification
import TauCeti.Algebra.Category.FrobeniusModuleCat.SemilinearEquiv

/-!
# Singular support under modification

Changing a lattice at a point can affect the connection there and at its predecessor.
We compute the new singular support when each singularity being moved has a regular
predecessor. There is no restriction on the other points in the chosen set.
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

/-- Off the singular support, Frobenius carries the shifted lattice onto the local one. -/
theorem notMem_singularSupport_iff (x : X) :
    x ∉ A.singularSupport ↔
      A.toFrobeniusModule.obj.frobenius '' (A.bundle.localLattice (σ.hom x) : Set _) =
        (A.bundle.localLattice x : Set _) :=
  not_not

theorem finite_preimage_singularSupport [NoetherianSpace X] :
    ((Subtype.val : CodimensionOnePoint X → X) ⁻¹' A.singularSupport).Finite :=
  A.finite_setOfPred_image_frobenius_ne

/-- Test the modified connection using only the two replacement lattices in the
original generic fibre. -/
theorem mem_singularSupport_modify_iff (x : X) :
    x ∈ (A.modify g).singularSupport ↔
      A.toFrobeniusModule.obj.frobenius '' (modifiedLattice g (σ.hom x) : Set _) ≠
        (modifiedLattice g x : Set _) := by
  have hi : Function.Injective g.inv.hom :=
    (show Function.LeftInverse g.hom.hom g.inv.hom from Iso.inv_hom_id_apply g).injective
  have he : g.inv.hom ∘ (A.modify g).toFrobeniusModule.obj.frobenius =
      A.toFrobeniusModule.obj.frobenius ∘ g.inv.hom := by
    funext v
    have h := FrobeniusModuleCat.map_frobenius (A.modifyIso g).inv.hom.hom v
    rw [← WithRationalHom.fiberMap_hom, ← WithRationalHom.fiberIso_inv, fiberIso_modifyIso] at h
    exact h
  apply not_congr
  refine (Set.image_injective.mpr hi).eq_iff.symm.trans ?_
  erw [← Set.image_comp, he, Set.image_comp, modifiedLattice_def,
    modifiedLattice_def, Submodule.map_coe, Submodule.map_coe]
  rfl

/-- The shift is an automorphism, so the semilinear action is bijective. -/
theorem frobenius_bijective :
    Function.Bijective A.toFrobeniusModule.obj.frobenius := by
  suffices ∀ M : FrobeniusModuleCat σ.hom.functionFieldMap.hom,
      Function.Bijective M.frobenius from this _
  rw [show σ.hom.functionFieldMap.hom = σ.hom.functionFieldEquiv.toRingHom from
    RingHom.ext fun x ↦ (σ.hom.functionFieldEquiv_apply x).symm]
  exact FrobeniusModuleCat.frobenius_bijective

theorem mem_singularSupport_iff (x : X) :
    x ∈ A.singularSupport ↔ modifiedLattice A.connectionIso x ≠ A.bundle.localLattice x := by
  apply not_congr
  rw [← A.coe_modifiedLattice_connectionIso, SetLike.coe_set_eq]

theorem isClosed_singularSupport : IsClosed A.singularSupport := by
  let F := (FiniteLocallyFreeSheaf.pullback σ.hom).obj A.bundle
  let e := ((finiteProjectiveModules _).ι.mapIso A.connectionIso.symm).toLinearEquiv
  have he : ⇑e = ⇑A.connectionIso.inv.hom := by
    funext v
    rw [Iso.toLinearEquiv_apply, Functor.mapIso_hom, Iso.symm_hom, ObjectProperty.ι_map]
  convert (F.isOpen_setOfPred_image_localLattice_eq A.bundle e).isClosed_compl using 1
  ext x
  rw [mem_singularSupport_iff, Set.mem_compl_iff, Set.mem_ofPred, modifiedLattice_def]
  apply not_congr
  rw [← SetLike.coe_set_eq, Submodule.map_coe, LinearMap.coe_restrictScalars, he]

/-- On a Noetherian integral curve the singular support is finite. -/
theorem finite_singularSupport [NoetherianSpace X] (hX : ∀ x : X, Order.coheight x ≤ 1) :
    A.singularSupport.Finite := by
  refine (A.finite_preimage_singularSupport.image Subtype.val).subset ?_
  intro x hx
  rcases eq_or_lt_of_le (hX x) with h | h
  · exact ⟨⟨x, h⟩, hx, rfl⟩
  exfalso
  apply hx
  rw [← connectionIso_map_localLattice_eq_iff_image_frobenius_eq,
    localLattice_eq_top_of_coheight_eq_zero _ (Order.lt_one_iff.mp h),
    localLattice_eq_top_of_coheight_eq_zero _ (Order.lt_one_iff.mp h)]
  rw [Submodule.map_top, LinearMap.range_eq_top]
  exact fun y ↦ ⟨A.connectionIso.inv.hom y, Iso.inv_hom_id_apply A.connectionIso y⟩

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

/-- At a point whose successor is unchanged, there is a unique replacement lattice
that makes the modified connection a regular isomorphism. -/
theorem notMem_singularSupport_modify_iff (x : X)
    (hy : modifiedLattice g (σ.hom x) = A.bundle.localLattice (σ.hom x)) :
    x ∉ (A.modify g).singularSupport ↔
      modifiedLattice g x = modifiedLattice A.connectionIso x := by
  rw [mem_singularSupport_modify_iff, hy, not_ne_iff, ← coe_modifiedLattice_connectionIso,
    SetLike.coe_set_eq, eq_comm]

/-- At an unchanged regular predecessor a singularity appears precisely when the
lattice at the successor changes. -/
theorem mem_singularSupport_modify_iff_of_notMem (x : X) (h : x ∉ A.singularSupport)
    (hx : modifiedLattice g x = A.bundle.localLattice x) :
    x ∈ (A.modify g).singularSupport ↔
      modifiedLattice g (σ.hom x) ≠ A.bundle.localLattice (σ.hom x) := by
  rw [mem_singularSupport_modify_iff, hx, ← (A.notMem_singularSupport_iff x).mp h]
  exact ((Set.image_injective.mpr A.frobenius_bijective.injective).eq_iff.trans
    SetLike.coe_set_eq).not

/-- Replacing lattices on `S` by the inverse images of their target lattices moves
the singularities in `S` to their predecessors, provided the latter were regular.
The set `S` can include regular points, even ones adjacent to a singularity. -/
theorem singularSupport_modify {S : Set X}
    (hr : ∀ x : X, σ.hom x ∈ A.singularSupport ∩ S → x ∉ A.singularSupport)
    (hon : ∀ x ∈ S, modifiedLattice g x = modifiedLattice A.connectionIso x)
    (hoff : ∀ x ∉ S, modifiedLattice g x = A.bundle.localLattice x) :
    (A.modify g).singularSupport =
      (A.singularSupport \ S) ∪ σ.hom ⁻¹' (A.singularSupport ∩ S) := by
  have unchanged (x : X) (hx : x ∉ A.singularSupport ∩ S) :
      modifiedLattice g x = A.bundle.localLattice x := by
    by_cases h : x ∈ S
    · rw [hon x h, ← not_ne_iff, ← mem_singularSupport_iff]
      exact fun he ↦ hx ⟨he, h⟩
    exact hoff x h
  ext x
  rw [Set.mem_union, Set.mem_preimage]
  by_cases hy : σ.hom x ∈ A.singularSupport ∩ S
  · have h := hr x hy
    rw [mem_singularSupport_modify_iff_of_notMem _ _ _ h
      (unchanged x fun he ↦ h he.1), hon _ hy.2, ← mem_singularSupport_iff]
    exact iff_of_true hy.1 (.inr hy)
  rw [or_iff_left hy]
  by_cases hx : x ∈ S
  · have h := (A.notMem_singularSupport_modify_iff g x (unchanged _ hy)).mpr (hon x hx)
    simp [h, hx]
  rw [mem_singularSupport_modify_iff_of_eq _ _ _ (hoff _ hx) (unchanged _ hy)]
  simp [hx]

end TauCeti.AlgebraicGeometry.RationalDifferenceConnection
