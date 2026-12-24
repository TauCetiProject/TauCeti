/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.VectorBundle.LocalLattice.Basic
import TauCeti.AlgebraicGeometry.Scheme.GenericPoint.Basic

/-!
# Regular loci for rational maps and frames of vector bundles

On an integral scheme, a rational linear map carries the source lattice into the target
lattice on an open set containing the generic point. A finite generating family of the generic
fiber spans the local lattice on such an open as well. If the space is Noetherian, the
exceptional sets in codimension one are finite. Freeness of each local lattice gives
a pointwise choice of adapted bases agreeing with a given basis off this finite set.
-/

public section

open CategoryTheory TopologicalSpace Filter Module
open scoped AlgebraicGeometry Topology

universe u

namespace TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf

open _root_.AlgebraicGeometry

variable {X : Scheme.{u}} [IsIntegral X] (E : FiniteLocallyFreeSheaf X)

/-- The regular locus of a rational section is open. -/
theorem isOpen_setOfPred_mem_localLattice (v : ((genericFiber X).obj E).obj) :
    IsOpen {x : X | v ∈ E.localLattice x} := by
  refine isOpen_iff_mem_nhds.mpr fun x hx ↦ ?_
  obtain ⟨a, rfl⟩ := (E.mem_localLattice_iff x v).mp hx
  obtain ⟨U, hxU, s, rfl⟩ := E.obj.presheaf.exists_germ_eq a
  have : Nonempty U := ⟨⟨x, hxU⟩⟩
  rw [stalkToGenericFiber_germ]
  exact Filter.mem_of_superset (U.isOpen.mem_nhds hxU) fun y hy ↦
    E.sectionsToGenericFiber_mem_localLattice hy s

/-- Testing a rational map against a family of submodules with open membership loci is
an open condition on the source lattices. -/
theorem isOpen_setOfPred_mapsTo_localLattice_of_isOpen {V : Type*} [AddCommMonoid V]
    [Module X.functionField V] (L : ∀ x : X, Submodule (X.stalkSubring x) V)
    (hL : ∀ v, IsOpen {x : X | v ∈ L x})
    (f : ((genericFiber X).obj E).obj →ₗ[X.functionField] V) :
    IsOpen {x : X | Set.MapsTo f (E.localLattice x) (L x)} := by
  refine isOpen_iff_mem_nhds.mpr fun x hx ↦ ?_
  simp only [Set.mem_ofPred_eq] at hx ⊢
  obtain ⟨U, hU, hxU, -⟩ := exists_isAffineOpen_mem_and_subset (x := x) (U := ⊤) trivial
  have : Nonempty U := ⟨⟨x, hxU⟩⟩
  have := ((E.obj.isFiniteLocallyFree_iff_forall_isAffineOpen).mp E.property U hU).1
  obtain ⟨n, e, he⟩ := Module.Finite.exists_fin (R := Γ(X, U)) (M := Γ(E.obj, U))
  have ht : ∀ᶠ y in 𝓝 x, ∀ i, f (E.sectionsToGenericFiber U (e i)) ∈ L y :=
    eventually_all.mpr fun i ↦ (hL _).mem_nhds
      (hx
        (E.sectionsToGenericFiber_mem_localLattice hxU (e i)))
  filter_upwards [U.isOpen.mem_nhds hxU, ht] with y hy h
  simp only [E.localLattice_eq_span_of_span_eq_top hU hy e he]
  exact Set.mapsTo_iff_image_subset.mpr ((Submodule.image_span_subset
    (f.restrictScalars (X.stalkSubring y)) _ (L y)).mpr (by rintro _ ⟨i, rfl⟩; exact h i))

variable (F : FiniteLocallyFreeSheaf X)

/-- The regular locus of a rational bundle map is open. -/
theorem isOpen_setOfPred_mapsTo_localLattice
    (f : ((genericFiber X).obj E).obj →ₗ[X.functionField] ((genericFiber X).obj F).obj) :
    IsOpen {x : X | Set.MapsTo f (E.localLattice x) (F.localLattice x)} :=
  E.isOpen_setOfPred_mapsTo_localLattice_of_isOpen F.localLattice
    F.isOpen_setOfPred_mem_localLattice f

/-- A rational isomorphism identifies lattices exactly when both directions preserve them. -/
theorem image_localLattice_eq_iff_mapsTo
    (e : ((genericFiber X).obj E).obj ≃ₗ[X.functionField] ((genericFiber X).obj F).obj) (x : X) :
    e '' ↑(E.localLattice x) = F.localLattice x ↔
      Set.MapsTo e (E.localLattice x) (F.localLattice x) ∧
        Set.MapsTo e.symm (F.localLattice x) (E.localLattice x) := by
  rw [Set.Subset.antisymm_iff, Set.image_subset_iff,
    Set.image_eq_preimage_of_inverse e.symm_apply_apply e.apply_symm_apply,
    Set.mapsTo_iff_subset_preimage, Set.mapsTo_iff_subset_preimage]

/-- The locus where a rational isomorphism identifies the two lattices is open. -/
theorem isOpen_setOfPred_image_localLattice_eq
    (e : ((genericFiber X).obj E).obj ≃ₗ[X.functionField] ((genericFiber X).obj F).obj) :
    IsOpen {x : X | e '' ↑(E.localLattice x) = F.localLattice x} := by
  convert (E.isOpen_setOfPred_mapsTo_localLattice F e.toLinearMap).inter
    (F.isOpen_setOfPred_mapsTo_localLattice E e.symm.toLinearMap) using 1
  ext x
  exact E.image_localLattice_eq_iff_mapsTo F e x

/-- A fixed finite family spans the lattice on an open set. -/
theorem isOpen_setOfPred_localLattice_eq_span {s : Set ((genericFiber X).obj E).obj}
    (hs : s.Finite) :
    IsOpen {x : X | E.localLattice x = Submodule.span (X.stalkSubring x) s} := by
  have h := E.isOpen_setOfPred_mapsTo_localLattice_of_isOpen
    (fun x ↦ Submodule.span (X.stalkSubring x) s)
    (Scheme.isOpen_setOfPred_mem_span_stalkSubring s) LinearMap.id
  convert h.inter (hs.isOpen_biInter fun v _ ↦ E.isOpen_setOfPred_mem_localLattice v) using 1
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, le_antisymm_iff,
    Submodule.span_le, LinearMap.id_coe, Set.mapsTo_iff_subset_preimage, Set.preimage_id,
    SetLike.coe_subset_coe]
  simp only [Set.subset_def, SetLike.mem_coe]

variable {ι : Type*}
variable [NoetherianSpace X]

/-- A rational map has only finitely many poles in codimension one. -/
theorem finite_setOfPred_not_mapsTo_localLattice
    (f : ((genericFiber X).obj E).obj →ₗ[X.functionField] ((genericFiber X).obj F).obj) :
    {x : CodimensionOnePoint X | ¬ Set.MapsTo f (E.localLattice x) (F.localLattice x)}.Finite := by
  apply CodimensionOnePoint.finite_setOfPred_not_of_isOpen
    (E.isOpen_setOfPred_mapsTo_localLattice F f)
  rw [F.localLattice_eq_top_of_coheight_eq_zero (Order.coheight_eq_zero.mpr
    Scheme.isMax_genericPoint)]
  exact fun _ _ ↦ Submodule.mem_top

/-- A rational isomorphism identifies lattices away from finitely many codimension-one points. -/
theorem finite_setOfPred_image_localLattice_ne
    (e : ((genericFiber X).obj E).obj ≃ₗ[X.functionField] ((genericFiber X).obj F).obj) :
    {x : CodimensionOnePoint X | e '' ↑(E.localLattice x) ≠ F.localLattice x}.Finite := by
  apply CodimensionOnePoint.finite_setOfPred_not_of_isOpen
    (E.isOpen_setOfPred_image_localLattice_eq F e)
  have h := Order.coheight_eq_zero.mpr (Scheme.isMax_genericPoint (X := X))
  rw [E.localLattice_eq_top_of_coheight_eq_zero h, F.localLattice_eq_top_of_coheight_eq_zero h]
  simp

/-- Any finite generating set of the generic fiber spans all but finitely many of the
codimension-one lattices. -/
theorem finite_setOfPred_localLattice_ne_span {s : Set ((genericFiber X).obj E).obj} (hs : s.Finite)
    (he : Submodule.span X.functionField s = ⊤) :
    {x : CodimensionOnePoint X |
      E.localLattice x ≠ Submodule.span (X.stalkSubring x) s}.Finite := by
  apply CodimensionOnePoint.finite_setOfPred_not_of_isOpen
    (E.isOpen_setOfPred_localLattice_eq_span hs)
  have h := Order.coheight_eq_zero.mpr (Scheme.isMax_genericPoint (X := X))
  have ht : X.stalkSubring (genericPoint X) = ⊤ :=
    Scheme.Hom.stalkSubringOver_eq_top_of_coheight_eq_zero (𝟙 X) h
  have hsur : Function.Surjective (algebraMap (X.stalkSubring (genericPoint X)) X.functionField) :=
    fun a ↦ ⟨⟨a, ht ▸ Subring.mem_top a⟩, rfl⟩
  rw [E.localLattice_eq_top_of_coheight_eq_zero h, ← Submodule.restrictScalars_span _ _ hsur,
    he, Submodule.restrictScalars_top]

/-- Choose a basis spanning the lattice at every point, equal to the given rational basis
at all but finitely many codimension-one points. The choices are pointwise. -/
theorem exists_basis_localLattice_eq_span_and_finite_setOfPred_ne
    (b : Basis ι X.functionField ((genericFiber X).obj E).obj) :
    ∃ c : X → Basis ι X.functionField ((genericFiber X).obj E).obj,
      (∀ x, E.localLattice x = Submodule.span (X.stalkSubring x) (Set.range (c x))) ∧
      {x : CodimensionOnePoint X | c x ≠ b}.Finite := by
  classical
  have := Module.Finite.finite_basis b
  choose a ha using fun x ↦ E.exists_basis_localLattice_eq_span x b
  let p (x : X) := E.localLattice x = Submodule.span (X.stalkSubring x) (Set.range b)
  refine ⟨fun x ↦ if p x then b else a x, fun x ↦ ?_, ?_⟩
  · dsimp only
    split
    · assumption
    · exact ha x
  · refine (E.finite_setOfPred_localLattice_ne_span (Set.finite_range b) b.span_eq).subset ?_
    intro x h hx
    exact h (ite_eq_left (show p x from hx))

end TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf
