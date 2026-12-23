/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.VectorBundle.LocalLattice
import TauCeti.AlgebraicGeometry.Scheme.GenericPoint.Basic

/-!
# Regular loci for rational maps and frames of vector bundles

On an integral scheme, a rational linear map carries the source lattice into the target
lattice on a dense open. A prescribed finite generating family of the generic fiber spans
the local lattice on a dense open as well. If the underlying space is Noetherian, the
exceptional sets in codimension one are finite.
-/

public section

open CategoryTheory TopologicalSpace Filter Module
open scoped AlgebraicGeometry Topology

universe u

namespace TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf

open _root_.AlgebraicGeometry

variable {X : Scheme.{u}} [IsIntegral X] (E : FiniteLocallyFreeSheaf X)

/-- The regular locus of a rational section is open. -/
theorem isOpen_setOf_mem_localLattice (v : ((genericFiber X).obj E).obj) :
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
theorem isOpen_setOf_mapsTo_localLattice_of_isOpen {V : Type*} [AddCommMonoid V]
    [Module X.functionField V] (L : ∀ x : X, Submodule (X.stalkSubring x) V)
    (hL : ∀ v, IsOpen {x : X | v ∈ L x})
    (f : ((genericFiber X).obj E).obj →ₗ[X.functionField] V) :
    IsOpen {x : X | Set.MapsTo f (E.localLattice x) (L x)} := by
  refine isOpen_iff_mem_nhds.mpr fun x hx ↦ ?_
  obtain ⟨U, hU, hxU, -⟩ := exists_isAffineOpen_mem_and_subset (x := x) (U := ⊤) trivial
  have : Nonempty U := ⟨⟨x, hxU⟩⟩
  have := ((E.obj.isFiniteLocallyFree_iff_forall_isAffineOpen).mp E.property U hU).1
  obtain ⟨n, e, he⟩ := Module.Finite.exists_fin (R := Γ(X, U)) (M := Γ(E.obj, U))
  have ht : ∀ᶠ y in 𝓝 x, ∀ i, f (E.sectionsToGenericFiber U (e i)) ∈ L y :=
    eventually_all.mpr fun i ↦ (hL _).mem_nhds
      ((show Set.MapsTo f (E.localLattice x) (L x) from hx)
        (E.sectionsToGenericFiber_mem_localLattice hxU (e i)))
  filter_upwards [U.isOpen.mem_nhds hxU, ht] with y hy h
  simp only [E.localLattice_eq_span_of_span_eq_top hU hy e he]
  exact Set.mapsTo_iff_image_subset.mpr ((Submodule.image_span_subset
    (f.restrictScalars (X.stalkSubring y)) _ (L y)).mpr (by rintro _ ⟨i, rfl⟩; exact h i))

variable (F : FiniteLocallyFreeSheaf X)

/-- The regular locus of a rational bundle map is open. -/
theorem isOpen_setOf_mapsTo_localLattice
    (f : ((genericFiber X).obj E).obj →ₗ[X.functionField] ((genericFiber X).obj F).obj) :
    IsOpen {x : X | Set.MapsTo f (E.localLattice x) (F.localLattice x)} :=
  E.isOpen_setOf_mapsTo_localLattice_of_isOpen F.localLattice F.isOpen_setOf_mem_localLattice f

/-- The locus where a rational isomorphism identifies the two lattices is open. -/
theorem isOpen_setOf_image_localLattice_eq
    (e : ((genericFiber X).obj E).obj ≃ₗ[X.functionField] ((genericFiber X).obj F).obj) :
    IsOpen {x : X | e '' ↑(E.localLattice x) = F.localLattice x} := by
  convert (E.isOpen_setOf_mapsTo_localLattice F e.toLinearMap).inter
    (F.isOpen_setOf_mapsTo_localLattice E e.symm.toLinearMap) using 1
  ext x
  change _ = _ ↔ Set.MapsTo e _ _ ∧ Set.MapsTo e.symm _ _
  rw [Set.Subset.antisymm_iff, Set.image_subset_iff]
  rw [Set.image_eq_preimage_of_inverse e.symm_apply_apply e.apply_symm_apply]
  rfl

/-- A fixed finite family spans the lattice on an open set. -/
theorem isOpen_setOf_localLattice_eq_span {s : Set ((genericFiber X).obj E).obj} (hs : s.Finite) :
    IsOpen {x : X | E.localLattice x = Submodule.span (X.stalkSubring x) s} := by
  have h := E.isOpen_setOf_mapsTo_localLattice_of_isOpen
    (fun x ↦ Submodule.span (X.stalkSubring x) s)
    (Scheme.isOpen_setOf_mem_span_stalkSubring s) LinearMap.id
  convert h.inter (hs.isOpen_biInter fun v _ ↦ E.isOpen_setOf_mem_localLattice v) using 1
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, le_antisymm_iff,
    Submodule.span_le]
  rfl

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm in
instance free_localLattice (x : X) : Module.Free (X.stalkSubring x) (E.localLattice x) := by
  rw [localLattice_def]
  exact Module.Free.of_equiv (LinearEquiv.ofInjective _ (E.stalkToGenericFiber_injective x))

variable {ι : Type*}

/-- At any point a given generic basis can be replaced by one spanning the local lattice. -/
theorem exists_basis_localLattice_eq_span (x : X)
    (b : Basis ι X.functionField ((genericFiber X).obj E).obj) :
    ∃ c : Basis ι X.functionField ((genericFiber X).obj E).obj,
      E.localLattice x = Submodule.span (X.stalkSubring x) (Set.range c) := by
  let L := E.localLattice x
  let a := Free.chooseBasis (X.stalkSubring x) L
  let d := a.reindex ((a.extendOfIsFullLattice X.functionField).indexEquiv b)
  refine ⟨d.extendOfIsFullLattice X.functionField, ?_⟩
  have he : ⇑(d.extendOfIsFullLattice X.functionField) = L.subtype ∘ d :=
    funext fun i ↦ Basis.extendOfIsFullLattice_apply _ _ _
  rw [he, Set.range_comp, ← Submodule.map_span, d.span_eq, Submodule.map_subtype_top]

variable [NoetherianSpace X]

private theorem finite_bad {p : X → Prop} (ho : IsOpen {x | p x})
    (hp : p (genericPoint X)) :
    {x : CodimensionOnePoint X | ¬ p x}.Finite := by
  let U : X.Opens := ⟨_, ho⟩
  have : Nonempty U := ⟨⟨_, hp⟩⟩
  exact CodimensionOnePoint.finite_setOfPred_notMem U

/-- A rational map has only finitely many poles in codimension one. -/
theorem finite_setOf_not_mapsTo_localLattice
    (f : ((genericFiber X).obj E).obj →ₗ[X.functionField] ((genericFiber X).obj F).obj) :
    {x : CodimensionOnePoint X | ¬ Set.MapsTo f (E.localLattice x) (F.localLattice x)}.Finite := by
  apply finite_bad (E.isOpen_setOf_mapsTo_localLattice F f)
  rw [F.localLattice_eq_top_of_coheight_eq_zero (Order.coheight_eq_zero.mpr
    Scheme.isMax_genericPoint)]
  exact fun _ _ ↦ trivial

/-- A rational isomorphism identifies lattices away from finitely many codimension-one points. -/
theorem finite_setOf_image_localLattice_ne
    (e : ((genericFiber X).obj E).obj ≃ₗ[X.functionField] ((genericFiber X).obj F).obj) :
    {x : CodimensionOnePoint X | e '' ↑(E.localLattice x) ≠ F.localLattice x}.Finite := by
  apply finite_bad (E.isOpen_setOf_image_localLattice_eq F e)
  have h := Order.coheight_eq_zero.mpr (Scheme.isMax_genericPoint (X := X))
  rw [E.localLattice_eq_top_of_coheight_eq_zero h, F.localLattice_eq_top_of_coheight_eq_zero h]
  simp

/-- Any finite generating set of the generic fiber spans all but finitely many of the
codimension-one lattices. -/
theorem finite_setOf_localLattice_ne_span {s : Set ((genericFiber X).obj E).obj} (hs : s.Finite)
    (he : Submodule.span X.functionField s = ⊤) :
    {x : CodimensionOnePoint X |
      E.localLattice x ≠ Submodule.span (X.stalkSubring x) s}.Finite := by
  apply finite_bad (E.isOpen_setOf_localLattice_eq_span hs)
  have h := Order.coheight_eq_zero.mpr (Scheme.isMax_genericPoint (X := X))
  have ht : X.stalkSubring (genericPoint X) = ⊤ :=
    Scheme.Hom.stalkSubringOver_eq_top_of_coheight_eq_zero (𝟙 X) h
  have hsur : Function.Surjective (algebraMap (X.stalkSubring (genericPoint X)) X.functionField) :=
    fun a ↦ ⟨⟨a, ht ▸ trivial⟩, rfl⟩
  rw [E.localLattice_eq_top_of_coheight_eq_zero h, ← Submodule.restrictScalars_span _ _ hsur,
    he, Submodule.restrictScalars_top]

/-- Choose a basis spanning the lattice at every point, retaining the given rational basis
away from finitely many codimension-one points. The choices are pointwise. -/
theorem exists_basis_localLattice_eq_span_finite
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
  · refine (E.finite_setOf_localLattice_ne_span (Set.finite_range b) b.span_eq).subset ?_
    intro x h hx
    exact h (ite_eq_left (show p x from hx))

end TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf
