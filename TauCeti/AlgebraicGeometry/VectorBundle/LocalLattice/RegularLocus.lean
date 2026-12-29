/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.VectorBundle.LocalLattice.Basic
import TauCeti.AlgebraicGeometry.Scheme.GenericPoint.Basic
import TauCeti.Algebra.Module.Submodule.Map
import TauCeti.Topology.JacobsonSpace
import TauCeti.LinearAlgebra.Span.Basic

/-!
# Regular loci for rational maps and frames of vector bundles

On an integral scheme, a rational linear map carries the source lattice into the target
lattice on an open set containing the generic point. A finite generating family of the generic
fiber spans the local lattice on such an open as well. If the space is Noetherian, the
exceptional sets in codimension one are finite. Freeness of each local lattice gives
a pointwise choice of adapted bases agreeing with a given basis at all but finitely many
codimension-one points. In dimension at most one, a finite spanning set of the generic
fiber in any rational coordinates generates the lattice at all but finitely many points of `X`.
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

/-- If each vector belongs to `L x` on an open set of points `x`, then the set of points
where the rational map `f` sends `E.localLattice x` into `L x` is open. -/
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

/-- The locus where a rational isomorphism identifies the two lattices is open. -/
theorem isOpen_setOfPred_image_localLattice_eq
    (e : ((genericFiber X).obj E).obj ≃ₗ[X.functionField] ((genericFiber X).obj F).obj) :
    IsOpen {x : X | e '' ↑(E.localLattice x) = F.localLattice x} := by
  convert (E.isOpen_setOfPred_mapsTo_localLattice F e.toLinearMap).inter
    (F.isOpen_setOfPred_mapsTo_localLattice E e.symm.toLinearMap) using 1
  ext x
  have h := Submodule.map_equiv_eq_iff_mapsTo
    (e.restrictScalars (X.stalkSubring x)) (E.localLattice x) (F.localLattice x)
  rw [← SetLike.coe_set_eq, Submodule.map_coe] at h
  have he : ⇑(e.restrictScalars (X.stalkSubring x)) = ⇑e :=
    funext fun v ↦ LinearEquiv.restrictScalars_apply _ _ v
  have hi : ⇑(e.restrictScalars (X.stalkSubring x)).symm = ⇑e.symm :=
    funext fun v ↦ LinearEquiv.restrictScalars_symm_apply _ _ v
  simp only [LinearEquiv.coe_toLinearMap, he, hi] at h
  exact h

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

/-- If the lattices agree with a single model around `x`, membership of a fixed vector
in the lattice at `x` persists on an open neighborhood. -/
theorem exists_open_forall_mem_of_mem {V : Type*} [AddCommGroup V] [Module X.functionField V]
    (L : ∀ x : X, Submodule (X.stalkSubring x) V) (x : X)
    (hxmodel : ∃ U : X.Opens, x ∈ U ∧ ∃ (F : FiniteLocallyFreeSheaf X)
      (f : ((genericFiber X).obj F).obj ≃ₗ[X.functionField] V),
        ∀ y ∈ U, L y = modelLattice F f y) (v : V) (hv : v ∈ L x) :
    ∃ U : X.Opens, x ∈ U ∧ ∀ y ∈ U, v ∈ L y := by
  obtain ⟨U, hx, E, f, hf⟩ := hxmodel
  rw [hf x hx, mem_modelLattice_iff] at hv
  refine ⟨U ⊓ ⟨_, E.isOpen_setOfPred_mem_localLattice (f.symm v)⟩, ⟨hx, hv⟩, ?_⟩
  intro y hy
  rw [hf y hy.1, mem_modelLattice_iff]
  exact hy.2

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

/-- A rational isomorphism identifies lattices at all but finitely many
codimension-one points. -/
theorem finite_setOfPred_image_localLattice_ne
    (e : ((genericFiber X).obj E).obj ≃ₗ[X.functionField] ((genericFiber X).obj F).obj) :
    {x : CodimensionOnePoint X | e '' ↑(E.localLattice x) ≠ F.localLattice x}.Finite := by
  apply CodimensionOnePoint.finite_setOfPred_not_of_isOpen
    (E.isOpen_setOfPred_image_localLattice_eq F e)
  have h := Order.coheight_eq_zero.mpr (Scheme.isMax_genericPoint (X := X))
  rw [E.localLattice_eq_top_of_coheight_eq_zero h, F.localLattice_eq_top_of_coheight_eq_zero h]
  simp

/-- A generic isomorphism identifies the local lattices at all but finitely many
codimension-one points. -/
theorem finite_setOfPred_map_localLattice_ne {E F : FiniteLocallyFreeSheaf X}
    (g : (genericFiber X).obj E ≅ (genericFiber X).obj F) :
    {p : CodimensionOnePoint X |
      (E.localLattice p).map (g.hom.hom.hom.restrictScalars (X.stalkSubring p)) ≠
        F.localLattice p}.Finite := by
  have he : ⇑((finiteProjectiveModules _).ι.mapIso g).toLinearEquiv = ⇑g.hom.hom := by
    funext v
    rw [Iso.toLinearEquiv_apply, Functor.mapIso_hom, ObjectProperty.ι_map]
  simpa only [ne_eq, ← SetLike.coe_set_eq, Submodule.map_coe, LinearMap.coe_restrictScalars,
    he] using E.finite_setOfPred_image_localLattice_ne F
      ((finiteProjectiveModules _).ι.mapIso g).toLinearEquiv

/-- On a Noetherian space, a rational change of bundle modifies the local lattice
at only finitely many codimension-one points. -/
theorem _root_.CategoryTheory.Iso.finite_setOfPred_modifiedLattice_ne
    {E F : FiniteLocallyFreeSheaf X}
    (g : (genericFiber X).obj E ≅ (genericFiber X).obj F) :
    {p : CodimensionOnePoint X | modifiedLattice g p ≠ E.localLattice p}.Finite := by
  simpa only [modifiedLattice_def, Iso.symm_hom] using finite_setOfPred_map_localLattice_ne g.symm

/-- Any finite generating set of the generic fiber spans all but finitely many of the
codimension-one lattices. -/
theorem finite_setOfPred_localLattice_ne_span {s : Set ((genericFiber X).obj E).obj} (hs : s.Finite)
    (he : Submodule.span X.functionField s = ⊤) :
    {x : CodimensionOnePoint X |
      E.localLattice x ≠ Submodule.span (X.stalkSubring x) s}.Finite := by
  apply CodimensionOnePoint.finite_setOfPred_not_of_isOpen
    (E.isOpen_setOfPred_localLattice_eq_span hs)
  have h := Order.coheight_eq_zero.mpr (Scheme.isMax_genericPoint (X := X))
  rw [E.localLattice_eq_top_of_coheight_eq_zero h,
    X.span_stalkSubring_eq_top_of_coheight_eq_zero h he]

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

section

variable {V : Type*} [AddCommGroup V] [Module X.functionField V]
  (e : ((genericFiber X).obj E).obj ≃ₗ[X.functionField] V)

/-- On an integral scheme with Noetherian underlying space of dimension at most one,
any finite spanning set in the generic fiber generates the model lattice at all but
finitely many points. -/
theorem eventually_modelLattice_eq_span (hX : topologicalKrullDim X ≤ 1)
    {s : Set V} (hs : s.Finite) (hspan : Submodule.span X.functionField s = ⊤) :
    ∀ᶠ x in cofinite, modelLattice E e x = Submodule.span (X.stalkSubring x) s := by
  have he : ∀ᶠ x in cofinite, E.localLattice x =
      Submodule.span (X.stalkSubring x) (e.symm '' s) := by
    refine Filter.eventually_cofinite.mpr (Scheme.finite_of_isClosed_of_genericPoint_notMem hX
      (E.isOpen_setOfPred_localLattice_eq_span (hs.image e.symm)).isClosed_compl ?_)
    simp only [Set.mem_ofPred_eq, not_not]
    refine E.localLattice_genericPoint.trans
      (X.span_stalkSubring_eq_top_of_coheight_eq_zero
        (Order.coheight_eq_zero.mpr Scheme.isMax_genericPoint) ?_).symm
    exact Submodule.span_image_eq_top_of_surjective (f := e.symm.toLinearMap)
      hspan e.symm.surjective
  filter_upwards [he] with x hx
  rw [modelLattice_def, hx, Submodule.map_span]
  simp only [LinearEquiv.coe_toLinearMap, LinearEquiv.restrictScalars_apply]
  exact congrArg (Submodule.span (X.stalkSubring x)) (e.toEquiv.image_symm_image s)

/-- On an integral scheme with Noetherian underlying space of dimension at most one,
two bundle models of the same rational vector space agree at all but finitely many points. -/
theorem eventually_modelLattice_eq (F : FiniteLocallyFreeSheaf X)
    (f : ((genericFiber X).obj F).obj ≃ₗ[X.functionField] V) (hX : topologicalKrullDim X ≤ 1) :
    ∀ᶠ x in cofinite, modelLattice E e x = modelLattice F f x := by
  have := Module.Finite.equiv e
  let b := Module.Free.chooseBasis X.functionField V
  have hb := Set.finite_range b
  filter_upwards [E.eventually_modelLattice_eq_span e hX hb b.span_eq,
    F.eventually_modelLattice_eq_span f hX hb b.span_eq] with x he hf
  exact he.trans hf.symm

end

section Curve

variable {V : Type*} [AddCommGroup V] [Module X.functionField V]
  (L : ∀ x : X, Submodule (X.stalkSubring x) V) (E : FiniteLocallyFreeSheaf X)
  (e : ((genericFiber X).obj E).obj ≃ₗ[X.functionField] V)

/-- On an integral scheme with Noetherian underlying space of dimension at most one,
a finite modification of the model lattices is locally realized around `x` if the new
lattice there is free and full and the generic lattice is full. -/
theorem exists_open_forall_eq_modelLattice (hX : topologicalKrullDim X ≤ 1) (x : X)
    [Module.Free (X.stalkSubring x) (L x)] [(L x).IsFullLattice X.functionField]
    [(L (genericPoint X)).IsFullLattice X.functionField]
    (hfin : ∀ᶠ y in cofinite, L y = modelLattice E e y) :
    ∃ U : X.Opens, x ∈ U ∧ ∃ f : ((genericFiber X).obj E).obj ≃ₗ[X.functionField] V,
      ∀ y ∈ U, L y = modelLattice E f y := by
  obtain ⟨f, hf⟩ := exists_modelLattice_eq E e x (L x)
  have he : ∀ᶠ y in cofinite, L y = modelLattice E f y := by
    filter_upwards [hfin, E.eventually_modelLattice_eq e E f hX] with y hy he
    exact hy.trans he
  let S := {y | L y ≠ modelLattice E f y}
  have hs : S.Finite := Filter.eventually_cofinite.mp he
  have hc : IsClosed S := by
    refine hs.isClosed_of_subset_closedPoints fun y hy ↦
      Scheme.isClosed_singleton_of_ne_genericPoint hX ?_
    rintro rfl
    exact hy ((X.fullLattice_eq_top_of_coheight_eq_zero
      (Order.coheight_eq_zero.mpr Scheme.isMax_genericPoint) (L (genericPoint X))).trans
        (E.modelLattice_genericPoint f).symm)
  refine ⟨⟨Sᶜ, hc.isOpen_compl⟩, ?_, f, ?_⟩
  · simpa [S] using hf.symm
  · intro y hy
    simpa [S] using hy

end Curve

end TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf
