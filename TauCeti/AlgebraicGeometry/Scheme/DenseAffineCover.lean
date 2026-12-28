/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Properties
import TauCeti.Topology.Irreducible

/-!
# Affine covers with dense total intersection

On a scheme with finitely many irreducible components, every point has an affine
neighbourhood containing all generic points of the components. If the scheme is also
quasi-compact, finitely many such neighbourhoods cover it, and their total intersection
is dense. In particular this applies to Noetherian schemes.

Such covers allow induction by adjoining one compactifiable affine open at a time while
keeping a dense common open. The density here is topological; no reducedness or
scheme-theoretic density is asserted.

The neighbourhood construction takes an affine open around the given point avoiding
the components not containing it, then adjoins disjoint affine neighbourhoods of the
remaining generic points. It applies to any property of opens that every neighbourhood of a
point admits around that point (`exists_pairwise_disjoint_genericPoints_subset_iSup`), such as
being affine and mapping into an affine open of a base. Affineness of the disjoint union is
supplied by Mathlib's `IsAffineOpen.iSup_of_disjoint`.

## References

* The Stacks Project, Lemma 28.30.4 (tag 01ZX), finding affine neighbourhoods of
  generic points. Here finiteness of all irreducible components permits choosing
  neighbourhoods inside their exclusive loci, without quasi-separatedness.
* The Stacks Project, Theorem 38.33.8 (tag 0F41), the finite affine-cover reduction
  in the Noetherian proof of Nagata compactification.
-/

public section

open TopologicalSpace
open scoped Function

namespace AlgebraicGeometry.Scheme

universe u

variable (X : Scheme.{u})

/-- For a scheme with finitely many irreducible components, the generic point of a
component has an affine neighbourhood contained in that component and disjoint from
every other component. -/
theorem exists_isAffineOpen_genericPoint_mem_and_disjoint
    (hX : (irreducibleComponents X).Finite) (C : irreducibleComponents X) :
    ∃ V : X.Opens, IsAffineOpen V ∧ (genericPoints.ofComponent C : X) ∈ V ∧
      (V : Set X) ⊆ C.val ∧
      ∀ D ∈ irreducibleComponents X, D ≠ C.val → Disjoint (V : Set X) D := by
  let T : Set (Set X) := irreducibleComponents X \ {C.val}
  have hT : T.Finite := hX.sdiff
  let O : X.Opens :=
    ⟨(⋃₀ T)ᶜ, hT.isOpen_compl_sUnion_of_subset_irreducibleComponents Set.sdiff_subset⟩
  have hOC : (O : Set X) ⊆ C.val := by
    rw [← closure_sUnion_irreducibleComponents_sdiff_singleton hX C.val C.property]
    exact subset_closure
  have hηO : (genericPoints.ofComponent C : X) ∈ O := by
    rintro ⟨D, hD, hηD⟩
    have hCD : C.val ⊆ D :=
      (genericPoints.isGenericPoint_ofComponent C).mem_closed_set_iff
        (isClosed_of_mem_irreducibleComponents D hD.1) |>.mp hηD
    exact hD.2 (Set.mem_singleton_iff.mpr
      (Set.Subset.antisymm (C.property.2 hD.1.1 hCD) hCD))
  obtain ⟨V, hV, hηV, hVO⟩ := exists_isAffineOpen_mem_and_subset hηO
  refine ⟨V, hV, hηV, hVO.trans hOC, fun D hD hDC ↦ ?_⟩
  exact Set.disjoint_left.mpr fun y hyV hyD ↦ hVO hyV ⟨D, ⟨hD, hDC⟩, hyD⟩

/-- Let `P` be a property of opens of a scheme with finitely many irreducible components, such
that every neighbourhood of a point contains a neighbourhood of that point with property `P`.
Then every point has a neighbourhood containing the generic points of all components which is the
union of finitely many pairwise disjoint opens with property `P`. -/
theorem exists_pairwise_disjoint_genericPoints_subset_iSup
    (hX : (irreducibleComponents X).Finite) {P : X.Opens → Prop}
    (hP : ∀ ⦃y : X⦄ ⦃N : X.Opens⦄, y ∈ N → ∃ W : X.Opens, P W ∧ y ∈ W ∧ W ≤ N) (x : X) :
    ∃ (ι : Type u) (_ : Finite ι) (W : ι → X.Opens), (∀ i, P (W i)) ∧
      Pairwise (Disjoint on W) ∧ x ∈ ⨆ i, W i ∧ genericPoints X ⊆ (⨆ i, W i : X.Opens) := by
  classical
  -- Start with a neighbourhood avoiding every component not containing x.
  let s : Set (Set X) := {C ∈ irreducibleComponents X | x ∉ C}
  have hs : s.Finite := hX.subset (fun _ hC ↦ hC.1)
  let W₀ : X.Opens :=
    ⟨(⋃₀ s)ᶜ, hs.isOpen_compl_sUnion_of_subset_irreducibleComponents (fun _ hC ↦ hC.1)⟩
  have hxW₀ : x ∈ W₀ := by
    rintro ⟨C, hC, hxC⟩
    exact hC.2 hxC
  obtain ⟨W, hW, hxW, hWW₀⟩ := hP hxW₀
  -- Each missing generic point has a neighbourhood inside its own component
  -- and outside every other component. These neighbourhoods are pairwise disjoint.
  choose V _ hηV hVC hVD using fun C : s ↦
    X.exists_isAffineOpen_genericPoint_mem_and_disjoint hX ⟨C.val, C.property.1⟩
  choose O hO hηO hOV using fun C : s ↦ hP (hηV C)
  have : Finite s := hs.to_subtype
  let A : Option s → X.Opens := fun C ↦ C.elim W O
  have hWO (C : s) : Disjoint W (O C) := by
    rw [← Opens.coe_disjoint]
    exact Set.disjoint_left.mpr fun y hyW hyO ↦
      hWW₀ hyW ⟨C.val, C.property, hVC C (hOV C hyO)⟩
  refine ⟨Option s, inferInstance, A, fun C ↦ C.rec hW hO, ?_,
    Opens.mem_iSup.mpr ⟨none, hxW⟩, fun η hη ↦ ?_⟩
  · rintro (_ | C) (_ | D) hCD
    · exact absurd rfl hCD
    · exact hWO D
    · exact (hWO C).symm
    · have hCD : C ≠ D := fun h ↦ hCD (congrArg some h)
      rw [Function.onFun, ← Opens.coe_disjoint]
      exact ((hVD C D.val D.property.1 (fun h ↦ hCD (Subtype.ext h.symm))).mono_right
        (hVC D)).mono (hOV C) (hOV D)
  let C := genericPoints.component ⟨η, hη⟩
  by_cases hxC : x ∈ (C : Set X)
  · exact Opens.mem_iSup.mpr ⟨none,
      ((genericPoints.isGenericPoint ⟨η, hη⟩).specializes hxC).mem_open W.isOpen hxW⟩
  · have hC : C.val ∈ s := ⟨C.property, hxC⟩
    have heq : (genericPoints.ofComponent ⟨C.val, C.property⟩ : X) = η :=
      congrArg Subtype.val (genericPoints.ofComponent_component ⟨η, hη⟩)
    refine Opens.mem_iSup.mpr ⟨some ⟨C.val, hC⟩, ?_⟩
    -- The member of `A` at `some C` is the neighbourhood `O C` of the generic point of `C`.
    change η ∈ O ⟨C.val, hC⟩
    simpa only [heq] using hηO ⟨C.val, hC⟩

/-- On a scheme with finitely many irreducible components, every point has an affine
neighbourhood containing the generic points of all components. -/
theorem exists_isAffineOpen_mem_and_genericPoints_subset
    (hX : (irreducibleComponents X).Finite) (x : X) :
    ∃ U : X.Opens, IsAffineOpen U ∧ x ∈ U ∧ genericPoints X ⊆ U := by
  obtain ⟨ι, _, W, hW, hdisj, hx, hη⟩ :=
    X.exists_pairwise_disjoint_genericPoints_subset_iSup hX (P := IsAffineOpen)
      (fun _ _ hy ↦ exists_isAffineOpen_mem_and_subset hy) x
  exact ⟨⨆ i, W i, IsAffineOpen.iSup_of_disjoint hW hdisj, hx, hη⟩

/-- Let `P` be a property of opens of a quasi-compact scheme such that every point has a
neighbourhood with property `P` containing the generic points of all components. Then finitely
many opens with property `P` cover the scheme and have dense total intersection. -/
theorem exists_finite_cover_dense_iInter [CompactSpace X] {P : X.Opens → Prop}
    (hP : ∀ x : X, ∃ U : X.Opens, P U ∧ x ∈ U ∧ genericPoints X ⊆ U) :
    ∃ (ι : Type u) (_ : Finite ι) (W : ι → X.Opens), (∀ i, P (W i)) ∧ iSup W = ⊤ ∧
      Dense (⋂ i, (W i : Set X)) := by
  choose U hU hxU hηU using hP
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (fun x ↦ (U x : Set X))
    (fun x ↦ (U x).isOpen) (fun x _ ↦ Set.mem_iUnion.mpr ⟨x, hxU x⟩)
  refine ⟨s, inferInstance, fun x ↦ U x, fun x ↦ hU x, top_unique fun x _ ↦ ?_, ?_⟩
  · obtain ⟨y, hys, hxy⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ x))
    exact Opens.mem_iSup.mpr ⟨⟨y, hys⟩, hxy⟩
  · exact (dense_iff_closure_eq.mpr (genericPoints.closure (X := X))).mono fun η hη ↦
      Set.mem_iInter.mpr fun x ↦ hηU x hη

/-- A quasi-compact scheme with finitely many irreducible components has a finite affine
open cover whose total intersection is dense. This includes every Noetherian scheme. -/
theorem exists_finite_affine_cover_dense_iInter [CompactSpace X]
    (hX : (irreducibleComponents X).Finite) :
    ∃ s : Finset X.affineOpens, (⨆ U ∈ s, U.val) = ⊤ ∧
      Dense (⋂ U ∈ s, (U.val : Set X)) := by
  classical
  obtain ⟨ι, _, W, hW, hcov, hd⟩ := X.exists_finite_cover_dense_iInter (P := IsAffineOpen)
    (X.exists_isAffineOpen_mem_and_genericPoints_subset hX)
  have := Fintype.ofFinite ι
  let s : Finset X.affineOpens := Finset.univ.image fun i ↦ ⟨W i, hW i⟩
  have hs (i : ι) : (⟨W i, hW i⟩ : X.affineOpens) ∈ s :=
    Finset.mem_image_of_mem _ (Finset.mem_univ i)
  refine ⟨s, top_unique ?_, hd.mono ?_⟩
  · rw [← hcov]
    exact iSup_le fun i ↦ le_iSup₂ (f := fun (U : X.affineOpens) (_ : U ∈ s) ↦ U.val) _ (hs i)
  · intro x hx
    simp only [Set.mem_iInter] at hx ⊢
    intro U hU
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hU
    exact hx i

end AlgebraicGeometry.Scheme
