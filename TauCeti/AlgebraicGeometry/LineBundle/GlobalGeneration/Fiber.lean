/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import Mathlib.AlgebraicGeometry.Fiber
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyClosed
public import TauCeti.AlgebraicGeometry.Fibers.SubsetOpen
public import TauCeti.AlgebraicGeometry.LineBundle.NonvanishingLocus
public import TauCeti.AlgebraicGeometry.LineBundle.Pullback
import Mathlib.AlgebraicGeometry.AffineScheme
import TauCeti.Topology.Sets.OpenCover

/-!
# Generation by sections on fibres

For a universally closed scheme morphism, the fibres on which a family of sections
generates a line bundle form an open set of the base. The locus commutes with base
change of the family of sections. A finite subfamily suffices on an affine
neighbourhood of each point of this locus.

For any scheme morphism, a section cover of the preimage of a base open gives a
cover by the nonvanishing loci of the restricted sections.
-/

public section

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace
open AlgebraicGeometry.Scheme.Modules

namespace AlgebraicGeometry.Scheme.Modules

universe u

variable {X S : Scheme.{u}} {ι : Type*} (M : X.Modules)
  [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X M]
  (σ : ι → Γ(M, ⊤)) (f : X ⟶ S)

/-- The open set of base points whose fibres are covered by the nonvanishing loci
of the section family. -/
def fiberSectionGenerationLocus [UniversallyClosed f] : S.Opens :=
  f.fiberSubsetOpen (⨆ i, M.nonvanishingLocus (σ i))

/-- The carrier of the generation locus omits the image of the nongeneration locus. -/
@[simp]
theorem coe_fiberSectionGenerationLocus [UniversallyClosed f] :
    (M.fiberSectionGenerationLocus σ f : Set S) =
      (f '' ((↑(⨆ i, M.nonvanishingLocus (σ i)) : Set X)ᶜ))ᶜ :=
  f.coe_fiberSubsetOpen _

/-- A base open lies in the generation locus exactly when its preimage is covered by the
nonvanishing loci of the sections. -/
theorem le_fiberSectionGenerationLocus_iff [UniversallyClosed f] (U : S.Opens) :
    U ≤ M.fiberSectionGenerationLocus σ f ↔ f ⁻¹ᵁ U ≤ ⨆ i, M.nonvanishingLocus (σ i) :=
  f.le_fiberSubsetOpen_iff _ U

/-- The section family generates along a fibre exactly when some section generates at each
point over the base point. -/
@[simp]
theorem mem_fiberSectionGenerationLocus_iff [UniversallyClosed f] (s : S) :
    s ∈ M.fiberSectionGenerationLocus σ f ↔
      ∀ x : X, f x = s → ∃ i, x ∈ M.nonvanishingLocus (σ i) := by
  simp only [fiberSectionGenerationLocus, Scheme.Hom.mem_fiberSubsetOpen, Opens.mem_iSup]

/-- A spanning family of global sections has the same fibrewise generation locus as all global
sections. -/
theorem fiberSectionGenerationLocus_eq_of_span_eq_top [UniversallyClosed f]
    (hspan : Submodule.span Γ(X, ⊤) (Set.range σ) = ⊤) :
    M.fiberSectionGenerationLocus σ f = M.fiberSectionGenerationLocus (fun t ↦ t) f := by
  apply TopologicalSpace.Opens.ext
  rw [coe_fiberSectionGenerationLocus, coe_fiberSectionGenerationLocus,
    iSup_nonvanishingLocus_eq_of_span_eq_top σ hspan]

/-- Membership in the fibrewise generation locus can be tested on the residue-field fibre
using the pulled-back sections. -/
theorem mem_fiberSectionGenerationLocus_iff_iSup_nonvanishingLocus_pullbackSectionsLE_eq_top
    [UniversallyClosed f] (s : S) :
    s ∈ M.fiberSectionGenerationLocus σ f ↔
      (⨆ i, ((pullback (f.fiberι s)).obj M).nonvanishingLocus
        ((f.fiberι s).pullbackSectionsLE M ⊤ ⊤ (f.fiberι s).preimage_top.ge (σ i))) = ⊤ := by
  rw [M.mem_fiberSectionGenerationLocus_iff σ f s]
  simp only [Scheme.Hom.nonvanishingLocus_pullbackSectionsLE_top,
    Opens.iSup_eq_top_iff_forall_exists_mem, Scheme.Hom.mem_preimage]
  constructor
  · intro h x
    have hx : f (f.fiberι s x) = s := by
      have hmem : f.fiberι s x ∈ Set.range (f.fiberι s) := ⟨x, rfl⟩
      rwa [f.range_fiberι s] at hmem
    exact h _ hx
  · intro h x hx
    have hmem : x ∈ Set.range (f.fiberι s) := by
      rw [f.range_fiberι s]
      exact hx
    obtain ⟨z, rfl⟩ := hmem
    exact h z

/-- Under a Cartesian base change, the generation locus of the pulled-back sections is the
preimage of the original locus. -/
theorem fiberSectionGenerationLocus_baseChange
    {X' S' : Scheme.{u}} {f' : X' ⟶ S'} {g : S' ⟶ S} {g' : X' ⟶ X}
    [UniversallyClosed f] (H : IsPullback g' f' f g) :
    letI : UniversallyClosed f' := MorphismProperty.of_isPullback H inferInstance
    ((pullback g').obj M).fiberSectionGenerationLocus
        (fun i ↦ g'.pullbackSectionsLE M ⊤ ⊤ g'.preimage_top.ge (σ i)) f' =
      g ⁻¹ᵁ M.fiberSectionGenerationLocus σ f := by
  have : UniversallyClosed f' := MorphismProperty.of_isPullback H inferInstance
  simp only [fiberSectionGenerationLocus, Scheme.Hom.nonvanishingLocus_pullbackSectionsLE_top,
    ← Scheme.Hom.preimage_iSup]
  exact (f.preimage_fiberSubsetOpen g H _).symm

/-- Over a point of the generation locus, a finite subfamily already generates on the fibre. -/
theorem exists_finset_mem_fiberSectionGenerationLocus [UniversallyClosed f]
    {s : S} (hs : s ∈ M.fiberSectionGenerationLocus σ f) :
    ∃ t : Finset ι, s ∈ M.fiberSectionGenerationLocus (fun i : t ↦ σ i) f := by
  classical
  rw [M.mem_fiberSectionGenerationLocus_iff σ f] at hs
  obtain ⟨t, ht⟩ := (f.isCompact_preimage_singleton s).elim_finite_subcover
    (fun i ↦ (M.nonvanishingLocus (σ i) : Set X))
    (fun i ↦ (M.nonvanishingLocus (σ i)).isOpen)
    (fun x hx ↦ Set.mem_iUnion.mpr (hs x hx))
  refine ⟨t, (M.mem_fiberSectionGenerationLocus_iff _ f s).2 fun x hx ↦ ?_⟩
  obtain ⟨i, hit, hix⟩ := Set.mem_iUnion₂.mp (ht hx)
  exact ⟨⟨i, hit⟩, hix⟩

/-- On an affine neighbourhood of a point of the fibrewise generation locus, a single finite
subfamily generates over the entire neighbourhood. -/
theorem exists_isAffineOpen_le_fiberSectionGenerationLocus [UniversallyClosed f] {s : S}
    (hs : s ∈ M.fiberSectionGenerationLocus σ f) :
    ∃ (t : Finset ι) (U : S.Opens), IsAffineOpen U ∧ s ∈ U ∧
      U ≤ M.fiberSectionGenerationLocus (fun i : t ↦ σ i) f := by
  obtain ⟨t, ht⟩ := M.exists_finset_mem_fiberSectionGenerationLocus σ f hs
  obtain ⟨U, hU, hsU, hle⟩ := exists_isAffineOpen_mem_and_subset ht
  exact ⟨t, U, hU, hsU, hle⟩

/-- If the nonvanishing loci cover the preimage of a base open, the nonvanishing loci of
the restricted sections cover the restricted source. -/
theorem iSup_nonvanishingLocus_pullbackSectionsLE_eq_top_of_preimage_le_iSup
    {U : S.Opens} (hU : f ⁻¹ᵁ U ≤ ⨆ i, M.nonvanishingLocus (σ i)) :
    (⨆ i, ((pullback (f ⁻¹ᵁ U).ι).obj M).nonvanishingLocus
      ((f ⁻¹ᵁ U).ι.pullbackSectionsLE M ⊤ ⊤ (f ⁻¹ᵁ U).ι.preimage_top.ge (σ i))) = ⊤ := by
  simp only [Scheme.Hom.nonvanishingLocus_pullbackSectionsLE_top,
    ← Scheme.Hom.preimage_iSup]
  simpa only [Scheme.Opens.ι_preimage_self, top_le_iff] using (f ⁻¹ᵁ U).ι.preimage_mono hU

/-- Above an open contained in the generation locus, the pulled-back nonvanishing loci
cover the restricted source. -/
theorem iSup_nonvanishingLocus_pullbackSectionsLE_eq_top_of_le_fiberSectionGenerationLocus
    [UniversallyClosed f] {U : S.Opens} (hU : U ≤ M.fiberSectionGenerationLocus σ f) :
    (⨆ i, ((pullback (f ⁻¹ᵁ U).ι).obj M).nonvanishingLocus
      ((f ⁻¹ᵁ U).ι.pullbackSectionsLE M ⊤ ⊤ (f ⁻¹ᵁ U).ι.preimage_top.ge (σ i))) = ⊤ :=
  M.iSup_nonvanishingLocus_pullbackSectionsLE_eq_top_of_preimage_le_iSup σ f
    ((M.le_fiberSectionGenerationLocus_iff σ f U).mp hU)

end AlgebraicGeometry.Scheme.Modules
