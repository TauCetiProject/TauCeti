/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.AlmostSplit.Endpoints
public import TauCeti.CategoryTheory.AlmostSplit.Kernel.Cokernel
public import TauCeti.CategoryTheory.Exact.YonedaExt.Minimal
import TauCeti.CategoryTheory.AlmostSplit.Kernel.Basic
public import TauCeti.Algebra.Homology.Ext.Realization
import TauCeti.Algebra.Homology.ShortComplex.ShortExact

/-!
# Relative almost split sequences

For an extension-closed, retract-closed full subcategory of an abelian category, a
minimal right almost split map ending at a non-Ext-projective object completes to
an almost split conflation. Dually, a minimal left almost split map starting at a
non-Ext-injective object completes to an almost split conflation.

The sequence is short exact in the ambient category. The two factorization properties
and minimality are internal to the full subcategory, which need not be abelian.
In the induced exact structure, the first term cannot be injective and the last
term cannot be projective.

## References

* M. Auslander and S. O. Smalø, *Almost split sequences in subcategories*, Journal of
  Algebra 69 (1981), 426–454, Theorem 2.4 and its dual.
-/

public section

open CategoryTheory CategoryTheory.Limits TauCeti

universe w v u

namespace CategoryTheory.ShortComplex

variable {C : Type u} [Category.{v} C] [Preadditive C] {P : ObjectProperty C}

/-- An almost split sequence in the full subcategory which is also a kernel–cokernel
pair after inclusion in the ambient category. -/
structure IsRelativeAlmostSplit (S : ShortComplex P.FullSubcategory) : Prop
    extends S.IsAlmostSplit where
  /-- The maps in the ambient category are a kernel and a cokernel of one another. -/
  isKernelCokernelPair_map : IsKernelCokernelPair (S.map P.ι)

variable {S T : ShortComplex P.FullSubcategory}

/-- The included sequence is short exact in the ambient category. -/
theorem IsRelativeAlmostSplit.shortExact_map (h : S.IsRelativeAlmostSplit) :
    (S.map P.ι).ShortExact :=
  have := h.shortExact.exact.hasZeroObject
  have := (P.ι.map_isZero (isZero_zero P.FullSubcategory)).hasZeroObject
  have := h.isKernelCokernelPair_map.hasHomology
  h.isKernelCokernelPair_map.shortExact

/-- Relative almost splitness is invariant under isomorphisms of short complexes. -/
theorem isRelativeAlmostSplit_iff_of_iso (e : S ≅ T) :
    S.IsRelativeAlmostSplit ↔ T.IsRelativeAlmostSplit := by
  have aux {S T : ShortComplex P.FullSubcategory} (i : S ≅ T) (h : S.IsRelativeAlmostSplit) :
      T.IsRelativeAlmostSplit :=
    ⟨isAlmostSplit_of_iso i h.toIsAlmostSplit,
      h.isKernelCokernelPair_map.of_iso (P.ι.mapShortComplex.mapIso i)⟩
  exact ⟨aux e, aux e.symm⟩

/-- In a balanced ambient category, relative almost splitness amounts to ambient short
exactness and the two internal lifting properties. A zero object in the subcategory
suffices to recover the internal short exact sequence. -/
theorem isRelativeAlmostSplit_iff [Balanced C] [HasZeroObject P.FullSubcategory] :
    S.IsRelativeAlmostSplit ↔
      (S.map P.ι).ShortExact ∧ IsLeftAlmostSplit S.f ∧ IsRightAlmostSplit S.g :=
  ⟨fun h ↦ ⟨h.shortExact_map, h.isLeftAlmostSplit_f, h.isRightAlmostSplit_g⟩,
    fun ⟨hS, hf, hg⟩ ↦
      ⟨⟨ShortExact.of_map P.ι hS, hf, hg⟩, IsKernelCokernelPair.of_shortExact hS⟩⟩

/-- The first map is left minimal in the subcategory. -/
theorem IsRelativeAlmostSplit.isLeftMinimal_f (h : S.IsRelativeAlmostSplit) :
    IsLeftMinimal S.f :=
  have hp := IsKernelCokernelPair.of_map P.ι h.isKernelCokernelPair_map
  hp.gIsCokernel.isLeftMinimal_of_isRightAlmostSplit h.isRightAlmostSplit_g

/-- The second map is right minimal in the subcategory. -/
theorem IsRelativeAlmostSplit.isRightMinimal_g (h : S.IsRelativeAlmostSplit) :
    IsRightMinimal S.g :=
  have hp := IsKernelCokernelPair.of_map P.ι h.isKernelCokernelPair_map
  hp.fIsKernel.isRightMinimal_of_isLeftAlmostSplit h.isLeftAlmostSplit_f

end CategoryTheory.ShortComplex

namespace CategoryTheory.ShortComplex

variable {C : Type u} [Category.{v} C] [Abelian C] {P : ObjectProperty C}
  [P.IsClosedUnderExtensions] {S : ShortComplex P.FullSubcategory}

/-- In the induced exact structure, a relative almost split sequence starts at a
noninjective object and ends at a nonprojective object. -/
theorem IsRelativeAlmostSplit.not_isInjective_and_not_isProjective
    (h : S.IsRelativeAlmostSplit) :
    let : P.ContainsZero := by
      obtain ⟨Z, hZ⟩ := h.shortExact.exact.hasZeroObject.zero
      exact ⟨Z.obj, P.ι.map_isZero hZ, Z.property⟩
    let hP := (ExactStructure.isExtensionClosed_abelian_iff P).mpr inferInstance
    let := hP.isClosedUnderIsomorphisms
    let := hP.isClosedUnderBinaryProducts
    let E := (ExactStructure.abelian C).fullSubcategory P hP
    ¬ E.isInjective S.X₁ ∧ ¬ E.isProjective S.X₃ := by
  intro _ _ _ _ E
  have hc : E.Conflation S := by
    simpa only [E, ExactStructure.fullSubcategory_conflation_iff,
      ExactStructure.abelian_conflation] using h.shortExact_map
  exact h.toIsAlmostSplit.not_isInjective_and_not_isProjective hc

variable [P.ContainsZero]

private theorem relative_of_conflation (hS : (S.map P.ι).ShortExact)
    (complete : ∀ [HasZeroObject P.FullSubcategory] [HasBinaryBiproducts P.FullSubcategory]
      (E : ExactStructure P.FullSubcategory), E.Conflation S → S.IsAlmostSplit) :
    S.IsRelativeAlmostSplit := by
  have hP := (ExactStructure.isExtensionClosed_abelian_iff P).mpr inferInstance
  have := hP.isClosedUnderIsomorphisms
  have := hP.isClosedUnderBinaryProducts
  let E := (ExactStructure.abelian C).fullSubcategory P hP
  refine ⟨complete E ?_, IsKernelCokernelPair.of_shortExact hS⟩
  simpa only [E, ExactStructure.fullSubcategory_conflation_iff,
    ExactStructure.abelian_conflation] using hS

/-- In a sequence short exact after inclusion, a minimal right almost split second map
suffices for relative almost splitness. -/
theorem isRelativeAlmostSplit_of_isRightAlmostSplit (hS : (S.map P.ι).ShortExact)
    (hg : IsRightAlmostSplit S.g) (hm : IsRightMinimal S.g) : S.IsRelativeAlmostSplit :=
  relative_of_conflation hS fun E hc ↦ E.isAlmostSplit_of_isRightAlmostSplit hc hg hm

/-- In a sequence short exact after inclusion, a minimal left almost split first map
suffices for relative almost splitness. -/
theorem isRelativeAlmostSplit_of_isLeftAlmostSplit (hS : (S.map P.ι).ShortExact)
    (hf : IsLeftAlmostSplit S.f) (hm : IsLeftMinimal S.f) : S.IsRelativeAlmostSplit :=
  relative_of_conflation hS fun E hc ↦ E.isAlmostSplit_of_isLeftAlmostSplit hc hf hm

end CategoryTheory.ShortComplex

namespace TauCeti

open CategoryTheory.Abelian

variable {C : Type u} [Category.{v} C] [Abelian C] {P : ObjectProperty C}
  [P.IsClosedUnderExtensions] [P.IsStableUnderRetracts] {X Y : P.FullSubcategory}
  {f : X ⟶ Y}

variable [HasExt.{w} C]

/-- A minimal right almost split map to a non-Ext-projective object ends a relative
almost split sequence, with the given map as its deflation. -/
theorem IsRightAlmostSplit.exists_isRelativeAlmostSplit (hf : IsRightAlmostSplit f)
    (hm : IsRightMinimal f) {L : P.FullSubcategory} (he : ¬ Subsingleton (Ext.{w} Y.obj L.obj 1)) :
    ∃ (K : P.FullSubcategory) (i : K ⟶ X) (hi : i ≫ f = 0),
      (ShortComplex.mk i f hi).IsRelativeAlmostSplit := by
  have := ObjectProperty.nonempty_of_prop X.property
  have := not_subsingleton_iff_nontrivial.mp he
  obtain ⟨e, he⟩ := exists_ne (0 : Ext.{w} Y.obj L.obj 1)
  obtain ⟨M, j, p, w, hS, rfl⟩ := e.exists_extClass_eq
  have hn : ¬ IsSplitEpi p := fun hp ↦
    he (hS.extClass_eq_zero_iff_exists_section.mpr ⟨section_ p, IsSplitEpi.id p⟩)
  obtain ⟨hep, hk⟩ := hf.epi_and_prop_kernel hS L.property (Iso.refl _) hn
  let K : P.FullSubcategory := ⟨kernel f.hom, hk⟩
  let i : K ⟶ X := ObjectProperty.homMk (kernel.ι f.hom)
  have hi : i ≫ f = 0 := P.hom_ext (kernel.condition f.hom)
  refine ⟨K, i, hi, ShortComplex.isRelativeAlmostSplit_of_isRightAlmostSplit ?_ hf hm⟩
  exact (ExactStructure.abelian_conflation _).mp
    (ExactStructure.abelian_conflation_of_epi f.hom)

/-- A minimal left almost split map from a non-Ext-injective object starts a relative
almost split sequence, with the given map as its inflation. -/
theorem IsLeftAlmostSplit.exists_isRelativeAlmostSplit (hf : IsLeftAlmostSplit f)
    (hm : IsLeftMinimal f) {N : P.FullSubcategory} (he : ¬ Subsingleton (Ext.{w} N.obj X.obj 1)) :
    ∃ (K : P.FullSubcategory) (p : Y ⟶ K) (hp : f ≫ p = 0),
      (ShortComplex.mk f p hp).IsRelativeAlmostSplit := by
  have := ObjectProperty.nonempty_of_prop X.property
  have := not_subsingleton_iff_nontrivial.mp he
  obtain ⟨e, he⟩ := exists_ne (0 : Ext.{w} N.obj X.obj 1)
  obtain ⟨M, j, q, w, hS, rfl⟩ := e.exists_extClass_eq
  have hn : ¬ IsSplitMono j := fun hj ↦ by
    have := hS.isSplitMono_f_iff_isSplitEpi_g.mp hj
    exact he (hS.extClass_eq_zero_iff_exists_section.mpr ⟨section_ q, IsSplitEpi.id q⟩)
  obtain ⟨hmo, hk⟩ := hf.mono_and_prop_cokernel hS N.property (Iso.refl _) hn
  let K : P.FullSubcategory := ⟨cokernel f.hom, hk⟩
  let p : Y ⟶ K := ObjectProperty.homMk (cokernel.π f.hom)
  have hp : f ≫ p = 0 := P.hom_ext (cokernel.condition f.hom)
  refine ⟨K, p, hp, ShortComplex.isRelativeAlmostSplit_of_isLeftAlmostSplit ?_ hf hm⟩
  exact (ExactStructure.abelian_conflation _).mp
    (ExactStructure.abelian_conflation_of_mono f.hom)

end TauCeti
