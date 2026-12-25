/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Embedding.ExtendHomology.Sequence
public import TauCeti.AlgebraicTopology.Cohomology.Twisted.Direct.Triple
public import TauCeti.CategoryTheory.Subobject.Cokernel
import TauCeti.Algebra.Homology.Embedding.ExtendSubobject

/-!
# The filtration of cochains with local coefficients by subspaces

Let `L` be a local coefficient system on a space `Y` and `X : ℤ → Set Y` a family of subsets, for
instance the preimages of the skeleta of a CW complex under a map to it. The singular cochains of
`Y` with values in `L` (`TauCeti.LocalCoefficientSystem.cochainComplex`) are filtered by the
cochains of the pairs `(Y, X q)`, that is, by the cochains vanishing on the simplices of `X q`
(`TauCeti.LocalCoefficientSystem.cochainFiltration`,
`TauCeti.LocalCoefficientSystem.mem_range_cochainFiltration_arrow_iff`). As in the filtration
`TauCeti.singularCochainFiltration` of cochains with constant coefficients, the cochain complexes
are reindexed along `ℕ ⊆ ℤ`, and the filtration decreases as `X q` grows.

For `X a ⊆ X b`, restriction to `X b` identifies the quotient of the stage at `a` by the stage at
`b` with the cochains of the pair `(X b, X a)` with values in the restriction of `L` to `X b`
(`TauCeti.LocalCoefficientSystem.cochainFiltrationCokernelIso`), because the cochain sequence of
the triple `(Y, X b, X a)` is short exact. The fibres of `L` are arbitrary modules over an arbitrary
ring.

Maps of filtered spaces are treated in
`TauCeti.AlgebraicTopology.Cohomology.Twisted.Direct.FilteredSpace.Map`, the spectral sequence in
`TauCeti.AlgebraicTopology.Cohomology.Twisted.Direct.FilteredSpace.SpectralSequence`. The filtration
of the chains with coefficients in `L` is `TauCeti.LocalCoefficientSystem.twistedChainFiltration`.

## Main definitions

* `TauCeti.LocalCoefficientSystem.cochainFiltration L X`: the filtration.
* `TauCeti.LocalCoefficientSystem.cochainFiltrationIso`: its stages are the cochains of the pairs
  `(Y, X q)`.
* `TauCeti.LocalCoefficientSystem.cochainFiltrationCokernelIso`: its quotients are the cochains of
  the pairs `(X b, X a)`.

## Main results

* `TauCeti.LocalCoefficientSystem.mem_range_cochainFiltration_arrow_iff`: a cochain lies in the
  stage at `q` exactly when it vanishes on the simplices of `X q`.

## References

* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Section 3.H.
* J. McCleary, *A User's Guide to Spectral Sequences*, 2nd ed., Cambridge University Press, 2001,
  Section 2.2 and Chapter 5.
-/

public section

noncomputable section

open CategoryTheory Limits HomologicalComplex
open scoped Simplicial

universe u v w

namespace TauCeti.LocalCoefficientSystem

variable {R : Type u} [Ring R] {Y : TopCat.{v}} (L : LocalCoefficientSystem.{u, v, max v w} R Y)
  (X : ℤ → Set Y)

/-- The inclusion of the cochains of `Y` relative to `X q` with values in `L` into the cochains of
`Y` with values in `L`, with both cochain complexes reindexed along `ℕ ⊆ ℤ`. -/
def cochainFiltrationι (q : ℤ) :
    ((TopPair.ofSubset (X q)).directCochainComplex L).extend ComplexShape.embeddingUpNat ⟶
      L.cochainComplex.extend ComplexShape.embeddingUpNat :=
  extendMap ((TopPair.ofSubset (X q)).directCochainComplexι L) _

/-- The inclusion of the cochains relative to `X q` is `TopPair.directCochainComplexι` of the pair
`(Y, X q)`, reindexed. -/
lemma cochainFiltrationι_def (q : ℤ) :
    cochainFiltrationι L X q =
      extendMap ((TopPair.ofSubset (X q)).directCochainComplexι L) ComplexShape.embeddingUpNat :=
  (rfl)

/-- The cochains relative to `X q` form a subcomplex of the cochains of `Y`, also after
reindexing. -/
instance (q : ℤ) : Mono (cochainFiltrationι L X q) := by
  rw [cochainFiltrationι_def]
  exact mono_extendMap _ _

/-- **The filtration of cochains with local coefficients by subspaces.** The stage at `q` consists
of the cochains of `Y` with values in `L` which vanish on the simplices of `X q`; the cochain
complexes are reindexed along `ℕ ⊆ ℤ`. It decreases as `X q` grows. -/
def cochainFiltration (q : ℤ) :
    Subobject (L.cochainComplex.extend ComplexShape.embeddingUpNat) :=
  Subobject.mk (cochainFiltrationι L X q)

/-- The stage of the filtration at `q` is the subobject given by the inclusion of the cochains
relative to `X q`. -/
lemma cochainFiltration_def (q : ℤ) :
    cochainFiltration L X q = Subobject.mk (cochainFiltrationι L X q) :=
  (rfl)

/-- The stage of the filtration at `q` is the reindexed complex of cochains of the pair
`(Y, X q)`. -/
def cochainFiltrationIso (q : ℤ) :
    (cochainFiltration L X q : CochainComplex (ModuleCat.{max v w} R) ℤ) ≅
      ((TopPair.ofSubset (X q)).directCochainComplex L).extend ComplexShape.embeddingUpNat :=
  Subobject.underlyingIso (cochainFiltrationι L X q)

/-- The identification of the stage at `q` with relative cochains is compatible with the
inclusions into the cochains of `Y`. -/
@[reassoc (attr := simp)]
lemma cochainFiltrationIso_hom_comp_cochainFiltrationι (q : ℤ) :
    (cochainFiltrationIso L X q).hom ≫ cochainFiltrationι L X q = (cochainFiltration L X q).arrow :=
  Subobject.underlyingIso_hom_comp_eq_mk _

/-- **A cochain vanishes on `X q` exactly when it lies in the stage of the filtration at `q`.** A
cochain `c` of degree `m` of `Y` with values in `L`, read in degree `n = m` of the reindexed
complex, lies in the stage at `q` exactly when `c` vanishes on every singular `m`-simplex of `Y`
with image in `X q`. -/
theorem mem_range_cochainFiltration_arrow_iff (q : ℤ) {m : ℕ} {n : ℤ}
    (hn : ComplexShape.embeddingUpNat.f m = n)
    (c : (L.cochainComplex.extend ComplexShape.embeddingUpNat).X n) :
    c ∈ LinearMap.range ((cochainFiltration L X q).arrow.f n).hom ↔
      ∀ σ : (TopCat.toSSet.obj Y) _⦋m⦌, Set.range (Y.toSSetObjEquiv _ σ) ⊆ X q →
        cochainComplexEval L m σ ((L.cochainComplex.extendXIso _ hn).hom c) = 0 := by
  rw [← cochainFiltrationIso_hom_comp_cochainFiltrationι, HomologicalComplex.comp_f,
    ModuleCat.hom_comp, LinearMap.range_comp_of_range_eq_top _ (ModuleCat.range_eq_top_of_epi _),
    cochainFiltrationι_def]
  refine (HomologicalComplex.mem_range_extendMap_f_iff _ _ hn c).trans <|
    ((TopPair.ofSubset (X q)).exists_directCochainComplexι_f_apply_eq_iff L m _).trans ?_
  refine ⟨fun h σ hσ ↦ ?_, fun h σ ↦ h _ ?_⟩
  · obtain ⟨τ, rfl⟩ :=
      ((TopPair.ofSubset (X q)).isEmbedding_map.isInducing.mem_range_toSSet_map_app_iff _ σ).2
        (by rwa [TopPair.range_ofSubset_map])
    exact h τ
  · have := ((TopPair.ofSubset (X q)).isEmbedding_map.isInducing.mem_range_toSSet_map_app_iff _
      ((TopCat.toSSet.map (TopPair.ofSubset (X q)).map).app _ σ)).1 ⟨σ, rfl⟩
    rwa [TopPair.range_ofSubset_map] at this

variable {X}

/-- For `X a ⊆ X b`, the inclusion of the cochains relative to `X b` into the cochains of `Y`
factors through the inclusion `C*(Y, X b; L) ⟶ C*(Y, X a; L)` of the triple `(Y, X b, X a)`. -/
@[simp, reassoc]
lemma extendMap_directCochainComplexTotalToOuter_comp_cochainFiltrationι {a b : ℤ}
    (hab : X a ⊆ X b) :
    extendMap ((TopTriple.ofSubset hab).directCochainComplexTotalToOuter L)
        ComplexShape.embeddingUpNat ≫ cochainFiltrationι L X a = cochainFiltrationι L X b := by
  rw [cochainFiltrationι_def, cochainFiltrationι_def]
  -- The pairs of the triple `(Y, X b, X a)` are `(Y, X b)` and `(Y, X a)` only up to definitional
  -- unfolding, here and below, so equations are composed with `exact` rather than by `rw`.
  exact (extendMap_comp _ _ _).symm.trans <| congrArg (extendMap · _)
    ((TopTriple.ofSubset hab).directCochainComplexTotalToOuter_comp_directCochainComplexι L)

/-- The filtration of cochains is antitone in the subsets. -/
lemma cochainFiltration_anti {a b : ℤ} (hab : X a ⊆ X b) :
    cochainFiltration L X b ≤ cochainFiltration L X a :=
  Subobject.mk_le_mk_of_comm _
    (extendMap_directCochainComplexTotalToOuter_comp_cochainFiltrationι L hab)

/-- Under the relative identifications the inclusion is induced by the triple of subsets. -/
@[reassoc]
lemma ofLE_comp_cochainFiltrationIso_hom {a b : ℤ} (hab : X a ⊆ X b) :
    Subobject.ofLE _ _ (cochainFiltration_anti L hab) ≫ (cochainFiltrationIso L X a).hom =
      (cochainFiltrationIso L X b).hom ≫
        extendMap ((TopTriple.ofSubset hab).directCochainComplexTotalToOuter L)
          ComplexShape.embeddingUpNat := by
  apply (cancel_mono (cochainFiltrationι L X a)).mp
  -- The outer and total pairs reduce to the corresponding pairs of subsets.
  erw [Category.assoc, cochainFiltrationIso_hom_comp_cochainFiltrationι,
    Subobject.ofLE_arrow, Category.assoc,
    extendMap_directCochainComplexTotalToOuter_comp_cochainFiltrationι L hab,
    cochainFiltrationIso_hom_comp_cochainFiltrationι]

/-- An increasing family of subsets gives a decreasing filtration of cochains. -/
lemma antitone_cochainFiltration (hX : Monotone X) : Antitone (cochainFiltration L X) :=
  fun _ _ h ↦ cochainFiltration_anti L (hX h)

/-- The stage of the filtration at an empty subset is everything. -/
@[simp]
lemma cochainFiltration_eq_top {a : ℤ} (ha : X a = ∅) : cochainFiltration L X a = ⊤ := by
  have : IsEmpty (X a) := by rw [ha]; exact Set.isEmpty_coe_sort.2 rfl
  -- There are no simplices in `X a`, so every cochain of `Y` vanishes on them.
  have hz : cochainComplexPullback (TopPair.ofSubset (X a)).map L = 0 := by
    ext n c : 3
    exact cochainComplex_ext _ fun σ ↦ isEmptyElim (α := X a) (initialVertex σ).as
  have : IsIso ((TopPair.ofSubset (X a)).directCochainComplexι L) :=
    KernelFork.IsLimit.isIso_ι _
      ((TopPair.ofSubset (X a)).isLimitKernelForkDirectCochainComplexι L) hz
  have : IsIso (cochainFiltrationι L X a) := by
    rw [cochainFiltrationι_def]
    infer_instance
  exact Subobject.mk_eq_top_of_isIso _

/-- The stage of the filtration at the whole space is zero. -/
@[simp]
lemma cochainFiltration_eq_bot {b : ℤ} (hb : X b = Set.univ) : cochainFiltration L X b = ⊥ := by
  refine Subobject.mk_eq_bot_iff_zero.2 ?_
  rw [cochainFiltrationι_def, hb, TopPair.directCochainComplexι_ofSubset_univ, extendMap_zero]

/-- **The quotients of the filtration are the cochains of pairs.** For `X a ⊆ X b`, the quotient of
the cochains of `Y` relative to `X a` by those relative to `X b` is the complex of cochains of the
pair `(X b, X a)` with values in the restriction of `L` to `X b`, reindexed along `ℕ ⊆ ℤ`. The
isomorphism is induced by restriction of cochains to `X b`
(`TauCeti.LocalCoefficientSystem.π_cochainFiltrationCokernelIso_hom`). -/
def cochainFiltrationCokernelIso {a b : ℤ} (hab : X a ⊆ X b) :
    cokernel (Subobject.ofLE _ _ (cochainFiltration_anti L hab)) ≅
      ((TopPair.ofInclusion hab).directCochainComplex
        ((TopPair.ofSubset (X b)).subspaceSystem L)).extend ComplexShape.embeddingUpNat :=
  Subobject.cokernelOfLEMkIso (cochainFiltrationι L X b) (cochainFiltrationι L X a) _
    (extendMap_directCochainComplexTotalToOuter_comp_cochainFiltrationι L hab)
    (((TopTriple.ofSubset hab).shortExact_directCochainComplexShortComplex L).extend
      ComplexShape.embeddingUpNat).gIsCokernel

/-- The identification of the quotient of the stages at `a` and `b` with the cochains of the pair
`(X b, X a)` is induced by the restriction of the cochains of `Y` relative to `X a` to `X b`. -/
@[reassoc (attr := simp)]
lemma π_cochainFiltrationCokernelIso_hom {a b : ℤ} (hab : X a ⊆ X b) :
    cokernel.π _ ≫ (cochainFiltrationCokernelIso L hab).hom =
      (cochainFiltrationIso L X a).hom ≫
        extendMap (TopPair.directCochainComplexMap
          (TopTriple.innerToTotal.app (TopTriple.ofSubset hab)) L) ComplexShape.embeddingUpNat :=
  Subobject.π_cokernelOfLEMkIso_hom (cochainFiltrationι L X b) (cochainFiltrationι L X a) _
    (extendMap_directCochainComplexTotalToOuter_comp_cochainFiltrationι L hab)
    (((TopTriple.ofSubset hab).shortExact_directCochainComplexShortComplex L).extend
      ComplexShape.embeddingUpNat).gIsCokernel

end TauCeti.LocalCoefficientSystem
