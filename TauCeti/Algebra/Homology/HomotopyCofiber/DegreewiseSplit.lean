/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.HomotopyCategory.DegreewiseSplit
public import TauCeti.Algebra.Homology.HomotopyCofiber
import TauCeti.Algebra.Homology.Embedding.Regrade
import TauCeti.Algebra.Homology.HomotopyCategory.MappingCone.Basic

/-!
# Mapping cones and degreewise split sequences

Let `S₁` and `S₂` be short complexes `X₁ ⟶ X₂ ⟶ X₃` of homological complexes in an additive
category which are split in every degree, by splittings that need not commute with the
differentials.

**Cones of maps of sequences.** The mapping cones of the three components of a morphism
`φ : S₁ ⟶ S₂` form a short complex
(`HomologicalComplex.homotopyCofiber.mapShortComplex`), which is again split in every degree
(`HomologicalComplex.homotopyCofiber.mapShortComplexSplitting`). Similarly, for a morphism
`g : F ⟶ X₂` the mapping cones of `g` and of its composite with `X₂ ⟶ X₃` form a degreewise split
sequence `X₁ ⟶ cone g ⟶ cone (g ≫ S.g)`
(`HomologicalComplex.homotopyCofiber.compShortComplexSplitting`).

**Two out of three.** A morphism of complexes is a homotopy equivalence if and only if its mapping
cone is contractible. As a degreewise split sequence gives a distinguished triangle in the homotopy
category, it follows that if two of the three components of `φ` are homotopy equivalences, then so
is the third. This is proved for cochain complexes and for chain complexes indexed by `ℤ`; the
second case is the first after regrading. It does not follow from the corresponding statement for
quasi-isomorphisms, as the complexes are not assumed to be projective or bounded.

## Main results

* `ChainComplex.homotopyEquivalences_τ₁_of_splitting`,
  `ChainComplex.homotopyEquivalences_τ₂_of_splitting`,
  `ChainComplex.homotopyEquivalences_τ₃_of_splitting`: two out of three for the homotopy
  equivalences among the components of a morphism of degreewise split sequences of chain complexes,
  and the same statements in the namespace `CochainComplex`.
* `ChainComplex.homotopyEquivalences_shortComplexF_iff_of_splitting`,
  `ChainComplex.homotopyEquivalences_shortComplexG_iff_of_splitting`: the first (second) map of a
  degreewise split sequence of chain complexes is a homotopy equivalence if and only if the third
  (first) term is contractible.
* `HomologicalComplex.homotopyCofiber.homotopyEquivalences_mapArrowHom`: a morphism of arrows
  consisting of homotopy equivalences induces a homotopy equivalence of mapping cones.
-/

public section

open CategoryTheory Limits HomologicalComplex

namespace HomologicalComplex.homotopyCofiber

variable {C ι : Type*} [Category* C] [Preadditive C] [HasBinaryBiproducts C] {c : ComplexShape ι}
  [DecidableRel c.Rel] (hc : ∀ j, ∃ i, c.Rel i j)

section MapShortComplex

variable {S₁ S₂ : ShortComplex (HomologicalComplex C c)} (φ : S₁ ⟶ S₂)

/-- The short complex `cone φ₁ ⟶ cone φ₂ ⟶ cone φ₃` of the mapping cones of the components of a
morphism `φ` of short complexes of homological complexes. For cochain complexes indexed by `ℤ` it is
also available as `CochainComplex.mappingCone.mapShortComplex`. -/
-- Exposed so that the `simps` lemmas are definitional.
@[expose, simps]
noncomputable def mapShortComplex : ShortComplex (HomologicalComplex C c) where
  X₁ := homotopyCofiber φ.τ₁
  X₂ := homotopyCofiber φ.τ₂
  X₃ := homotopyCofiber φ.τ₃
  f := mapArrowHom φ.τ₁ φ.τ₂ hc (Arrow.homMk S₁.f S₂.f φ.comm₁₂.symm)
  g := mapArrowHom φ.τ₂ φ.τ₃ hc (Arrow.homMk S₁.g S₂.g φ.comm₂₃.symm)
  zero := by
    rw [← mapArrowHom_comp]
    -- The mapping cone is an additive functor on morphisms of complexes.
    exact (congrArg (mapArrowHom φ.τ₁ φ.τ₃ hc) (by ext <;> simp)).trans
      ((arrowFunctor c hc).map_zero (Arrow.mk φ.τ₁) (Arrow.mk φ.τ₃))

/-- The mapping cones of the components of a morphism `φ : S₁ ⟶ S₂` form a sequence which is split
in a degree `i` with successor `j`, if `S₁` is split in degree `j` and `S₂` in degree `i`. -/
noncomputable def mapShortComplexSplitting {i : ι} (hi : c.Rel i (c.next i))
    (σ₁ : (S₁.map (eval C c (c.next i))).Splitting) (σ₂ : (S₂.map (eval C c i)).Splitting) :
    ((mapShortComplex hc φ).map (eval C c i)).Splitting where
  r := fstX φ.τ₂ i _ hi ≫ σ₁.r ≫ inlX φ.τ₁ _ i hi + sndX φ.τ₂ i ≫ σ₂.r ≫ inrX φ.τ₁ i
  s := fstX φ.τ₃ i _ hi ≫ σ₁.s ≫ inlX φ.τ₂ _ i hi + sndX φ.τ₃ i ≫ σ₂.s ≫ inrX φ.τ₂ i
  -- In each field the evaluations in degree `i` are unfolded, by definition, to the maps of cones.
  f_r := by
    have h₁ : S₁.f.f (c.next i) ≫ σ₁.r = 𝟙 _ := σ₁.f_r
    have h₂ : S₂.f.f i ≫ σ₂.r = 𝟙 _ := σ₂.f_r
    change (mapArrowHom φ.τ₁ φ.τ₂ hc (Arrow.homMk S₁.f S₂.f φ.comm₁₂.symm)).f i ≫ _ =
      𝟙 ((homotopyCofiber φ.τ₁).X i)
    apply ext_from_X φ.τ₁ _ _ hi
    · simp [reassoc_of% h₁]
    · simp [reassoc_of% h₂]
  s_g := by
    have h₁ : σ₁.s ≫ S₁.g.f (c.next i) = 𝟙 _ := σ₁.s_g
    have h₂ : σ₂.s ≫ S₂.g.f i = 𝟙 _ := σ₂.s_g
    change _ ≫ (mapArrowHom φ.τ₂ φ.τ₃ hc (Arrow.homMk S₁.g S₂.g φ.comm₂₃.symm)).f i =
      𝟙 ((homotopyCofiber φ.τ₃).X i)
    apply ext_from_X φ.τ₃ _ _ hi
    · simp [reassoc_of% h₁]
    · simp [reassoc_of% h₂]
  id := by
    have h₁ : (σ₁.r ≫ S₁.f.f (c.next i) : S₁.X₂.X (c.next i) ⟶ S₁.X₂.X (c.next i)) +
      (S₁.g.f (c.next i) ≫ σ₁.s : S₁.X₂.X (c.next i) ⟶ S₁.X₂.X (c.next i)) = 𝟙 _ := σ₁.id
    have h₂ : (σ₂.r ≫ S₂.f.f i : S₂.X₂.X i ⟶ S₂.X₂.X i) +
      (S₂.g.f i ≫ σ₂.s : S₂.X₂.X i ⟶ S₂.X₂.X i) = 𝟙 _ := σ₂.id
    change (_ ≫ (mapArrowHom φ.τ₁ φ.τ₂ hc (Arrow.homMk S₁.f S₂.f φ.comm₁₂.symm)).f i :
        (homotopyCofiber φ.τ₂).X i ⟶ (homotopyCofiber φ.τ₂).X i) +
      ((mapArrowHom φ.τ₂ φ.τ₃ hc (Arrow.homMk S₁.g S₂.g φ.comm₂₃.symm)).f i ≫ _ :
        (homotopyCofiber φ.τ₂).X i ⟶ (homotopyCofiber φ.τ₂).X i) = 𝟙 _
    apply ext_from_X φ.τ₂ _ _ hi
    · simpa using h₁ =≫ inlX φ.τ₂ _ i hi
    · simpa using h₂ =≫ inrX φ.τ₂ i

end MapShortComplex

section CompShortComplex

variable {F : HomologicalComplex C c} (S : ShortComplex (HomologicalComplex C c)) (g : F ⟶ S.X₂)

/-- The short complex `X₁ ⟶ cone g ⟶ cone (g ≫ S.g)` of the mapping cones of a morphism `g : F ⟶ X₂`
and of its composite with the second map of a short complex `S`, given by `X₁ ⟶ X₂ ⟶ X₃`. -/
noncomputable abbrev compShortComplex : ShortComplex (HomologicalComplex C c) :=
  ShortComplex.mk (S.f ≫ inr g) (mapArrowHom g (g ≫ S.g) hc (Arrow.homMk (𝟙 F) S.g)) (by simp)

variable {S}

/-- If `S` is split in a degree `i` which has a successor, then so is the sequence
`X₁ ⟶ cone g ⟶ cone (g ≫ S.g)` of mapping cones. -/
noncomputable def compShortComplexSplitting {i : ι} (hi : c.Rel i (c.next i))
    (σ : (S.map (eval C c i)).Splitting) :
    ((compShortComplex hc S g).map (eval C c i)).Splitting where
  r := sndX g i ≫ σ.r
  s := fstX (g ≫ S.g) i _ hi ≫ inlX g _ i hi + sndX (g ≫ S.g) i ≫ σ.s ≫ inrX g i
  f_r := by
    have h : S.f.f i ≫ σ.r = 𝟙 _ := σ.f_r
    simpa using h
  s_g := by
    have h : σ.s ≫ S.g.f i = 𝟙 _ := σ.s_g
    apply ext_from_X (g ≫ S.g) _ _ hi
    · simp
    · simp [reassoc_of% h]
  id := by
    have h : (σ.r ≫ S.f.f i : S.X₂.X i ⟶ S.X₂.X i) +
      (S.g.f i ≫ σ.s : S.X₂.X i ⟶ S.X₂.X i) = 𝟙 _ := σ.id
    apply ext_from_X g _ _ hi
    · simp
    · simpa using h =≫ inrX g i

end CompShortComplex

end HomologicalComplex.homotopyCofiber

namespace CochainComplex

open Pretriangulated HomotopyCategory

variable {C : Type*} [Category* C] [Preadditive C] [HasBinaryBiproducts C] [HasZeroObject C]

variable {S₁ S₂ : ShortComplex (CochainComplex C ℤ)} (φ : S₁ ⟶ S₂)
  (σ₁ : ∀ n, (S₁.map (eval C _ n)).Splitting) (σ₂ : ∀ n, (S₂.map (eval C _ n)).Splitting)
include σ₁ σ₂

/-- The distinguished triangle on the mapping cones of the components of a morphism of degreewise
split sequences. -/
private theorem exists_distinguished_mappingCone :
    ∃ (f : (quotient C _).obj (mappingCone φ.τ₁) ⟶ (quotient C _).obj (mappingCone φ.τ₂))
      (g : (quotient C _).obj (mappingCone φ.τ₂) ⟶ (quotient C _).obj (mappingCone φ.τ₃))
      (h : (quotient C _).obj (mappingCone φ.τ₃) ⟶
        ((quotient C _).obj (mappingCone φ.τ₁))⟦(1 : ℤ)⟧), Triangle.mk f g h ∈ distTriang _ :=
  ⟨_, _, _, trianglehOfDegreewiseSplit_distinguished _ fun n ↦
    homotopyCofiber.mapShortComplexSplitting (fun j ↦ ⟨j - 1, by simp⟩) φ (by simp) (σ₁ _) (σ₂ n)⟩

/-- If the second and third components of a morphism of degreewise split sequences of cochain
complexes are homotopy equivalences, then so is the first. -/
theorem homotopyEquivalences_τ₁_of_splitting (h₂ : homotopyEquivalences _ _ φ.τ₂)
    (h₃ : homotopyEquivalences _ _ φ.τ₃) : homotopyEquivalences _ _ φ.τ₁ := by
  rw [homotopyEquivalences_iff_isZero_quotient_obj_mappingCone] at *
  obtain ⟨_, _, _, h⟩ := exists_distinguished_mappingCone φ σ₁ σ₂
  exact Triangle.isZero₁_of_isZero₂₃ _ h h₂ h₃

/-- If the first and third components of a morphism of degreewise split sequences of cochain
complexes are homotopy equivalences, then so is the second. -/
theorem homotopyEquivalences_τ₂_of_splitting (h₁ : homotopyEquivalences _ _ φ.τ₁)
    (h₃ : homotopyEquivalences _ _ φ.τ₃) : homotopyEquivalences _ _ φ.τ₂ := by
  rw [homotopyEquivalences_iff_isZero_quotient_obj_mappingCone] at *
  obtain ⟨_, _, _, h⟩ := exists_distinguished_mappingCone φ σ₁ σ₂
  exact Triangle.isZero₂_of_isZero₁₃ _ h h₁ h₃

/-- If the first and second components of a morphism of degreewise split sequences of cochain
complexes are homotopy equivalences, then so is the third. -/
theorem homotopyEquivalences_τ₃_of_splitting (h₁ : homotopyEquivalences _ _ φ.τ₁)
    (h₂ : homotopyEquivalences _ _ φ.τ₂) : homotopyEquivalences _ _ φ.τ₃ := by
  rw [homotopyEquivalences_iff_isZero_quotient_obj_mappingCone] at *
  obtain ⟨_, _, _, h⟩ := exists_distinguished_mappingCone φ σ₁ σ₂
  exact Triangle.isZero₃_of_isZero₁₂ _ h h₁ h₂

end CochainComplex

namespace ChainComplex

open ComplexShape

variable {C : Type*} [Category* C] [Preadditive C] [HasBinaryBiproducts C] [HasZeroObject C]

section ShortComplex

variable {S : ShortComplex (ChainComplex C ℤ)} (σ : ∀ n, (S.map (eval C _ n)).Splitting)
include σ

/-- The first map of a degreewise split sequence of chain complexes is a homotopy equivalence if and
only if the third term is contractible. -/
theorem homotopyEquivalences_shortComplexF_iff_of_splitting :
    homotopyEquivalences _ _ S.f ↔ Nonempty (Homotopy (𝟙 S.X₃) 0) := by
  rw [← homotopyEquivalences_restrictionMap_iff 0, ← nonempty_homotopy_id_zero_restriction_iff 0]
  exact CochainComplex.homotopyEquivalences_shortComplexF_iff_of_splitting _
    ((embeddingUpIntDownIntSub 0).splittingRestriction σ)

/-- The second map of a degreewise split sequence of chain complexes is a homotopy equivalence if
and only if the first term is contractible. -/
theorem homotopyEquivalences_shortComplexG_iff_of_splitting :
    homotopyEquivalences _ _ S.g ↔ Nonempty (Homotopy (𝟙 S.X₁) 0) := by
  rw [← homotopyEquivalences_restrictionMap_iff 0, ← nonempty_homotopy_id_zero_restriction_iff 0]
  exact CochainComplex.homotopyEquivalences_shortComplexG_iff_of_splitting _
    ((embeddingUpIntDownIntSub 0).splittingRestriction σ)

end ShortComplex

variable {S₁ S₂ : ShortComplex (ChainComplex C ℤ)} (φ : S₁ ⟶ S₂)
  (σ₁ : ∀ n, (S₁.map (eval C _ n)).Splitting) (σ₂ : ∀ n, (S₂.map (eval C _ n)).Splitting)
include σ₁ σ₂

/-- If the second and third components of a morphism of degreewise split sequences of chain
complexes are homotopy equivalences, then so is the first. -/
theorem homotopyEquivalences_τ₁_of_splitting (h₂ : homotopyEquivalences _ _ φ.τ₂)
    (h₃ : homotopyEquivalences _ _ φ.τ₃) : homotopyEquivalences _ _ φ.τ₁ :=
  (homotopyEquivalences_restrictionMap_iff 0 _).1 <|
    CochainComplex.homotopyEquivalences_τ₁_of_splitting
      (((embeddingUpIntDownIntSub 0).restrictionFunctor C).mapShortComplex.map φ)
      ((embeddingUpIntDownIntSub 0).splittingRestriction σ₁)
      ((embeddingUpIntDownIntSub 0).splittingRestriction σ₂)
      ((homotopyEquivalences_restrictionMap_iff 0 _).2 h₂)
      ((homotopyEquivalences_restrictionMap_iff 0 _).2 h₃)

/-- If the first and third components of a morphism of degreewise split sequences of chain
complexes are homotopy equivalences, then so is the second. -/
theorem homotopyEquivalences_τ₂_of_splitting (h₁ : homotopyEquivalences _ _ φ.τ₁)
    (h₃ : homotopyEquivalences _ _ φ.τ₃) : homotopyEquivalences _ _ φ.τ₂ :=
  (homotopyEquivalences_restrictionMap_iff 0 _).1 <|
    CochainComplex.homotopyEquivalences_τ₂_of_splitting
      (((embeddingUpIntDownIntSub 0).restrictionFunctor C).mapShortComplex.map φ)
      ((embeddingUpIntDownIntSub 0).splittingRestriction σ₁)
      ((embeddingUpIntDownIntSub 0).splittingRestriction σ₂)
      ((homotopyEquivalences_restrictionMap_iff 0 _).2 h₁)
      ((homotopyEquivalences_restrictionMap_iff 0 _).2 h₃)

/-- If the first and second components of a morphism of degreewise split sequences of chain
complexes are homotopy equivalences, then so is the third. -/
theorem homotopyEquivalences_τ₃_of_splitting (h₁ : homotopyEquivalences _ _ φ.τ₁)
    (h₂ : homotopyEquivalences _ _ φ.τ₂) : homotopyEquivalences _ _ φ.τ₃ :=
  (homotopyEquivalences_restrictionMap_iff 0 _).1 <|
    CochainComplex.homotopyEquivalences_τ₃_of_splitting
      (((embeddingUpIntDownIntSub 0).restrictionFunctor C).mapShortComplex.map φ)
      ((embeddingUpIntDownIntSub 0).splittingRestriction σ₁)
      ((embeddingUpIntDownIntSub 0).splittingRestriction σ₂)
      ((homotopyEquivalences_restrictionMap_iff 0 _).2 h₁)
      ((homotopyEquivalences_restrictionMap_iff 0 _).2 h₂)

end ChainComplex

namespace HomologicalComplex.homotopyCofiber

variable {C : Type*} [Category* C] [Preadditive C] [HasBinaryBiproducts C] [HasZeroObject C]
  {F G F' G' : ChainComplex C ℤ} (φ : F ⟶ G) (φ' : F' ⟶ G')

/-- **Maps of mapping cones preserve homotopy equivalences.** If a morphism of arrows `α` from
`φ : F ⟶ G` to `φ' : F' ⟶ G'` consists of homotopy equivalences of chain complexes, the induced map
`homotopyCofiber φ ⟶ homotopyCofiber φ'` of mapping cones is a homotopy equivalence. -/
theorem homotopyEquivalences_mapArrowHom (α : Arrow.mk φ ⟶ Arrow.mk φ')
    (hl : homotopyEquivalences _ _ α.left) (hr : homotopyEquivalences _ _ α.right) :
    homotopyEquivalences _ _ (mapArrowHom φ φ' (fun j ↦ ⟨j + 1, rfl⟩) α) := by
  have hc (j : ℤ) : ∃ i, (ComplexShape.down ℤ).Rel i j := ⟨j + 1, rfl⟩
  have hc' (i : ℤ) : (ComplexShape.down ℤ).Rel i ((ComplexShape.down ℤ).next i) := by simp
  -- As for quasi-isomorphisms (`quasiIso_mapArrowHom`), the third terms of the sequences
  -- `G ⟶ cone φ ⟶ cone (F ⟶ 0)` are compared through the contractible cones of `𝟙 F` and `𝟙 F'`.
  have h₃ : homotopyEquivalences _ _ (coneShortComplexMap φ φ' hc α).τ₃ := by
    refine ChainComplex.homotopyEquivalences_τ₃_of_splitting
      (coneShortComplexMap (𝟙 F) (𝟙 F') hc (Arrow.homMk α.left α.left))
      (fun i ↦ coneShortComplexSplitting (𝟙 F) hc i (hc' i))
      (fun i ↦ coneShortComplexSplitting (𝟙 F') hc i (hc' i)) hl ?_
    rw [← isIso_quotient_map_iff_homotopyEquivalences]
    exact ((HomotopyCategory.isZero_quotient_obj_iff _).2 ⟨homotopyToZeroOfId F hc⟩).isIso
      ((HomotopyCategory.isZero_quotient_obj_iff _).2 ⟨homotopyToZeroOfId F' hc⟩) _
  exact ChainComplex.homotopyEquivalences_τ₂_of_splitting (coneShortComplexMap φ φ' hc α)
    (fun i ↦ coneShortComplexSplitting φ hc i (hc' i))
    (fun i ↦ coneShortComplexSplitting φ' hc i (hc' i)) hr h₃

end HomologicalComplex.homotopyCofiber
