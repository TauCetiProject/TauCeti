/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.HomotopyCofiber

/-!
# Mapping cones and degreewise split sequences

Let `S₁` and `S₂` be short complexes `X₁ ⟶ X₂ ⟶ X₃` of homological complexes in an additive
category which are split in every degree, by splittings that need not commute with the
differentials. The mapping cones of the three components of a morphism `φ : S₁ ⟶ S₂` form a short
complex, which is again split in every degree. Similarly, for a morphism `g : F ⟶ X₂` the mapping
cones of `g` and of its composite with `X₂ ⟶ X₃` form a degreewise split sequence
`X₁ ⟶ cone g ⟶ cone (g ≫ S.g)`.

The consequences for homotopy equivalences are in
`TauCeti.Algebra.Homology.HomotopyCategory.DegreewiseSplit`.

## Main definitions

* `HomologicalComplex.homotopyCofiber.mapShortComplex`: the short complex of the mapping cones of
  the components of `φ`, and `HomologicalComplex.homotopyCofiber.mapShortComplexSplitting`: its
  splitting in each degree.
* `HomologicalComplex.homotopyCofiber.compShortComplex`: the short complex
  `X₁ ⟶ cone g ⟶ cone (g ≫ S.g)`, and
  `HomologicalComplex.homotopyCofiber.compShortComplexSplitting`: its splitting in each degree.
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

section

variable {i : ι} (hi : c.Rel i (c.next i)) (σ₁ : (S₁.map (eval C c (c.next i))).Splitting)
  (σ₂ : (S₂.map (eval C c i)).Splitting)

/-- The retraction of `mapShortComplexSplitting` is given by those of `S₁` and `S₂` on the two
summands of the mapping cone. -/
@[simp]
theorem mapShortComplexSplitting_r :
    (mapShortComplexSplitting hc φ hi σ₁ σ₂).r =
      fstX φ.τ₂ i _ hi ≫ σ₁.r ≫ inlX φ.τ₁ _ i hi + sndX φ.τ₂ i ≫ σ₂.r ≫ inrX φ.τ₁ i :=
  (rfl)

/-- The section of `mapShortComplexSplitting` is given by those of `S₁` and `S₂` on the two
summands of the mapping cone. -/
@[simp]
theorem mapShortComplexSplitting_s :
    (mapShortComplexSplitting hc φ hi σ₁ σ₂).s =
      fstX φ.τ₃ i _ hi ≫ σ₁.s ≫ inlX φ.τ₂ _ i hi + sndX φ.τ₃ i ≫ σ₂.s ≫ inrX φ.τ₂ i :=
  (rfl)

end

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
    simpa using σ.f_r
  s_g := by
    have h : σ.s ≫ S.g.f i = 𝟙 _ := by simpa using σ.s_g
    apply ext_from_X (g ≫ S.g) _ _ hi
    · simp
    · simp [reassoc_of% h]
  id := by
    have h : (σ.r ≫ S.f.f i : S.X₂.X i ⟶ S.X₂.X i) +
      (S.g.f i ≫ σ.s : S.X₂.X i ⟶ S.X₂.X i) = 𝟙 _ := by simpa using σ.id
    apply ext_from_X g _ _ hi
    · simp
    · simpa using h =≫ inrX g i

section

variable {i : ι} (hi : c.Rel i (c.next i)) (σ : (S.map (eval C c i)).Splitting)

/-- The retraction of `compShortComplexSplitting` is that of `S` on the summand `X₂`. -/
@[simp]
theorem compShortComplexSplitting_r :
    (compShortComplexSplitting hc g hi σ).r = sndX g i ≫ σ.r :=
  (rfl)

/-- The section of `compShortComplexSplitting` is the identity on the summand `F` and the section of
`S` on the summand `X₃`. -/
@[simp]
theorem compShortComplexSplitting_s :
    (compShortComplexSplitting hc g hi σ).s =
      fstX (g ≫ S.g) i _ hi ≫ inlX g _ i hi + sndX (g ≫ S.g) i ≫ σ.s ≫ inrX g i :=
  (rfl)

end

end CompShortComplex

end HomologicalComplex.homotopyCofiber
