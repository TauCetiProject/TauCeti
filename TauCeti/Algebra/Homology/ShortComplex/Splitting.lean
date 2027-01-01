/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.ShortComplex.Exact
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.CategoryTheory.Linear.Basic
public import Mathlib.CategoryTheory.Retract
public import TauCeti.CategoryTheory.ObjectProperty.Stably

/-!
# Splittings and their canonical biproduct comparisons

For a split short complex `X₁ ⟶ X₂ ⟶ X₃` with retraction `r` and section `s`, a morphism out of
`X₂` which vanishes on `X₁` factors through the projection `g` via the section `s`, and dually a
morphism into `X₂` which vanishes after `g` factors through the inclusion `f` via the retraction
`r`. Both factorizations follow from the splitting identity `r ≫ f + g ≫ s = 𝟙 X₂`.
The canonical biproduct comparison sends the inclusion `f` to `biprod.inl`.

In an `R`-linear category, if a scalar `a` kills both outer terms, the splitting identity gives
`a • 𝟙 X₂ = 0`. Conversely, if `a` kills the middle term, the identities `f ≫ r = 𝟙 X₁` and
`s ≫ g = 𝟙 X₃` show that it kills both outer terms. This equivalence applies to natural and
integer multiples in any preadditive category.

For a split short complex of homological complexes, the homology of the outer terms is a retract
of that of the middle term, so the outer terms are exact wherever the middle term is (assuming
only that the relevant outer homology exists).

Let `P` be a property of objects which is closed under isomorphisms and under cancellation of
biproduct summands. If the middle term of a split short complex and one of its outer terms satisfy
`P`, then so does the other outer term.

Gaussian elimination produces splittings. If a morphism `φ` out of a biproduct `P ⊞ Q` restricts
to an isomorphism on `P`, then `φ` is a split epimorphism whose kernel is `Q`; dually, if a
morphism into `P ⊞ Q` has an isomorphism as its component in `Q`, then it is a split monomorphism
whose cokernel is `P`. For complexes, the mapping cones of such maps are then homotopy equivalent
to `Q` shifted by one and to `P` (see
`TauCeti.Algebra.Homology.HomotopyCategory.MappingCone.Basic` and
`TauCeti.Algebra.Homology.HomotopyCofiber`).

## Main results

* `CategoryTheory.ShortComplex.Splitting.binaryBicone`,
  `CategoryTheory.ShortComplex.Splitting.isBilimitBinaryBicone` and
  `CategoryTheory.ShortComplex.Splitting.isLimitBinaryFan`: the middle term of a split short
  complex is a binary biproduct, in particular a binary product, of the outer terms.
* `CategoryTheory.ShortComplex.Splitting.f_isoBinaryBiproduct_hom`: the inclusion under the
  canonical biproduct comparison.
* `CategoryTheory.ShortComplex.Splitting.ofRetract`: a retract of a split short complex is split.
* `CategoryTheory.ShortComplex.Splitting.ofSuccAbove`: one summand of a finite biproduct and the
  biproduct of the others form a split short complex.
* `CategoryTheory.ShortComplex.Splitting.ofBicone`: a finite biproduct of split short complexes is
  split.
* `CategoryTheory.ShortComplex.Splitting.ofIsIsoInlComp` and
  `CategoryTheory.ShortComplex.Splitting.ofIsIsoCompSnd`: Gaussian elimination, the splittings of
  a morphism out of, respectively into, a biproduct with an invertible component.
* `CategoryTheory.ShortComplex.Splitting.g_s_comp_eq_of_f_comp_eq_zero`: if `S.f ≫ k = 0`, then
  `S.g ≫ s.s ≫ k = k`.
* `CategoryTheory.ShortComplex.Splitting.comp_r_f_eq_of_comp_g_eq_zero`: if `k ≫ S.g = 0`, then
  `k ≫ s.r ≫ S.f = k`.
* `CategoryTheory.ShortComplex.Splitting.smul_id_X₂_eq_zero_iff`: in an `R`-linear category, a
  scalar kills the middle term if and only if it kills both outer terms.
* `CategoryTheory.ShortComplex.Splitting.comp_s_hom_comp_g_hom_of_comp_f_hom_eq_zero`: a linear
  map out of the middle module that vanishes on the first factors through the projection.
* `CategoryTheory.ShortComplex.Splitting.exactAt_X₁`,
  `CategoryTheory.ShortComplex.Splitting.exactAt_X₃`,
  `CategoryTheory.ShortComplex.Splitting.acyclic_X₁` and
  `CategoryTheory.ShortComplex.Splitting.acyclic_X₃`: the outer terms of a split short complex of
  homological complexes are exact (or acyclic) when the middle term is.
* `HomologicalComplex.cokernelSequenceSplitting`: the cokernel sequence of a morphism of homological
  complexes with a retraction in every degree is split in every degree.
* `CategoryTheory.ObjectProperty.prop_X₁_of_splitting` and
  `CategoryTheory.ObjectProperty.prop_X₃_of_splitting`: cancellation in a split short complex.

## References

* D. Bar-Natan, *Fast Khovanov homology computations*, J. Knot Theory Ramifications 16 (2007),
  243--255, Lemma 4.2 (Gaussian elimination).

## Implementation notes

The module version is stated for linear maps rather than as an instance of the categorical one
because its target module may live in any universe, for instance the ring itself when the modules
of the short complex live in a different universe.
-/

public section

open CategoryTheory Limits

namespace CategoryTheory.ShortComplex.Splitting

section Preadditive

variable {C : Type*} [Category* C] [Preadditive C] {S : ShortComplex C}

/-- A morphism out of the middle term of a split short complex which vanishes on the first term
factors through the projection via the section. -/
@[reassoc]
theorem g_s_comp_eq_of_f_comp_eq_zero (s : S.Splitting) {Y : C} (k : S.X₂ ⟶ Y)
    (hk : S.f ≫ k = 0) : S.g ≫ s.s ≫ k = k := by
  simp [s.g_s_assoc, hk]

/-- A morphism into the middle term of a split short complex which vanishes after the projection
factors through the inclusion via the retraction. -/
@[reassoc]
theorem comp_r_f_eq_of_comp_g_eq_zero (s : S.Splitting) {Y : C} (k : Y ⟶ S.X₂)
    (hk : k ≫ S.g = 0) : k ≫ s.r ≫ S.f = k := by
  simp [s.r_f, reassoc_of% hk]

/-- In an `R`-linear category, a scalar kills the middle term of a split short complex if and only
if it kills both outer terms. In particular, this applies to natural and integer multiples in any
preadditive category. -/
theorem smul_id_X₂_eq_zero_iff {R : Type*} [Semiring R] [Linear R C] (s : S.Splitting) {r : R} :
    r • 𝟙 S.X₂ = 0 ↔ r • 𝟙 S.X₁ = 0 ∧ r • 𝟙 S.X₃ = 0 := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨h₁, h₃⟩ ↦ ?_⟩
  · calc r • 𝟙 S.X₁ = S.f ≫ (r • 𝟙 S.X₂) ≫ s.r := by simp
      _ = 0 := by simp [h]
  · calc r • 𝟙 S.X₃ = s.s ≫ (r • 𝟙 S.X₂) ≫ S.g := by simp
      _ = 0 := by simp [h]
  · calc r • 𝟙 S.X₂ = s.r ≫ (r • 𝟙 S.X₁) ≫ S.f + S.g ≫ (r • 𝟙 S.X₃) ≫ s.s := by
          simp [← s.id]
      _ = 0 := by simp [h₁, h₃]

/-- The binary bicone of a split short complex: `S.X₂` with the inclusions `S.f`, `s.s` and the
projections `s.r`, `S.g`. It is exposed so that its `simps` lemmas are definitional. -/
@[expose, simps]
def binaryBicone (s : S.Splitting) : BinaryBicone S.X₁ S.X₃ where
  pt := S.X₂
  fst := s.r
  snd := S.g
  inl := S.f
  inr := s.s
  inl_fst := s.f_r
  inl_snd := S.zero
  inr_fst := s.s_r
  inr_snd := s.s_g

/-- The bicone of a splitting is a binary bilimit: `S.X₂` is a biproduct of `S.X₁` and `S.X₃`
through `S.f`, `s.s`, `s.r` and `S.g`, because `s.r ≫ S.f + S.g ≫ s.s = 𝟙 S.X₂`. -/
def isBilimitBinaryBicone (s : S.Splitting) : s.binaryBicone.IsBilimit :=
  isBinaryBilimitOfTotal _ s.id

/-- The middle term of a split short complex, with the projections `s.r` and `S.g`, is a binary
product of the outer terms. -/
def isLimitBinaryFan (s : S.Splitting) : IsLimit (BinaryFan.mk s.r S.g) :=
  s.isBilimitBinaryBicone.isLimit

/-- A retract of a split short complex is split. -/
def ofRetract (s : S.Splitting) {S' : ShortComplex C} (h : Retract S' S) : S'.Splitting where
  r := h.i.τ₂ ≫ s.r ≫ h.r.τ₁
  s := h.i.τ₃ ≫ s.s ≫ h.r.τ₂
  f_r := by rw [← h.i.comm₁₂_assoc, s.f_r_assoc, ← ShortComplex.comp_τ₁, h.retract, id_τ₁]
  s_g := by
    rw [Category.assoc, Category.assoc, h.r.comm₂₃, s.s_g_assoc, ← ShortComplex.comp_τ₃, h.retract,
      id_τ₃]
  id := by
    have hs : s.r ≫ S.f ≫ h.r.τ₂ + S.g ≫ s.s ≫ h.r.τ₂ = h.r.τ₂ := by
      simpa using s.id =≫ h.r.τ₂
    simp [h.r.comm₁₂, ← h.i.comm₂₃_assoc, ← Preadditive.comp_add, hs, ← ShortComplex.comp_τ₂,
      h.retract]

/-- The retraction of the splitting of a retract. -/
@[simp]
theorem ofRetract_r (s : S.Splitting) {S' : ShortComplex C} (h : Retract S' S) :
    (s.ofRetract h).r = h.i.τ₂ ≫ s.r ≫ h.r.τ₁ := (rfl)

/-- The section of the splitting of a retract. -/
@[simp]
theorem ofRetract_s (s : S.Splitting) {S' : ShortComplex C} (h : Retract S' S) :
    (s.ofRetract h).s = h.i.τ₃ ≫ s.s ≫ h.r.τ₂ := (rfl)

/-! ### Finite biproducts -/

/-- **Splitting off one summand.** In a biproduct `b.pt` of `X 0, …, X n`, the inclusion of `X p`
and the projection onto a biproduct `b'.pt` of the other summands form a split short complex. -/
def ofSuccAbove {n : ℕ} {X : Fin (n + 1) → C} {b : Bicone X} (hb : b.IsBilimit) (p : Fin (n + 1))
    {b' : Bicone fun i ↦ X (p.succAbove i)} (hb' : b'.IsBilimit) :
    (ShortComplex.mk (b.ι p) (∑ i, b.π (p.succAbove i) ≫ b'.ι i) (by
      simp [Preadditive.comp_sum, bicone_ι_π_ne_assoc b (p.ne_succAbove _)])).Splitting where
  r := b.π p
  s := ∑ i, b'.π i ≫ b.ι (p.succAbove i)
  f_r := by simp
  s_g := by
    simp [Preadditive.comp_sum, Preadditive.sum_comp, b.ι_π_assoc, dite_comp, comp_dite,
      ← IsBilimit.total hb']
  id := by
    simp [Preadditive.comp_sum, Preadditive.sum_comp, b'.ι_π_assoc, dite_comp, comp_dite,
      ← IsBilimit.total hb, Fin.sum_univ_succAbove _ p]

/-- The retraction of the splitting of a biproduct into one summand and the others is the projection
onto that summand. -/
@[simp]
theorem ofSuccAbove_r {n : ℕ} {X : Fin (n + 1) → C} {b : Bicone X} (hb : b.IsBilimit)
    (p : Fin (n + 1)) {b' : Bicone fun i ↦ X (p.succAbove i)} (hb' : b'.IsBilimit) :
    (ofSuccAbove hb p hb').r = b.π p := (rfl)

/-- The section of the splitting of a biproduct into one summand and the others is the inclusion of
the others. -/
@[simp]
theorem ofSuccAbove_s {n : ℕ} {X : Fin (n + 1) → C} {b : Bicone X} (hb : b.IsBilimit)
    (p : Fin (n + 1)) {b' : Bicone fun i ↦ X (p.succAbove i)} (hb' : b'.IsBilimit) :
    (ofSuccAbove hb p hb').s = ∑ i, b'.π i ≫ b.ι (p.succAbove i) := (rfl)

/-- A finite biproduct of split short complexes, formed on arbitrary biproducts of the three
families of terms, is split. -/
def ofBicone {J : Type*} [Fintype J] {S : J → ShortComplex C} (s : ∀ j, (S j).Splitting)
    {b₁ : Bicone fun j ↦ (S j).X₁} {b₂ : Bicone fun j ↦ (S j).X₂} {b₃ : Bicone fun j ↦ (S j).X₃}
    (h₁ : b₁.IsBilimit) (h₂ : b₂.IsBilimit) (h₃ : b₃.IsBilimit) :
    (ShortComplex.mk (∑ j, b₁.π j ≫ (S j).f ≫ b₂.ι j) (∑ j, b₂.π j ≫ (S j).g ≫ b₃.ι j) (by
      classical
      simp [Preadditive.comp_sum, Preadditive.sum_comp, b₂.ι_π_assoc, dite_comp,
        comp_dite])).Splitting where
  r := ∑ j, b₂.π j ≫ (s j).r ≫ b₁.ι j
  s := ∑ j, b₃.π j ≫ (s j).s ≫ b₂.ι j
  f_r := by
    classical
    simp [Preadditive.comp_sum, Preadditive.sum_comp, b₂.ι_π_assoc, dite_comp, comp_dite,
      ← IsBilimit.total h₁]
  s_g := by
    classical
    simp [Preadditive.comp_sum, Preadditive.sum_comp, b₂.ι_π_assoc, dite_comp, comp_dite,
      ← IsBilimit.total h₃]
  id := by
    classical
    have h (j : J) : (s j).r ≫ (S j).f ≫ b₂.ι j + (S j).g ≫ (s j).s ≫ b₂.ι j = b₂.ι j := by
      rw [← Category.assoc, ← Category.assoc, ← Preadditive.add_comp, (s j).id, Category.id_comp]
    simp [Preadditive.comp_sum, Preadditive.sum_comp, b₁.ι_π_assoc, b₃.ι_π_assoc, dite_comp,
      comp_dite, ← IsBilimit.total h₂, ← Finset.sum_add_distrib, ← Preadditive.comp_add, h]

/-- The retraction of a finite biproduct of splittings is the sum of the retractions. -/
@[simp]
theorem ofBicone_r {J : Type*} [Fintype J] {S : J → ShortComplex C} (s : ∀ j, (S j).Splitting)
    {b₁ : Bicone fun j ↦ (S j).X₁} {b₂ : Bicone fun j ↦ (S j).X₂} {b₃ : Bicone fun j ↦ (S j).X₃}
    (h₁ : b₁.IsBilimit) (h₂ : b₂.IsBilimit) (h₃ : b₃.IsBilimit) :
    (ofBicone s h₁ h₂ h₃).r = ∑ j, b₂.π j ≫ (s j).r ≫ b₁.ι j := (rfl)

/-- The section of a finite biproduct of splittings is the sum of the sections. -/
@[simp]
theorem ofBicone_s {J : Type*} [Fintype J] {S : J → ShortComplex C} (s : ∀ j, (S j).Splitting)
    {b₁ : Bicone fun j ↦ (S j).X₁} {b₂ : Bicone fun j ↦ (S j).X₂} {b₃ : Bicone fun j ↦ (S j).X₃}
    (h₁ : b₁.IsBilimit) (h₂ : b₂.IsBilimit) (h₃ : b₃.IsBilimit) :
    (ofBicone s h₁ h₂ h₃).s = ∑ j, b₃.π j ≫ (s j).s ≫ b₂.ι j := (rfl)

/-! ### Gaussian elimination -/

section GaussianElimination

variable {P Q X : C} (c : BinaryBicone P Q) (hc : c.fst ≫ c.inl + c.snd ≫ c.inr = 𝟙 c.pt)

include hc in
private theorem comp_inl_eq_of_inl_comp_eq_id (k : c.pt ⟶ P) (hk : c.inl ≫ k = 𝟙 P) :
    k ≫ c.inl = c.fst ≫ c.inl + c.snd ≫ c.inr ≫ k ≫ c.inl := by
  calc k ≫ c.inl = (c.fst ≫ c.inl + c.snd ≫ c.inr) ≫ k ≫ c.inl := by rw [hc, Category.id_comp]
    _ = _ := by simp [Preadditive.add_comp, reassoc_of% hk]

include hc in
private theorem snd_comp_eq_of_comp_snd_eq_id (k : Q ⟶ c.pt) (hk : k ≫ c.snd = 𝟙 Q) :
    c.snd ≫ k = c.snd ≫ k ≫ c.fst ≫ c.inl + c.snd ≫ c.inr := by
  calc c.snd ≫ k = c.snd ≫ k ≫ (c.fst ≫ c.inl + c.snd ≫ c.inr) := by rw [hc, Category.comp_id]
    _ = _ := by simp [Preadditive.comp_add, reassoc_of% hk]

/-- **Gaussian elimination on the source.** Let `c` exhibit `c.pt` as a biproduct of `P` and `Q`,
and let `φ : c.pt ⟶ X` restrict to an isomorphism `c.inl ≫ φ` on `P`. Then `φ` is a split
epimorphism, with section `inv (c.inl ≫ φ) ≫ c.inl`, and its kernel is `Q`, included by `c.inr`
corrected along `P`. -/
noncomputable def ofIsIsoInlComp (φ : c.pt ⟶ X) [IsIso (c.inl ≫ φ)] :
    (ShortComplex.mk (c.inr - c.inr ≫ φ ≫ inv (c.inl ≫ φ) ≫ c.inl) φ
      (by simp)).Splitting where
  r := c.snd
  s := inv (c.inl ≫ φ) ≫ c.inl
  f_r := by simp
  s_g := by simp
  id := by
    dsimp only
    have h := comp_inl_eq_of_inl_comp_eq_id c hc (φ ≫ inv (c.inl ≫ φ))
      (by rw [← Category.assoc, IsIso.hom_inv_id])
    simp only [Preadditive.comp_sub, ← hc, ← sub_eq_iff_eq_add.mpr h, Category.assoc]
    abel

/-- The retraction of `ofIsIsoInlComp` is the projection onto `Q`. -/
@[simp]
theorem ofIsIsoInlComp_r (φ : c.pt ⟶ X) [IsIso (c.inl ≫ φ)] :
    (ofIsIsoInlComp c hc φ).r = c.snd :=
  (rfl)

/-- The section of `ofIsIsoInlComp` is the inverse of `c.inl ≫ φ` followed by `c.inl`. -/
@[simp]
theorem ofIsIsoInlComp_s (φ : c.pt ⟶ X) [IsIso (c.inl ≫ φ)] :
    (ofIsIsoInlComp c hc φ).s = inv (c.inl ≫ φ) ≫ c.inl :=
  (rfl)

/-- **Gaussian elimination on the target.** Let `c` exhibit `c.pt` as a biproduct of `P` and `Q`,
and let `φ : X ⟶ c.pt` have an isomorphism `φ ≫ c.snd` as its component in `Q`. Then `φ` is a
split monomorphism, with retraction `c.snd ≫ inv (φ ≫ c.snd)`, and its cokernel is `P`, projected
to by `c.fst` corrected along `Q`. -/
noncomputable def ofIsIsoCompSnd (φ : X ⟶ c.pt) [IsIso (φ ≫ c.snd)] :
    (ShortComplex.mk φ (c.fst - c.snd ≫ inv (φ ≫ c.snd) ≫ φ ≫ c.fst)
      (by rw [Preadditive.comp_sub, ← Category.assoc φ c.snd, IsIso.hom_inv_id_assoc,
        sub_self])).Splitting where
  r := c.snd ≫ inv (φ ≫ c.snd)
  s := c.inl
  f_r := by
    dsimp only
    rw [← Category.assoc, IsIso.hom_inv_id]
  s_g := by simp
  id := by
    dsimp only
    have h := snd_comp_eq_of_comp_snd_eq_id c hc (inv (φ ≫ c.snd) ≫ φ)
      (by rw [Category.assoc, IsIso.inv_hom_id])
    simp only [Preadditive.sub_comp, ← hc, ← sub_eq_iff_eq_add'.mpr h, Category.assoc]
    abel

/-- The retraction of `ofIsIsoCompSnd` is the projection onto `Q` followed by the inverse of
`φ ≫ c.snd`. -/
@[simp]
theorem ofIsIsoCompSnd_r (φ : X ⟶ c.pt) [IsIso (φ ≫ c.snd)] :
    (ofIsIsoCompSnd c hc φ).r = c.snd ≫ inv (φ ≫ c.snd) :=
  (rfl)

/-- The section of `ofIsIsoCompSnd` is the inclusion of `P`. -/
@[simp]
theorem ofIsIsoCompSnd_s (φ : X ⟶ c.pt) [IsIso (φ ≫ c.snd)] :
    (ofIsIsoCompSnd c hc φ).s = c.inl :=
  (rfl)

end GaussianElimination

variable [HasBinaryBiproduct S.X₁ S.X₃]

-- Apply before isoBinaryBiproduct_hom rewrites the comparison into biprod.lift.

/-- The inclusion of a split short complex is the first biproduct inclusion under its
canonical comparison. -/
@[reassoc (attr := simp↓), simp↓]
theorem f_isoBinaryBiproduct_hom (s : S.Splitting) :
    S.f ≫ s.isoBinaryBiproduct.hom = biprod.inl := by
  apply biprod.hom_ext <;> simp [isoBinaryBiproduct]

end Preadditive

section HomologicalComplex

variable {C ι : Type*} [Category* C] [Preadditive C] {c : ComplexShape ι}
  {S : ShortComplex (HomologicalComplex C c)}

/-- In a split short complex of homological complexes, the first term is exact in every degree
where the middle term is, since its homology is a retract of that of the middle term. -/
theorem exactAt_X₁ (s : S.Splitting) {i : ι} [S.X₁.HasHomology i] (h : S.X₂.ExactAt i) :
    S.X₁.ExactAt i := by
  have := h.hasHomology
  rw [HomologicalComplex.exactAt_iff_isZero_homology] at h ⊢
  rw [IsZero.iff_id_eq_zero, ← HomologicalComplex.homologyMap_id, ← s.f_r,
    HomologicalComplex.homologyMap_comp, h.eq_of_tgt (HomologicalComplex.homologyMap S.f i) 0,
    zero_comp]

/-- In a split short complex of homological complexes, the third term is exact in every degree
where the middle term is, since its homology is a retract of that of the middle term. -/
theorem exactAt_X₃ (s : S.Splitting) {i : ι} [S.X₃.HasHomology i] (h : S.X₂.ExactAt i) :
    S.X₃.ExactAt i := by
  have := h.hasHomology
  rw [HomologicalComplex.exactAt_iff_isZero_homology] at h ⊢
  rw [IsZero.iff_id_eq_zero, ← HomologicalComplex.homologyMap_id, ← s.s_g,
    HomologicalComplex.homologyMap_comp, h.eq_of_tgt (HomologicalComplex.homologyMap s.s i) 0,
    zero_comp]

/-- The first term of a split short complex of homological complexes is acyclic when the middle
term is. -/
theorem acyclic_X₁ (s : S.Splitting) [∀ i, S.X₁.HasHomology i] (h : S.X₂.Acyclic) :
    S.X₁.Acyclic :=
  fun i ↦ s.exactAt_X₁ (h i)

/-- The third term of a split short complex of homological complexes is acyclic when the middle
term is. -/
theorem acyclic_X₃ (s : S.Splitting) [∀ i, S.X₃.HasHomology i] (h : S.X₂.Acyclic) :
    S.X₃.Acyclic :=
  fun i ↦ s.exactAt_X₃ (h i)

end HomologicalComplex

section ModuleCat

variable {R : Type*} [Ring R] {S : ShortComplex (ModuleCat R)} {M : Type*} [AddCommMonoid M]
  [Module R M]

/-- A linear map out of the middle term of a split short complex of modules which vanishes on the
first term factors through the projection via the section. -/
theorem comp_s_hom_comp_g_hom_of_comp_f_hom_eq_zero (s : S.Splitting) (ρ : S.X₂ →ₗ[R] M)
    (hρ : ρ ∘ₗ S.f.hom = 0) : (ρ ∘ₗ s.s.hom) ∘ₗ S.g.hom = ρ := by
  calc (ρ ∘ₗ s.s.hom) ∘ₗ S.g.hom
      = (ρ ∘ₗ S.f.hom) ∘ₗ s.r.hom + (ρ ∘ₗ s.s.hom) ∘ₗ S.g.hom := by
          rw [hρ, LinearMap.zero_comp, zero_add]
    _ = ρ ∘ₗ (s.r ≫ S.f + S.g ≫ s.s).hom := by
          simp [LinearMap.comp_add, LinearMap.comp_assoc]
    _ = ρ := by rw [s.id, ModuleCat.hom_id, LinearMap.comp_id]

end ModuleCat

end CategoryTheory.ShortComplex.Splitting

namespace HomologicalComplex

variable {C ι : Type*} [Category* C] [Abelian C] {c : ComplexShape ι} {K L : HomologicalComplex C c}
  (f : K ⟶ L) (r : ∀ i, L.X i ⟶ K.X i) (hr : ∀ i, f.f i ≫ r i = 𝟙 _)

/-- If a morphism `f : K ⟶ L` of homological complexes has a retraction in every degree, which need
not commute with the differentials, then the sequence `K ⟶ L ⟶ cokernel f` is split in every
degree. -/
noncomputable def cokernelSequenceSplitting (i : ι) :
    ((ShortComplex.cokernelSequence f).map (eval C c i)).Splitting :=
  have hf : Mono f := mono_of_mono_f _ fun i ↦ mono_of_mono_fac (hr i)
  have hS := (shortExact_iff_degreewise_shortExact _).1
    { exact := ShortComplex.cokernelSequence_exact f, mono_f := hf } i
  .ofExactOfRetraction _ hS.exact (r i) (hr i) hS.epi_g

/-- The retraction of `cokernelSequenceSplitting` in degree `i` is the given one. -/
@[simp]
theorem cokernelSequenceSplitting_r (i : ι) : (cokernelSequenceSplitting f r hr i).r = r i :=
  (rfl)

end HomologicalComplex

namespace CategoryTheory.ObjectProperty

variable {C : Type*} [Category* C] [Preadditive C] [HasBinaryBiproducts C] (P : ObjectProperty C)
  [P.IsClosedUnderIsomorphisms] [P.IsClosedUnderCancellation] {S : ShortComplex C}

/-- In a split short complex whose middle and right terms satisfy a property closed under
isomorphisms and cancellation, the left term satisfies it. -/
theorem prop_X₁_of_splitting (σ : S.Splitting) (h₂ : P S.X₂) (h₃ : P S.X₃) : P S.X₁ :=
  P.prop_left_of_biprod (P.prop_of_iso σ.isoBinaryBiproduct h₂) h₃

/-- In a split short complex whose left and middle terms satisfy a property closed under
isomorphisms and cancellation, the right term satisfies it. -/
theorem prop_X₃_of_splitting (σ : S.Splitting) (h₁ : P S.X₁) (h₂ : P S.X₂) : P S.X₃ :=
  P.prop_right_of_biprod (P.prop_of_iso σ.isoBinaryBiproduct h₂) h₁

end CategoryTheory.ObjectProperty
