/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.FreeGroup.Basic
public import Mathlib.Algebra.Group.Equiv.Basic
public import Mathlib.CategoryTheory.Limits.Sifted
public import Mathlib.CategoryTheory.Limits.Shapes.IsTerminal
public import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.BinaryProducts

/-!
# The category of marked tuples in a group

For a group `Γ`, a marked tuple is a pair `(n, γ)` of a natural number `n` and a homomorphism
`γ : F_n → Γ`, where `F_n = FreeGroup (Fin n)`. Equivalently it is an `n`-tuple of elements of `Γ`.
A morphism `(n, γ) ⟶ (m, δ)` is a homomorphism `u : F_n → F_m` with `δ ∘ u = γ`: it substitutes a
word in `m` letters and their inverses for each of the `n` letters. These form the small category
`TauCeti.MarkedTuple Γ`, the index category of the excursion algebra, whose diagrams are indexed by
finite free groups over `Γ`.

The free product `F_n * F_m = F_(n+m)` with the concatenated marking is the binary coproduct, and
the tuple with `n = 0` is initial. So the category is nonempty and has binary coproducts, and it is
sifted.

A tuple is terminal exactly when its mark is bijective. So the category has a terminal object
exactly when `Γ` is free of finite rank, and for `Γ = F_n` the tuple of the `n` generators is
terminal. A colimit over the marked tuples in `F_n` is then the value at this tuple
(`CategoryTheory.Limits.colimitOfDiagramTerminal`).

## Main definitions

* `TauCeti.MarkedTuple Γ`: the objects, with the category structure by homomorphisms over `Γ`.
* `TauCeti.MarkedTuple.ofFn`: the marked tuple of a finite family of elements of `Γ`.
* `TauCeti.MarkedTuple.sum`: the concatenation of two tuples, with `TauCeti.MarkedTuple.inl`,
  `TauCeti.MarkedTuple.inr` and `TauCeti.MarkedTuple.desc`.
* `TauCeti.MarkedTuple.empty`: the tuple without letters.
* `MulEquiv.toMarkedTuple`: the tuple of a free basis of `Γ`.

## Main results

* `TauCeti.MarkedTuple.sumIsColimit`: the concatenation is a binary coproduct.
* `TauCeti.MarkedTuple.isInitialEmpty`: the empty tuple is initial.
* `TauCeti.MarkedTuple.isSifted`: the category of marked tuples is sifted.
* `TauCeti.MarkedTuple.toMonoidHom_eq_symm_comp_mark`: a morphism into a tuple whose mark is an
  isomorphism `e` is `e⁻¹ ∘ Y.mark`.
* `TauCeti.MarkedTuple.nonempty_isTerminal_iff`: a tuple is terminal exactly when its mark is
  bijective.
* `TauCeti.MarkedTuple.hasTerminal_iff`: the category has a terminal object exactly when `Γ` is free
  of finite rank.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  arXiv:2102.13459 (2021), Section VIII.3.
-/

public section

open CategoryTheory CategoryTheory.Limits

namespace TauCeti

universe u

/-- A marked tuple in the group `Γ`: a finite number of letters and a homomorphism to `Γ` from the
free group on these letters. -/
structure MarkedTuple (Γ : Type u) [Group Γ] where
  /-- The number of letters. -/
  rank : ℕ
  /-- The homomorphism that sends each letter to the element of `Γ` that marks it. -/
  mark : FreeGroup (Fin rank) →* Γ

namespace MarkedTuple

variable {Γ : Type u} [Group Γ]

/-- The marked tuple of a finite family `γ` of elements of `Γ`: the `i`-th letter is marked by
`γ i`. -/
abbrev ofFn {n : ℕ} (γ : Fin n → Γ) : MarkedTuple Γ :=
  ⟨n, FreeGroup.lift γ⟩

/-- The rank of the marked tuple of a family `γ : Fin n → Γ` is `n`. -/
@[simp]
theorem ofFn_rank {n : ℕ} (γ : Fin n → Γ) : (ofFn γ).rank = n :=
  (rfl)

/-- The `i`-th letter of the marked tuple of a family `γ` is marked by `γ i`. Since `ofFn` is
reducible, `simp` already proves this from `FreeGroup.lift_apply_of`, so it is not a simp lemma. -/
theorem ofFn_mark_of {n : ℕ} (γ : Fin n → Γ) (i : Fin n) :
    (ofFn γ).mark (FreeGroup.of i) = γ i :=
  FreeGroup.lift_apply_of

/-- A morphism of marked tuples: a homomorphism of the free groups that is compatible with the
homomorphisms to `Γ`. -/
@[ext]
structure Hom (X Y : MarkedTuple Γ) where
  /-- The homomorphism that substitutes a word in the letters of `Y` for each letter of `X`. -/
  toMonoidHom : FreeGroup (Fin X.rank) →* FreeGroup (Fin Y.rank)
  /-- The substitution is compatible with the homomorphisms to `Γ`. -/
  mark_comp : Y.mark.comp toMonoidHom = X.mark

attribute [simp] Hom.mark_comp

/-- The marked tuples in `Γ` form a category, with the homomorphisms of free groups over `Γ` as
morphisms. -/
instance : Category.{0} (MarkedTuple Γ) where
  Hom := Hom
  id X := ⟨MonoidHom.id _, MonoidHom.comp_id _⟩
  comp f g := ⟨g.toMonoidHom.comp f.toMonoidHom, by
    rw [← MonoidHom.comp_assoc, g.mark_comp, f.mark_comp]⟩
  id_comp f := by exact Hom.ext (MonoidHom.comp_id f.toMonoidHom)
  comp_id f := by exact Hom.ext (MonoidHom.id_comp f.toMonoidHom)
  assoc f g h := by exact Hom.ext (MonoidHom.comp_assoc _ _ _).symm

/-- The identity of a marked tuple is the identity of its free group. -/
@[simp]
theorem id_toMonoidHom (X : MarkedTuple Γ) : Hom.toMonoidHom (𝟙 X) = MonoidHom.id _ :=
  (rfl)

/-- The composite of morphisms of marked tuples is the composite of the homomorphisms. -/
@[simp]
theorem comp_toMonoidHom {X Y Z : MarkedTuple Γ} (f : X ⟶ Y) (g : Y ⟶ Z) :
    Hom.toMonoidHom (f ≫ g) = (Hom.toMonoidHom g).comp (Hom.toMonoidHom f) :=
  (rfl)

/-- A morphism of marked tuples does not change the image of a word in `Γ`. -/
@[simp]
theorem mark_toMonoidHom_apply {X Y : MarkedTuple Γ} (f : X ⟶ Y) (w : FreeGroup (Fin X.rank)) :
    Y.mark (Hom.toMonoidHom f w) = X.mark w :=
  DFunLike.congr_fun (Hom.mark_comp f) w

/-- A morphism of marked tuples in `Γ` is compatible with the composites of the marks with a
homomorphism `q` out of `Γ`. -/
@[simp]
theorem _root_.MonoidHom.comp_mark_comp_toMonoidHom {Q : Type*} [Monoid Q] (q : Γ →* Q)
    {X Y : MarkedTuple Γ} (u : X ⟶ Y) :
    (q.comp Y.mark).comp (Hom.toMonoidHom u) = q.comp X.mark := by
  rw [MonoidHom.comp_assoc, u.mark_comp]

/-- Two morphisms of marked tuples are equal if they substitute the same word for each letter. -/
@[ext]
theorem hom_ext {X Y : MarkedTuple Γ} {f g : X ⟶ Y}
    (h : ∀ i, Hom.toMonoidHom f (FreeGroup.of i) = Hom.toMonoidHom g (FreeGroup.of i)) : f = g :=
  Hom.ext (FreeGroup.ext_hom _ _ h)

/-- The concatenation of two marked tuples: the letters of the first tuple, then the letters of the
second, with their marks. -/
-- Exposed: the types of the lemmas below identify the letters of `sum X Y` with `Fin (_ + _)`.
@[expose] def sum (X Y : MarkedTuple Γ) : MarkedTuple Γ where
  rank := X.rank + Y.rank
  mark := FreeGroup.lift
    (Fin.append (fun i ↦ X.mark (FreeGroup.of i)) fun j ↦ Y.mark (FreeGroup.of j))

/-- The length of the concatenation is the sum of the lengths. -/
@[simp]
theorem sum_rank (X Y : MarkedTuple Γ) : (sum X Y).rank = X.rank + Y.rank :=
  (rfl)

/-- The first letters of the concatenation have the marks of the first tuple. -/
@[simp]
theorem sum_mark_of_castAdd (X Y : MarkedTuple Γ) (i : Fin X.rank) :
    (sum X Y).mark (FreeGroup.of (Fin.castAdd Y.rank i)) = X.mark (FreeGroup.of i) :=
  FreeGroup.lift_apply_of.trans (Fin.append_left _ _ i)

/-- The last letters of the concatenation have the marks of the second tuple. -/
@[simp]
theorem sum_mark_of_natAdd (X Y : MarkedTuple Γ) (j : Fin Y.rank) :
    (sum X Y).mark (FreeGroup.of (Fin.natAdd X.rank j)) = Y.mark (FreeGroup.of j) :=
  FreeGroup.lift_apply_of.trans (Fin.append_right _ _ j)

/-- The inclusion of the first tuple into the concatenation. -/
def inl (X Y : MarkedTuple Γ) : X ⟶ sum X Y where
  toMonoidHom := FreeGroup.map (β := Fin (sum X Y).rank) (Fin.castAdd Y.rank)
  -- `FreeGroup.map` sends a letter to its image by definition (`FreeGroup.map.of`).
  mark_comp := FreeGroup.ext_hom _ _ (sum_mark_of_castAdd X Y)

/-- The inclusion of the second tuple into the concatenation. -/
def inr (X Y : MarkedTuple Γ) : Y ⟶ sum X Y where
  toMonoidHom := FreeGroup.map (β := Fin (sum X Y).rank) (Fin.natAdd X.rank)
  mark_comp := FreeGroup.ext_hom _ _ (sum_mark_of_natAdd X Y)

/-- The first inclusion sends the letters of `X` to the first letters of the concatenation. -/
@[simp]
theorem inl_toMonoidHom_of (X Y : MarkedTuple Γ) (i : Fin X.rank) :
    Hom.toMonoidHom (inl X Y) (FreeGroup.of i) =
      FreeGroup.of (α := Fin (sum X Y).rank) (Fin.castAdd Y.rank i) :=
  FreeGroup.map.of

/-- The second inclusion sends the letters of `Y` to the last letters of the concatenation. -/
@[simp]
theorem inr_toMonoidHom_of (X Y : MarkedTuple Γ) (j : Fin Y.rank) :
    Hom.toMonoidHom (inr X Y) (FreeGroup.of j) =
      FreeGroup.of (α := Fin (sum X Y).rank) (Fin.natAdd X.rank j) :=
  FreeGroup.map.of

/-- The homomorphism of free groups underlying `desc`. -/
private def descHom {X Y T : MarkedTuple Γ} (f : X ⟶ T) (g : Y ⟶ T) :
    FreeGroup (Fin (sum X Y).rank) →* FreeGroup (Fin T.rank) :=
  FreeGroup.lift (Fin.append (fun i ↦ Hom.toMonoidHom f (FreeGroup.of i))
    fun j ↦ Hom.toMonoidHom g (FreeGroup.of j))

private theorem descHom_of_castAdd {X Y T : MarkedTuple Γ} (f : X ⟶ T) (g : Y ⟶ T)
    (i : Fin X.rank) : descHom f g (FreeGroup.of (Fin.castAdd Y.rank i)) =
      Hom.toMonoidHom f (FreeGroup.of i) :=
  FreeGroup.lift_apply_of.trans (Fin.append_left _ _ i)

private theorem descHom_of_natAdd {X Y T : MarkedTuple Γ} (f : X ⟶ T) (g : Y ⟶ T)
    (j : Fin Y.rank) : descHom f g (FreeGroup.of (Fin.natAdd X.rank j)) =
      Hom.toMonoidHom g (FreeGroup.of j) :=
  FreeGroup.lift_apply_of.trans (Fin.append_right _ _ j)

/-- The morphism out of the concatenation that is given on the two parts. -/
def desc {X Y T : MarkedTuple Γ} (f : X ⟶ T) (g : Y ⟶ T) : sum X Y ⟶ T where
  toMonoidHom := descHom f g
  mark_comp := FreeGroup.ext_hom _ _ fun k ↦ by
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k <;>
      simp [descHom_of_castAdd, descHom_of_natAdd]

/-- The morphism `desc f g` is `f` on the first letters. -/
@[simp]
theorem desc_toMonoidHom_of_castAdd {X Y T : MarkedTuple Γ} (f : X ⟶ T) (g : Y ⟶ T)
    (i : Fin X.rank) : Hom.toMonoidHom (desc f g) (FreeGroup.of (Fin.castAdd Y.rank i)) =
      Hom.toMonoidHom f (FreeGroup.of i) :=
  descHom_of_castAdd f g i

/-- The morphism `desc f g` is `g` on the last letters. -/
@[simp]
theorem desc_toMonoidHom_of_natAdd {X Y T : MarkedTuple Γ} (f : X ⟶ T) (g : Y ⟶ T)
    (j : Fin Y.rank) : Hom.toMonoidHom (desc f g) (FreeGroup.of (Fin.natAdd X.rank j)) =
      Hom.toMonoidHom g (FreeGroup.of j) :=
  descHom_of_natAdd f g j

/-- The morphism `desc f g` extends `f`. -/
@[reassoc (attr := simp)]
theorem inl_desc {X Y T : MarkedTuple Γ} (f : X ⟶ T) (g : Y ⟶ T) : inl X Y ≫ desc f g = f :=
  hom_ext fun i ↦ by simp

/-- The morphism `desc f g` extends `g`. -/
@[reassoc (attr := simp)]
theorem inr_desc {X Y T : MarkedTuple Γ} (f : X ⟶ T) (g : Y ⟶ T) : inr X Y ≫ desc f g = g :=
  hom_ext fun j ↦ by simp

/-- Two morphisms out of the concatenation are equal if they agree on the two parts. -/
theorem sum_hom_ext {X Y T : MarkedTuple Γ} {f g : sum X Y ⟶ T}
    (hl : inl X Y ≫ f = inl X Y ≫ g) (hr : inr X Y ≫ f = inr X Y ≫ g) : f = g := by
  refine hom_ext fun k ↦ Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
  · simpa using congr(Hom.toMonoidHom $hl (FreeGroup.of i))
  · simpa using congr(Hom.toMonoidHom $hr (FreeGroup.of j))

/-- The concatenation of two marked tuples is their binary coproduct. -/
def sumIsColimit (X Y : MarkedTuple Γ) : IsColimit (BinaryCofan.mk (inl X Y) (inr X Y)) :=
  BinaryCofan.IsColimit.mk _ (fun f g ↦ desc f g) inl_desc inr_desc fun f g _ h₁ h₂ ↦
    sum_hom_ext (h₁.trans (inl_desc f g).symm) (h₂.trans (inr_desc f g).symm)

/-- Marked tuples have binary coproducts, given by concatenation. -/
instance : HasBinaryCoproducts (MarkedTuple Γ) := by
  have : ∀ X Y : MarkedTuple Γ, HasColimit (pair X Y) := fun X Y ↦ ⟨⟨⟨_, sumIsColimit X Y⟩⟩⟩
  apply hasBinaryCoproducts_of_hasColimit_pair

variable (Γ) in
/-- The empty marked tuple: no letters. -/
def empty : MarkedTuple Γ where
  rank := 0
  mark := 1

variable (Γ) in
/-- The empty marked tuple has no letters. -/
@[simp]
theorem empty_rank : (empty Γ).rank = 0 :=
  (rfl)

variable (Γ) in
/-- The mark of the empty marked tuple is the trivial homomorphism. -/
@[simp]
theorem empty_mark : (empty Γ).mark = 1 :=
  (rfl)

/-- The empty marked tuple is initial: the trivial group has exactly one homomorphism to each free
group. -/
def isInitialEmpty : IsInitial (empty Γ) :=
  IsInitial.ofUniqueHom (fun _ ↦ ⟨1, FreeGroup.ext_hom _ _ fun i ↦ Fin.elim0 i⟩)
    fun _ _ ↦ hom_ext fun i ↦ Fin.elim0 i

instance : _root_.Nonempty (MarkedTuple Γ) :=
  ⟨empty Γ⟩

variable (Γ) in
/-- The category of marked tuples is sifted, since it is nonempty and has binary coproducts. -/
theorem isSifted : IsSifted (MarkedTuple Γ) :=
  inferInstance

/-- Every morphism `f : Y ⟶ X` into a tuple whose mark is an isomorphism `e` is `e⁻¹ ∘ Y.mark`:
it sends each word of `Y` to the word in the letters of `X` with the same image in `Γ`. -/
theorem toMonoidHom_eq_symm_comp_mark {X Y : MarkedTuple Γ} (f : Y ⟶ X)
    (e : FreeGroup (Fin X.rank) ≃* Γ) (he : e.toMonoidHom = X.mark) :
    Hom.toMonoidHom f = e.symm.toMonoidHom.comp Y.mark :=
  (Equiv.eq_symm_apply e.monoidHomCongrRightEquiv).2 <| by
    rw [MulEquiv.monoidHomCongrRightEquiv_apply, he]
    exact Hom.mark_comp f

/-- A marked tuple whose mark is bijective is terminal. The unique morphism from `Y` sends each word
in the letters of `Y` to the word in the letters of `X` that has the same image in `Γ`. -/
noncomputable def isTerminalOfBijective (X : MarkedTuple Γ) (h : Function.Bijective X.mark) :
    IsTerminal X :=
  IsTerminal.ofUniqueHom
    (fun Y ↦ ⟨(MulEquiv.ofBijective X.mark h).symm.toMonoidHom.comp Y.mark,
      MonoidHom.ext fun _ ↦ MulEquiv.ofBijective_apply_symm_apply X.mark h⟩)
    fun _ f ↦ Hom.ext <| toMonoidHom_eq_symm_comp_mark f _ (MonoidHom.ext fun _ ↦ rfl)

/-- The morphism from `Y` to a tuple with bijective mark substitutes for each word of `Y` the word
with the same image in `Γ`. -/
@[simp]
theorem isTerminalOfBijective_from_toMonoidHom (X : MarkedTuple Γ) (h : Function.Bijective X.mark)
    (Y : MarkedTuple Γ) : Hom.toMonoidHom ((isTerminalOfBijective X h).from Y) =
      (MulEquiv.ofBijective X.mark h).symm.toMonoidHom.comp Y.mark :=
  toMonoidHom_eq_symm_comp_mark _ _ (MonoidHom.ext fun _ ↦ rfl)

/-- A marked tuple is terminal exactly when its mark is bijective, that is, when its letters form a
free basis of `Γ`. -/
theorem nonempty_isTerminal_iff (X : MarkedTuple Γ) :
    Nonempty (IsTerminal X) ↔ Function.Bijective X.mark := by
  refine ⟨fun ⟨t⟩ ↦ ⟨fun w w' hw ↦ ?_, fun γ ↦ ?_⟩, fun h ↦ ⟨isTerminalOfBijective X h⟩⟩
  · -- The one-letter tuple marked by `X.mark w` has a morphism to `X` that substitutes `w` and one
    -- that substitutes `w'`. They are equal, since `X` is terminal.
    let Y : MarkedTuple Γ := ⟨1, FreeGroup.lift fun _ ↦ X.mark w⟩
    let sub (v : FreeGroup (Fin X.rank)) (hv : X.mark v = X.mark w) : Y ⟶ X :=
      ⟨FreeGroup.lift fun _ ↦ v, FreeGroup.ext_hom _ _ fun _ ↦ by simp [Y, hv]⟩
    simpa [sub] using congr(Hom.toMonoidHom $(t.hom_ext (sub w rfl) (sub w' hw.symm))
      (FreeGroup.of 0))
  · -- The unique morphism to `X` from the one-letter tuple marked by `γ` gives a word with
    -- mark `γ`.
    let Y : MarkedTuple Γ := ⟨1, FreeGroup.lift fun _ ↦ γ⟩
    exact ⟨Hom.toMonoidHom (t.from Y) (FreeGroup.of 0),
      (mark_toMonoidHom_apply (t.from Y) (FreeGroup.of 0)).trans (by simp [Y])⟩

end MarkedTuple

end TauCeti

namespace MulEquiv

open TauCeti CategoryTheory.Limits

variable {Γ : Type*} [Group Γ]

/-- The marked tuple of a free basis of `Γ`: its letters are marked by the images of the generators
of `FreeGroup (Fin n)` under an isomorphism to `Γ`. -/
-- Exposed: the type of `toMarkedTuple_mark` identifies the letters with `Fin n`.
@[expose] def toMarkedTuple {n : ℕ} (e : FreeGroup (Fin n) ≃* Γ) : MarkedTuple Γ where
  rank := n
  mark := e.toMonoidHom

/-- The marked tuple of a free basis has one letter for each generator. -/
@[simp]
theorem toMarkedTuple_rank {n : ℕ} (e : FreeGroup (Fin n) ≃* Γ) : e.toMarkedTuple.rank = n :=
  (rfl)

/-- The mark of the marked tuple of a free basis is the isomorphism. -/
@[simp]
theorem toMarkedTuple_mark {n : ℕ} (e : FreeGroup (Fin n) ≃* Γ) :
    e.toMarkedTuple.mark = e.toMonoidHom :=
  (rfl)

/-- The marked tuple of a free basis of `Γ` is terminal. For `Γ = FreeGroup (Fin n)` and the
identity, this is the tuple of the `n` generators. -/
noncomputable def isTerminalToMarkedTuple {n : ℕ} (e : FreeGroup (Fin n) ≃* Γ) :
    IsTerminal e.toMarkedTuple :=
  MarkedTuple.isTerminalOfBijective _ e.bijective

/-- The morphism from `Y` to the tuple of a free basis `e` is `e⁻¹ ∘ Y.mark`. For the identity of
`FreeGroup (Fin n)` it is the mark of `Y` itself. -/
@[simp]
theorem isTerminalToMarkedTuple_from_toMonoidHom {n : ℕ} (e : FreeGroup (Fin n) ≃* Γ)
    (Y : MarkedTuple Γ) :
    MarkedTuple.Hom.toMonoidHom ((isTerminalToMarkedTuple e).from Y) =
      e.symm.toMonoidHom.comp Y.mark :=
  MarkedTuple.toMonoidHom_eq_symm_comp_mark ((isTerminalToMarkedTuple e).from Y) e rfl

end MulEquiv

namespace TauCeti.MarkedTuple

open CategoryTheory.Limits

variable (Γ : Type*) [Group Γ]

/-- The category of marked tuples in `Γ` has a terminal object exactly when `Γ` is a free group of
finite rank. -/
theorem hasTerminal_iff :
    HasTerminal (MarkedTuple Γ) ↔ ∃ n : ℕ, Nonempty (FreeGroup (Fin n) ≃* Γ) :=
  ⟨fun _ ↦ ⟨_, ⟨MulEquiv.ofBijective _ ((nonempty_isTerminal_iff (⊤_ _)).1 ⟨terminalIsTerminal⟩)⟩⟩,
    fun ⟨_, ⟨e⟩⟩ ↦ e.isTerminalToMarkedTuple.hasTerminal⟩

/-- The tuple of the `n` generators is terminal among the marked tuples in `FreeGroup (Fin n)`. -/
instance (n : ℕ) : HasTerminal (MarkedTuple (FreeGroup (Fin n))) :=
  (MulEquiv.refl _).isTerminalToMarkedTuple.hasTerminal

end TauCeti.MarkedTuple
