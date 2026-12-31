/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Exact.Equivalence
public import TauCeti.CategoryTheory.Exact.ExtensionClosed
public import TauCeti.CategoryTheory.Exact.Projective
import TauCeti.CategoryTheory.Exact.Resolution.Extension

/-!
# Resolving subcategories of exact categories

Let `E` be an exact structure on an additive category `C`. An object property `P` is resolving
for `E` when it contains a zero object, is closed under binary direct sums and extensions, is
closed under kernels of deflations between `P`-objects, and every object of `C` admits a finite
`P`-resolution.

This file packages those hypotheses as `TauCeti.ExactStructure.IsResolving`. The full subcategory
on a resolving property inherits the exact structure induced from `E`; its inclusion preserves
and reflects conflations. These are the exact-category data used by the general resolution
theorem. Repleteness is derived from zero and binary-product closure rather than stored as a
redundant field.

The property of all objects is resolving. More substantially, the relatively projective objects
are resolving whenever every object admits a finite projective resolution. For the latter
example, kernel closure follows because a conflation with projective quotient splits, making its
kernel a retract of the projective middle term.

The first three hypotheses, together with a weak form of the last one, are the preresolving
hypotheses `TauCeti.ExactStructure.IsPreresolving`: instead of finite resolutions, only a refinement
of every deflation onto a `P`-object by a `P`-object is asked for. They control `P`-dimension along
conflations: for a conflation `X' ↪ X ↠ X''` they give Quillen's three inequalities

* `dim X ≤ max (dim X') (dim X'')`,
* `dim X'' ≤ max (dim X) (dim X' + 1)`,
* `dim X' ≤ max (dim X) (dim X'' - 1)`.

The first two hold more generally, by `TauCeti/CategoryTheory/Exact/Resolution/Extension.lean`. The
inequalities are what make the Euler class of a finite resolution well defined in
`TauCeti/CategoryTheory/GrothendieckGroup/Resolving.lean`, and the objects of bounded `P`-dimension
exact subcategories in `TauCeti/CategoryTheory/Exact/Resolving/Dimension.lean`.

## Main definitions

* `TauCeti.ExactStructure.IsResolving`: the resolving hypotheses for an object property.
* `TauCeti.ExactStructure.IsPreresolving`: the same hypotheses, with finite resolutions of all
  ambient objects replaced by a refinement of every deflation onto a `P`-object by a `P`-object.
* `TauCeti.ExactStructure.resolvingSubcategory`: the induced exact structure on the full
  subcategory.

## Main results

* `TauCeti.ExactStructure.IsResolving.prop_X₁`: closure under kernels of deflations between
  objects of the property.
* `TauCeti.ExactStructure.IsResolving.isConflationExact_ι` and
  `TauCeti.ExactStructure.IsResolving.reflectsConflations_ι`: the inclusion preserves and
  reflects conflations.
* `TauCeti.ExactStructure.isResolving_top`: the full category is resolving.
* `TauCeti.ExactStructure.isResolving_inverseImage_ι`: a criterion for a property to be resolving in
  the full subcategory on an extension-closed property.
* `TauCeti.ExactStructure.isResolving_isProjective`: finite projective resolutions make the
  relatively projective objects a resolving subcategory.
* `TauCeti.ExactStructure.IsPreresolving.of_exists_isDeflation`: an extension-closed property
  closed under kernels of deflations between its objects is preresolving if every object receives a
  deflation from one of its objects.
* `TauCeti.ExactStructure.IsPreresolving.isResolving`: a preresolving property is resolving if every
  object has a finite resolution.
* `TauCeti.ExactStructure.isPreresolving_of_le_isProjective`: a retract-closed additive class of
  relative projectives is preresolving.
* `TauCeti.ExactStructure.IsPreresolving.exists_finiteResolution_X₂_length_le`,
  `TauCeti.ExactStructure.IsPreresolving.exists_finiteResolution_X₃_length_le_succ` and
  `TauCeti.ExactStructure.IsPreresolving.exists_finiteResolution_X₁_length_le`: the three
  inequalities above, the last of which is **dimension shifting**.
* `TauCeti.ExactStructure.IsPreresolving.prop_X₁_of_exists_finiteResolution_length_le_one`: if the
  quotient of a conflation has `P`-dimension at most one and the middle term satisfies `P`, so does
  the kernel.
* `TauCeti.ExactEquiv.isResolving_inverseImage_inverse`: resolving properties are transported along
  exact equivalences.

## References

* Charles A. Weibel, *The K-book: An Introduction to Algebraic K-theory*, Chapter II,
  Section 7, especially Theorem II.7.6.
* Daniel Quillen, *Higher algebraic K-theory: I*, in *Algebraic K-theory I*, Lecture Notes in
  Mathematics **341** (1973), 85--147, §4, Corollary 1 of Theorem 3, pp. 109--111, for the
  refinement hypothesis and the three inequalities.
-/

public section

namespace TauCeti

open CategoryTheory CategoryTheory.Limits ZeroObject

universe v u v' u'

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C]
  [HasBinaryBiproducts C]

namespace ExactStructure

variable (E : ExactStructure C) (P : ObjectProperty C)

/-- An object property is **resolving** for an exact structure when it is additive and extension
closed, is closed under kernels of deflations between its objects, and gives a finite resolution
of every ambient object.

The first two fields imply that `P` is closed under isomorphisms, so repleteness is exposed as a
derived theorem rather than duplicated in the structure. -/
class IsResolving : Prop extends P.ContainsZero, P.IsClosedUnderBinaryProducts where
  /-- Extensions of two resolving objects are resolving. -/
  isExtensionClosed : E.IsExtensionClosed P
  /-- The kernel term of a conflation is resolving when its middle and quotient terms are. -/
  prop_X₁ {S : ShortComplex C} (hS : E.Conflation S) (h₂ : P S.X₂) (h₃ : P S.X₃) : P S.X₁
  /-- Every object admits a finite resolution by resolving objects. -/
  finiteResolution (X : C) : E.admitsFiniteResolution P X

/-- An object property is **preresolving** for an exact structure when it is additive and extension
closed, is closed under kernels of deflations between its objects, and every deflation `X ↠ Q` onto
one of its objects is refined by one of its objects: there is a morphism `Q' ⟶ X` from an object of
the property such that `Q' ⟶ X ↠ Q` is again a deflation.

These are the hypotheses of the resolution theorem that do not refer to finite resolutions of the
ambient objects. They hold for a resolving property (`TauCeti.ExactStructure.IsResolving`) and for a
retract-closed additive class of relative projectives
(`TauCeti.ExactStructure.isPreresolving_of_le_isProjective`), and they make the property resolving
in the full subcategory of the objects with finite resolutions. -/
class IsPreresolving : Prop extends P.ContainsZero, P.IsClosedUnderBinaryProducts where
  /-- Extensions of two objects of the property satisfy the property. -/
  isExtensionClosed : E.IsExtensionClosed P
  /-- The kernel term of a conflation satisfies the property when its middle and quotient terms
  do. -/
  prop_X₁ {S : ShortComplex C} (hS : E.Conflation S) (h₂ : P S.X₂) (h₃ : P S.X₃) : P S.X₁
  /-- Every deflation onto an object of the property is refined by an object of the property. -/
  exists_isDeflation_comp {X Q : C} {p : X ⟶ Q} (hp : E.IsDeflation p) (hQ : P Q) :
    ∃ (Q' : C) (f : Q' ⟶ X), P Q' ∧ E.IsDeflation (f ≫ p)

variable {E P} in
/-- An extension-closed property which is closed under kernels of deflations between its objects is
preresolving if every object of the ambient category receives a deflation from one of its objects.
That the property contains a zero object and is closed under binary products follows. -/
theorem IsPreresolving.of_exists_isDeflation (hP : E.IsExtensionClosed P)
    (hker : ∀ {S : ShortComplex C}, E.Conflation S → P S.X₂ → P S.X₃ → P S.X₁)
    (hcover : ∀ X, ∃ (Q : C) (f : Q ⟶ X), P Q ∧ E.IsDeflation f) : E.IsPreresolving P :=
  -- `P` contains the kernel of the identity of any of its objects.
  have ⟨_, _, hQ, _⟩ := hcover 0
  have : P.ContainsZero := ⟨0, isZero_zero C, hker (E.conflation_zero_id _) hQ hQ⟩
  have := hP.isClosedUnderIsomorphisms
  { toIsClosedUnderLimitsOfShape := hP.isClosedUnderBinaryProducts
    isExtensionClosed := hP
    prop_X₁ := hker
    exists_isDeflation_comp {X _ p} hp _ :=
      have ⟨Q', f, hQ', hf⟩ := hcover X
      ⟨Q', f, hQ', E.isDeflation_comp f p hf hp⟩ }

/-- A resolving property is preresolving. -/
instance IsResolving.isPreresolving [E.IsResolving P] : E.IsPreresolving P :=
  .of_exists_isDeflation IsResolving.isExtensionClosed IsResolving.prop_X₁ fun X ↦
    have ⟨_, Q, _, f, _, hQ, hf, _⟩ := E.exists_conflation_prop_X₂_admitsFiniteResolution_X₁
      (P := P) X (IsResolving.finiteResolution X)
    ⟨Q, f, hQ, E.isDeflation_g hf⟩

variable {E P} in
/-- A preresolving property is resolving if every object has a finite resolution by its objects. -/
theorem IsPreresolving.isResolving [E.IsPreresolving P]
    (h : ∀ X, E.admitsFiniteResolution P X) : E.IsResolving P where
  isExtensionClosed := IsPreresolving.isExtensionClosed
  prop_X₁ := IsPreresolving.prop_X₁
  finiteResolution := h

/-- The exact structure on the full subcategory of resolving objects induced from the ambient
exact structure. Its conflations are precisely the ambient conflations whose three terms satisfy
`P`. It is by definition `TauCeti.ExactStructure.fullSubcategory`, so the Grothendieck-group
API of induced structures applies to it unchanged. -/
noncomputable abbrev resolvingSubcategory [E.IsResolving P] : ExactStructure P.FullSubcategory :=
  E.fullSubcategory P IsResolving.isExtensionClosed

/-- The inclusion of a resolving subcategory preserves conflations. -/
theorem IsResolving.isConflationExact_ι [E.IsResolving P] :
    (E.resolvingSubcategory P).IsConflationExact E P.ι where
  map_conflation hS := (E.fullSubcategory_conflation_iff IsResolving.isExtensionClosed _).mp hS

/-- The inclusion of a resolving subcategory reflects conflations. -/
theorem IsResolving.reflectsConflations_ι [E.IsResolving P] :
    (E.resolvingSubcategory P).ReflectsConflations E P.ι where
  reflects_conflation hS :=
    (E.fullSubcategory_conflation_iff IsResolving.isExtensionClosed _).mpr hS

/-- The essential image of the inclusion of a resolving subcategory is the resolving property. -/
theorem IsResolving.essImage_ι [E.IsResolving P] : P.ι.essImage = P :=
  have : P.IsClosedUnderIsomorphisms := ObjectProperty.isClosedUnderIsomorphisms_of_containsZero P
  P.essImage_ι.trans P.isoClosure_eq_self

/-- The essential image of the inclusion of a resolving subcategory is resolving. -/
instance isResolving_essImage_ι [E.IsResolving P] : E.IsResolving P.ι.essImage :=
  (IsResolving.essImage_ι E P).symm ▸ ‹E.IsResolving P›

/-- The property of all objects is resolving for every exact structure. -/
instance isResolving_top : E.IsResolving (⊤ : ObjectProperty C) where
  isExtensionClosed := ⟨fun _ _ _ => trivial⟩
  prop_X₁ _ _ _ := trivial
  finiteResolution _ := (E.admitsFiniteResolution_iff _).mpr ⟨.base trivial⟩

variable {E P} in
/-- A class of relative projectives which contains a zero object and is closed under binary products
and retracts is preresolving. -/
theorem isPreresolving_of_le_isProjective [P.ContainsZero] [P.IsClosedUnderBinaryProducts]
    [P.IsStableUnderRetracts] (hP : P ≤ E.isProjective) : E.IsPreresolving P where
  isExtensionClosed := E.isExtensionClosed_of_le_isProjective hP
  -- A conflation with projective quotient splits, so its kernel is a retract of its middle term.
  prop_X₁ {S} hS h₂ h₃ :=
    let s := E.splittingOfProjective hS (hP _ h₃)
    P.prop_of_retract ⟨S.f, s.r, s.f_r⟩ h₂
  exists_isDeflation_comp hp hQ :=
    have ⟨_, Q', _, f, _, _, hQ', hf⟩ := exists_prop_conflation_comp_of_le_isProjective hP hp hQ
    ⟨Q', f, hQ', E.isDeflation_g hf⟩

/-- If every object admits a finite resolution by relative projectives, then the relative
projectives form a resolving subcategory. -/
theorem isResolving_isProjective
    (hfinite : ∀ X : C, E.admitsFiniteResolution E.isProjective X) :
    E.IsResolving E.isProjective :=
  have := isPreresolving_of_le_isProjective (E := E) le_rfl
  IsPreresolving.isResolving hfinite

variable {E P} in
/-- Let `P` and `Q` be extension-closed properties. If `P` is closed under kernels of deflations
between its objects, and if every object of `Q` has a finite resolution by objects satisfying `P`
and `Q` with syzygies in `Q`, then `P` is resolving in the exact category of the objects of `Q`. -/
theorem isResolving_inverseImage_ι {Q : ObjectProperty C} [Q.ContainsZero]
    [Q.IsClosedUnderBinaryProducts] (hQ : E.IsExtensionClosed Q) (hP : E.IsExtensionClosed P)
    (hker : ∀ {S : ShortComplex C}, E.Conflation S → P S.X₂ → P S.X₃ → P S.X₁)
    (hres : (E.fullSubcategory Q hQ).admitsFiniteResolution (P.inverseImage Q.ι) = ⊤) :
    (E.fullSubcategory Q hQ).IsResolving (P.inverseImage Q.ι) := by
  -- The last term of a resolution of a zero object is some object `X` of `P`, so `P` contains the
  -- kernel of the identity of `X`.
  obtain ⟨r⟩ := (admitsFiniteResolution_iff _ _).1
    (hres.ge (0 : Q.FullSubcategory) trivial)
  have h0 : P 0 := hker (E.conflation_zero_id _) r.prop_syzygy_length r.prop_syzygy_length
  have : P.ContainsZero := ⟨0, isZero_zero C, h0⟩
  have := hP.isClosedUnderIsomorphisms
  have := hQ.isClosedUnderIsomorphisms
  have := hP.isClosedUnderBinaryProducts
  exact
    { exists_zero := ⟨⟨0, Q.prop_zero⟩, .of_full_of_faithful_of_isZero Q.ι _ (isZero_zero C), h0⟩
      toIsClosedUnderLimitsOfShape := inferInstance
      isExtensionClosed := hP.inverseImage (E.isConflationExact_ι hQ)
      prop_X₁ hS h₂ h₃ := hker ((E.isConflationExact_ι hQ).map_conflation hS) h₂ h₃
      finiteResolution _ := hres.ge _ trivial }

section DimensionShifting

variable {E P} [E.IsPreresolving P]

/-- A deflation onto an object of a preresolving property `P` is refined by a deflation from an
object of `P` whose kernel is in `P`. -/
theorem IsPreresolving.exists_prop_conflation_comp {X Q : C} {p : X ⟶ Q}
    (hp : E.IsDeflation p) (hQ : P Q) :
    ∃ (K Q' : C) (i : K ⟶ Q') (f : Q' ⟶ X) (w : i ≫ f ≫ p = 0), P K ∧ P Q' ∧
      E.Conflation (ShortComplex.mk i (f ≫ p) w) := by
  obtain ⟨Q', f, hQ', hf⟩ := IsPreresolving.exists_isDeflation_comp hp hQ
  obtain ⟨K, i, w, hK⟩ := (E.isDeflation_iff _).1 hf
  exact ⟨K, Q', i, f, w, IsPreresolving.prop_X₁ hK hQ' hQ, hQ', hK⟩

/-- **Extensions do not raise the `P`-dimension.** If the outer terms of a conflation have
`P`-dimension at most `n`, then so does the middle term. -/
theorem IsPreresolving.exists_finiteResolution_X₂_length_le {n : ℕ} {S : ShortComplex C}
    (hS : E.Conflation S) (h₁ : ∃ r : E.FiniteResolution P S.X₁, r.length ≤ n)
    (h₃ : ∃ r : E.FiniteResolution P S.X₃, r.length ≤ n) :
    ∃ r : E.FiniteResolution P S.X₂, r.length ≤ n :=
  exists_finiteResolution_X₂_length_le_of_refinement IsPreresolving.isExtensionClosed
    IsPreresolving.exists_prop_conflation_comp hS h₁ h₃

/-- If the kernel of a conflation has `P`-dimension at most `n` and the middle term has
`P`-dimension at most `n + 1`, then the quotient has `P`-dimension at most `n + 1`. -/
theorem IsPreresolving.exists_finiteResolution_X₃_length_le_succ {n : ℕ} {S : ShortComplex C}
    (hS : E.Conflation S) (h₁ : ∃ r : E.FiniteResolution P S.X₁, r.length ≤ n)
    (h₂ : ∃ r : E.FiniteResolution P S.X₂, r.length ≤ n + 1) :
    ∃ r : E.FiniteResolution P S.X₃, r.length ≤ n + 1 :=
  exists_finiteResolution_X₃_length_le_succ_of_refinement IsPreresolving.isExtensionClosed
    IsPreresolving.exists_prop_conflation_comp hS h₁ h₂

/-- **Dimension shifting.** If the middle term of a conflation has `P`-dimension at most `n` and
the quotient has `P`-dimension at most `n + 1`, then the kernel has `P`-dimension at most `n`. In
particular, if `K ↪ Q ↠ X` is a conflation with `Q` in `P` and `X` has `P`-dimension at most
`n + 1`, then `K` has `P`-dimension at most `n`, whichever first step `Q ↠ X` is chosen. -/
theorem IsPreresolving.exists_finiteResolution_X₁_length_le {n : ℕ} {S : ShortComplex C}
    (hS : E.Conflation S) (h₂ : ∃ r : E.FiniteResolution P S.X₂, r.length ≤ n)
    (h₃ : ∃ r : E.FiniteResolution P S.X₃, r.length ≤ n + 1) :
    ∃ r : E.FiniteResolution P S.X₁, r.length ≤ n := by
  -- If `X₂` satisfies `P`, pull back along the first step `Q₀ ↠ X₃` of a short resolution: the
  -- pullback is an extension of `X₂`, and `X₁` is the kernel of its deflation onto `Q₀`.
  have kernel {m : ℕ} {T : ShortComplex C} (hT : E.Conflation T) (hT₂ : P T.X₂)
      (hT₃ : ∃ r : E.FiniteResolution P T.X₃, r.length ≤ m + 1) :
      ∃ r : E.FiniteResolution P T.X₁, r.length ≤ m := by
    obtain ⟨K₀, Q₀, i₀, p₀, h₀, hQ₀, hc₀, hK₀⟩ :=
      E.exists_conflation_of_exists_finiteResolution_length_le_succ hT₃
    obtain ⟨W, a, b, j, j', hj, hj', -, hW, hW'⟩ := E.exists_conflation_of_common_target hT hc₀
    exact E.exists_finiteResolution_X₁_length_le_of_prop_X₃ (P := P) IsPreresolving.prop_X₁
      (S := ShortComplex.mk j b hj) hW hQ₀
      (exists_finiteResolution_X₂_length_le (S := ShortComplex.mk j' a hj') hW' hK₀
        ⟨.base hT₂, by simp⟩)
  cases n with
  | zero =>
    obtain ⟨r, hr⟩ := h₂
    exact kernel hS (by simpa using r.prop_syzygy hr) h₃
  | succ n =>
    -- Cover `X₂` by an object `Q` of `P`, with kernel `K`. The kernel `L` of `Q ↠ X₂ ↠ X₃` maps
    -- onto `X₁` with kernel `K`.
    obtain ⟨K, Q, i, a, hia, hQ, hc, hK⟩ :=
      E.exists_conflation_of_exists_finiteResolution_length_le_succ h₂
    obtain ⟨L, c, α, β, hc', hβ, hL, hKL, -, -⟩ := E.exists_conflation_comp' hS hc
    exact exists_finiteResolution_X₃_length_le_succ (S := ShortComplex.mk β α hβ) hKL hK
      (kernel (T := ShortComplex.mk c (a ≫ S.g) hc') hL hQ h₃)

/-- If `K ↪ Q ↠ X` is a conflation with `Q` in `P` and `X` has `P`-dimension at most one, then `K`
lies in `P`. In particular, when every object has `P`-dimension at most one, `P` is closed under
admissible subobjects. -/
theorem IsPreresolving.prop_X₁_of_exists_finiteResolution_length_le_one {S : ShortComplex C}
    (hS : E.Conflation S) (h₂ : P S.X₂) (h₃ : ∃ r : E.FiniteResolution P S.X₃, r.length ≤ 1) :
    P S.X₁ := by
  obtain ⟨r, hr⟩ := exists_finiteResolution_X₁_length_le (n := 0) hS ⟨.base h₂, by simp⟩ h₃
  simpa using r.prop_syzygy hr

end DimensionShifting

end ExactStructure

namespace ExactEquiv

variable {D : Type u'} [Category.{v'} D] [Preadditive D] [HasZeroObject D] [HasBinaryBiproducts D]
  {E : ExactStructure C} {E' : ExactStructure D} {P : ObjectProperty C}

/-- An exact equivalence transports finite resolutions without changing their length: `Y` has a
resolution of length at most `n` by the objects whose images under the inverse satisfy `P` as soon
as the image of `Y` has a `P`-resolution of length at most `n`. -/
theorem exists_finiteResolution_inverseImage_inverse_length_le [P.IsClosedUnderIsomorphisms]
    (h : ExactEquiv E E') {n : ℕ} {Y : D}
    (hY : ∃ r : E.FiniteResolution P (h.equiv.inverse.obj Y), r.length ≤ n) :
    ∃ r : E'.FiniteResolution (P.inverseImage h.equiv.inverse) Y, r.length ≤ n := by
  rw [← ExactStructure.admitsFiniteResolutionOfLengthLE_iff] at hY ⊢
  exact ObjectProperty.prop_of_iso _ (h.equiv.counitIso.app Y) <|
    E.admitsFiniteResolutionOfLengthLE_le_inverseImage P (P' := P.inverseImage h.equiv.inverse)
      h.isConflationExact (fun X hX ↦ P.prop_of_iso (h.equiv.unitIso.app X) hX) n _ hY

/-- **Resolving properties are transported along exact equivalences.** If `P` is resolving for `E`
and `h` is an exact equivalence from `E` to `E'`, the objects whose images under the inverse of `h`
satisfy `P` are resolving for `E'`. -/
theorem isResolving_inverseImage_inverse (h : ExactEquiv E E') [E.IsResolving P] :
    E'.IsResolving (P.inverseImage h.equiv.inverse) :=
  have : P.IsClosedUnderIsomorphisms := ObjectProperty.isClosedUnderIsomorphisms_of_containsZero P
  { toContainsZero := inferInstance
    toIsClosedUnderLimitsOfShape := inferInstance
    isExtensionClosed :=
      (ExactStructure.IsResolving.isExtensionClosed (E := E)).inverseImage
        h.inverse_isConflationExact
    prop_X₁ hS h₂ h₃ :=
      ExactStructure.IsResolving.prop_X₁ (E := E)
        (h.inverse_isConflationExact.map_conflation hS) h₂ h₃
    finiteResolution Y := by
      obtain ⟨r⟩ := (E.admitsFiniteResolution_iff P).1
        (ExactStructure.IsResolving.finiteResolution (h.equiv.inverse.obj Y))
      obtain ⟨s, -⟩ := h.exists_finiteResolution_inverseImage_inverse_length_le ⟨r, le_rfl⟩
      exact (E'.admitsFiniteResolution_iff _).2 ⟨s⟩ }

end ExactEquiv

end TauCeti
