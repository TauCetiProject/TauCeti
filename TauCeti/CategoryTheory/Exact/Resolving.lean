/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Exact.Equivalence
public import TauCeti.CategoryTheory.Exact.ExtensionClosed
public import TauCeti.CategoryTheory.Exact.Projective
import TauCeti.CategoryTheory.Exact.Bicartesian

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

The proofs use only pullbacks of deflations and the Noether conflation of a composite deflation. The
inequalities are what make the Euler class of a finite resolution well defined in
`TauCeti/CategoryTheory/GrothendieckGroup/Resolving.lean`, and the objects of bounded `P`-dimension
exact subcategories in `TauCeti/CategoryTheory/Exact/Resolving/Dimension.lean`.

## Main definitions

* `TauCeti.ExactStructure.IsResolving`: the resolving hypotheses for an object property.
* `TauCeti.ExactStructure.IsPreresolving`: the same hypotheses without finite resolutions of all
  ambient objects.
* `TauCeti.ExactStructure.resolvingSubcategory`: the induced exact structure on the full
  subcategory.

## Main results

* `TauCeti.ExactStructure.IsResolving.prop_X₁`: closure under kernels of admissible deflations.
* `TauCeti.ExactStructure.IsResolving.isConflationExact_ι` and
  `TauCeti.ExactStructure.IsResolving.reflectsConflations_ι`: the inclusion preserves and
  reflects conflations.
* `TauCeti.ExactStructure.isResolving_top`: the full category is resolving.
* `TauCeti.ExactStructure.isResolving_isProjective`: finite projective resolutions make the
  relatively projective objects a resolving subcategory.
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

/-- A resolving property is preresolving: every object `X` is the target of a deflation from an
object of the property. -/
instance IsResolving.isPreresolving [E.IsResolving P] : E.IsPreresolving P where
  isExtensionClosed := IsResolving.isExtensionClosed
  prop_X₁ := IsResolving.prop_X₁
  exists_isDeflation_comp {X Q p} hp _ := by
    have : P.IsClosedUnderIsomorphisms := ObjectProperty.isClosedUnderIsomorphisms_of_containsZero P
    obtain ⟨_, Q', _, f, _, hQ', hf, -⟩ := E.exists_conflation_prop_X₂_admitsFiniteResolution_X₁
      (P := P) X (IsResolving.finiteResolution X)
    exact ⟨Q', f, hQ', E.isDeflation_comp f p (E.isDeflation_g hf) hp⟩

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
and retracts is preresolving. A conflation with projective quotient splits, so its kernel is a
retract of its middle term, and a deflation onto a projective object has a section. -/
theorem isPreresolving_of_le_isProjective [P.ContainsZero] [P.IsClosedUnderBinaryProducts]
    [P.IsStableUnderRetracts] (hP : P ≤ E.isProjective) : E.IsPreresolving P where
  isExtensionClosed := E.isExtensionClosed_of_le_isProjective hP
  prop_X₁ {S} hS h₂ h₃ :=
    let s := E.splittingOfProjective hS (hP _ h₃)
    P.prop_of_retract ⟨S.f, s.r, s.f_r⟩ h₂
  exists_isDeflation_comp {X Q p} hp hQ :=
    ⟨Q, (hP _ hQ).factorThru hp (𝟙 Q), hQ, by simpa using E.isDeflation_id Q⟩

/-- If every object admits a finite resolution by relative projectives, then the relative
projectives form a resolving subcategory. -/
theorem isResolving_isProjective
    (hfinite : ∀ X : C, E.admitsFiniteResolution E.isProjective X) :
    E.IsResolving E.isProjective :=
  have := isPreresolving_of_le_isProjective (E := E) le_rfl
  { isExtensionClosed := IsPreresolving.isExtensionClosed
    prop_X₁ := IsPreresolving.prop_X₁
    finiteResolution := hfinite }

section DimensionShifting

variable {E P} [E.IsPreresolving P]

/-- If the middle term of a conflation has `P`-dimension at most `n + 1`, and extensions of the
kernel by objects of `P`-dimension at most `n` have `P`-dimension at most `n`, then the quotient has
`P`-dimension at most `n + 1`. -/
private theorem exists_finiteResolution_X₃_of_extension [P.IsClosedUnderIsomorphisms] {n : ℕ}
    {S : ShortComplex C} (hS : E.Conflation S)
    (ext : ∀ {T : ShortComplex C}, E.Conflation T → T.X₃ = S.X₁ →
      (∃ r : E.FiniteResolution P T.X₁, r.length ≤ n) →
      ∃ r : E.FiniteResolution P T.X₂, r.length ≤ n)
    (h₂ : ∃ r : E.FiniteResolution P S.X₂, r.length ≤ n + 1) :
    ∃ r : E.FiniteResolution P S.X₃, r.length ≤ n + 1 := by
  -- Cover `X₂` by an object `Q` of `P`, with kernel `K` of `P`-dimension at most `n`. The kernel
  -- of `Q ↠ X₂ ↠ X₃` is an extension of `X₁` by `K`.
  obtain ⟨K, Q, i, a, hia, hQ, hc, hK⟩ :=
    E.exists_conflation_of_exists_finiteResolution_length_le_succ h₂
  obtain ⟨L, c, α, β, hc', hβ, hL, hKL, -, -⟩ := E.exists_conflation_comp' hS hc
  obtain ⟨t, ht⟩ := ext hKL rfl hK
  exact ⟨.step hQ c (a ≫ S.g) hc' hL t, by simpa using ht⟩

/-- An extension of an object of `P` by an object of `P`-dimension at most `n` has `P`-dimension at
most `n`. -/
private theorem exists_finiteResolution_X₂_of_prop_X₃ (n : ℕ) {S : ShortComplex C}
    (hS : E.Conflation S) (h₃ : P S.X₃) (h₁ : ∃ r : E.FiniteResolution P S.X₁, r.length ≤ n) :
    ∃ r : E.FiniteResolution P S.X₂, r.length ≤ n := by
  have : P.IsClosedUnderIsomorphisms := ObjectProperty.isClosedUnderIsomorphisms_of_containsZero P
  induction n generalizing S with
  | zero =>
    obtain ⟨r, hr⟩ := h₁
    have hX₁ : P S.X₁ := by simpa using r.prop_syzygy hr
    exact ⟨.base (IsPreresolving.isExtensionClosed.prop_X₂ hS hX₁ h₃), by simp⟩
  | succ n ih =>
    -- Choose `f : Q ⟶ X₂` with `Q` in `P` such that `Q ⟶ X₂ ↠ X₃` is a deflation. The pullback of
    -- `X₂ ↠ X₃` along it splits as `X₁ ⊞ Q`, and maps onto `X₂` with kernel in `P`.
    obtain ⟨r, hr⟩ := h₁
    obtain ⟨Q, f, hQ, hf⟩ := IsPreresolving.exists_isDeflation_comp (E.isDeflation_g hS) h₃
    obtain ⟨L, i, hi, hL⟩ := (E.isDeflation_iff _).1 hf
    obtain ⟨W, a, b, j, j', hj, hj', sq, hW, hW'⟩ := E.exists_conflation_of_common_target hS hL
    let s := (E.isKernelCokernelPair _ hW).splittingOfSection (sq.lift f (𝟙 Q) (by simp)) (by simp)
    refine exists_finiteResolution_X₃_of_extension hW' (fun hT h ↦ ih hT ?_)
      ⟨(r.biprod (.base hQ)).ofIso s.isoBinaryBiproduct.symm, by simpa using hr⟩
    rw [h]
    exact IsPreresolving.prop_X₁ (S := ShortComplex.mk i (f ≫ S.g) hi) hL hQ h₃

/-- **Extensions do not raise the `P`-dimension.** If the outer terms of a conflation have
`P`-dimension at most `n`, then so does the middle term. -/
theorem IsPreresolving.exists_finiteResolution_X₂_length_le {n : ℕ} {S : ShortComplex C}
    (hS : E.Conflation S) (h₁ : ∃ r : E.FiniteResolution P S.X₁, r.length ≤ n)
    (h₃ : ∃ r : E.FiniteResolution P S.X₃, r.length ≤ n) :
    ∃ r : E.FiniteResolution P S.X₂, r.length ≤ n := by
  have : P.IsClosedUnderIsomorphisms := ObjectProperty.isClosedUnderIsomorphisms_of_containsZero P
  induction n generalizing S with
  | zero =>
    obtain ⟨r, hr⟩ := h₃
    exact exists_finiteResolution_X₂_of_prop_X₃ 0 hS (by simpa using r.prop_syzygy hr) h₁
  | succ n ih =>
    -- The pullback `W` of `X₂ ↠ X₃` along `Q ↠ X₃`, with `Q` in `P`, is an extension of `Q` by
    -- `X₁`, and maps onto `X₂` with the same kernel as `Q ↠ X₃`.
    obtain ⟨K, Q, i, p, hip, hQ, hc, hK⟩ :=
      E.exists_conflation_of_exists_finiteResolution_length_le_succ h₃
    obtain ⟨W, a, b, j, j', hj, hj', -, hW, hW'⟩ := E.exists_conflation_of_common_target hS hc
    exact exists_finiteResolution_X₃_of_extension hW' (fun hT h h₁ ↦ ih hT h₁ (by rw [h]; exact hK))
      (exists_finiteResolution_X₂_of_prop_X₃ (n + 1) (S := ShortComplex.mk j b hj) hW hQ h₁)

/-- If the kernel of a conflation has `P`-dimension at most `n` and the middle term has
`P`-dimension at most `n + 1`, then the quotient has `P`-dimension at most `n + 1`. -/
theorem IsPreresolving.exists_finiteResolution_X₃_length_le_succ {n : ℕ} {S : ShortComplex C}
    (hS : E.Conflation S) (h₁ : ∃ r : E.FiniteResolution P S.X₁, r.length ≤ n)
    (h₂ : ∃ r : E.FiniteResolution P S.X₂, r.length ≤ n + 1) :
    ∃ r : E.FiniteResolution P S.X₃, r.length ≤ n + 1 :=
  have : P.IsClosedUnderIsomorphisms := ObjectProperty.isClosedUnderIsomorphisms_of_containsZero P
  exists_finiteResolution_X₃_of_extension hS
    (fun hT h h₁' ↦ exists_finiteResolution_X₂_length_le hT h₁' (by rwa [h])) h₂

/-- **Dimension shifting.** If the middle term of a conflation has `P`-dimension at most `n` and
the quotient has `P`-dimension at most `n + 1`, then the kernel has `P`-dimension at most `n`. In
particular, if `K ↪ Q ↠ X` is a conflation with `Q` in `P` and `X` has `P`-dimension at most
`n + 1`, then `K` has `P`-dimension at most `n`, whichever first step `Q ↠ X` is chosen. -/
theorem IsPreresolving.exists_finiteResolution_X₁_length_le {n : ℕ} {S : ShortComplex C}
    (hS : E.Conflation S) (h₂ : ∃ r : E.FiniteResolution P S.X₂, r.length ≤ n)
    (h₃ : ∃ r : E.FiniteResolution P S.X₃, r.length ≤ n + 1) :
    ∃ r : E.FiniteResolution P S.X₁, r.length ≤ n := by
  have : P.IsClosedUnderIsomorphisms := ObjectProperty.isClosedUnderIsomorphisms_of_containsZero P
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
      (exists_finiteResolution_X₂_of_prop_X₃ m (S := ShortComplex.mk j' a hj') hW' hT₂ hK₀)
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
  obtain ⟨r, hr⟩ := hY
  exact ⟨.ofIso (h.equiv.counitIso.app Y) (r.map (P' := P.inverseImage h.equiv.inverse)
    h.isConflationExact fun X hX ↦ P.prop_of_iso (h.equiv.unitIso.app X) hX),
    (ExactStructure.FiniteResolution.length_ofIso _ _).trans_le ((r.length_map _ _).trans_le hr)⟩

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
