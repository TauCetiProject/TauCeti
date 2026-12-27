/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Exact.Equivalence
public import TauCeti.CategoryTheory.Exact.ExtensionClosed
public import TauCeti.CategoryTheory.Exact.Projective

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

Finally, the resolving hypotheses control `P`-dimension along conflations with a resolving term.
The proofs use only pullbacks of deflations and the Noether conflation of a composite deflation,
never a splitting, and are what make the Euler class of a finite resolution well defined in
`TauCeti/CategoryTheory/GrothendieckGroup/Resolving.lean`.

## Main definitions

* `TauCeti.ExactStructure.IsResolving`: the resolving hypotheses for an object property.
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
* `TauCeti.ExactStructure.IsResolving.exists_finiteResolution_X₁_length_le_of_prop_X₂`:
  **dimension shifting**. If `K ↪ Q ↠ X` is a conflation with `Q` resolving and `X` has
  `P`-dimension at most `n + 1`, then `K` has `P`-dimension at most `n`.
* `TauCeti.ExactStructure.IsResolving.exists_finiteResolution_X₂_length_le_of_prop_X₃` and
  `TauCeti.ExactStructure.IsResolving.exists_finiteResolution_X₁_length_le_of_prop_X₃`: extensions
  of a resolving object, and kernels of deflations onto one, do not raise `P`-dimension.
* `TauCeti.ExactStructure.IsResolving.prop_X₁_of_exists_finiteResolution_length_le_one`: if the
  quotient of a conflation has `P`-dimension at most one and the middle term satisfies `P`, so does
  the kernel.
* `TauCeti.ExactEquiv.isResolving_inverseImage_inverse`: resolving properties are transported along
  exact equivalences.
* `TauCeti.ExactStructure.ReflectsConflations.isDeflation_of_isDeflation_map`: a fully faithful
  functor which reflects conflations reflects the deflations whose kernels lie in its essential
  image.

## References

* Charles A. Weibel, *The K-book: An Introduction to Algebraic K-theory*, Chapter II,
  Section 7, especially Theorem II.7.6.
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

/-- If every object admits a finite resolution by relative projectives, then the relative
projectives form a resolving subcategory.

Extension closure follows because an extension with projective quotient splits. For kernel
closure, a conflation with projective quotient identifies its middle term with the biproduct of
its kernel and quotient; hence the kernel is a retract of the projective middle term. -/
theorem isResolving_isProjective
    (hfinite : ∀ X : C, E.admitsFiniteResolution E.isProjective X) :
    E.IsResolving E.isProjective where
  isExtensionClosed := E.isExtensionClosed_of_le_isProjective le_rfl
  prop_X₁ {S} hS h₂ h₃ := by
    let s := E.splittingOfProjective hS h₃
    have hbiprod : E.isProjective (S.X₁ ⊞ S.X₃) :=
      E.isProjective.prop_of_iso s.isoBinaryBiproduct h₂
    exact ObjectProperty.IsStableUnderRetracts.of_biprod_left E.isProjective hbiprod
  finiteResolution := hfinite

section DimensionShifting

variable {E P} [E.IsResolving P]

/-- The two halves of the dimension-shifting induction: at level `n`, an extension of an object
of `P` by an object of `P`-dimension at most `n` has `P`-dimension at most `n`, and a kernel of a
deflation from an object of `P` onto an object of `P`-dimension at most `n + 1` has
`P`-dimension at most `n`. -/
private theorem dimension_shift_aux (n : ℕ) :
    (∀ {S : ShortComplex C}, E.Conflation S → P S.X₃ →
      (∃ r : E.FiniteResolution P S.X₁, r.length ≤ n) →
      ∃ r : E.FiniteResolution P S.X₂, r.length ≤ n) ∧
    (∀ {S : ShortComplex C}, E.Conflation S → P S.X₂ →
      (∃ r : E.FiniteResolution P S.X₃, r.length ≤ n + 1) →
      ∃ r : E.FiniteResolution P S.X₁, r.length ≤ n) := by
  have : P.IsClosedUnderIsomorphisms := ObjectProperty.isClosedUnderIsomorphisms_of_containsZero P
  -- The kernel statement at level `n` follows from the extension statement at level `n`, by
  -- pulling back the given deflation along the first step of a short resolution.
  have kernel : ∀ n : ℕ, (∀ {S : ShortComplex C}, E.Conflation S → P S.X₃ →
      (∃ r : E.FiniteResolution P S.X₁, r.length ≤ n) →
      ∃ r : E.FiniteResolution P S.X₂, r.length ≤ n) →
      ∀ {S : ShortComplex C}, E.Conflation S → P S.X₂ →
        (∃ r : E.FiniteResolution P S.X₃, r.length ≤ n + 1) →
        ∃ r : E.FiniteResolution P S.X₁, r.length ≤ n := by
    intro n ext S hS h₂ h₃
    obtain ⟨K₀, Q₀, i₀, p₀, h₀, hQ₀, hc₀, hK₀⟩ :=
      E.exists_conflation_of_exists_finiteResolution_length_le_succ h₃
    have : HasPullback S.g p₀ :=
      E.hasPullbacks_deflations.hasPullback p₀ (E.isDeflation_g hS)
    have sq : IsPullback (pullback.fst S.g p₀) (pullback.snd S.g p₀) S.g p₀ :=
      IsPullback.of_hasPullback _ _
    let T₁ := ShortComplex.mk (baseChangeι S sq) (pullback.snd S.g p₀)
      (baseChangeι_snd S sq)
    have hY₁ : E.Conflation T₁ := by
      simpa only [T₁, baseChange_def] using E.conflation_baseChange hS sq
    let T₂ := ShortComplex.mk (baseChangeι (ShortComplex.mk i₀ p₀ h₀) sq.flip)
      (pullback.fst S.g p₀) (baseChangeι_snd (ShortComplex.mk i₀ p₀ h₀) sq.flip)
    have hY₂ : E.Conflation T₂ := by
      simpa only [T₂, baseChange_def] using E.conflation_baseChange hc₀ sq.flip
    exact E.exists_finiteResolution_X₁_length_le_of_prop_X₃ (P := P)
      IsResolving.prop_X₁ (S := T₁) hY₁ hQ₀ (ext (S := T₂) hY₂ h₂ hK₀)
  induction n with
  | zero =>
      have ext : ∀ {S : ShortComplex C}, E.Conflation S → P S.X₃ →
          (∃ r : E.FiniteResolution P S.X₁, r.length ≤ 0) →
          ∃ r : E.FiniteResolution P S.X₂, r.length ≤ 0 := by
        rintro S hS h₃ ⟨r, hr⟩
        have hX₁ : P S.X₁ := by simpa using r.prop_syzygy hr
        exact ⟨.base (IsResolving.isExtensionClosed.prop_X₂ hS hX₁ h₃), by simp⟩
      exact ⟨ext, kernel 0 ext⟩
  | succ n ih =>
      -- Cover `X₂` by an object `Q` of `P`; the kernel `L` of `Q ↠ X₂ ↠ X₃` satisfies `P`, and
      -- the kernel of `Q ↠ X₂` is a kernel of `L ↠ X₁`, of `P`-dimension at most `n`.
      have ext : ∀ {S : ShortComplex C}, E.Conflation S → P S.X₃ →
          (∃ r : E.FiniteResolution P S.X₁, r.length ≤ n + 1) →
          ∃ r : E.FiniteResolution P S.X₂, r.length ≤ n + 1 := by
        intro S hS h₃ h₁
        obtain ⟨K, Q, i, a, hia, hQ, hc, -⟩ :=
          E.exists_conflation_prop_X₂_admitsFiniteResolution_X₁ (P := P) S.X₂
            (IsResolving.finiteResolution S.X₂)
        obtain ⟨L, c, α, β, hc', hβ, hL, hKL, -, -⟩ := E.exists_conflation_comp' hS hc
        obtain ⟨t, ht⟩ := ih.2 (S := ShortComplex.mk β α hβ) hKL
          (IsResolving.prop_X₁ (S := ShortComplex.mk c (a ≫ S.g) hc') hL hQ h₃) h₁
        exact ⟨.step hQ i a hia hc t, by simpa using ht⟩
      exact ⟨ext, kernel (n + 1) ext⟩

/-- An extension of an object of `P` by an object of `P`-dimension at most `n` has
`P`-dimension at most `n`. -/
theorem IsResolving.exists_finiteResolution_X₂_length_le_of_prop_X₃ {n : ℕ}
    {S : ShortComplex C} (hS : E.Conflation S) (h₃ : P S.X₃)
    (h₁ : ∃ r : E.FiniteResolution P S.X₁, r.length ≤ n) :
    ∃ r : E.FiniteResolution P S.X₂, r.length ≤ n :=
  (dimension_shift_aux n).1 hS h₃ h₁

/-- **Dimension shifting.** If `K ↪ Q ↠ X` is a conflation with `Q` in the resolving
subcategory and `X` has `P`-dimension at most `n + 1`, then `K` has `P`-dimension at most `n`,
whichever first step `Q ↠ X` is chosen. -/
theorem IsResolving.exists_finiteResolution_X₁_length_le_of_prop_X₂ {n : ℕ}
    {S : ShortComplex C} (hS : E.Conflation S) (h₂ : P S.X₂)
    (h₃ : ∃ r : E.FiniteResolution P S.X₃, r.length ≤ n + 1) :
    ∃ r : E.FiniteResolution P S.X₁, r.length ≤ n :=
  (dimension_shift_aux n).2 hS h₂ h₃

/-- If `K ↪ Q ↠ X` is a conflation with `Q` in the resolving subcategory and `X` has
`P`-dimension at most one, then `K` lies in the resolving subcategory. In particular, when every
object has `P`-dimension at most one, `P` is closed under admissible subobjects. -/
theorem IsResolving.prop_X₁_of_exists_finiteResolution_length_le_one {S : ShortComplex C}
    (hS : E.Conflation S) (h₂ : P S.X₂) (h₃ : ∃ r : E.FiniteResolution P S.X₃, r.length ≤ 1) :
    P S.X₁ := by
  obtain ⟨r, hr⟩ := exists_finiteResolution_X₁_length_le_of_prop_X₂ (n := 0) hS h₂ h₃
  simpa using r.prop_syzygy hr

end DimensionShifting

section Functor

variable {E} {D : Type u'} [Category.{v'} D] [Preadditive D] [HasZeroObject D]
  [HasBinaryBiproducts D] {E' : ExactStructure D} {F : C ⥤ D} [F.Additive]

/-- **Reflecting deflations.** A fully faithful functor `F` which reflects conflations reflects
every deflation `F X ↠ F Y` whose kernel lies in the essential image of `F`. -/
theorem ReflectsConflations.isDeflation_of_isDeflation_map [F.Full] [F.Faithful]
    (hF : E.ReflectsConflations E' F) {X Y : C} {p : X ⟶ Y} (hp : E'.IsDeflation (F.map p))
    (hker : ∀ {K : D} {i : K ⟶ F.obj X} (w : i ≫ F.map p = 0),
      E'.Conflation (ShortComplex.mk i (F.map p) w) → F.essImage K) : E.IsDeflation p := by
  obtain ⟨K, i, w, hS⟩ := (ConflationClass.isDeflation_iff E'.toConflationClass _).1 hp
  obtain ⟨K', ⟨e⟩⟩ := hker w hS
  have w' : F.preimage (e.hom ≫ i) ≫ p = 0 := F.map_injective (by simp [w])
  exact E.isDeflation_g (S := ShortComplex.mk _ p w') (hF.reflects_conflation
    (E'.conflation_of_iso (S := ShortComplex.mk i (F.map p) w)
      (ShortComplex.isoMk e.symm (Iso.refl _) (Iso.refl _) (by simp) (by simp)) hS))

end Functor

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
