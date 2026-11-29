/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.IdealSheaf.WeilRestriction

import TauCeti.AlgebraicGeometry.Morphisms.ClosedImmersion.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Separated

/-!
# Agreement of morphisms out of a finite locally free family

Let `g : X ⟶ S` be finite locally free, let `p : Y ⟶ B` be separated, and let
`a, b : X ⟶ Y` be two maps over `B`. Their agreement on the whole family is represented
by a closed subscheme of `S`.
The ideal `Scheme.Hom.agreementLocus` is obtained by pulling back the kernel ideal of Mathlib's
relative diagonal `pullback.diagonal` along the pair of maps and applying Tau Ceti's
`Scheme.IdealSheafData.weilRestriction`. The criterion
`Scheme.Hom.agreementLocus_le_ker_iff` says that the agreement ideal lies in the kernel of a test
map exactly when the two morphisms agree on the pulled-back family, not just on its points.
Without separatedness, `CategoryTheory.IsPullback.agreementLocus_le_ker_iff_diagonal_ker_le`
instead tests whether the relative diagonal ideal vanishes on the pulled-back pair. The theorem
`Scheme.Hom.existsUnique_comp_subschemeι_agreementLocus_iff` gives the unique factorization
through the closed locus, and `Scheme.Hom.pullback_snd_subschemeι_agreementLocus_comp_eq`
gives agreement on the family over the locus itself. Its defining ideal commutes with arbitrary
base change by `CategoryTheory.IsPullback.comap_agreementLocus`.

## References

* S. Bosch, W. Lütkebohmert and M. Raynaud, *Néron Models*, §7.6, for Weil restriction.
-/

public section

open CategoryTheory Limits

namespace AlgebraicGeometry.Scheme.Hom

universe u

variable {X Y S B : Scheme.{u}} (g : X ⟶ S)
  [IsFinite g] [Flat g] [LocallyOfFinitePresentation g]
  {p : Y ⟶ B} {a b : X ⟶ Y} (h : a ≫ p = b ≫ p)

/-- The ideal on `S` obtained by pulling back the kernel ideal of the relative diagonal of
`p` along the pair `(a, b)` and taking the Weil restriction of the closed subscheme it defines.
If `p` is separated, the resulting closed subscheme of `S` represents agreement
of the two maps on the base change of the finite locally free family `g`. -/
noncomputable def agreementLocus : S.IdealSheafData :=
  ((pullback.diagonal p).ker.comap (pullback.lift a b h)).weilRestriction g

variable {g} in
/-- In any pullback square for the finite locally free family, the agreement ideal vanishes on
the base map exactly when the relative diagonal ideal vanishes on the pulled-back pair.
This does not require `p` to be separated. -/
theorem _root_.CategoryTheory.IsPullback.agreementLocus_le_ker_iff_diagonal_ker_le
    {T X' : Scheme.{u}} {t : T ⟶ S} {g' : X' ⟶ T} {i : X' ⟶ X}
    (H : IsPullback g' i t g) {h : a ≫ p = b ≫ p} :
    g.agreementLocus h ≤ t.ker ↔ (pullback.diagonal p).ker ≤ (i ≫ pullback.lift a b h).ker := by
  rw [agreementLocus, IdealSheafData.weilRestriction_le_ker_iff_of_isPullback _ H,
    IdealSheafData.comap_le_ker_iff]

variable {g} in
/-- In any pullback square for the finite locally free family, the base map factors through the
agreement locus exactly when the two maps over `B` agree on the pulled-back family, provided
`p : Y ⟶ B` is separated.

This lemma is not `@[simp]` because the pullback witness is not in its conclusion. The canonical
pullback variant `Scheme.Hom.agreementLocus_le_ker_iff` is a simp lemma. -/
theorem _root_.CategoryTheory.IsPullback.agreementLocus_le_ker_iff [IsSeparated p]
    {T X' : Scheme.{u}} {t : T ⟶ S} {g' : X' ⟶ T} {i : X' ⟶ X}
    (H : IsPullback g' i t g) (h : a ≫ p = b ≫ p) :
    g.agreementLocus h ≤ t.ker ↔ i ≫ a = i ≫ b := by
  rw [H.agreementLocus_le_ker_iff_diagonal_ker_le, p.ker_diagonal_le_ker_iff]
  simp only [Category.assoc, pullback.lift_fst, pullback.lift_snd]

variable {g} in
/-- A morphism `t : T ⟶ S` factors through the agreement locus exactly when the two maps to
`Y` over `B` agree on the pullback of the finite locally free family to `T`, provided
`p : Y ⟶ B` is separated. -/
@[simp]
theorem agreementLocus_le_ker_iff [IsSeparated p] {T : Scheme.{u}} {t : T ⟶ S} :
    g.agreementLocus h ≤ t.ker ↔ pullback.snd t g ≫ a = pullback.snd t g ≫ b :=
  (IsPullback.of_hasPullback t g).agreementLocus_le_ker_iff h

variable {g} in
/-- If `p : Y ⟶ B` is separated, a map `t : T ⟶ S` factors uniquely through the closed subscheme
of `g.agreementLocus h` if and only if `a` and `b` agree on the family pulled back to `T`.
This is not a separate `@[simp]` lemma: the general closed-immersion criterion and the
agreement kernel criterion already simplify the factorization. -/
theorem existsUnique_comp_subschemeι_agreementLocus_iff [IsSeparated p]
    {T : Scheme.{u}} {t : T ⟶ S} :
    (∃! u : T ⟶ (g.agreementLocus h).subscheme, u ≫ (g.agreementLocus h).subschemeι = t) ↔
      pullback.snd t g ≫ a = pullback.snd t g ≫ b := by
  rw [Scheme.Hom.existsUnique_comp_eq_iff_ker_le, IdealSheafData.ker_subschemeι,
    agreementLocus_le_ker_iff]

/-- If `p : Y ⟶ B` is separated, the two maps over `B` agree on the family pulled back to
the closed subscheme of `g.agreementLocus h`. -/
theorem pullback_snd_subschemeι_agreementLocus_comp_eq [IsSeparated p] :
    pullback.snd (g.agreementLocus h).subschemeι g ≫ a =
      pullback.snd (g.agreementLocus h).subschemeι g ≫ b := by
  exact (agreementLocus_le_ker_iff h).1 (IdealSheafData.ker_subschemeι _).ge

/-- If `p` is separated, the agreement ideal is zero precisely when the two maps agree
before base change. -/
@[simp]
theorem agreementLocus_eq_bot_iff [IsSeparated p] : g.agreementLocus h = ⊥ ↔ a = b := by
  simpa only [← le_bot_iff, Scheme.Hom.ker_eq_bot_of_isIso, Category.id_comp] using
    (IsPullback.id_horiz g |>.flip).agreementLocus_le_ker_iff h

/-- The agreement ideal for a map paired with itself is zero, even without separatedness. -/
@[simp]
theorem agreementLocus_self : g.agreementLocus (p := p) (a := a) (b := a) rfl = ⊥ := by
  have hlift : pullback.lift a a (rfl : a ≫ p = a ≫ p) = a ≫ pullback.diagonal p := by
    apply pullback.hom_ext
    · simp only [Category.assoc, pullback.lift_fst, pullback.diagonal_fst, Category.comp_id]
    · simp only [Category.assoc, pullback.lift_snd, pullback.diagonal_snd, Category.comp_id]
  simp only [agreementLocus, hlift, IdealSheafData.comap_comp,
    Scheme.Hom.comap_ker_self, IdealSheafData.comap_bot, IdealSheafData.weilRestriction_bot]

variable {g} in
/-- In any pullback square for the finite locally free family, the agreement ideal of the
precomposed maps is the inverse image of the original agreement ideal. The pulled-back family
is finite locally free by base change. -/
theorem _root_.CategoryTheory.IsPullback.comap_agreementLocus
    {T X' : Scheme.{u}} {t : T ⟶ S} {g' : X' ⟶ T} {i : X' ⟶ X}
    (H : IsPullback g' i t g) (h : a ≫ p = b ≫ p) :
    (g.agreementLocus h).comap t =
      @agreementLocus _ _ _ _ g' (MorphismProperty.of_isPullback H.flip ‹IsFinite g›)
        (MorphismProperty.of_isPullback H.flip ‹Flat g›)
        (MorphismProperty.of_isPullback H.flip ‹LocallyOfFinitePresentation g›)
        p (i ≫ a) (i ≫ b) (by simp only [Category.assoc, h]) := by
  have hlift : i ≫ pullback.lift a b h =
      pullback.lift (i ≫ a) (i ≫ b) (by simp only [Category.assoc, h]) := by
    apply pullback.hom_ext <;> simp only [Category.assoc, pullback.lift_fst, pullback.lift_snd]
  unfold agreementLocus
  rw [← IdealSheafData.weilRestriction_comap_of_isPullback _ H,
    ← IdealSheafData.comap_comp, hlift]

/-- After pulling back the finite locally free family along `t`, the agreement ideal of the
precomposed maps is the inverse image of the original agreement ideal. -/
theorem comap_agreementLocus {T : Scheme.{u}} (t : T ⟶ S) :
    (g.agreementLocus h).comap t =
      (pullback.fst t g).agreementLocus
        (p := p) (a := pullback.snd t g ≫ a) (b := pullback.snd t g ≫ b)
        (by simp only [Category.assoc, h]) :=
  (IsPullback.of_hasPullback t g).comap_agreementLocus h

end AlgebraicGeometry.Scheme.Hom
