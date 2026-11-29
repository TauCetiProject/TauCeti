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
The ideal `Scheme.Hom.agreementLocus` is obtained by pulling back Mathlib's relative diagonal
`pullback.diagonal` along the pair of maps and applying Tau Ceti's
`Scheme.IdealSheafData.weilRestriction`. The criterion
`Scheme.Hom.agreementLocus_le_ker_iff` uses `Scheme.Hom.ker_diagonal_le_iff` to test equality of
morphisms after pulling back the family, not just equality on points. The theorem
`Scheme.Hom.existsUnique_comp_subschemeι_agreementLocus_iff` gives the unique factorization
through the closed locus, and `Scheme.Hom.comp_pullback_snd_subschemeι_agreementLocus_eq`
gives agreement on the family over the locus itself. Its defining ideal commutes with arbitrary
base change by `Scheme.Hom.comap_agreementLocus`.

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

/-- The ideal on `S` obtained by Weil restriction of the inverse image of the diagonal of
`p` along the pair `(a, b)`. If `p` is separated, its closed subscheme represents agreement
of the two maps on the base change of the finite locally free family `g`. -/
noncomputable def agreementLocus : S.IdealSheafData :=
  ((pullback.diagonal p).ker.comap (pullback.lift a b h)).weilRestriction g

/-- The agreement ideal is the Weil restriction of the inverse image of the diagonal ideal. -/
theorem agreementLocus_eq_weilRestriction :
    g.agreementLocus h =
      ((pullback.diagonal p).ker.comap (pullback.lift a b h)).weilRestriction g :=
  (rfl)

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
  rw [g.agreementLocus_eq_weilRestriction h,
    IdealSheafData.weilRestriction_comap_le_ker_iff _ _ H
      (k' := i ≫ pullback.lift a b h) (gX := 𝟙 _) (Category.comp_id _),
    IdealSheafData.comap_id, p.ker_diagonal_le_iff]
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
of `g.agreementLocus h` if and only if `a` and `b` agree on the family pulled back to `T`. -/
@[simp]
theorem existsUnique_comp_subschemeι_agreementLocus_iff [IsSeparated p]
    {T : Scheme.{u}} {t : T ⟶ S} :
    (∃! u : T ⟶ (g.agreementLocus h).subscheme, u ≫ (g.agreementLocus h).subschemeι = t) ↔
      pullback.snd t g ≫ a = pullback.snd t g ≫ b := by
  rw [Scheme.Hom.existsUnique_comp_eq_iff_ker_le, IdealSheafData.ker_subschemeι,
    agreementLocus_le_ker_iff]

/-- If `p : Y ⟶ B` is separated, the two maps over `B` agree on the family pulled back to
the closed subscheme of `g.agreementLocus h`. -/
theorem comp_pullback_snd_subschemeι_agreementLocus_eq [IsSeparated p] :
    pullback.snd (g.agreementLocus h).subschemeι g ≫ a =
      pullback.snd (g.agreementLocus h).subschemeι g ≫ b := by
  exact (agreementLocus_le_ker_iff h).1 (IdealSheafData.ker_subschemeι _).ge

/-- The agreement ideal is zero precisely when the two maps agree before base change. -/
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
  have hcomap : (pullback.diagonal p).ker.comap (a ≫ pullback.diagonal p) = ⊥ := by
    rw [← le_bot_iff, ← Scheme.Hom.ker_eq_bot_of_isIso (𝟙 X),
      ← IdealSheafData.le_map_iff_comap_le, IdealSheafData.map_ker, Category.id_comp]
    exact a.le_ker_comp (pullback.diagonal p)
  rw [agreementLocus_eq_weilRestriction, hlift, hcomap, IdealSheafData.weilRestriction_bot]

/-- After pulling back the finite locally free family along `t`, the agreement ideal of the
precomposed maps is the inverse image of the original agreement ideal. -/
theorem comap_agreementLocus {T : Scheme.{u}} (t : T ⟶ S) :
    (g.agreementLocus h).comap t =
      (pullback.fst t g).agreementLocus
        (p := p) (a := pullback.snd t g ≫ a) (b := pullback.snd t g ≫ b)
        (by simp only [Category.assoc, h]) := by
  rw [agreementLocus_eq_weilRestriction, agreementLocus_eq_weilRestriction,
    ← IdealSheafData.weilRestriction_comap, ← IdealSheafData.comap_comp]
  congr 2
  apply pullback.hom_ext <;> simp only [Category.assoc, pullback.lift_fst, pullback.lift_snd]

end AlgebraicGeometry.Scheme.Hom
