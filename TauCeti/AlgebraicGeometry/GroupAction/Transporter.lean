/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.IdealSheaf.WeilRestrictionCover
public import TauCeti.CategoryTheory.Monoidal.Cartesian.Over
public import Mathlib.AlgebraicGeometry.Pullbacks

/-!
# The closed transporter of a subscheme

Let a monoid scheme `G` over a field act on `X`, let `j : Y ⟶ X` be a morphism,
and let `Z` be a closed subscheme of `X`. Those elements of `G` that carry
`Y` into `Z` form a closed subscheme of `G`. The criterion is scheme-theoretic
and holds on arbitrary test schemes. For a closed immersion `j` this is the
transporter of one closed subscheme into another.

The ideal is the closed Weil restriction along the first projection of the
pullback of the ideal of `Z` along the action restricted to `G × Y`.
-/

public noncomputable section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open AlgebraicGeometry.Scheme.IdealSheafData

universe u

namespace TauCeti.SchemeAction

variable {k : Type u} [Field k] (G : Over (Spec (.of k)))
  {X Y T : Over (Spec (.of k))} [MonObj G] [ModObj G X]
  (j : Y ⟶ X) (Z : X.left.IdealSheafData)

/-- The defining ideal of the closed transporter carrying `Y` into the closed
subscheme cut out by `Z`. The morphism `j` need not be an immersion. -/
def transporterIdeal : G.left.IdealSheafData :=
  (Z.comap (G ◁ j ≫ γ[G, X]).left).weilRestriction (pullback.fst G.hom Y.hom)

/-- A family `g` belongs to the transporter if and only if acting by `g` on
the family `Y` factors through the closed subscheme defined by `Z`. -/
theorem transporterIdeal_le_ker_iff (g : T ⟶ G) :
    transporterIdeal G j Z ≤ g.left.ker ↔ Z ≤ ((g ⊗ₘ j) ≫ γ[G, X]).left.ker := by
  have H := isWeilRestriction_of_isPullback_spec_field
    (IsPullback.of_hasPullback G.hom Y.hom) (Z.comap (G ◁ j ≫ γ[G, X]).left)
  rw [transporterIdeal, H.le_ker_iff_of_isPullback (Over.isPullback_whiskerRight g Y),
    ← le_map_iff_comap_le, map_ker, tensorHom_def, Category.assoc, Over.comp_left (g ▷ Y)]

/-- The transporter is represented by a closed subscheme of the acting monoid.
A test map has a unique lift exactly when the translated map factors through
the target closed subscheme. -/
theorem existsUnique_lift_transporter_iff (g : T ⟶ G) :
    (∃! t : T.left ⟶ (transporterIdeal G j Z).subscheme,
      t ≫ (transporterIdeal G j Z).subschemeι = g.left) ↔
    (∃! z : (T ⊗ Y).left ⟶ Z.subscheme,
      z ≫ Z.subschemeι = ((g ⊗ₘ j) ≫ γ[G, X]).left) := by
  have hl {A B : Scheme.{u}} (D : B.IdealSheafData) (f : A ⟶ B) :
      (∃! h : A ⟶ D.subscheme, h ≫ D.subschemeι = f) ↔ D ≤ f.ker := by
    constructor
    · rintro ⟨h, rfl, _⟩
      exact (ker_subschemeι D).ge.trans (Scheme.Hom.le_ker_comp _ _)
    · intro h
      refine ⟨IsClosedImmersion.lift D.subschemeι f (by rwa [ker_subschemeι]),
        IsClosedImmersion.lift_fac _ _ _, fun t ht ↦ ?_⟩
      rw [← cancel_mono D.subschemeι, ht, IsClosedImmersion.lift_fac]
  rw [hl, hl, transporterIdeal_le_ker_iff]

/-- The transporter condition can be tested on points after all further changes
of the test scheme. In particular this retains the conditions at nonreduced points. -/
theorem transporterIdeal_le_ker_iff_forall_smul (g : T ⟶ G) :
    transporterIdeal G j Z ≤ g.left.ker ↔
      ∀ ⦃U : Over (Spec (.of k))⦄ (t : U ⟶ T) (y : U ⟶ Y),
        Z ≤ ((t ≫ g) • (y ≫ j)).left.ker := by
  rw [transporterIdeal_le_ker_iff]
  constructor
  · intro h U t y
    have hc := h.trans (Scheme.Hom.le_ker_comp (lift t y).left _)
    rwa [← Over.comp_left, lift_map_assoc, ← Hom.smul_def] at hc
  · intro h
    simpa only [Hom.smul_def, ← lift_map_assoc, lift_fst_snd, Category.id_comp] using
      h (fst T Y) (snd T Y)

end TauCeti.SchemeAction
