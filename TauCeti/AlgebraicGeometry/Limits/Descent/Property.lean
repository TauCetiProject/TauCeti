/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Limits.Descent
import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Cofiltered

/-! # Descending properties of finitely presented models -/

public section

universe u

open CategoryTheory Limits

namespace CategoryTheory.Limits.IsLimit

open AlgebraicGeometry

variable {I : Type u} [Category.{u} I] [IsCofilteredOrEmpty I] {D : I ⥤ Scheme.{u}}
  [∀ {i j : I} (f : i ⟶ j), IsAffineHom (D.map f)] {c : Cone D} (hc : IsLimit c)

include hc in
/-- Let a cofiltered diagram have affine transition maps and a quasi-compact quasi-separated
member `D.obj i₀`. Let `P` be invariant under precomposition with isomorphisms and descend
to a finite stage for finitely presented morphisms. Then a finitely presented scheme over the
limit whose structure morphism has `P` is the base change of a model with `P` over a stage
mapping to `i₀`. -/
theorem exists_isPullback_of_property (i₀ : I)
    [CompactSpace (D.obj i₀)] [QuasiSeparatedSpace (D.obj i₀)]
    (P : MorphismProperty Scheme.{u}) [P.RespectsLeft (MorphismProperty.isomorphisms Scheme.{u})]
    (hstage : ∀ {i : I} [CompactSpace (D.obj i)] [QuasiSeparatedSpace (D.obj i)]
      {Z : Scheme.{u}} (p : Z ⟶ D.obj i)
      [LocallyOfFinitePresentation p] [QuasiCompact p] [QuasiSeparated p],
      P (pullback.snd p (c.π.app i)) →
        ∃ (j : I) (t : j ⟶ i), P (pullback.snd p (D.map t)))
    {X : Scheme.{u}} (f : X ⟶ c.pt)
    [LocallyOfFinitePresentation f] [QuasiCompact f] [QuasiSeparated f] (hf : P f) :
    ∃ (i : I) (_ : i ⟶ i₀) (Y : Scheme.{u}) (p : Y ⟶ D.obj i)
      (_ : LocallyOfFinitePresentation p) (_ : QuasiCompact p) (_ : QuasiSeparated p)
      (_ : P p) (a : X ⟶ Y),
      IsPullback a f p (c.π.app i) := by
  have : IsCofiltered I := .mk (nonempty := ⟨i₀⟩)
  obtain ⟨i, ii₀, Z, p, hfp, hqc, hqs, a, H⟩ := hc.exists_isPullback_of_finitePresentation i₀ f
  have : CompactSpace (D.obj i) := QuasiCompact.compactSpace_of_compactSpace (D.map ii₀)
  have : QuasiSeparatedSpace (D.obj i) := quasiSeparatedSpace_of_quasiSeparated (D.map ii₀)
  let := hfp
  let := hqc
  let := hqs
  obtain ⟨j, t, hp⟩ := hstage p (by
    rw [← H.isoPullback_inv_snd]
    exact MorphismProperty.RespectsLeft.precomp (Q := MorphismProperty.isomorphisms Scheme.{u}) _
      (MorphismProperty.isomorphisms.infer_property _) _ hf)
  obtain ⟨a', H', -⟩ := c.exists_isPullback_pullback_snd t H
  exact ⟨j, t ≫ ii₀, _, _, inferInstance, inferInstance, inferInstance, hp, a', H'⟩


end CategoryTheory.Limits.IsLimit
