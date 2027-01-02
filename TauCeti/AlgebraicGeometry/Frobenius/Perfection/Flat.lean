/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import TauCeti.AlgebraicGeometry.Frobenius.Perfection.Basic
import TauCeti.RingTheory.Perfect.Colimit.Flat

/-!
# The perfection of a flat morphism

Let `p` be a prime. The perfection `f^perf : X^perf ⟶ Y^perf` of a flat morphism `f : X ⟶ Y` of
schemes over `𝔽_p` is flat. As the perfection also preserves surjectivity
(`AlgebraicGeometry.Scheme.Hom.surjective_perfection`), the perfection of a faithfully flat
morphism, that is of a flat and surjective one, is faithfully flat.

The perfection of `f` is a universal homeomorphism `X^perf ⟶ X ×_Y Y^perf` followed by a base
change of `f`, but this does not give flatness, because universal homeomorphisms need not be flat.
Instead we compute `f^perf` on the charts of the perfections: over affine opens `V` of `X` and `U`
of `Y` with `V ≤ f ⁻¹ᵁ U`, it is the spectrum of the map of colimit perfections induced by
`Γ(Y, U) ⟶ Γ(X, V)`. That map is flat by `TauCeti.ColimitPerfection.map_flat`, and the charts over
such `V` cover the perfection of `X`.

The converse fails: the closed immersion `Spec 𝔽_p ⟶ Spec 𝔽_p[ε]/(ε²)` is not flat, and its
perfection is an isomorphism.

## Main results

* `AlgebraicGeometry.Scheme.Hom.flat_perfection`: the perfection of a flat morphism is flat.

## References

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math.
  209 (2017), Lemma 3.4 (xii).
-/

public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.Hom

open TauCeti

variable {X Y : Scheme.{u}} (f : X ⟶ Y) (p : ℕ) [Fact p.Prime]
  (hX : (p : Γ(X, ⊤)) = 0) (hY : (p : Γ(Y, ⊤)) = 0)

/-- The charts of the perfection of `X` over the affine opens `V` of `X` that `f` maps into an
affine open of `Y` cover the perfection of `X`. -/
private theorem iSup_opensRange_perfectionCover_f_eq_top :
    ⨆ V : {V : X.AffineZariskiSite // ∃ U : Y.AffineZariskiSite, V.val ≤ f ⁻¹ᵁ U.val},
      ((X.perfectionCover p hX).f V.val).opensRange = ⊤ := by
  refine eq_top_iff.2 fun x _ ↦ ?_
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ := Y.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ (f (X.fromPerfection p hX x))) isOpen_univ
  obtain ⟨_, ⟨V, hV, rfl⟩, hxV, hVU⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open
    (show X.fromPerfection p hX x ∈ f ⁻¹ᵁ U from hxU) (f ⁻¹ᵁ U).isOpen
  refine TopologicalSpace.Opens.mem_iSup.2 ⟨⟨⟨V, hV⟩, ⟨U, hU⟩, hVU⟩, ?_⟩
  rw [← X.fromPerfection_preimage p hX ⟨V, hV⟩]
  exact hxV

/-- **The perfection of a flat morphism is flat** (Bhatt–Scholze 2017, Lemma 3.4 (xii)). The
converse fails: the perfection of `Spec 𝔽_p ⟶ Spec 𝔽_p[ε]/(ε²)` is an isomorphism. -/
instance flat_perfection [Flat f] : Flat (f.perfection p hX hY) := by
  -- Instance search does not find this consequence of `HasRingHomProperty @Flat RingHom.Flat`.
  have : IsZariskiLocalAtSource @Flat.{u} :=
    HasRingHomProperty.instIsZariskiLocalAtSource (Q := @RingHom.Flat)
  refine IsZariskiLocalAtSource.of_iSup_eq_top (P := @Flat) _
    (f.iSup_opensRange_perfectionCover_f_eq_top p hX) fun ⟨V, U, e⟩ ↦ ?_
  have hV : Flat (Spec.map (CommRingCat.ofHom (ColimitPerfection.map
      (natCast_app_eq_zero hY U.val) (natCast_app_eq_zero hX V.val)
      (f.appLE U.val V.val e).hom))) :=
    Flat.SpecMap_iff.2 (ColimitPerfection.map_flat _ _ (f.flat_appLE U.property V.property e))
  have := Y.isOpenImmersion_perfectionCover_f p hY U
  have hU : Flat ((Y.perfectionCover p hY).f U) := inferInstance
  rw [← Scheme.Hom.isoOpensRange_inv_comp, Category.assoc,
    f.perfectionCover_f_perfection p hX hY U V e]
  exact MorphismProperty.comp_mem _ _ _ inferInstance (MorphismProperty.comp_mem _ _ _ hV hU)

end AlgebraicGeometry.Scheme.Hom
