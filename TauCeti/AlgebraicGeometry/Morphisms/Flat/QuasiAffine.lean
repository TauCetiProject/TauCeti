/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.QuasiAffine
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
import TauCeti.AlgebraicGeometry.AffineScheme.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Flat.Descent
import TauCeti.AlgebraicGeometry.Morphisms.Flat.StructureSheaf
import TauCeti.AlgebraicGeometry.Morphisms.QuasiCompact

/-!
# Quasi-affineness descends along faithfully flat base change

Let `p : S' ⟶ S` be a flat, surjective, affine morphism to an affine scheme `S`, for instance
`Spec R' ⟶ Spec R` for a faithfully flat ring map `R → R'` such as a field extension. If a
scheme `X` over `S` becomes quasi-affine after base change along `p`, then `X` is quasi-affine
(`AlgebraicGeometry.Scheme.IsQuasiAffine.of_isPullback_of_surjective_of_flat`).

The base change `Y ⟶ X` is affine and surjective, so `X` inherits quasi-compactness and
quasi-separatedness from the quasi-affine scheme `Y`
(`AlgebraicGeometry.quasiSeparatedSpace_of_surjective`).

The base change of the affinization `X ⟶ Spec Γ(X, ⊤)` along the flat surjective affine morphism
`Spec Γ(X, ⊤) ×_S S' ⟶ Spec Γ(X, ⊤)` is a morphism from `Y = X ×_S S'` to the affine scheme
`Spec Γ(X, ⊤) ×_S S'`. Flat base change for global functions
(`TauCeti.AlgebraicGeometry.isIso_appTop_of_isPullback_of_flat`) makes it an isomorphism on global
functions, so it is the affinization of `Y` up to isomorphism, an open immersion when `Y` is
quasi-affine. Open immersions satisfy fpqc descent
(`AlgebraicGeometry.descendsAlong_isOpenImmersion_surjective_inf_flat_inf_quasicompact'`), so the
affinization of `X` is an open immersion.

## References

* [The Stacks Project, Tag 01P6](https://stacks.math.columbia.edu/tag/01P6), quasi-affine schemes.
* [The Stacks Project, Tag 02L3](https://stacks.math.columbia.edu/tag/02L3), fpqc descent of open
  immersions.
* A. Grothendieck, *Éléments de géométrie algébrique* IV₂, Proposition 2.7.1.
-/

public section

open CategoryTheory Limits

universe u

namespace AlgebraicGeometry.Scheme

/-- **Quasi-affineness descends along faithfully flat base change.** Let `p : S' ⟶ S` be a flat,
surjective, affine morphism to an affine scheme, such as `Spec R' ⟶ Spec R` for a faithfully flat
ring map `R → R'`, and let `Y = X ×_S S'` for a scheme `X` over `S`. If `Y` is quasi-affine, then
so is `X`. -/
theorem IsQuasiAffine.of_isPullback_of_surjective_of_flat {X Y S S' : Scheme.{u}}
    {fX : X ⟶ S} {fY : Y ⟶ S'} {g : Y ⟶ X} {p : S' ⟶ S} (H : IsPullback g fY fX p) [IsAffine S]
    [IsAffineHom p] [Flat p] [Surjective p] [Y.IsQuasiAffine] :
    X.IsQuasiAffine := by
  -- `X` is quasi-compact and quasi-separated, being the image of `Y` under an affine surjection.
  have : Surjective g := MorphismProperty.of_isPullback H.flip ‹_›
  have : IsAffineHom g := MorphismProperty.of_isPullback H.flip ‹_›
  have : CompactSpace X := g.surjective.compactSpace g.continuous
  have : QuasiSeparatedSpace X := quasiSeparatedSpace_of_surjective g
  -- The structure morphism of `X` factors through its affinization `j : X ⟶ Z = Spec Γ(X, ⊤)`.
  let j := X.toSpecΓ
  let q : Spec Γ(X, ⊤) ⟶ S := Spec.map fX.appTop ≫ S.isoSpec.inv
  have hq : j ≫ q = fX := Scheme.toSpecΓ_SpecMap_appTop_isoSpec_inv fX
  -- Base change `j` along the flat surjective affine morphism `h : Z' = Z ×_S S' ⟶ Z`.
  let h := pullback.fst q p
  let j' : Y ⟶ pullback q p := pullback.lift (g ≫ j) fY (by rw [Category.assoc, hq, H.w])
  have hleft : IsPullback j' g h j :=
    IsPullback.of_right (by simpa only [j', pullback.lift_snd, hq] using H.flip)
      (pullback.lift_fst _ _ _) (IsPullback.of_hasPullback q p).flip
  have : IsAffine (pullback q p) := isAffine_of_isAffineHom h
  -- Flat base change makes `j'` an isomorphism on global functions, so it is the affinization of
  -- `Y` up to isomorphism, an open immersion since `Y` is quasi-affine.
  have : IsIso j.appTop := inferInstanceAs (IsIso X.toSpecΓ.appTop)
  have : IsIso j'.appTop := TauCeti.AlgebraicGeometry.isIso_appTop_of_isPullback_of_flat hleft.flip
  have : IsOpenImmersion j' := by
    have : IsOpenImmersion (j' ≫ (pullback q p).isoSpec.hom) := by
      rw [Scheme.isoSpec_hom, Scheme.toSpecΓ_naturality]
      infer_instance
    exact .of_comp j' (pullback q p).isoSpec.hom
  -- Open immersions descend along the fpqc morphism `h`.
  have : IsOpenImmersion j :=
    MorphismProperty.of_isPullback_of_surjective_of_flat_of_quasiCompact (P := @IsOpenImmersion)
      hleft this
  exact ⟨⟩

end AlgebraicGeometry.Scheme
