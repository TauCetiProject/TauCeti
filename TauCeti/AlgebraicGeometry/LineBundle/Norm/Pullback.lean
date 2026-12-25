/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.FlatRank
public import TauCeti.AlgebraicGeometry.LineBundle.Norm.Basic
import TauCeti.AlgebraicGeometry.VectorBundle.Determinant.Biproduct
import TauCeti.AlgebraicGeometry.VectorBundle.Free.Basic
import TauCeti.AlgebraicGeometry.VectorBundle.ProjectionFormula

/-!
# The norm of a pulled-back line bundle along a morphism with free direct image

Let `f : X ⟶ Y` be finite locally free, and suppose that `f_* 𝒪_X` is free of rank `n`, that
is, `f_* 𝒪_X ≅ 𝒪_Y^n`. Then the norm of a pulled-back line bundle is a power:
`Norm_f (f^* L) ≅ L^{⊗ n}`. By the projection formula, `f_* f^* L ≅ f_* 𝒪_X ⊗ L ≅ L^{⊕ n}`, whose
determinant is `L^{⊗ n}`; the determinant of `f_* 𝒪_X ≅ 𝒪_Y^n` is trivial.

The direct image is free in the case that matters for extension of scalars: if `f` is the base
change of a finite locally free morphism `p : S' ⟶ Spec R` to a local ring `R`, along any
`g : Y ⟶ Spec R`, then `f_* 𝒪_X ≅ g^* p_* 𝒪_{S'}` (affine base change), and `p_* 𝒪_{S'}` is free
because `R` is local. In particular, for a scheme `Y` over a field `k` and a finite `k`-algebra
`A`, the projection `π : Y_A = Y ×_k Spec A ⟶ Y` satisfies `Norm_π (π^* L) ≅ L^{⊗ [A : k]}`: on
line-bundle classes, the norm after extension of scalars is multiplication by the degree, the
identity `cor ∘ res = [A : k]` of restriction–corestriction arguments.

## Main declarations

* `TauCeti.AlgebraicGeometry.LineBundleClass.norm_pullback_of_iso_free`: if `f_* 𝒪_X ≅ 𝒪_Y^I`,
  then `Norm_f (f^* c) = c ^ |I|`;
* `TauCeti.AlgebraicGeometry.LineBundleClass.norm_pullback_of_isPullback_of_isLocalRing`: for the
  base change `f` of a finite locally free `p : S' ⟶ Spec R` with `R` local,
  `Norm_f (f^* c) = c ^ n`, where `n` is the rank of `p` at the closed point;
* `TauCeti.AlgebraicGeometry.LineBundleClass.norm_pullback_of_isPullback_specMap`: for the base
  change `f : Y_A ⟶ Y` of `Spec A ⟶ Spec k`, with `A` a finite algebra over a field `k`,
  `Norm_f (f^* c) = c ^ [A : k]`.

## References

* [The Stacks Project, Tag 0BCY](https://stacks.math.columbia.edu/tag/0BCY) and
  [Tag 0BD2](https://stacks.math.columbia.edu/tag/0BD2), for the norm of an invertible sheaf.
* R. Hartshorne, *Algebraic Geometry*, Exercise II.5.1(d), for the projection formula.
-/

public section

open CategoryTheory Limits MonoidalCategory

universe u

namespace TauCeti.AlgebraicGeometry.LineBundleClass

open _root_.AlgebraicGeometry FiniteLocallyFreeSheaf

noncomputable section

variable {X Y : Scheme.{u}} (f : X ⟶ Y) [IsFinite f] [Flat f] [LocallyOfFinitePresentation f]

/-- If `f_* 𝒪_X ≅ 𝒪_Y^I` and `E ≅ f^* L`, then `f_* E ≅ L^{⊕ n}` for `n = |I|`: by the projection
formula `f_* (𝒪_X ⊗ f^* L) ≅ f_* 𝒪_X ⊗ L`, and tensoring with `L` distributes over the direct
sum `𝒪_Y^I`. -/
private def pushforwardIsoBiproduct {I : Type u} [Fintype I]
    (e : (FiniteLocallyFreeSheaf.pushforward f).obj (𝟙_ (FiniteLocallyFreeSheaf X)) ≅ free Y I)
    (L : InvertibleSheaf Y) {E : FiniteLocallyFreeSheaf X}
    (h : E.obj ≅ (Scheme.Modules.pullback f).obj L.obj) :
    ((FiniteLocallyFreeSheaf.pushforward f).obj E).obj ≅
      ⨁ fun _ : Fin (Fintype.card I) ↦ ((InvertibleSheaf.toFiniteLocallyFree Y).obj L).obj :=
  eqToIso (pushforward_obj_obj f E) ≪≫
    (Scheme.Modules.pushforward f).mapIso (h ≪≫ (λ_ _).symm) ≪≫
    (Scheme.Hom.pushforwardTensorPullbackIso f (𝟙_ X.Modules)
      ((InvertibleSheaf.toFiniteLocallyFree Y).obj L)).symm ≪≫
    whiskerRightIso (eqToIso (pushforward_obj_obj f _).symm ≪≫
      (Scheme.Modules.isFiniteLocallyFree Y).ι.mapIso e ≪≫
      biproduct.uniqueUpToIso _ (isBilimitFreeBicone Y I) ≪≫
      biproduct.whiskerEquiv (f := fun _ : I ↦ 𝟙_ Y.Modules)
        (g := fun _ : Fin (Fintype.card I) ↦ 𝟙_ Y.Modules) (Fintype.equivFin I)
        fun _ ↦ Iso.refl _) L.obj ≪≫
    (tensorRight L.obj).mapBiproduct _ ≪≫ biproduct.mapIso fun _ ↦ λ_ L.obj

/-- **The norm of a pullback along a morphism with free direct image.** If `f : X ⟶ Y` is finite
locally free and `f_* 𝒪_X ≅ 𝒪_Y^I` is free, then `Norm_f (f^* c) = c ^ |I|` for every line-bundle
class `c` on `Y`. -/
theorem norm_pullback_of_iso_free {I : Type u} [Finite I]
    (e : (FiniteLocallyFreeSheaf.pushforward f).obj (𝟙_ (FiniteLocallyFreeSheaf X)) ≅ free Y I)
    (c : LineBundleClass Y) : norm f (pullback f c) = c ^ Nat.card I := by
  have := Fintype.ofFinite I
  obtain ⟨L, rfl⟩ := mk_surjective c
  have hdet (K : InvertibleSheaf Y) :
      mk (det ((InvertibleSheaf.toFiniteLocallyFree Y).obj K)) = mk K :=
    mk_eq_mk_iff.mpr
      ⟨(SheafOfModules.isInvertible Y).ι.mapIso (InvertibleSheaf.detToFiniteLocallyFreeIso K)⟩
  rw [pullback_mk, norm_mk_eq_div,
    mk_det_of_iso_biproduct _ (pushforwardIsoBiproduct f e L (Iso.refl _)),
    mk_det_of_iso_biproduct _ (pushforwardIsoBiproduct f e (InvertibleSheaf.trivial Y)
      (InvertibleSheaf.trivialObjIsoUnit X ≪≫ (Scheme.Modules.pullbackObjUnitIso f).symm ≪≫
        (Scheme.Modules.pullback f).mapIso (InvertibleSheaf.trivialObjIsoUnit Y).symm))]
  simp [hdet, mk_trivial, Nat.card_eq_fintype_card]

section LocalBase

variable {f} {R : CommRingCat.{u}} [IsLocalRing R] {S' : Scheme.{u}} {p : S' ⟶ Spec R}
  [IsFinite p] [Flat p] [LocallyOfFinitePresentation p] {g : Y ⟶ Spec R} {g' : X ⟶ S'}

/-- **The norm of a pullback along a base change to a local ring.** Let `f : X ⟶ Y` be the base
change of a finite locally free morphism `p : S' ⟶ Spec R` along `g : Y ⟶ Spec R`, with `R` a
local ring. Then `Norm_f (f^* c) = c ^ n` for every line-bundle class `c` on `Y`, where `n` is the
rank of `p` at the closed point of `Spec R`. -/
theorem norm_pullback_of_isPullback_of_isLocalRing (H : IsPullback g' f p g)
    (c : LineBundleClass Y) :
    norm f (pullback f c) = c ^ p.finrank (IsLocalRing.closedPoint R) := by
  obtain ⟨e⟩ := nonempty_pushforward_unit_iso_free_of_isPullback H
  rw [norm_pullback_of_iso_free f e, Nat.card_ulift, Nat.card_fin]

end LocalBase

variable {f} in
/-- **The norm of a pullback along extension of scalars.** Let `A` be a finite algebra over a
field `k`, and let `f : X ⟶ Y` be the base change of `Spec A ⟶ Spec k` along `g : Y ⟶ Spec k`,
so that `X = Y ×_k Spec A`. Then `Norm_f (f^* c) = c ^ [A : k]` for every line-bundle class `c`
on `Y`. -/
theorem norm_pullback_of_isPullback_specMap {k A : Type u} [Field k] [CommRing A] [Algebra k A]
    [Module.Finite k A] {g : Y ⟶ Spec (.of k)} {g' : X ⟶ Spec (.of A)}
    (H : IsPullback g' f (Spec.map (CommRingCat.ofHom (algebraMap k A))) g)
    (c : LineBundleClass Y) : norm f (pullback f c) = c ^ Module.finrank k A := by
  have : IsLocalRing (CommRingCat.of k) := inferInstanceAs (IsLocalRing k)
  have : IsFinite (Spec.map (CommRingCat.ofHom (algebraMap k A))) :=
    (IsFinite.SpecMap_iff _).mpr (RingHom.finite_algebraMap.mpr inferInstance)
  have : Flat (Spec.map (CommRingCat.ofHom (algebraMap k A))) :=
    Flat.SpecMap_iff.mpr (RingHom.flat_algebraMap_iff.mpr inferInstance)
  rw [norm_pullback_of_isPullback_of_isLocalRing H, Scheme.Hom.finrank_SpecMap_algebraMap,
    Module.rankAtStalk_eq_finrank_of_free, Pi.natCast_apply, Nat.cast_id]

end

end TauCeti.AlgebraicGeometry.LineBundleClass
