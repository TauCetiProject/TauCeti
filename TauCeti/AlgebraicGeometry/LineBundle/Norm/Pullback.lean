/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.FlatRank
public import TauCeti.AlgebraicGeometry.LineBundle.Norm.Basic
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Free.Tensor
import TauCeti.AlgebraicGeometry.LineBundle.LocalRing
import TauCeti.AlgebraicGeometry.VectorBundle.Determinant.Biproduct
import TauCeti.AlgebraicGeometry.VectorBundle.ProjectionFormula

/-!
# The norm of a pulled-back line bundle along a morphism with free direct image

Let `f : X ⟶ Y` be finite locally free, and suppose that `f_* 𝒪_X` is free of rank `n`, that
is, `f_* 𝒪_X ≅ 𝒪_Y^n`. Then the norm of a pulled-back line bundle is a power:
`Norm_f (f^* L) ≅ L^{⊗ n}`. By the projection formula, `f_* f^* L ≅ f_* 𝒪_X ⊗ L ≅ L^{⊕ n}`, whose
determinant is `L^{⊗ n}`; the determinant of `f_* 𝒪_X ≅ 𝒪_Y^n` is trivial.

The direct image is free in the cases that matter for extension of scalars: if `f` is the base
change of a finite locally free morphism `p : S' ⟶ S` along `g : Y ⟶ S`, then
`f_* 𝒪_X ≅ g^* p_* 𝒪_{S'}` (affine base change), so `f_* 𝒪_X` is free as soon as `p_* 𝒪_{S'}` is.
This holds when `S = Spec R` with `R` local, and when `p` is `Spec A ⟶ Spec R` for a finite free
`R`-algebra `A`. In particular, for a scheme `Y` over a ring `R` and a finite free `R`-algebra `A`
(for instance a finite algebra over a field), the projection `π : Y_A = Y ×_R Spec A ⟶ Y`
satisfies `Norm_π (π^* L) ≅ L^{⊗ rank_R A}`: on line-bundle classes, the norm after extension of
scalars is multiplication by the degree, the identity `cor ∘ res = deg` of restriction–corestriction
arguments.

Conversely, a line bundle `M` on `X_A` whose two pullbacks to `X_A ×_X X_A` agree, for instance
one representing a section over `Spec R` of a relative Picard sheaf, satisfies
`π^* Norm_π M ≅ M^{⊗ rank_R A}`. Indeed `X_A ×_X X_A = X_A ×_A Spec (A ⊗_R A)`, and by base change
`π^* Norm_π M = Norm_{pr₁} (pr₂^* M) = Norm_{pr₁} (pr₁^* M)`, where `A ⊗_R A` is free over `A` of
rank `rank_R A`. This is the other half of the restriction–corestriction identity: on classes
defined only after extension of scalars, the norm followed by restriction is multiplication by
the degree.

## Main declarations

* `TauCeti.AlgebraicGeometry.LineBundleClass.norm_pullback_of_iso_free`: if `f_* 𝒪_X ≅ 𝒪_Y^I`,
  then `Norm_f (f^* c) = c ^ |I|`;
* `TauCeti.AlgebraicGeometry.LineBundleClass.norm_pullback_of_isPullback_of_isLocalRing`: for the
  base change `f` of a finite locally free `p : S' ⟶ Spec R` with `R` local,
  `Norm_f (f^* c) = c ^ n`, where `n` is the rank of `p` at the closed point;
* `TauCeti.AlgebraicGeometry.LineBundleClass.norm_pullback_of_isPullback_specMap`: for the base
  change `f : Y_A ⟶ Y` of `Spec A ⟶ Spec R`, with `A` a finite free algebra over a commutative
  ring `R`, `Norm_f (f^* c) = c ^ rank_R A`.
* `TauCeti.AlgebraicGeometry.LineBundleClass.pullback_norm_of_isPullback_specMap`: for the same
  base change `π : X_A ⟶ X` and a class `c` on `X_A` whose two pullbacks to `X_A ×_X X_A` agree,
  `π^* Norm_π c = c ^ rank_R A`.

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

/-- If `f_* 𝒪_X ≅ 𝒪_Y^I` and `E ≅ f^* L`, then `f_* E ≅ L^{⊕ I}`: by the projection formula
`f_* (𝒪_X ⊗ f^* L) ≅ f_* 𝒪_X ⊗ L`, and tensoring with `L` distributes over the direct sum
`𝒪_Y^I`. -/
private def pushforwardIsoBiproduct {I : Type u} [Finite I]
    (e : (FiniteLocallyFreeSheaf.pushforward f).obj (𝟙_ (FiniteLocallyFreeSheaf X)) ≅ free Y I)
    (L : InvertibleSheaf Y) {E : FiniteLocallyFreeSheaf X}
    (h : E.obj ≅ (Scheme.Modules.pullback f).obj L.obj) :
    ((FiniteLocallyFreeSheaf.pushforward f).obj E).obj ≅
      ⨁ fun _ : I ↦ ((InvertibleSheaf.toFiniteLocallyFree Y).obj L).obj :=
  eqToIso (pushforward_obj_obj f E) ≪≫
    (Scheme.Modules.pushforward f).mapIso (h ≪≫ (λ_ _).symm) ≪≫
    (Scheme.Hom.pushforwardTensorPullbackIso f (𝟙_ X.Modules)
      ((InvertibleSheaf.toFiniteLocallyFree Y).obj L)).symm ≪≫
    whiskerRightIso (eqToIso (pushforward_obj_obj f _).symm ≪≫
      (Scheme.Modules.isFiniteLocallyFree Y).ι.mapIso e ≪≫ eqToIso (free_obj Y I)) L.obj ≪≫
    β_ _ _ ≪≫ (L.obj.biproductConstIsoTensorFree (R := Y.sheaf) I).symm

/-- **The norm of a pullback along a morphism with free direct image.** If `f : X ⟶ Y` is finite
locally free and `f_* 𝒪_X ≅ 𝒪_Y^I` is free, then `Norm_f (f^* c) = c ^ |I|` for every line-bundle
class `c` on `Y`. -/
theorem norm_pullback_of_iso_free {I : Type u} [Finite I]
    (e : (FiniteLocallyFreeSheaf.pushforward f).obj (𝟙_ (FiniteLocallyFreeSheaf X)) ≅ free Y I)
    (c : LineBundleClass Y) : norm f (pullback f c) = c ^ Nat.card I := by
  have := Fintype.ofFinite I
  obtain ⟨L, rfl⟩ := mk_surjective c
  rw [pullback_mk, norm_mk_eq_div,
    mk_det_of_iso_biproduct _ (pushforwardIsoBiproduct f e L
      (eqToIso (InvertibleSheaf.pullback_obj_obj f L))),
    mk_det_of_iso_biproduct _ (pushforwardIsoBiproduct f e (InvertibleSheaf.trivial Y)
      (InvertibleSheaf.trivialObjIsoUnit X ≪≫ (Scheme.Modules.pullbackObjUnitIso f).symm ≪≫
        (Scheme.Modules.pullback f).mapIso (InvertibleSheaf.trivialObjIsoUnit Y).symm))]
  simp [mk_trivial, Nat.card_eq_fintype_card]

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
/-- **The norm of a pullback along extension of scalars.** Let `A` be a finite free algebra over
a commutative ring `R`, and let `f : X ⟶ Y` be the base change of `Spec A ⟶ Spec R`
along `g : Y ⟶ Spec R`, so that `X = Y ×_R Spec A`. Then `Norm_f (f^* c) = c ^ rank_R A` for
every line-bundle class `c` on `Y`. -/
theorem norm_pullback_of_isPullback_specMap {R A : Type u} [CommRing R] [CommRing A]
    [Algebra R A] [Module.Finite R A] [Module.Free R A] {g : Y ⟶ Spec (.of R)}
    {g' : X ⟶ Spec (.of A)} (H : IsPullback g' f (Spec.map (CommRingCat.ofHom (algebraMap R A))) g)
    (c : LineBundleClass Y) : norm f (pullback f c) = c ^ Module.finrank R A := by
  have := Module.finitePresentation_of_projective R A
  obtain _ | _ := subsingleton_or_nontrivial R
  · -- Over the zero ring, `A = 0` has a basis indexed by a point, and `finrank R A = 1`.
    have := Module.subsingleton R A
    rw [norm_pullback_of_iso_free f (pushforwardUnitIsoFreeOfIsPullback H
      (pushforwardUnitSpecIsoFree (.ofRepr (.ofSubsingleton A (PUnit.{u + 1} →₀ R))))),
      Nat.card_unique, Module.finrank_subsingleton]
  · let b := Module.Free.chooseBasis R A
    rw [norm_pullback_of_iso_free f (pushforwardUnitIsoFreeOfIsPullback H
      (pushforwardUnitSpecIsoFree b)), Module.finrank_eq_nat_card_basis b]

open TensorProduct in
/-- **Restriction of the norm of a class with descent datum.** Let `A` be a finite free algebra
over a commutative ring `R`, and let `π : X' ⟶ X` be the base change of `Spec A ⟶ Spec R` along
`h : X ⟶ Spec R`, so that `X' = X ×_R Spec A`. If a line-bundle class `c` on `X'` has equal
pullbacks along the two projections `X' ×_X X' ⟶ X'`, then `π^* Norm_π c = c ^ rank_R A`. -/
theorem pullback_norm_of_isPullback_specMap {R A : Type u} [CommRing R] [CommRing A]
    [Algebra R A] [Module.Finite R A] [Module.Free R A] {X X' : Scheme.{u}}
    {h : X ⟶ Spec (.of R)} {q : X' ⟶ Spec (.of A)} {π : X' ⟶ X}
    [IsFinite π] [Flat π] [LocallyOfFinitePresentation π]
    (H : IsPullback q π (Spec.map (CommRingCat.ofHom (algebraMap R A))) h)
    (c : LineBundleClass X')
    (hc : pullback (Limits.pullback.fst π π) c = pullback (Limits.pullback.snd π π) c) :
    pullback π (norm π c) = c ^ Module.finrank R A := by
  -- `X' ×_X X' ⟶ X'` is the base change of `Spec (A ⊗_R A) ⟶ Spec A` along `q`.
  have hT := isPullback_SpecMap_of_isPushout _ _ _ _ (CommRingCat.isPushout_tensorProduct R A A)
  let u : Limits.pullback π π ⟶ Spec (.of (A ⊗[R] A)) :=
    hT.lift (Limits.pullback.fst π π ≫ q) (Limits.pullback.snd π π ≫ q) (by
      simp only [Category.assoc, H.w, Limits.pullback.condition_assoc])
  have H' : IsPullback u (Limits.pullback.fst π π)
      (Spec.map (CommRingCat.ofHom (algebraMap A (A ⊗[R] A)))) q := by
    refine IsPullback.of_right ?_ (hT.lift_fst _ _ _) hT.flip
    rw [hT.lift_snd, H.w]
    exact (IsPullback.of_hasPullback π π).flip.paste_horiz H
  obtain hA | hA := subsingleton_or_nontrivial A
  · -- Over the zero ring, `X'` is empty and its Picard group is trivial.
    have : IsEmpty (Spec (.of A)) := inferInstanceAs (IsEmpty (PrimeSpectrum A))
    have : IsEmpty X' := Function.isEmpty q.base
    exact Subsingleton.elim _ _
  · have := (algebraMap R A).domain_nontrivial
    rw [norm_baseChange π (IsPullback.of_hasPullback π π).flip, ← hc,
      norm_pullback_of_isPullback_specMap H', Module.finrank_baseChange]

end

end TauCeti.AlgebraicGeometry.LineBundleClass
