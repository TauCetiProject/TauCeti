/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.GoodReduction.Subscheme
public import TauCeti.RingTheory.AdicCompletion.DiscreteValuationRing
import Mathlib.AlgebraicGeometry.Morphisms.LocalFlatDescent
import TauCeti.AlgebraicGeometry.StructureSheaf.Stalk.Basic

/-!
# Good reduction of closed subschemes under change of the base

Let `p : X ⟶ S` be a morphism to an integral scheme whose stalks are valuation rings, for instance
a Dedekind scheme, and let `H = V(J)` be a closed subscheme of its generic fibre `X_η`. Let
`g : T ⟶ S` be a morphism from another such scheme, `X' = X ×_S T`, and `H'` the inverse image of
`H` in the generic fibre of `X'` over `T`. This file proves that `H'` has good reduction at `t : T`
exactly when `H` has good reduction at `g t`.

The closure of `H'` in `X'` is the base change of the closure of `H` in `X`
(`AlgebraicGeometry.Scheme.IdealSheafData.exists_isPullback_subschemeι_map_comap`). So the special
fibre of the closure of `H'` over `t` is the base change of the special fibre of the closure of `H`
along the field extension `κ(g t) ⟶ κ(t)`, and smoothness descends along it.

Two cases matter for abelian schemes over a Dedekind scheme. When `T` is the spectrum of the local
ring at `s`, the statement says that good reduction at `s` may be tested after base change of `X` to
that spectrum. When `T` is the spectrum of the completed local ring at `s`, it says that good
reduction at `s` may be tested on the closure over the completed local ring of the base change of
`H` to the completed function field. The model `X` is fixed throughout: whether good reduction
depends on the choice of a model with the given generic fibre is not treated here.

## Main results

* `AlgebraicGeometry.Scheme.IdealSheafData.hasGoodReductionAt_comap_iff`: good reduction of the
  base change at `t` is good reduction at `g t`.
* `AlgebraicGeometry.Scheme.IdealSheafData.hasGoodReduction_comap_iff_hasGoodReductionAt`: over a
  local base, good reduction of the base change is good reduction at the image of the closed point.
* `Scheme.IdealSheafData.hasGoodReductionAt_iff_hasGoodReduction_comap_adicCompletion`:
  good reduction at `s` is smoothness of the closure over the completed local ring at `s`.

## References

* S. Bosch, W. Lütkebohmert, M. Raynaud, *Néron Models*, Ergebnisse der Mathematik und ihrer
  Grenzgebiete (3) 21, Springer, 1990, §2.5, pp. 55–56 (schematic closures over a Dedekind base).
-/

public section

open CategoryTheory Limits IsLocalRing

universe u

namespace AlgebraicGeometry.Scheme.IdealSheafData

variable {X S Xη X' T Xη' : Scheme.{u}} {p : X ⟶ S} {ι : Xη ⟶ X} {p' : X' ⟶ T} {ι' : Xη' ⟶ X'}
  {g : T ⟶ S} {g' : X' ⟶ X} [IsIntegral S] [IsIntegral T]
  {q : Xη ⟶ Spec S.functionField} {q' : Xη' ⟶ Spec T.functionField}

variable {γ : Xη' ⟶ Xη} (hS : ∀ s : S, ValuationRing (S.presheaf.stalk s)) (J : Xη.IdealSheafData)
include hS

/-- **Good reduction is insensitive to change of the base.** Let `X' = X ×_S T` be the base change
of `p : X ⟶ S` along `g : T ⟶ S`, where `S` and `T` are integral schemes whose stalks are valuation
rings, for instance Dedekind schemes. A closed subscheme `V(J)` of the generic fibre of `X` has
good reduction at `g t` exactly when its inverse image in the generic fibre of `X'` has good
reduction at `t`. In particular good reduction at `s` may be tested over `Spec 𝒪_{S,s}`. The second
finiteness assumption, which is needed to state good reduction at `t`, follows from the first by
`locallyOfFinitePresentation_subschemeι_map_comap`. -/
theorem hasGoodReductionAt_comap_iff (hT : ∀ t : T, ValuationRing (T.presheaf.stalk t))
    (hX : IsPullback g' p' p g) (h : IsPullback ι q p (S.fromSpecStalk (genericPoint S)))
    (h' : IsPullback ι' q' p' (T.fromSpecStalk (genericPoint T))) (hγ : γ ≫ ι = ι' ≫ g')
    [LocallyOfFinitePresentation ((J.map ι).subschemeι ≫ p)]
    [LocallyOfFinitePresentation (((J.comap γ).map ι').subschemeι ≫ p')] (t : T) :
    (J.comap γ).HasGoodReductionAt p' ι' t ↔ J.HasGoodReductionAt p ι (g t) := by
  rw [hasGoodReductionAt_iff_smooth_fiberToSpecResidueField hT h',
    hasGoodReductionAt_iff_smooth_fiberToSpecResidueField hS h]
  obtain ⟨a, ha⟩ := exists_isPullback_subschemeι_map_comap hS J hX h h' hγ
  -- The fibre over `t` is the base change of the fibre over `g t` along `κ(g t) ⟶ κ(t)`.
  have H := isPullback_fiberToSpecResidueField_of_isPullback ha t
  refine ⟨fun hs ↦ ?_, fun hs ↦ MorphismProperty.of_isPullback H hs⟩
  exact MorphismProperty.of_isPullback_of_descendsAlong H.flip
    (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact) ⟨⟨inferInstance, inferInstance⟩, inferInstance⟩ hs

/-- **Good reduction over a local base.** Let `B` be a valuation ring and `g : Spec B ⟶ S` a
morphism to an integral scheme whose stalks are valuation rings. For `p : X ⟶ S` universally closed,
such as an abelian scheme, a closed subscheme `V(J)` of the generic fibre of `X` has good reduction
at the image of the closed point of `Spec B` exactly when the closure of its base change is smooth
over `B`. -/
theorem hasGoodReduction_comap_iff_hasGoodReductionAt {B : Type u} [CommRing B] [IsDomain B]
    [ValuationRing B] {g : Spec (.of B) ⟶ S} {p' : X' ⟶ Spec (.of B)}
    {q' : Xη' ⟶ Spec (Spec (.of B)).functionField} [UniversallyClosed p]
    (hX : IsPullback g' p' p g) (h : IsPullback ι q p (S.fromSpecStalk (genericPoint S)))
    (h' : IsPullback ι' q' p' ((Spec (.of B)).fromSpecStalk (genericPoint (Spec (.of B)))))
    (hγ : γ ≫ ι = ι' ≫ g') [LocallyOfFinitePresentation ((J.map ι).subschemeι ≫ p)] :
    (J.comap γ).HasGoodReduction p' ι' ↔ J.HasGoodReductionAt p ι (g (closedPoint B)) := by
  have := locallyOfFinitePresentation_subschemeι_map_comap hS J hX h h' hγ
  have : UniversallyClosed p' := MorphismProperty.of_isPullback hX inferInstance
  rw [hasGoodReduction_iff_forall_isClosed_hasGoodReductionAt,
    ← hasGoodReductionAt_comap_iff hS J (fun _ ↦ inferInstance) hX h h' hγ (closedPoint B)]
  refine ⟨fun H ↦ H _ (isClosed_singleton_closedPoint B), fun H t ht ↦ ?_⟩
  obtain rfl : t = closedPoint B := PrimeSpectrum.ext <|
    eq_maximalIdeal ((PrimeSpectrum.isClosed_singleton_iff_isMaximal t).mp ht)
  exact H

/-- **Good reduction is tested over the completed local ring.** Let `ι : X_η ⟶ X` be the generic
fibre of a universally closed `p : X ⟶ S`, such as an abelian scheme, over an integral scheme `S`
whose stalks are valuation rings, and let `s : S` be a point whose local ring is a discrete
valuation ring, for instance a closed point of a Dedekind scheme that is not the spectrum of a
field. Let `X'` be the base change of `X` to the completed local ring at `s`. A closed subscheme
`V(J)` of `X_η` has good reduction at `s` exactly when the closure in `X'` of its base change to the
completed function field is smooth over the completed local ring. -/
theorem hasGoodReductionAt_iff_hasGoodReduction_comap_adicCompletion {s : S}
    [IsDiscreteValuationRing (S.presheaf.stalk s)] [UniversallyClosed p]
    {p' : X' ⟶ Spec (.of (AdicCompletion (maximalIdeal (S.presheaf.stalk s))
      (S.presheaf.stalk s)))}
    {q' : Xη' ⟶ Spec (Spec (.of (AdicCompletion (maximalIdeal (S.presheaf.stalk s))
      (S.presheaf.stalk s)))).functionField}
    (hX : IsPullback g' p' p (Spec.map (CommRingCat.ofHom (algebraMap (S.presheaf.stalk s)
      (AdicCompletion (maximalIdeal (S.presheaf.stalk s)) (S.presheaf.stalk s)))) ≫
        S.fromSpecStalk s))
    (h : IsPullback ι q p (S.fromSpecStalk (genericPoint S)))
    (h' : IsPullback ι' q' p' (Scheme.fromSpecStalk _ (genericPoint _))) (hγ : γ ≫ ι = ι' ≫ g')
    [LocallyOfFinitePresentation ((J.map ι).subschemeι ≫ p)] :
    J.HasGoodReductionAt p ι s ↔ (J.comap γ).HasGoodReduction p' ι' := by
  have hs : (Spec.map (CommRingCat.ofHom (algebraMap (S.presheaf.stalk s)
      (AdicCompletion (maximalIdeal (S.presheaf.stalk s)) (S.presheaf.stalk s)))) ≫
        S.fromSpecStalk s) (closedPoint _) = s := by
    have : IsLocalHom (CommRingCat.ofHom (algebraMap (S.presheaf.stalk s)
        (AdicCompletion (maximalIdeal (S.presheaf.stalk s)) (S.presheaf.stalk s)))).hom :=
      inferInstanceAs (IsLocalHom (algebraMap _ _))
    exact (Scheme.Hom.comp_apply _ _ _).trans
      ((congrArg _ Spec_closedPoint).trans S.fromSpecStalk_closedPoint)
  rw [hasGoodReduction_comap_iff_hasGoodReductionAt hS J hX h h' hγ, hs]

end AlgebraicGeometry.Scheme.IdealSheafData
