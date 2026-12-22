/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.GoodReduction.Subscheme
public import TauCeti.RingTheory.AdicCompletion.DiscreteValuationRing
public import TauCeti.RingTheory.AdicCompletion.Flat.Basic
import Mathlib.AlgebraicGeometry.Morphisms.LocalFlatDescent
import TauCeti.RingTheory.Localization.PrincipalIdealRing

/-!
# Good reduction of closed subschemes under change of the base

Let `p : X ⟶ S` be a morphism to an integral scheme whose stalks are valuation rings, for instance
a Dedekind scheme, and let `H = V(J)` be a closed subscheme of its generic fibre `X_η`. Let
`g : T ⟶ S` be a morphism from another such scheme, `X' = X ×_S T`, and `H'` the inverse image of
`H` in the generic fibre of `X'` over `T`. This file proves that the closure of `H'` in `X'` is the
base change of the closure of `H` in `X`, and that `H'` has good reduction at `t : T` exactly when
`H` has good reduction at `g t`.

The closure of `H` is flat over `S`, so its base change is flat over `T`. The generic fibre of the
base change is `H'`, and a flat closed subscheme is the closure of its generic fibre. No
description of the generic fibre of `X'` as a base change of `X_η` along `K(S) ⟶ K(T)` is needed,
only the canonical map between the two generic fibres. For good reduction, the special fibre of the
closure of `H'` over `t` is the base change of the special fibre of the closure of `H` along the
field extension `κ(g t) ⟶ κ(t)`, and smoothness descends along it.

Two cases matter for abelian schemes over a Dedekind scheme. When `T` is the spectrum of the local
ring at `s`, the statement says that good reduction at `s` depends only on `H` and the local ring
at `s`. When `T` is the spectrum of the completed local ring at `s`, it says that good reduction at
`s` may be tested on the closure over the completed local ring of the base change of `H` to the
completed function field.

## Main results

* `AlgebraicGeometry.Scheme.IdealSheafData.exists_genericFiber_map`: for dominant `g`, the
  canonical map from the generic fibre of `X ×_S T` to that of `X`.
* `AlgebraicGeometry.Scheme.IdealSheafData.map_comap_genericFiber_eq_comap_map`: the closure of the
  base change is the base change of the closure.
* `AlgebraicGeometry.Scheme.IdealSheafData.hasGoodReductionAt_comap_iff`: good reduction of the
  base change at `t` is good reduction at `g t`.
* `AlgebraicGeometry.Scheme.IdealSheafData.hasGoodReduction_comap_iff_hasGoodReductionAt`: over a
  local base, good reduction of the base change is good reduction at the image of the closed point.
* `AlgebraicGeometry.Scheme.IdealSheafData.hasGoodReductionAt_iff_hasGoodReduction_completion`:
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

/-- **The map of generic fibres.** Let `X' = X ×_S T` be the base change of `X` along a dominant
morphism `g : T ⟶ S` of integral schemes. The projection `X' ⟶ X` restricts to a unique morphism
from the generic fibre of `X'` over `T` to the generic fibre of `X` over `S`. -/
theorem exists_genericFiber_map [IsDominant g] (hX : IsPullback g' p' p g)
    (h : IsPullback ι q p (S.fromSpecStalk (genericPoint S)))
    (h' : IsPullback ι' q' p' (T.fromSpecStalk (genericPoint T))) :
    ∃! γ : Xη' ⟶ Xη, γ ≫ ι = ι' ≫ g' := by
  have hη : g (genericPoint T) = genericPoint S := isDominant_iff_genericPoint_eq.mp ‹_›
  -- The generic point of `T` maps to that of `S`, so `K(S)` maps to `K(T)`.
  obtain ⟨φ, hφ⟩ : ∃ φ : Spec T.functionField ⟶ Spec S.functionField,
      φ ≫ S.fromSpecStalk (genericPoint S) = T.fromSpecStalk (genericPoint T) ≫ g :=
    ⟨Spec.map (g.stalkMap (genericPoint T)) ≫
      Spec.map (S.presheaf.stalkSpecializes (specializes_of_eq hη)), by
      rw [Category.assoc, Scheme.SpecMap_stalkSpecializes_fromSpecStalk,
        Scheme.SpecMap_stalkMap_fromSpecStalk]⟩
  have : Mono ι := h.mono_fst_of_mono
  refine ⟨h.lift (ι' ≫ g') (q' ≫ φ) ?_, h.lift_fst _ _ _, fun γ hγ ↦ ?_⟩
  · rw [Category.assoc, hX.w, reassoc_of% h'.w, Category.assoc, hφ]
  · rw [← cancel_mono ι, hγ, h.lift_fst]

variable {γ : Xη' ⟶ Xη} (hS : ∀ s : S, ValuationRing (S.presheaf.stalk s)) (J : Xη.IdealSheafData)
include hS

/-- **Closures of generic subschemes commute with change of the base.** Let `p : X ⟶ S` be a
morphism to an integral scheme whose stalks are valuation rings, `X' = X ×_S T` its base change to
an integral scheme `T`, and `V(J)` a closed subscheme of the generic fibre of `X`. The closure in
`X'` of the inverse image of `V(J)` in the generic fibre of `X'` is the base change of the closure
of `V(J)` in `X`. -/
theorem map_comap_genericFiber_eq_comap_map (hX : IsPullback g' p' p g)
    (h : IsPullback ι q p (S.fromSpecStalk (genericPoint S)))
    (h' : IsPullback ι' q' p' (T.fromSpecStalk (genericPoint T))) (hγ : γ ≫ ι = ι' ≫ g') :
    (J.comap γ).map ι' = (J.map ι).comap g' := by
  have hJ := flat_subschemeι_map_comp hS h J
  have : IsSchemeTheoreticallyDominant (S.fromSpecStalk (genericPoint S)) := .of_isDominant _
  have : IsSchemeTheoreticallyDominant (T.fromSpecStalk (genericPoint T)) := .of_isDominant _
  -- The base change of the closure of `V(J)` is flat over `T`, with generic fibre `V(J.comap γ)`.
  have : Flat (((J.map ι).comap g').subschemeι ≫ p') :=
    MorphismProperty.of_isPullback ((J.map ι).isPullback_subschemeMap_comap p hX) hJ
  refine ((eq_map_iff_comap_eq_of_isPullback h').2 ?_).symm
  rw [← comap_comp, ← hγ, comap_comp, (eq_map_iff_comap_eq_of_isPullback h).1 rfl]

/-- The closure of the base change of `V(J)` is a base change of the closure of `V(J)`, compatibly
with the structure morphisms to `T` and `S`. -/
theorem exists_isPullback_subschemeι_map_comap (hX : IsPullback g' p' p g)
    (h : IsPullback ι q p (S.fromSpecStalk (genericPoint S)))
    (h' : IsPullback ι' q' p' (T.fromSpecStalk (genericPoint T))) (hγ : γ ≫ ι = ι' ≫ g') :
    ∃ a : ((J.comap γ).map ι').subscheme ⟶ (J.map ι).subscheme,
      IsPullback a (((J.comap γ).map ι').subschemeι ≫ p') ((J.map ι).subschemeι ≫ p) g := by
  rw [map_comap_genericFiber_eq_comap_map hS J hX h h' hγ]
  exact ⟨_, (J.map ι).isPullback_subschemeMap_comap p hX⟩

/-- **Good reduction is insensitive to change of the base.** Let `X' = X ×_S T` be the base change
of `p : X ⟶ S` along `g : T ⟶ S`, where `S` and `T` are integral schemes whose stalks are valuation
rings, for instance Dedekind schemes. A closed subscheme `V(J)` of the generic fibre of `X` has
good reduction at `g t` exactly when its inverse image in the generic fibre of `X'` has good
reduction at `t`. In particular good reduction at `s` depends only on the local ring at `s`. -/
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
  obtain ⟨a, ha⟩ := exists_isPullback_subschemeι_map_comap hS J hX h h' hγ
  have : LocallyOfFinitePresentation (((J.comap γ).map ι').subschemeι ≫ p') :=
    MorphismProperty.of_isPullback ha inferInstance
  have : UniversallyClosed p' := MorphismProperty.of_isPullback hX inferInstance
  have hT (t : Spec (.of B)) : ValuationRing ((Spec (.of B)).presheaf.stalk t) := by
    let P : PrimeSpectrum B := t
    let : Algebra B ((Spec (.of B)).presheaf.stalk t) := StructureSheaf.stalkAlgebra B P
    have : IsLocalization.AtPrime ((Spec (.of B)).presheaf.stalk t) P.asIdeal :=
      StructureSheaf.IsLocalization.to_stalk B P
    have := IsLocalization.isBezout P.asIdeal.primeCompl ((Spec (.of B)).presheaf.stalk t)
    infer_instance
  rw [hasGoodReduction_iff_forall_isClosed_hasGoodReductionAt,
    ← hasGoodReductionAt_comap_iff hS J hT hX h h' hγ (closedPoint B)]
  refine ⟨fun H ↦ H _ (isClosed_singleton_closedPoint B), fun H t ht ↦ ?_⟩
  obtain rfl : t = closedPoint B := PrimeSpectrum.ext <|
    eq_maximalIdeal ((PrimeSpectrum.isClosed_singleton_iff_isMaximal t).mp ht)
  exact H

/-- **Good reduction is tested over the completed local ring.** Let `ι : X_η ⟶ X` be the generic
fibre of a universally closed `p : X ⟶ S`, such as an abelian scheme, over an integral scheme `S`
whose stalks are valuation rings, and let `s : S` be a point whose local ring is a discrete
valuation ring, for instance a closed point of a Dedekind scheme. Let `X'` be the base change of `X`
to the completed local ring at `s`. A closed subscheme `V(J)` of `X_η` has good reduction at `s`
exactly when the closure in `X'` of its base change to the completed function field is smooth over
the completed local ring. -/
theorem hasGoodReductionAt_iff_hasGoodReduction_completion {s : S}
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
