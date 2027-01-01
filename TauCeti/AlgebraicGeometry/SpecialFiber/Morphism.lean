/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyInjective
public import TauCeti.AlgebraicGeometry.SpecialFiber.Basic
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
import TauCeti.AlgebraicGeometry.Fibers.Composition
import TauCeti.AlgebraicGeometry.Morphisms.ClosedImmersion.Fiber
import TauCeti.AlgebraicGeometry.Morphisms.Finite.ClosedFiber
import TauCeti.AlgebraicGeometry.Morphisms.UniversallyInjective.Fiber
import TauCeti.CategoryTheory.MorphismProperty.Limits

/-!
# Morphisms over a local ring and their generic and special fibres

Let `f : X ⟶ Y` be a morphism of schemes over a local ring `R` with residue field `k`, and let `f_k`
be its scalar extension to `k`, the morphism of special fibres. If `X` is proper over `R` and `Y` is
separated over `R`, then `f` is finite as soon as `f_k` is locally quasi-finite, for instance
injective on geometric points; and `f` is a closed immersion exactly when `f_k` is.

Let now `R` be a domain of dimension at most one with fraction field `K`, for instance a discrete
valuation ring. Every point of `Y` lies in the generic or in the special fibre. So a property stable
under base change that holds for `f_K` and `f_k` holds for every fibre of `f` over a point of `Y`,
and in particular `f` is universally injective exactly when `f_K` and `f_k` are.

Here `f_K` and `f_k` are both written `TauCeti.genericFiberMapOfHom R _ f hf`, the scalar extension
of `f` along an arbitrary `R`-algebra.

## Main results

* `AlgebraicGeometry.Scheme.Hom.fiberToSpecResidueField_mem_of_genericFiber_of_specialFiber`: the
  fibres of `f` inherit base-change-stable properties from `f_K` and `f_k`.
* `AlgebraicGeometry.Scheme.Hom.universallyInjective_iff_genericFiber_and_specialFiber`: universal
  injectivity.
* `AlgebraicGeometry.Scheme.Hom.isFinite_of_locallyQuasiFinite_specialFiber`: finiteness from
  the special fibre.
* `AlgebraicGeometry.Scheme.Hom.isClosedImmersion_iff_specialFiber`: closed immersions are detected
  on the special fibre.
-/

public section

open CategoryTheory Limits IsLocalRing TauCeti

namespace AlgebraicGeometry.Scheme.Hom

universe u

variable {X Y : Scheme.{u}} {R : Type u} [CommRing R] (f : X ⟶ Y)
  {p : Y ⟶ Spec (.of R)} {q : X ⟶ Spec (.of R)} (hf : f ≫ p = q)

section Fibers

variable (P : MorphismProperty Scheme.{u}) [P.IsStableUnderBaseChange]

/-- A base-change-stable property holds for the restriction of `f : X ⟶ Y` to the fibre of `Y` over
the closed point of `Spec R` exactly when it holds for the morphism of special fibres. -/
theorem pullback_snd_fiberι_closedPoint_mem_iff [IsLocalRing R] :
    P (pullback.snd f (p.fiberι (closedPoint R))) ↔
      P (genericFiberMapOfHom R (ResidueField R) f hf) := by
  have := MorphismProperty.IsStableUnderBaseChange.respectsIso (P := P)
  rw [← (isPullback_genericFiberMapOfHom R (ResidueField R) f hf).flip.isoPullback_hom_snd,
    P.cancel_left_of_respectsIso]
  exact ⟨P.pullback_snd_of_comp_eq f _ _ (specialFiberIsoFiberClosedPoint_hom_fiberι (.of R) p),
    P.pullback_snd_of_comp_eq f _ _
      (specialFiberIsoFiberClosedPoint_inv_specialFiberι (.of R) p)⟩

variable [IsDomain R] (K : Type u) [CommRing K] [Algebra R K] [IsFractionRing R K]

/-- A base-change-stable property holds for the restriction of `f : X ⟶ Y` to the fibre of `Y` over
the generic point of `Spec R` exactly when it holds for the scalar extension of `f` to a fraction
ring of `R`. -/
theorem pullback_snd_fiberι_genericPoint_mem_iff :
    P (pullback.snd f (p.fiberι (genericPoint (Spec (.of R))))) ↔
      P (genericFiberMapOfHom R K f hf) := by
  have := MorphismProperty.IsStableUnderBaseChange.respectsIso (P := P)
  rw [← (isPullback_genericFiberMapOfHom R K f hf).flip.isoPullback_hom_snd,
    P.cancel_left_of_respectsIso]
  exact ⟨P.pullback_snd_of_comp_eq f _ _ (genericFiberIsoFiberGenericPoint_hom_fiberι (K := K) p),
    P.pullback_snd_of_comp_eq f _ _
      (genericFiberIsoFiberGenericPoint_inv_genericFiberι (K := K) p)⟩

variable [IsLocalRing R] [Ring.DimensionLEOne R] {K}

/-- **The fibres of a morphism over a local domain of dimension at most one.** Let `P` be a property
of morphisms stable under base change, and `f : X ⟶ Y` a morphism over a local domain `R` of
dimension at most one. If `P` holds for the morphisms of generic and special fibres induced by `f`,
then it holds for every fibre `f⁻¹(y) ⟶ Spec κ(y)`. -/
theorem fiberToSpecResidueField_mem_of_genericFiber_of_specialFiber
    (hK : P (genericFiberMapOfHom R K f hf)) (hk : P (genericFiberMapOfHom R (ResidueField R) f hf))
    (y : Y) : P (f.fiberToSpecResidueField y) := by
  refine f.fiberToSpecResidueField_mem_of_pullback_fiberι P p y ?_
  obtain h | h := IsLocalRing.Ring.KrullDimLE.eq_bot_or_eq_top (p y)
  · rw [h, ← genericPoint_eq_bot_of_affine (.of R)]
    exact (pullback_snd_fiberι_genericPoint_mem_iff f hf P K).mpr hK
  · -- the largest element of `Spec R` is by definition the closed point
    rw [h, show (⊤ : PrimeSpectrum R) = closedPoint R from rfl]
    exact (pullback_snd_fiberι_closedPoint_mem_iff f hf P).mpr hk

end Fibers

/-- **Universal injectivity over a local domain of dimension at most one** is detected on the
generic and the special fibre. -/
theorem universallyInjective_iff_genericFiber_and_specialFiber [IsDomain R] [IsLocalRing R]
    [Ring.DimensionLEOne R] (K : Type u) [CommRing K] [Algebra R K] [IsFractionRing R K] :
    UniversallyInjective f ↔ UniversallyInjective (genericFiberMapOfHom R K f hf) ∧
      UniversallyInjective (genericFiberMapOfHom R (ResidueField R) f hf) :=
  ⟨fun h ↦ ⟨MorphismProperty.of_isPullback (isPullback_genericFiberMapOfHom R K f hf).flip h,
    MorphismProperty.of_isPullback (isPullback_genericFiberMapOfHom R _ f hf).flip h⟩,
    fun ⟨hK, hk⟩ ↦ (universallyInjective_iff_forall_fiberToSpecResidueField f).mpr
      (fiberToSpecResidueField_mem_of_genericFiber_of_specialFiber f hf _ hK hk)⟩

variable [IsLocalRing R] [IsProper q] [IsSeparated p]

/-- **Finiteness is detected on the special fibre.** Let `f : X ⟶ Y` be a morphism over a local
ring `R`, with `X` proper and `Y` separated over `R`. If the morphism of special fibres is locally
quasi-finite, then `f` is finite. The morphism of special fibres is locally of finite type, so it is
locally quasi-finite if it is universally injective, that is, injective on geometric points. -/
theorem isFinite_of_locallyQuasiFinite_specialFiber
    (hk : LocallyQuasiFinite (genericFiberMapOfHom R (ResidueField R) f hf)) : IsFinite f := by
  subst hf
  have := IsProper.of_comp f p
  have := (pullback_snd_fiberι_closedPoint_mem_iff f rfl @LocallyQuasiFinite).mpr hk
  exact f.isFinite_of_isFinite_pullback_closedFiber p (.of_isProper_of_locallyQuasiFinite _)

/-- **Closed immersions are detected on the special fibre.** Let `f : X ⟶ Y` be a morphism over a
local ring `R`, with `X` proper and `Y` separated over `R`. Then `f` is a closed immersion if and
only if the morphism of special fibres is one. No flatness is assumed. -/
theorem isClosedImmersion_iff_specialFiber :
    IsClosedImmersion f ↔
      IsClosedImmersion (genericFiberMapOfHom R (ResidueField R) f hf) := by
  subst hf
  have := IsProper.of_comp f p
  exact (isClosedImmersion_iff_pullback_closedFiber f p).trans
    (pullback_snd_fiberι_closedPoint_mem_iff f rfl @IsClosedImmersion)

end AlgebraicGeometry.Scheme.Hom
