/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.RegularLocalRing.Defs
public import TauCeti.AlgebraicGeometry.ModularCurve.CoarseModuli.Representable
public import TauCeti.AlgebraicGeometry.ModularCurve.JLine
public import TauCeti.AlgebraicGeometry.ModularCurve.YFull
public import TauCeti.AlgebraicGeometry.Quotient.FiniteGroup.Glued.Basic
import TauCeti.AlgebraicGeometry.ModularCurve.CoarseModuli.BaseChange
import TauCeti.AlgebraicGeometry.ModularCurve.CoarseModuli.JLine
import TauCeti.AlgebraicGeometry.ModularCurve.CoarseModuli.JMap
import TauCeti.AlgebraicGeometry.ModularCurve.CoarseModuli.KatzMazurQuotient
import TauCeti.AlgebraicGeometry.ModularCurve.KatzMazurQuotient.StandardLevel
import TauCeti.AlgebraicGeometry.Quotient.FiniteGroup.Glued.Smooth
import TauCeti.AlgebraicGeometry.Scheme.CoefficientInvertibility

/-!
# Flatness of `Y_full(N)` over the `j`-line

Let `N ≥ 3`. This file proves that the `j`-invariant `Y_full(N) ⟶ Spec R[X]` of the universal
elliptic curve with a naive `[Γ(N)]`-structure over a ring `R` is flat
(`TauCeti.AlgebraicGeometry.EllObj.flat_toJLine_yFull`). The integer `N` need not be invertible
in `R`.

The assertion is stable under base change, so it suffices to treat the ring `ℤ`. The argument
applies to every regular ring `R`. Suppose first that `N` is invertible in `R`. The problem `[Γ(1)]`
is the quotient of `[Γ(N)]` by `GL₂(ℤ/Nℤ)`, and the coarse moduli scheme of `[Γ(1)]` is the
`j`-line. As the formation of coarse moduli schemes is compatible with quotients, the `j`-line is
the quotient of the scheme `Y_full(N)` by `GL₂(ℤ/Nℤ)`. A quotient of a smooth relative curve over a
regular base by a finite group is flat
(`TauCeti.InvariantQuotient.flat_projection_of_smoothOfRelativeDimension_one`).

In general, `Y_full(N)` over `R` is `Y_full(N)` over `R[1/N]`, and `Spec R[1/N][X] ⟶ Spec R[X]` is
an open immersion.

## Main results

* `TauCeti.AlgebraicGeometry.EllObj.flat_toJLine_yFull`: `Y_full(N)` is flat over the `j`-line.
* `TauCeti.AlgebraicGeometry.CoarseModuliData.hasInvariantAffineCover_yFull` and
  `TauCeti.AlgebraicGeometry.CoarseModuliData.flat_projection_yFull`: for an action of a finite
  group on `Y_full(N)` over a regular ring `R`, the quotient exists and `Y_full(N)` is flat over it.

## References

* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, 7.4.2, 8.1.5 and 8.2.1.
-/

public section

open CategoryTheory Limits Opposite AlgebraicGeometry Polynomial

universe u v

namespace TauCeti.AlgebraicGeometry

open ModuliProblem

namespace CoarseModuliData

variable {R : Type u} [CommRing R] {N : ℕ} {h3 : 3 ≤ N} {G : Type v} [Group G]
  {σ : G →* Aut (ofRepresentableBy (gammaNaiveRepresentableBy (Spec (.of R)) h3)).M}

/-- For every action of a group on `Y_full(N)` over a ring `R`, the invariant affine opens cover
`Y_full(N)`, since it is affine. -/
theorem hasInvariantAffineCover_yFull : InvariantQuotient.HasInvariantAffineCover σ :=
  -- the scheme on which `G` acts is the base of `Y_full(N)`, by `ofRepresentableBy_M`
  have : IsAffine (ofRepresentableBy (gammaNaiveRepresentableBy (Spec (.of R)) h3)).M :=
    inferInstanceAs (IsAffine (EllObj.yFull (Spec (.of R)) N h3).base)
  InvariantQuotient.hasInvariantAffineCover_of_isAffine

/-- Let a finite group act on `Y_full(N)` over a regular ring `R`, by automorphisms over `R`. Then
`Y_full(N)` is flat over its quotient. -/
theorem flat_projection_yFull [IsRegularRing R] [Finite G]
    (hσ : ∀ g, (σ g).asIso.hom ≫
      (ofRepresentableBy (gammaNaiveRepresentableBy (Spec (.of R)) h3)).structureMap =
        (ofRepresentableBy (gammaNaiveRepresentableBy (Spec (.of R)) h3)).structureMap) :
    Flat (InvariantQuotient.projection σ hasInvariantAffineCover_yFull) :=
  -- this is the structure morphism of `Y_full(N)`, by `ofRepresentableBy_structureMap`
  have : SmoothOfRelativeDimension 1
      (ofRepresentableBy (gammaNaiveRepresentableBy (Spec (.of R)) h3)).structureMap :=
    inferInstanceAs (SmoothOfRelativeDimension 1 (EllObj.yFull (Spec (.of R)) N h3).structureMap)
  InvariantQuotient.flat_projection_of_smoothOfRelativeDimension_one _ hσ _

end CoarseModuliData

namespace EllObj

variable {R : Type u} [CommRing R] {N : ℕ}

/-- The case where `N` is invertible in `R`: the `j`-line is the quotient of `Y_full(N)`. -/
private theorem flat_toJLine_yFull_of_natCast_ne_zero [IsRegularRing R] (h3 : 3 ≤ N)
    (hN : ∀ b : Spec (.of R), (N : (Spec (.of R)).residueField b) ≠ 0) :
    Flat ((yFull (Spec (.of R)) N h3).curve.toJLine (yFull (Spec (.of R)) N h3).structureMap) := by
  have : NeZero N := ⟨by omega⟩
  -- `[Γ(1)]` is the quotient of `[Γ(N)]`
  have hq := (isFppfQuotient_gammaNaiveMul hN (one_mul N) (by omega)).comp_of_isIso
    (gammaIsoGammaNaive (Spec (.of R)) 1 (by simp)).inv
  have := (RelRepData.hasProperty_iff _).1 (hasProperty_isFinite_gammaNaiveRelRepData hN)
  have := (RelRepData.hasProperty_iff _).1
    (hasProperty_etale_gammaNaiveRelRepData (B := Spec (.of R)) (N := N))
  let K := hq.katzMazurQuotientData gammaNaiveRelRepData
  let C := CoarseModuliData.ofRepresentableBy (gammaNaiveRepresentableBy (Spec (.of R)) h3)
  let C' := CoarseModuliData.jLine (gamma (Spec (.of R)) 1)
  have hC := CoarseModuliData.hasInvariantAffineCover_yFull (σ := C.mapAut.comp K.act)
  have hflat : Flat (InvariantQuotient.projection _ hC) := CoarseModuliData.flat_projection_yFull
    fun g ↦ by rw [MonoidHom.comp_apply, C.mapAut_apply_asIso, C.mapIso_hom, C.map_structureMap]
  have h : C.map C' K.q = C.toJLine := C.hom_ext fun X α ↦
    (C.classify_map C' _ _ _).trans (C.classify_toJLine X α).symm
  rw [← CoarseModuliData.ofRepresentableBy_toJLine (gammaNaiveRepresentableBy (Spec (.of R)) h3)]
  refine h ▸ K.projection_comp_coarseQuotientIso_hom C C' hC ▸ ?_
  exact MorphismProperty.comp_mem _ _ _ hflat inferInstance

/-- The case of a regular ring `R`, in which `N` need not be invertible. -/
private theorem flat_toJLine_yFull_of_isRegularRing [IsRegularRing R] (h3 : 3 ≤ N) :
    Flat ((yFull (Spec (.of R)) N h3).curve.toJLine (yFull (Spec (.of R)) N h3).structureMap) := by
  have : NeZero N := ⟨by omega⟩
  let R' := Localization.Away (N : R)
  have : IsRegularRing R' := inferInstanceAs (IsRegularRing (Localization.Away (N : R)))
  let f : Spec (.of R') ⟶ Spec (.of R) := Spec.map (CommRingCat.ofHom (algebraMap R R'))
  have : IsOpenImmersion f := IsOpenImmersion.of_isLocalization (N : R)
  let V := yFull (Spec (.of R)) N h3
  let V' := yFull (Spec (.of R')) N h3
  have hV' : Flat (V'.curve.toJLine V'.structureMap) :=
    flat_toJLine_yFull_of_natCast_ne_zero h3
      Scheme.natCast_residueField_Spec_localizationAway_ne_zero
  let e := yFullIsoPullback (N := N) f h3
  let k : (map f).obj V' ⟶ V := (map f).map e.hom ≫ V.pullbackHom f
  have hk := V.isPullback_pullbackHom_base f
  -- the image of `Y_full(N)` in `Spec R` is contained in `Spec R'`
  obtain ⟨s, hs⟩ := exists_comp_basicOpen_ι_eq_structureMap_of_gammaNaive
    ((gammaNaiveRepresentableBy (Spec (.of R)) h3).homEquiv (𝟙 V))
  let t := IsOpenImmersion.lift f V.structureMap (by
    rintro _ ⟨x, rfl⟩
    refine (PrimeSpectrum.localization_away_comap_range R' (N : R)).ge ?_
    have hx : V.structureMap x ∈ (Spec (.of R)).basicOpen (N : Γ(Spec (.of R), ⊤)) :=
      hs ▸ (s x).property
    rwa [basicOpen_eq_of_affine', map_natCast] at hx)
  -- hence the projection from `Y_full(N)` over `R'` to `Y_full(N)` over `R` is an isomorphism
  have : Mono (V.pullbackHom f).base :=
    MorphismProperty.of_isPullback (P := .monomorphisms _) hk.flip ‹IsOpenImmersion f›.mono
  have : IsSplitEpi (V.pullbackHom f).base :=
    .mk' ⟨hk.lift (𝟙 _) t ((Category.id_comp _).trans (IsOpenImmersion.lift_fac _ _ _).symm),
      hk.lift_fst _ _ _⟩
  have : IsIso (V.pullbackHom f).base := isIso_of_mono_of_isSplitEpi _
  have : IsIso e.hom.base := (isIso_iff_isIso_base _ _).mp inferInstance
  have : IsIso k.base := (comp_base _ _ : k.base = e.hom.base ≫ (V.pullbackHom f).base) ▸
    inferInstance
  have : Flat (Spec.map (CommRingCat.ofHom (mapRingHom (algebraMap R R')))) :=
    MorphismProperty.of_isPullback (isPullback_SpecMap_polynomial R R').flip
      (inferInstanceAs (Flat f))
  rw [← MorphismProperty.cancel_left_of_respectsIso @Flat k.base, k.base_comp_toJLine]
  exact V'.curve.toJLine_comp_SpecMap_mapRingHom (algebraMap R R') V'.structureMap ▸
    MorphismProperty.comp_mem _ _ _ hV' this

/-- **`Y_full(N)` is flat over the `j`-line**, for `N ≥ 3` and every ring `R`: the `j`-invariant of
the universal elliptic curve with a naive `[Γ(N)]`-structure is a flat morphism to the affine line
over `R`. -/
theorem flat_toJLine_yFull (h3 : 3 ≤ N) :
    Flat ((yFull (Spec (.of R)) N h3).curve.toJLine (yFull (Spec (.of R)) N h3).structureMap) := by
  let φ : ULift.{u} ℤ →+* R := (Int.castRingHom R).comp ULift.ringEquiv.toRingHom
  have : IsRegularRing (ULift.{u} ℤ) := .of_ringEquiv ULift.ringEquiv.symm
  let r₀ := gammaNaiveRepresentableBy (Spec (.of (ULift.{u} ℤ))) h3
  let C₀ := CoarseModuliData.ofRepresentableBy r₀
  let C := CoarseModuliData.ofRepresentableBy (gammaNaiveRepresentableBy (Spec (.of R)) h3)
  let e := (naiveLevelRestrictIso (A := Multiplicative (ZMod N × ZMod N))
    (Spec.map (CommRingCat.ofHom φ))).symm
  have h₀ : Flat C₀.toJLine :=
    CoarseModuliData.ofRepresentableBy_toJLine r₀ ▸ flat_toJLine_yFull_of_isRegularRing h3
  rw [← CoarseModuliData.ofRepresentableBy_toJLine (gammaNaiveRepresentableBy (Spec (.of R)) h3)]
  exact MorphismProperty.of_isPullback (C₀.isPullback_toJLine φ C e.hom
    (CoarseModuliData.isPullback_baseChangeMap_of_representableBy r₀ C C₀ e)
    (C.classify_baseChangeMap C₀ e.hom)) h₀

end EllObj

end TauCeti.AlgebraicGeometry
