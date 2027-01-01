/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Relative.Basic
public import TauCeti.AlgebraicGeometry.ModularCurve.Compactified.DiamondQuotient
public import TauCeti.NumberTheory.ArithmeticFunction.DedekindPsi
import TauCeti.AlgebraicGeometry.IdealSheaf.BaseChange
import TauCeti.AlgebraicGeometry.ModularCurve.Compactified.Flat
import TauCeti.AlgebraicGeometry.ModularCurve.YOne.Degree
import TauCeti.AlgebraicGeometry.Morphisms.Flat.Rank
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Infinity
import TauCeti.AlgebraicGeometry.Pullback.Carrier
import TauCeti.RingTheory.KrullDimension.Localization
import TauCeti.RingTheory.Nagata.Polynomial
import TauCeti.RingTheory.RegularLocalRing.Basic

/-!
# The cusp scheme of the modular curves `X_H`

Let `N ≥ 4` be invertible in a ring `R`, let `H` be a subgroup of `(ℤ/Nℤ)ˣ`, and let `X_H` be the
compactified modular curve `TauCeti.AlgebraicGeometry.xOneQuotient` over `R`, the normalization of
the projective `j`-line `ℙ¹_j` in `Y_H = Y₁(N)/H`. This file defines the **cusp scheme**
`Cusps_H = X_H ×_{ℙ¹_j} {∞}`, the scheme-theoretic fibre of `X_H ⟶ ℙ¹_j` over the section at
infinity. It is a closed subscheme of `X_H`, with underlying set the complement of `Y_H`.

Let `R` be a regular ring of dimension at most one for which `R[X]` is a Nagata ring, for instance
`ℤ[1/N]`. Then `X_H` is finite and flat over `ℙ¹_j`
(`TauCeti.AlgebraicGeometry.flat_xOneQuotientToProjectiveJLine`). It follows that `Cusps_H` is
finite locally free over `R`, and that it is a relative effective Cartier divisor in `X_H`, as the
inverse image of the divisor `∞` of `ℙ¹_j`. Its rank is the degree of the `j`-map `Y_H ⟶ 𝔸¹_j`,
so it is `(N² - 1)/(2 · #H)` for a prime `N` and a subgroup `H` of `(ℤ/Nℤ)ˣ/{±1}`. For `Y₀(N)` it is
the Dedekind function `ψ(N)`, which is `N + 1` for a prime `N`.

The cusp scheme is not the reduced scheme of cusps of Katz and Mazur (8.6.3.2): the multiplicity of
a cusp in `Cusps_H` is its ramification index over `ℙ¹_j`. Nothing is asserted here on the reduced
scheme of cusps, or on the smoothness of `X_H` at the cusps.

## Main definitions

* `TauCeti.AlgebraicGeometry.xOneQuotientCusps`: the cusp scheme `Cusps_H`, with its inclusion
  `TauCeti.AlgebraicGeometry.xOneQuotientCuspsι` into `X_H` and its structure morphism
  `TauCeti.AlgebraicGeometry.xOneQuotientCuspsToBase`.
* `TauCeti.AlgebraicGeometry.xOneQuotientCuspsMap`: the morphism `Cusps_H ⟶ Cusps_K` for `H ≤ K`.

## Main results

* `TauCeti.AlgebraicGeometry.range_xOneQuotientCuspsι`: the cusp scheme is the complement of `Y_H`.
* `TauCeti.AlgebraicGeometry.isFinite_xOneQuotientCuspsToBase`,
  `TauCeti.AlgebraicGeometry.flat_xOneQuotientCuspsToBase` and
  `TauCeti.AlgebraicGeometry.locallyOfFinitePresentation_xOneQuotientCuspsToBase`: the cusp scheme
  is finite locally free over `R`.
* `TauCeti.AlgebraicGeometry.isRelativeEffectiveCartier_ker_xOneQuotientCuspsι`: the cusp scheme is
  a relative effective Cartier divisor in `X_H`.
* `TauCeti.AlgebraicGeometry.finrank_xOneQuotientCuspsToBase` and
  `TauCeti.AlgebraicGeometry.finrank_xOneQuotientCuspsToBase_eq`: the rank of the cusp scheme is the
  degree of the `j`-map of `Y_H`.
* `TauCeti.AlgebraicGeometry.finrank_xOneQuotientCuspsToBase_mul_natCard`,
  `TauCeti.AlgebraicGeometry.finrank_xOneQuotientCuspsToBase_comap_mul_natCard`,
  `TauCeti.AlgebraicGeometry.finrank_xOneQuotientCuspsToBase_comap_of_prime` and
  `TauCeti.AlgebraicGeometry.finrank_xOneQuotientCuspsToBase_top`: the value of this rank.
* `TauCeti.AlgebraicGeometry.isPullback_xOneQuotientCuspsMap`: the cusp scheme of `X_H` is the
  inverse image of the cusp scheme of `X_K`, for `H ≤ K`.

The cases over `ℤ[1/N]` have the suffix `_away`.

## References

* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, Annals of Mathematics Studies
  108, Princeton University Press, 1985, 8.6.
-/

public section

open CategoryTheory Limits AlgebraicGeometry Polynomial

universe u

namespace TauCeti.AlgebraicGeometry

variable {R : Type u} [CommRing R] {N : ℕ} [NeZero N]
  (hN : ∀ b : Spec (.of R), (N : (Spec (.of R)).residueField b) ≠ 0) (h4 : 4 ≤ N)

section Curve

variable (H : Subgroup (ZMod N)ˣ)

/-! ### The cusp scheme -/

/-- The **cusp scheme `Cusps_H = X_H ×_{ℙ¹_j} {∞}`** of the compactified modular curve `X_H` over
`R`: the scheme-theoretic fibre of `X_H ⟶ ℙ¹_j` over the section at infinity. It is in general not
reduced, as `X_H ⟶ ℙ¹_j` is ramified at the cusps. -/
noncomputable def xOneQuotientCusps : Scheme.{u} :=
  pullback (xOneQuotientToProjectiveJLine hN h4 H) (projectiveLine.infinitySection R)

/-- The inclusion `Cusps_H ⟶ X_H`. It is a closed immersion
(`isClosedImmersion_xOneQuotientCuspsι`). -/
noncomputable def xOneQuotientCuspsι : xOneQuotientCusps hN h4 H ⟶ xOneQuotient hN h4 H :=
  pullback.fst _ _

/-- The structure morphism `Cusps_H ⟶ Spec R`. -/
noncomputable def xOneQuotientCuspsToBase : xOneQuotientCusps hN h4 H ⟶ Spec (.of R) :=
  pullback.snd _ _

/-- The cusp scheme is the fibre of `X_H ⟶ ℙ¹_j` over the section at infinity. -/
theorem isPullback_xOneQuotientCuspsι :
    IsPullback (xOneQuotientCuspsι hN h4 H) (xOneQuotientCuspsToBase hN h4 H)
      (xOneQuotientToProjectiveJLine hN h4 H) (projectiveLine.infinitySection R) :=
  .of_hasPullback _ _

/-- The morphism `X_H ⟶ ℙ¹_j` is constant at infinity on the cusp scheme. -/
@[reassoc (attr := simp)]
theorem xOneQuotientCuspsι_comp_xOneQuotientToProjectiveJLine :
    xOneQuotientCuspsι hN h4 H ≫ xOneQuotientToProjectiveJLine hN h4 H =
      xOneQuotientCuspsToBase hN h4 H ≫ projectiveLine.infinitySection R :=
  (isPullback_xOneQuotientCuspsι hN h4 H).w

/-- The inclusion `Cusps_H ⟶ X_H` is a morphism over `Spec R`. -/
@[reassoc (attr := simp)]
theorem xOneQuotientCuspsι_comp_xOneQuotientToBase :
    xOneQuotientCuspsι hN h4 H ≫ xOneQuotientToBase hN h4 H = xOneQuotientCuspsToBase hN h4 H := by
  rw [← xOneQuotientToProjectiveJLine_over,
    xOneQuotientCuspsι_comp_xOneQuotientToProjectiveJLine_assoc,
    projectiveLine.infinitySection_over, Category.comp_id]

/-- The cusp scheme is a closed subscheme of `X_H`. -/
instance isClosedImmersion_xOneQuotientCuspsι : IsClosedImmersion (xOneQuotientCuspsι hN h4 H) :=
  inferInstanceAs (IsClosedImmersion (pullback.fst _ _))

/-- **The cusp scheme is the complement of `Y_H` in `X_H`**, as a set. -/
theorem range_xOneQuotientCuspsι :
    Set.range (xOneQuotientCuspsι hN h4 H) = (Set.range (yOneQuotientToXOneQuotient hN h4 H))ᶜ := by
  rw [compl_range_yOneQuotientToXOneQuotient]
  exact Scheme.Pullback.range_fst_of_isPullback (isPullback_xOneQuotientCuspsι hN h4 H)

/-- The ideal sheaf of the cusp scheme is the inverse image of the ideal sheaf of the point at
infinity of `ℙ¹_j`. -/
theorem ker_xOneQuotientCuspsι : (xOneQuotientCuspsι hN h4 H).ker =
    (projectiveLine.infinitySection R).ker.comap (xOneQuotientToProjectiveJLine hN h4 H) :=
  Scheme.IdealSheafData.ker_eq_comap_of_isPullback _ (isPullback_xOneQuotientCuspsι hN h4 H)

/-- The cusp scheme is integral over `R`, for every ring `R` in which `N` is invertible. -/
instance isIntegralHom_xOneQuotientCuspsToBase : IsIntegralHom (xOneQuotientCuspsToBase hN h4 H) :=
  inferInstanceAs (IsIntegralHom (pullback.snd _ _))

/-- The cusp scheme is finite over `R`, if `R` is reduced and `R[X]` is a Nagata ring. -/
instance isFinite_xOneQuotientCuspsToBase [_root_.IsReduced R] [Ring.IsNagata R[X]] :
    IsFinite (xOneQuotientCuspsToBase hN h4 H) :=
  inferInstanceAs (IsFinite (pullback.snd _ _))

/-! ### The cusp scheme over a regular ring of dimension at most one -/

section Regular

variable [IsRegularRing R] [Ring.KrullDimLE 1 R] [Ring.IsNagata R[X]]

/-- The cusp scheme is flat over `R`. -/
instance flat_xOneQuotientCuspsToBase : Flat (xOneQuotientCuspsToBase hN h4 H) :=
  inferInstanceAs (Flat (pullback.snd _ _))

/-- The cusp scheme is locally of finite presentation over `R`. Together with
`isFinite_xOneQuotientCuspsToBase` and `flat_xOneQuotientCuspsToBase` this says that **the cusp
scheme is finite locally free over `R`**. -/
instance locallyOfFinitePresentation_xOneQuotientCuspsToBase :
    LocallyOfFinitePresentation (xOneQuotientCuspsToBase hN h4 H) :=
  LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr inferInstance

/-- **The cusp scheme `Cusps_H` is a relative effective Cartier divisor in `X_H`** over `R`: it is
the inverse image of the point at infinity under the flat morphism `X_H ⟶ ℙ¹_j`. -/
theorem isRelativeEffectiveCartier_ker_xOneQuotientCuspsι :
    (xOneQuotientCuspsι hN h4 H).ker.IsRelativeEffectiveCartier (xOneQuotientToBase hN h4 H) := by
  rw [ker_xOneQuotientCuspsι, ← xOneQuotientToProjectiveJLine_over]
  exact (projectiveLine.isRelativeEffectiveCartier_ker_infinitySection R).comap_of_flat _

/-- **The rank of the cusp scheme is the degree of the `j`-map**: the rank of `Cusps_H` over `R` at
the image `s` in `Spec R` of a point `x` of the affine `j`-line is the rank at `x` of the finite
locally free morphism `Y_H ⟶ 𝔸¹_j`. -/
theorem finrank_xOneQuotientCuspsToBase (x : Spec (.of R[X])) :
    (xOneQuotientCuspsToBase hN h4 H).finrank
        (Spec.map (CommRingCat.ofHom (C : R →+* R[X])) x) =
      (yOneQuotientToJLine hN h4 H).finrank x := by
  have : LocallyOfFinitePresentation (xOneQuotientToProjectiveJLine hN h4 H) :=
    LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr inferInstance
  -- `x` and the point at infinity lie in the same fibre of the projective line, which is connected
  let p := projectiveLine R ↘ Spec (.of R)
  let y := projectiveLine.polynomialChartι R 0 x
  have hy : p y = Spec.map (CommRingCat.ofHom (C : R →+* R[X])) x := by
    rw [← Scheme.Hom.comp_apply, projectiveLine.polynomialChartι_over, algebraMap_eq]
  have hp : p (projectiveLine.infinitySection R (p y)) = p y := by
    rw [← Scheme.Hom.comp_apply, projectiveLine.infinitySection_over]
    simp
  rw [← hy, Scheme.Hom.finrank_of_isPullback _ _ _ _ (isPullback_xOneQuotientCuspsι hN h4 H),
    Scheme.Hom.finrank_eq_of_apply_eq _ p hp,
    Scheme.Hom.finrank_of_isPullback _ _ _ _ (isPullback_yOneQuotientToXOneQuotient hN h4 H)]

/-- The rank of the cusp scheme at a point of `Spec R` is the rank of the `j`-map at some point of
the affine `j`-line, for instance at `j = 0` over the given point. -/
private theorem exists_finrank_xOneQuotientCuspsToBase_eq (s : Spec (.of R)) :
    ∃ x : Spec (.of R[X]),
      (xOneQuotientCuspsToBase hN h4 H).finrank s = (yOneQuotientToJLine hN h4 H).finrank x := by
  let x : Spec (.of R[X]) := Spec.map (CommRingCat.ofHom (evalRingHom 0)) s
  have hx : Spec.map (CommRingCat.ofHom (C : R →+* R[X])) x = s := by
    have h : (evalRingHom 0).comp C = RingHom.id R := RingHom.ext fun _ ↦ eval_C
    rw [← Scheme.Hom.comp_apply, ← Spec.map_comp, ← CommRingCat.ofHom_comp, h]
    simp
  exact ⟨x, by rw [← finrank_xOneQuotientCuspsToBase, hx]⟩

/-- **The cusp scheme has constant rank, the degree of the `j`-map**: its rank at every point of
`Spec R` is the rank of `Y_H ⟶ 𝔸¹_j` at every point of the affine `j`-line. -/
theorem finrank_xOneQuotientCuspsToBase_eq (s : Spec (.of R)) (x : Spec (.of R[X])) :
    (xOneQuotientCuspsToBase hN h4 H).finrank s = (yOneQuotientToJLine hN h4 H).finrank x := by
  obtain ⟨y, hy⟩ := exists_finrank_xOneQuotientCuspsToBase_eq hN h4 H s
  rw [hy, finrank_yOneQuotientToJLine_eq hN h4 H y x]

/-- **The rank of the cusp scheme `Cusps_H`** over `R`, times the order of the subgroup generated by
`H` and `-1`, is `J₂(N) = N² ∏_{p ∣ N} (1 - p⁻²)`. -/
theorem finrank_xOneQuotientCuspsToBase_mul_natCard (s : Spec (.of R)) :
    ((xOneQuotientCuspsToBase hN h4 H).finrank s *
      Nat.card (H ⊔ Subgroup.zpowers (-1) : Subgroup (ZMod N)ˣ) : ℤ) =
        ArithmeticFunction.jordanTotient 2 N := by
  obtain ⟨x, hx⟩ := exists_finrank_xOneQuotientCuspsToBase_eq hN h4 _ s
  rw [hx, finrank_yOneQuotientToJLine_mul_natCard]

/-- **The rank of the cusp scheme `Cusps_H` for a subgroup `H` of `(ℤ/Nℤ)ˣ/{±1}`**: twice the order
of `H` times the rank is `J₂(N)`. -/
theorem finrank_xOneQuotientCuspsToBase_comap_mul_natCard
    (H : Subgroup ((ZMod N)ˣ ⧸ Subgroup.zpowers (-1 : (ZMod N)ˣ))) (s : Spec (.of R)) :
    ((xOneQuotientCuspsToBase hN h4 (H.comap (QuotientGroup.mk' _))).finrank s *
      (2 * Nat.card H) : ℤ) = ArithmeticFunction.jordanTotient 2 N := by
  obtain ⟨x, hx⟩ := exists_finrank_xOneQuotientCuspsToBase_eq hN h4 _ s
  rw [hx, finrank_yOneQuotientToJLine_comap_mul_natCard]

/-- **The rank of the cusp scheme `Cusps_H` for a prime `N`** and a subgroup `H` of
`(ℤ/Nℤ)ˣ/{±1}` is `(N² - 1)/(2 · #H)`. -/
theorem finrank_xOneQuotientCuspsToBase_comap_of_prime (hp : N.Prime)
    (H : Subgroup ((ZMod N)ˣ ⧸ Subgroup.zpowers (-1 : (ZMod N)ˣ))) (s : Spec (.of R)) :
    (xOneQuotientCuspsToBase hN h4 (H.comap (QuotientGroup.mk' _))).finrank s =
      (N ^ 2 - 1) / (2 * Nat.card H) := by
  obtain ⟨x, hx⟩ := exists_finrank_xOneQuotientCuspsToBase_eq hN h4 _ s
  rw [hx, finrank_yOneQuotientToJLine_comap_of_prime hN h4 hp]

/-- **The rank of the cusp scheme of `X₀(N) = X₁(N)/(ℤ/Nℤ)ˣ`** is `ψ(N) = N ∏_{p ∣ N} (1 + p⁻¹)`.
For a prime `N` this is `N + 1`, by `ArithmeticFunction.dedekindPsi_apply_prime`. -/
theorem finrank_xOneQuotientCuspsToBase_top (s : Spec (.of R)) :
    ((xOneQuotientCuspsToBase hN h4 ⊤).finrank s : ℤ) = ArithmeticFunction.dedekindPsi N := by
  obtain ⟨x, hx⟩ := exists_finrank_xOneQuotientCuspsToBase_eq hN h4 _ s
  rw [hx, finrank_yOneQuotientToJLine_top]

end Regular

end Curve

/-! ### Change of the subgroup -/

section Map

variable {H K L : Subgroup (ZMod N)ˣ}

/-- For `H ≤ K`, the morphism `Cusps_H ⟶ Cusps_K` of cusp schemes induced by `X_H ⟶ X_K`. -/
noncomputable def xOneQuotientCuspsMap (h : H ≤ K) :
    xOneQuotientCusps hN h4 H ⟶ xOneQuotientCusps hN h4 K :=
  (isPullback_xOneQuotientCuspsι hN h4 K).lift
    (xOneQuotientCuspsι hN h4 H ≫ xOneQuotientMap hN h4 h) (xOneQuotientCuspsToBase hN h4 H)
    (by simp)

/-- The morphism `Cusps_H ⟶ Cusps_K` is the restriction of `X_H ⟶ X_K`. -/
@[reassoc (attr := simp)]
theorem xOneQuotientCuspsMap_comp_xOneQuotientCuspsι (h : H ≤ K) :
    xOneQuotientCuspsMap hN h4 h ≫ xOneQuotientCuspsι hN h4 K =
      xOneQuotientCuspsι hN h4 H ≫ xOneQuotientMap hN h4 h :=
  IsPullback.lift_fst _ _ _ _

/-- The morphism `Cusps_H ⟶ Cusps_K` is a morphism over `Spec R`. -/
@[reassoc (attr := simp)]
theorem xOneQuotientCuspsMap_comp_xOneQuotientCuspsToBase (h : H ≤ K) :
    xOneQuotientCuspsMap hN h4 h ≫ xOneQuotientCuspsToBase hN h4 K =
      xOneQuotientCuspsToBase hN h4 H :=
  IsPullback.lift_snd _ _ _ _

/-- **The cusp scheme of `X_H` is the inverse image of the cusp scheme of `X_K`**, for `H ≤ K`. -/
theorem isPullback_xOneQuotientCuspsMap (h : H ≤ K) :
    IsPullback (xOneQuotientCuspsι hN h4 H) (xOneQuotientCuspsMap hN h4 h)
      (xOneQuotientMap hN h4 h) (xOneQuotientCuspsι hN h4 K) := by
  refine .of_bot ?_ (xOneQuotientCuspsMap_comp_xOneQuotientCuspsι hN h4 h).symm
    (isPullback_xOneQuotientCuspsι hN h4 K)
  simpa using isPullback_xOneQuotientCuspsι hN h4 H

/-- The morphism `Cusps_H ⟶ Cusps_K` is integral. -/
instance isIntegralHom_xOneQuotientCuspsMap (h : H ≤ K) :
    IsIntegralHom (xOneQuotientCuspsMap hN h4 h) :=
  MorphismProperty.of_isPullback (isPullback_xOneQuotientCuspsMap hN h4 h) inferInstance

@[simp]
theorem xOneQuotientCuspsMap_refl : xOneQuotientCuspsMap hN h4 (le_refl H) = 𝟙 _ := by
  simp [← cancel_mono (xOneQuotientCuspsι hN h4 H)]

/-- The morphisms between the cusp schemes are transitive. -/
@[reassoc (attr := simp)]
theorem xOneQuotientCuspsMap_comp_xOneQuotientCuspsMap (h : H ≤ K) (h' : K ≤ L) :
    xOneQuotientCuspsMap hN h4 h ≫ xOneQuotientCuspsMap hN h4 h' =
      xOneQuotientCuspsMap hN h4 (h.trans h') := by
  simp [← cancel_mono (xOneQuotientCuspsι hN h4 L)]

/-- The morphism `Cusps_H ⟶ Cusps_K` is finite, if `R` is reduced and `R[X]` is a Nagata ring. -/
instance isFinite_xOneQuotientCuspsMap [_root_.IsReduced R] [Ring.IsNagata R[X]] (h : H ≤ K) :
    IsFinite (xOneQuotientCuspsMap hN h4 h) :=
  MorphismProperty.of_isPullback (isPullback_xOneQuotientCuspsMap hN h4 h) inferInstance

end Map

/-! ### The cusp schemes over `ℤ[1/N]` -/

section Away

variable (H : Subgroup (ZMod N)ˣ)

/-- **The cusp scheme `Cusps_H` over `ℤ[1/N]` is finite.** -/
theorem isFinite_xOneQuotientCuspsToBase_away :
    IsFinite (xOneQuotientCuspsToBase
      (Scheme.natCast_residueField_Spec_localizationAway_ne_zero (R := ℤ) (n := N)) h4 H) :=
  inferInstance

/-- **The cusp scheme `Cusps_H` over `ℤ[1/N]` is flat.** -/
theorem flat_xOneQuotientCuspsToBase_away :
    Flat (xOneQuotientCuspsToBase
      (Scheme.natCast_residueField_Spec_localizationAway_ne_zero (R := ℤ) (n := N)) h4 H) :=
  inferInstance

/-- **The cusp scheme `Cusps_H` over `ℤ[1/N]` is locally of finite presentation**, and so finite
locally free by `isFinite_xOneQuotientCuspsToBase_away` and `flat_xOneQuotientCuspsToBase_away`. -/
theorem locallyOfFinitePresentation_xOneQuotientCuspsToBase_away :
    LocallyOfFinitePresentation (xOneQuotientCuspsToBase
      (Scheme.natCast_residueField_Spec_localizationAway_ne_zero (R := ℤ) (n := N)) h4 H) :=
  inferInstance

/-- **The cusp scheme `Cusps_H` over `ℤ[1/N]` has constant rank, the degree of the `j`-map** of
`Y_H`. -/
theorem finrank_xOneQuotientCuspsToBase_away (s : Spec (.of (Localization.Away (N : ℤ))))
    (x : Spec (.of (Localization.Away (N : ℤ))[X])) :
    (xOneQuotientCuspsToBase
        (Scheme.natCast_residueField_Spec_localizationAway_ne_zero (R := ℤ) (n := N)) h4
          H).finrank s =
      (yOneQuotientToJLine
        (Scheme.natCast_residueField_Spec_localizationAway_ne_zero (R := ℤ) (n := N)) h4
          H).finrank x :=
  finrank_xOneQuotientCuspsToBase_eq _ h4 H s x

/-- **The cusp scheme `Cusps_H` over `ℤ[1/N]` is a relative effective Cartier divisor** in the
curve `X_H`. -/
theorem isRelativeEffectiveCartier_ker_xOneQuotientCuspsι_away :
    (xOneQuotientCuspsι
      (Scheme.natCast_residueField_Spec_localizationAway_ne_zero (R := ℤ) (n := N)) h4
        H).ker.IsRelativeEffectiveCartier (xOneQuotientToBase
      (Scheme.natCast_residueField_Spec_localizationAway_ne_zero (R := ℤ) (n := N)) h4 H) :=
  isRelativeEffectiveCartier_ker_xOneQuotientCuspsι _ h4 H

end Away

end TauCeti.AlgebraicGeometry
