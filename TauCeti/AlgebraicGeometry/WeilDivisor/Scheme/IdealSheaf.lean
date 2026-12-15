/-
Copyright (c) 2026 The Tau Ceti contributors and the QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.CartierDivisor.Factorial
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Dimension
import TauCeti.AlgebraicGeometry.IdealSheaf.Stalk
import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.Order

/-!
# Ideal sheaves of effective Weil divisors

At a codimension-one point `x` of an integral Noetherian scheme, the Weil divisor of an effective
Cartier ideal sheaf `I` has coefficient zero exactly when `x` lies outside the support of `I`
(`AlgebraicGeometry.Scheme.IdealSheafData.IsEffectiveCartier.coeff_toWeilDivisor_eq_zero_iff`).

On a Noetherian integral scheme whose local rings are unique factorization domains, Weil and
Cartier divisors agree (`SchemeWeilDivisor.equivCartierDivisorOfUniqueFactorizationMonoid`), so an
effective Weil divisor `D` has an ideal sheaf `D.idealSheaf hD`: the ideal sheaf of the effective
Cartier divisor it corresponds to. It is an effective Cartier ideal sheaf, it turns sums of
divisors into products of ideals, and its support contains the generic point of a prime divisor
exactly when that prime divisor has nonzero coefficient in `D`. Its support is the union of the
closures of the prime divisors of `D` (`SchemeWeilDivisor.mem_support_idealSheaf_iff`). These are
the ideals whose sums are the base ideals of systems of effective divisors
(`TauCeti.AlgebraicGeometry.SchemeWeilDivisor.baseIdeal`).

## References

* R. Hartshorne, *Algebraic Geometry*, II.6.11 and II.6.13.

The definitions and proofs adapt `QPainleve/AlgebraicGeometry/WeilDivisor/IdealSheaf` and
`QPainleve/AlgebraicGeometry/CartierDivisor/Support` from
[QPainleve](https://github.com/q-painleve-lean/QPainleve) (Apache-2.0).
-/

public section

open AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.IdealSheafData.IsEffectiveCartier

open TauCeti.AlgebraicGeometry

variable {X : Scheme.{u}} [IsIntegral X] [IsNoetherian X] {I : X.IdealSheafData}

/-- At a codimension-one point, the Weil coefficient of an effective Cartier ideal sheaf vanishes
exactly when the point lies outside its support. -/
theorem coeff_toWeilDivisor_eq_zero_iff (hI : I.IsEffectiveCartier) (x : CodimensionOnePoint X) :
    WeilDivisor.coeff hI.toCartierDivisor.toWeilDivisor x = 0 ↔ (x : X) ∉ I.support := by
  obtain ⟨U, hxU, a, ha, hUa⟩ := (isEffectiveCartier_iff I).mp hI (x : X)
  have : Nonempty U.val := ⟨⟨x, hxU⟩⟩
  have ha0 : a ≠ 0 := ha.isLeftRegular.ne_zero
  rw [hI.toCartierDivisor.coeff_toWeilDivisor_eq_ord x hxU _
      (hI.toCartierDivisor_restrict U ha0 hUa).symm,
    Units.val_mk0, ← X.algebraMap_germ_eq_germToFunctionField hxU a]
  have hb : (X.presheaf.germ U.val x hxU).hom a ≠ 0 :=
    (map_ne_zero_iff _ (germ_injective_of_isIntegral X x hxU)).mpr ha0
  rw [Scheme.ord_algebraMap_stalk_eq_zero_iff x.property specializes_rfl hb,
    I.mem_support_iff_stalkIdeal_ne_top, not_not, I.stalkIdeal_eq_map U x hxU, hUa,
    Ideal.map_span, Set.image_singleton, Ideal.span_singleton_eq_top]
  simp [TopCat.Presheaf.stalkSpecializes_refl, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]

end AlgebraicGeometry.Scheme.IdealSheafData.IsEffectiveCartier

namespace TauCeti.AlgebraicGeometry.SchemeWeilDivisor

noncomputable section

variable {X : Scheme.{u}} [IsIntegral X] [IsNoetherian X]
  [∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)]

/-- The **ideal sheaf of an effective Weil divisor** on a Noetherian integral scheme with factorial
local rings: the ideal sheaf of the effective Cartier divisor corresponding to it. -/
def idealSheaf (D : SchemeWeilDivisor X) (hD : 0 ≤ D) : X.IdealSheafData :=
  ((isEffective_equivCartierDivisorOfUniqueFactorizationMonoid_iff D).mpr hD).idealSheaf

/-- The ideal sheaf of an effective Weil divisor is an effective Cartier ideal sheaf. -/
theorem isEffectiveCartier_idealSheaf (D : SchemeWeilDivisor X) (hD : 0 ≤ D) :
    (D.idealSheaf hD).IsEffectiveCartier :=
  ((isEffective_equivCartierDivisorOfUniqueFactorizationMonoid_iff D).mpr
    hD).isEffectiveCartier_idealSheaf

/-- The Cartier divisor of the ideal sheaf of an effective Weil divisor is the Cartier divisor
corresponding to it. -/
@[simp]
theorem toCartierDivisor_idealSheaf (D : SchemeWeilDivisor X) (hD : 0 ≤ D) :
    (D.isEffectiveCartier_idealSheaf hD).toCartierDivisor =
      equivCartierDivisorOfUniqueFactorizationMonoid D :=
  Scheme.CartierDivisor.IsEffective.toCartierDivisor_idealSheaf _

/-- The Weil divisor of the ideal sheaf of an effective Weil divisor is the divisor itself. -/
theorem toWeilDivisor_toCartierDivisor_idealSheaf (D : SchemeWeilDivisor X) (hD : 0 ≤ D) :
    (D.isEffectiveCartier_idealSheaf hD).toCartierDivisor.toWeilDivisor = D := by
  rw [toCartierDivisor_idealSheaf, toWeilDivisor_equivCartierDivisorOfUniqueFactorizationMonoid]

section Normal

attribute [local instance] IsNormalScheme.of_uniqueFactorizationMonoid_stalk

/-- Taking the ideal sheaf of the Weil divisor of an effective Cartier divisor recovers its ideal
sheaf. -/
@[simp]
theorem idealSheaf_toWeilDivisor {D : Scheme.CartierDivisor X} (hD : D.IsEffective) :
    idealSheaf D.toWeilDivisor
      ((Scheme.CartierDivisor.isEffective_iff_toWeilDivisor_nonneg D).mp hD) = hD.idealSheaf :=
  ((isEffectiveCartier_idealSheaf _ _).toCartierDivisor_eq_iff
    hD.isEffectiveCartier_idealSheaf).mp (by
      rw [toCartierDivisor_idealSheaf,
        equivCartierDivisorOfUniqueFactorizationMonoid_toWeilDivisor,
        Scheme.CartierDivisor.IsEffective.toCartierDivisor_idealSheaf])

end Normal

/-- Two effective Weil divisors have the same ideal sheaf exactly when they are equal. -/
@[simp]
theorem idealSheaf_inj {D E : SchemeWeilDivisor X} (hD : 0 ≤ D) (hE : 0 ≤ E) :
    D.idealSheaf hD = E.idealSheaf hE ↔ D = E := by
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; rfl⟩
  rw [← toWeilDivisor_toCartierDivisor_idealSheaf D hD,
    ← toWeilDivisor_toCartierDivisor_idealSheaf E hE]
  exact congrArg _ (((D.isEffectiveCartier_idealSheaf hD).toCartierDivisor_eq_iff _).mpr h)

/-- The zero Weil divisor has the unit ideal sheaf. -/
@[simp]
theorem idealSheaf_zero : idealSheaf (0 : SchemeWeilDivisor X) le_rfl = ⊤ := by
  apply ((isEffectiveCartier_idealSheaf _ _).toCartierDivisor_eq_iff
    (Scheme.IdealSheafData.isEffectiveCartier_top X)).mp
  rw [toCartierDivisor_idealSheaf, map_zero,
    Scheme.IdealSheafData.IsEffectiveCartier.toCartierDivisor_top]

/-- The ideal sheaf of a sum of effective Weil divisors is the product of their ideal sheaves. -/
@[simp]
theorem idealSheaf_add (D E : SchemeWeilDivisor X) (hD : 0 ≤ D) (hE : 0 ≤ E) :
    (D + E).idealSheaf (add_nonneg hD hE) = D.idealSheaf hD * E.idealSheaf hE := by
  let hI := D.isEffectiveCartier_idealSheaf hD
  let hJ := E.isEffectiveCartier_idealSheaf hE
  apply ((isEffectiveCartier_idealSheaf (D + E) _).toCartierDivisor_eq_iff
    (TauCeti.isEffectiveCartier_mul hI hJ)).mp
  rw [Scheme.IdealSheafData.IsEffectiveCartier.toCartierDivisor_mul hI hJ,
    toCartierDivisor_idealSheaf, toCartierDivisor_idealSheaf, toCartierDivisor_idealSheaf, map_add]

/-- A prime divisor does not occur in an effective Weil divisor exactly when its generic point lies
outside the support of the ideal sheaf. -/
theorem coeff_eq_zero_iff_notMem_support (D : SchemeWeilDivisor X) (hD : 0 ≤ D)
    (x : CodimensionOnePoint X) :
    WeilDivisor.coeff D x = 0 ↔ (x : X) ∉ (D.idealSheaf hD).support := by
  have h := (D.isEffectiveCartier_idealSheaf hD).coeff_toWeilDivisor_eq_zero_iff x
  rwa [toWeilDivisor_toCartierDivisor_idealSheaf] at h

/-- The support of the ideal sheaf of an effective Weil divisor is the union of the closures of
its prime divisors. -/
theorem mem_support_idealSheaf_iff {D : SchemeWeilDivisor X} (hD : 0 ≤ D) {x : X} :
    x ∈ (D.idealSheaf hD).support ↔ ∃ p ∈ D.support, (p : X) ⤳ x := by
  rw [(D.isEffectiveCartier_idealSheaf hD).mem_support_iff_exists_codimensionOnePoint]
  refine exists_congr fun p ↦ and_congr_left fun _ ↦ ?_
  rw [Finsupp.mem_support_iff, ← WeilDivisor.coeff_eq_apply, Ne,
    D.coeff_eq_zero_iff_notMem_support hD p, not_not]

end

end TauCeti.AlgebraicGeometry.SchemeWeilDivisor
