/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Chow.SurfaceIntersection.Restriction
public import TauCeti.AlgebraicGeometry.CartierDivisor.Excision
public import TauCeti.AlgebraicGeometry.IdealSheaf.Over
public import TauCeti.AlgebraicGeometry.Morphisms.Flat.Rank
import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveSpace.Finite
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Dimension
import TauCeti.AlgebraicGeometry.Morphisms.RelativeDimension

/-!
# Local lengths of proper intersections on surfaces

Let `X` be a projective scheme over a field `k`, and let `C = V(I)` and `D = V(J)` be effective
Cartier divisors on `X` meeting properly: the restriction of `I` to `D` is again an effective
Cartier divisor, that is, a local equation of `C` is a nonzerodivisor on `D`. Suppose `D` has
dimension at most one, as it does when `X` is a surface
(`IsEffectiveCartier.topologicalKrullDim_subscheme_le`). For instance two distinct prime divisors
on a locally factorial surface meet properly. Then the surface intersection number `C · D` of
`𝒪_X(C)` and `𝒪_X(D)`, defined by Euler characteristics, is computed locally:

* `C · D` is the rank over `k` of the scheme-theoretic intersection `C ∩ D = V(I + J)`, which is
  finite over `k`
  (`Chow.classIntersectionNumber_inv_mk_toInvertibleSheaf_eq_finrank_comap_subschemeι`);
* hence `C · D = Σ_P [κ(P) : k] · length 𝒪_{X,P} ⧸ (I_P + J_P)`, the sum of the local
  intersection lengths weighted by residue degrees
  (`Chow.classIntersectionNumber_inv_mk_toInvertibleSheaf_eq_finsum_residueDegree_mul_length`);
* where `C` and `D` meet transversally, that is `I_P + J_P` is the maximal ideal at each common
  point `P`, `C · D = Σ_{P ∈ C ∩ D} [κ(P) : k]`
  (`classIntersectionNumber_inv_mk_toInvertibleSheaf_eq_finsum_of_stalkIdeal_sup_eq_maximalIdeal`);
* in particular `C · D > 0` exactly when `C` and `D` meet
  (`Chow.classIntersectionNumber_inv_mk_toInvertibleSheaf_pos_iff_support_inter_nonempty`).

Neither divisor need be reduced or irreducible, and `k` is arbitrary: the residue degrees
`[κ(P) : k]` account for non-rational intersection points. On a locally factorial surface the
formulas apply to the classes of two distinct prime divisors.

The surface pairing is computed by the degree on `D`. The rank, local-length and positivity
formulas then follow from the corresponding formulas for a line bundle intersecting a proper curve.

## References

* R. Hartshorne, *Algebraic Geometry*, GTM 52, Springer, 1977, Proposition V.1.4 and
  Theorem V.1.1.
* [The Stacks Project, Tag 0B05](https://stacks.math.columbia.edu/tag/0B05):
  the local multiplicity formula for a Cartier divisor and a curve.
* Adapted from QPainleve (Apache-2.0),
  [`Chow/ProperIntersection.lean`](https://github.com/q-painleve-lean/QPainleve/blob/fbf24d0498f093cb364f38006b99a5182db89c71/QPainleve/AlgebraicGeometry/Chow/ProperIntersection.lean).
-/

public section

open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.Scheme.IdealSheafData

universe u

namespace TauCeti.AlgebraicGeometry.Chow

variable (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))] [X.IsProjectiveOver k]
  {I J : X.IdealSheafData}

/-- For properly meeting effective Cartier divisors, the surface pairing agrees with the
intersection number of `𝒪_X(C)` with the curve `D`. -/
private theorem classIntersectionNumber_eq_intersectionNumber
    (hI : I.IsEffectiveCartier) (hJ : J.IsEffectiveCartier)
    (hIJ : (I.comap J.subschemeι).IsEffectiveCartier)
    [J.subscheme.IsProjectiveOver k] [RelativeDimensionLE 1 (J.subscheme ↘ Spec (.of k))] :
    classIntersectionNumber k X (LineBundleClass.mk hI.toInvertibleSheaf)⁻¹
        (LineBundleClass.mk hJ.toInvertibleSheaf)⁻¹ =
      LineBundleClass.intersectionNumber k J.subschemeι
        (LineBundleClass.mk hI.toInvertibleSheaf)⁻¹ := by
  have hJdim := (relativeDimensionLE_iff_of_field (J.subscheme ↘ Spec (.of k))).mp
    (inferInstance : RelativeDimensionLE 1 (J.subscheme ↘ Spec (.of k)))
  have h := (classIntersectionNumber_comm _ _).trans
    (classIntersectionNumber_inv_mk_toInvertibleSheaf_inv k J hJ hJdim
      (LineBundleClass.mk hI.toInvertibleSheaf))
  rw [h, LineBundleClass.intersectionNumber_mk_toInvertibleSheaf k _ hI hIJ default,
    LineBundleClass.intersectionNumber_inv_mk_toInvertibleSheaf k _ hI hIJ default, neg_neg]

/-- **Proper intersections as the rank of the intersection scheme.** Let `C = V(I)` and
`D = V(J)` be effective Cartier divisors on a projective scheme over a field, with `D` of
dimension at most one (as on a surface), meeting properly in the sense that `I` restricts to an
effective Cartier divisor on `D`. Then the intersection number `C · D` of `𝒪_X(C)` and
`𝒪_X(D)`, the inverses of the classes of the ideals, is the rank over `k` of the intersection
scheme `V(I + J)`, which is finite over `k`; `s` is the unique point of `Spec k`. -/
theorem classIntersectionNumber_inv_mk_toInvertibleSheaf_eq_finrank_comap_subschemeι
    (hI : I.IsEffectiveCartier) (hJ : J.IsEffectiveCartier)
    (hJdim : topologicalKrullDim J.subscheme ≤ (1 : ℕ))
    (hIJ : (I.comap J.subschemeι).IsEffectiveCartier) (s : Spec (.of k)) :
    classIntersectionNumber k X (LineBundleClass.mk hI.toInvertibleSheaf)⁻¹
        (LineBundleClass.mk hJ.toInvertibleSheaf)⁻¹ =
      ((I.comap J.subschemeι).subscheme ↘ Spec (.of k)).finrank s := by
  have : J.subscheme.IsProjectiveOver k :=
    Scheme.IsProjectiveOver.of_isClosedImmersion k J.subschemeι
  have : RelativeDimensionLE 1 (J.subscheme ↘ Spec (.of k)) :=
    (relativeDimensionLE_iff_of_field _).mpr hJdim
  rw [classIntersectionNumber_eq_intersectionNumber k hI hJ hIJ, over_eq_subschemeι_comp]
  exact LineBundleClass.intersectionNumber_inv_mk_toInvertibleSheaf k _ hI hIJ s

/-- **The local-length formula for proper intersections.** For properly meeting effective
Cartier divisors `C = V(I)` and `D = V(J)` on a projective scheme over a field `k`, with `D` of
dimension at most one (as on a surface),
`C · D = Σ_P [κ(P) : k] · length 𝒪_{X,P} ⧸ (I_P + J_P)`. Only the finitely many points of
`C ∩ D` contribute. -/
theorem classIntersectionNumber_inv_mk_toInvertibleSheaf_eq_finsum_residueDegree_mul_length
    (hI : I.IsEffectiveCartier) (hJ : J.IsEffectiveCartier)
    (hJdim : topologicalKrullDim J.subscheme ≤ (1 : ℕ))
    (hIJ : (I.comap J.subschemeι).IsEffectiveCartier) :
    classIntersectionNumber k X (LineBundleClass.mk hI.toInvertibleSheaf)⁻¹
        (LineBundleClass.mk hJ.toInvertibleSheaf)⁻¹ =
      ∑ᶠ x : X, ((X ↘ Spec (.of k)).residueDegree x : ℤ) *
        (Module.length (X.presheaf.stalk x)
          (X.presheaf.stalk x ⧸ (I.stalkIdeal x ⊔ J.stalkIdeal x))).toNat := by
  have : J.subscheme.IsProjectiveOver k :=
    Scheme.IsProjectiveOver.of_isClosedImmersion k J.subschemeι
  have : RelativeDimensionLE 1 (J.subscheme ↘ Spec (.of k)) :=
    (relativeDimensionLE_iff_of_field _).mpr hJdim
  have hf (y : J.subscheme) : (J.subscheme ↘ Spec (.of k)).residueDegree y =
      (X ↘ Spec (.of k)).residueDegree (J.subschemeι y) := by
    rw [over_eq_subschemeι_comp, Scheme.Hom.residueDegree_comp,
      Scheme.Hom.residueDegree_eq_one_of_surjectiveOnStalks J.subschemeι y, mul_one]
  rw [classIntersectionNumber_eq_intersectionNumber k hI hJ hIJ,
    LineBundleClass.intersectionNumber_inv_mk_toInvertibleSheaf_eq_finsum_of_residueDegree_eq
      k J.subschemeι (X ↘ Spec (.of k)) hf hI hIJ, J.ker_subschemeι]

/-- **Transversal intersections.** If properly meeting effective Cartier divisors `C = V(I)` and
`D = V(J)` on a projective scheme over `k`, with `D` of dimension at most one, meet
transversally, so that `I_P + J_P` is the
maximal ideal of `𝒪_{X,P}` at every common point `P`, then `C · D = Σ_{P ∈ C ∩ D} [κ(P) : k]`. -/
theorem classIntersectionNumber_inv_mk_toInvertibleSheaf_eq_finsum_of_stalkIdeal_sup_eq_maximalIdeal
    (hI : I.IsEffectiveCartier) (hJ : J.IsEffectiveCartier)
    (hJdim : topologicalKrullDim J.subscheme ≤ (1 : ℕ))
    (hIJ : (I.comap J.subschemeι).IsEffectiveCartier)
    (h : ∀ x ∈ (I ⊔ J).support,
      I.stalkIdeal x ⊔ J.stalkIdeal x = IsLocalRing.maximalIdeal (X.presheaf.stalk x)) :
    classIntersectionNumber k X (LineBundleClass.mk hI.toInvertibleSheaf)⁻¹
        (LineBundleClass.mk hJ.toInvertibleSheaf)⁻¹ =
      ∑ᶠ x ∈ ((I ⊔ J).support : Set X), ((X ↘ Spec (.of k)).residueDegree x : ℤ) := by
  rw [classIntersectionNumber_inv_mk_toInvertibleSheaf_eq_finsum_residueDegree_mul_length
    k hI hJ hJdim hIJ]
  refine finsum_congr fun x ↦ ?_
  classical
  by_cases hx : x ∈ (I ⊔ J).support
  · have hx' : x ∈ ((I ⊔ J).support : Set X) := hx
    rw [finsum_eq_if, h x hx, Ideal.length_quotient_eq_one]
    simp only [hx', ↓reduceIte, ENat.toNat_one, Nat.cast_one, mul_one]
  · have htop : I.stalkIdeal x ⊔ J.stalkIdeal x = ⊤ := by
      rw [← stalkIdeal_sup]
      by_contra hne
      exact hx (((I ⊔ J).mem_support_iff_stalkIdeal_ne_top x).mpr hne)
    have hx' : x ∉ ((I ⊔ J).support : Set X) := hx
    rw [finsum_eq_if, htop]
    simp only [hx', ↓reduceIte]
    simp

/-- Properly meeting effective Cartier divisors on a projective scheme over a field, one of
dimension at most one, have positive intersection number exactly when they meet. -/
theorem classIntersectionNumber_inv_mk_toInvertibleSheaf_pos_iff_support_inter_nonempty
    (hI : I.IsEffectiveCartier) (hJ : J.IsEffectiveCartier)
    (hJdim : topologicalKrullDim J.subscheme ≤ (1 : ℕ))
    (hIJ : (I.comap J.subschemeι).IsEffectiveCartier) :
    0 < classIntersectionNumber k X (LineBundleClass.mk hI.toInvertibleSheaf)⁻¹
      (LineBundleClass.mk hJ.toInvertibleSheaf)⁻¹ ↔
        ((I.support : Set X) ∩ (J.support : Set X)).Nonempty := by
  have : J.subscheme.IsProjectiveOver k :=
    Scheme.IsProjectiveOver.of_isClosedImmersion k J.subschemeι
  have : RelativeDimensionLE 1 (J.subscheme ↘ Spec (.of k)) :=
    (relativeDimensionLE_iff_of_field _).mpr hJdim
  rw [classIntersectionNumber_eq_intersectionNumber k hI hJ hIJ,
    LineBundleClass.intersectionNumber_inv_mk_toInvertibleSheaf_pos_iff k _ hI hIJ]
  exact Set.nonempty_preimage_iff.trans (by rw [J.range_subschemeι])

section PrimeDivisor

variable [IsLocallyNoetherian X] [∀ x : X, IsDomain (X.presheaf.stalk x)]
  [∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)]

/-- On a locally factorial projective surface over a field, the intersection number of two
distinct prime divisors `C` and `D` is
`Σ_P [κ(P) : k] · length 𝒪_{X,P} ⧸ (I_{C,P} + I_{D,P})`, with `I_C` and `I_D` their reduced
ideals. -/
theorem classIntersectionNumber_primeDivisorClass_eq_finsum_residueDegree_mul_length
    (hX : topologicalKrullDim X ≤ 2) {p q : CodimensionOnePoint X} (hpq : p ≠ q) :
    classIntersectionNumber k X (LineBundleClass.primeDivisorClass p)
        (LineBundleClass.primeDivisorClass q) =
      ∑ᶠ x : X, ((X ↘ Spec (.of k)).residueDegree x : ℤ) *
        (Module.length (X.presheaf.stalk x) (X.presheaf.stalk x ⧸
          ((vanishingIdeal ⟨closure {(p : X)}, isClosed_closure⟩).stalkIdeal x ⊔
            (vanishingIdeal ⟨closure {(q : X)}, isClosed_closure⟩).stalkIdeal x))).toNat := by
  have hp := isEffectiveCartier_vanishingIdeal_closure_singleton p.property
  have hq := isEffectiveCartier_vanishingIdeal_closure_singleton q.property
  rw [LineBundleClass.primeDivisorClass_def, LineBundleClass.primeDivisorClass_def]
  exact classIntersectionNumber_inv_mk_toInvertibleSheaf_eq_finsum_residueDegree_mul_length k hp hq
    (hq.topologicalKrullDim_subscheme_le (d := 1) (by simpa using hX))
    (IsEffectiveCartier.comap_subschemeι_vanishingIdeal_closure_singleton_of_ne hp hpq.symm)

/-- Two distinct prime divisors on a locally factorial projective surface over a field have
positive intersection number exactly when their closures meet. -/
theorem classIntersectionNumber_primeDivisorClass_pos_iff
    (hX : topologicalKrullDim X ≤ 2) {p q : CodimensionOnePoint X} (hpq : p ≠ q) :
    0 < classIntersectionNumber k X (LineBundleClass.primeDivisorClass p)
        (LineBundleClass.primeDivisorClass q) ↔
      (closure {(p : X)} ∩ closure {(q : X)}).Nonempty := by
  have hp := isEffectiveCartier_vanishingIdeal_closure_singleton p.property
  have hq := isEffectiveCartier_vanishingIdeal_closure_singleton q.property
  rw [LineBundleClass.primeDivisorClass_def, LineBundleClass.primeDivisorClass_def]
  simpa only [coe_support_vanishingIdeal, TopologicalSpace.Closeds.coe_mk] using
    classIntersectionNumber_inv_mk_toInvertibleSheaf_pos_iff_support_inter_nonempty k hp hq
      (hq.topologicalKrullDim_subscheme_le (d := 1) (by simpa using hX))
      (IsEffectiveCartier.comap_subschemeι_vanishingIdeal_closure_singleton_of_ne hp hpq.symm)

end PrimeDivisor

end TauCeti.AlgebraicGeometry.Chow
