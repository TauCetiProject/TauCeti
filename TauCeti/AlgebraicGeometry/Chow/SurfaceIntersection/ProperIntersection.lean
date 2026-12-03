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
import TauCeti.AlgebraicGeometry.Cohomology.ClosedImmersion.Linear
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Dimension
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Finite
import TauCeti.AlgebraicGeometry.IdealSheaf.Rank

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
  finite over `k` (`Chow.classIntersectionNumber_eq_finrank_intersection`);
* hence `C · D = Σ_P [κ(P) : k] · length 𝒪_{X,P} ⧸ (I_P + J_P)`, the sum of the local
  intersection lengths weighted by residue degrees
  (`Chow.classIntersectionNumber_eq_finsum_residueDegree_mul_length`);
* where `C` and `D` meet transversally, that is `I_P + J_P` is the maximal ideal at each common
  point `P`, `C · D = Σ_{P ∈ C ∩ D} [κ(P) : k]`
  (`Chow.classIntersectionNumber_eq_finsum_residueDegree_of_stalkIdeal_sup_eq_maximalIdeal`);
* in particular `C · D > 0` exactly when `C` and `D` meet
  (`Chow.classIntersectionNumber_pos_iff_support_inter_nonempty`).

Neither divisor need be reduced or irreducible, and `k` is arbitrary: the residue degrees
`[κ(P) : k]` account for non-rational intersection points. On a locally factorial surface the
formulas apply to the classes of two distinct prime divisors.

The proof restricts first to `D` and then to `C ∩ D` with the exact sequences of effective
Cartier divisors (`IsEffectiveCartier.eulerCharBelow_sub_eulerCharBelow_mul_mk`), which apply
because `D` has dimension at most one and hence `C ∩ D` dimension zero. The local decomposition
of the rank is Tau Ceti's `Scheme.Hom.finrank_comp_eq_finsum_of_isClosedImmersion`.

## References

* R. Hartshorne, *Algebraic Geometry*, GTM 52, Springer, 1977, Proposition V.1.4 and
  Theorem V.1.1.
* [The Stacks Project, Tag 0B05](https://stacks.math.columbia.edu/tag/0B05):
  the local multiplicity formula for a Cartier divisor and a curve.
-/

public section

open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.Scheme.IdealSheafData
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

namespace TauCeti.AlgebraicGeometry.Chow

variable (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))] [X.IsProjectiveOver k]
  {I J : X.IdealSheafData}

/-- If `J` cuts out a scheme of dimension at most one on which `I` restricts to an effective
Cartier divisor, the intersection scheme `V(I + J)` is zero-dimensional and finite over the
field. -/
private theorem topologicalKrullDim_cartierIntersection
    (hJdim : topologicalKrullDim J.subscheme ≤ (1 : ℕ))
    (hIJ : (I.comap J.subschemeι).IsEffectiveCartier) :
    topologicalKrullDim (I.comap J.subschemeι).subscheme ≤ (0 : ℕ) ∧
      IsFinite ((I.comap J.subschemeι).subscheme ↘ Spec (.of k)) := by
  refine ⟨hIJ.topologicalKrullDim_subscheme_le (d := 0) (by simpa using hJdim), ?_⟩
  have : RelativeDimensionLE 1 (J.subscheme ↘ Spec (.of k)) :=
    (relativeDimensionLE_iff_of_field _).mpr hJdim
  have : J.subscheme.IsProjectiveOver k :=
    Scheme.IsProjectiveOver.of_isClosedImmersion k J.subschemeι
  rw [over_eq_subschemeι_comp]
  exact hIJ.isFinite_subschemeι_comp

/-- The intersection scheme `V(I + J)` is cut out of `X` by `I ⊔ J`. -/
private theorem ker_cartierIntersection (I J : X.IdealSheafData) :
    ((I.comap J.subschemeι).subschemeι ≫ J.subschemeι).ker = I ⊔ J := by
  simp [Scheme.Hom.ker_comp]

/-- **Proper intersections as the rank of the intersection scheme.** Let `C = V(I)` and
`D = V(J)` be effective Cartier divisors on a projective scheme over a field, with `D` of
dimension at most one (as on a surface), meeting properly in the sense that `I` restricts to an
effective Cartier divisor on `D`. Then the intersection number `C · D` of `𝒪_X(C)` and
`𝒪_X(D)`, the inverses of the classes of the ideals, is the rank over `k` of the intersection
scheme `V(I + J)`, which is finite over `k`; `s` is the unique point of `Spec k`. -/
theorem classIntersectionNumber_eq_finrank_intersection (hI : I.IsEffectiveCartier)
    (hJ : J.IsEffectiveCartier) (hJdim : topologicalKrullDim J.subscheme ≤ (1 : ℕ))
    (hIJ : (I.comap J.subschemeι).IsEffectiveCartier) (s : Spec (.of k)) :
    classIntersectionNumber k X (LineBundleClass.mk hI.toInvertibleSheaf)⁻¹
        (LineBundleClass.mk hJ.toInvertibleSheaf)⁻¹ =
      ((I.comap J.subschemeι).subscheme ↘ Spec (.of k)).finrank s := by
  let K := I.comap J.subschemeι
  obtain ⟨hKdim, _⟩ := topologicalKrullDim_cartierIntersection k hJdim hIJ
  have : J.subscheme.IsProjectiveOver k :=
    Scheme.IsProjectiveOver.of_isClosedImmersion k J.subschemeι
  -- Restrict `𝒪_X` and the ideal of `C` to `D`, then the restriction of `𝒪_D` to `C ∩ D`.
  have h₁ := hJ.eulerCharBelow_sub_eulerCharBelow_mul_mk k
    (hJdim.trans_lt (by decide : ((1 : ℕ) : WithBot ℕ∞) < (2 : ℕ))) 1
  have h₂ := hJ.eulerCharBelow_sub_eulerCharBelow_mul_mk k
    (hJdim.trans_lt (by decide : ((1 : ℕ) : WithBot ℕ∞) < (2 : ℕ)))
    (LineBundleClass.mk hI.toInvertibleSheaf)
  have h₃ := hIJ.eulerCharBelow_sub_eulerCharBelow_mul_mk k
    (hKdim.trans_lt (by decide : ((0 : ℕ) : WithBot ℕ∞) < (1 : ℕ))) 1
  simp only [one_mul, LineBundleClass.pullback_one] at h₁ h₃
  rw [hI.pullback_mk_toInvertibleSheaf hIJ] at h₂
  -- The structure sheaf of the finite scheme `C ∩ D` has Euler characteristic its rank.
  have hχ : LineBundleClass.eulerCharBelow k (1 : LineBundleClass K.subscheme) 1 =
      (K.subscheme ↘ Spec (.of k)).finrank s := by
    let e := eqToIso (InvertibleSheaf.trivial_obj K.subscheme) ≪≫
      TauCeti.SheafOfModules.freePUnitIsoUnit K.subscheme.ringCatSheaf
    rw [LineBundleClass.eulerCharBelow_one, eulerCharBelow_congr k e 1]
    exact (K.subschemeι.eulerCharBelow_pushforward k _ 1).symm.trans
      (K.subschemeι.eulerCharBelow_pushforward_structureSheaf k s 0)
  rw [classIntersectionNumber_eq, inv_inv, inv_inv]
  linear_combination h₁ - h₂ + h₃ + hχ

/-- **The local-length formula for proper intersections.** For properly meeting effective
Cartier divisors `C = V(I)` and `D = V(J)` on a projective scheme over a field `k`, with `D` of
dimension at most one (as on a surface),
`C · D = Σ_P [κ(P) : k] · length 𝒪_{X,P} ⧸ (I_P + J_P)`. Only the finitely many points of
`C ∩ D` contribute. -/
theorem classIntersectionNumber_eq_finsum_residueDegree_mul_length
    (hI : I.IsEffectiveCartier) (hJ : J.IsEffectiveCartier)
    (hJdim : topologicalKrullDim J.subscheme ≤ (1 : ℕ))
    (hIJ : (I.comap J.subschemeι).IsEffectiveCartier) :
    classIntersectionNumber k X (LineBundleClass.mk hI.toInvertibleSheaf)⁻¹
        (LineBundleClass.mk hJ.toInvertibleSheaf)⁻¹ =
      ∑ᶠ x : X, ((X ↘ Spec (.of k)).residueDegree x : ℤ) *
        (Module.length (X.presheaf.stalk x)
          (X.presheaf.stalk x ⧸ (I.stalkIdeal x ⊔ J.stalkIdeal x))).toNat := by
  let i := (I.comap J.subschemeι).subschemeι ≫ J.subschemeι
  have hbase : (I.comap J.subschemeι).subscheme ↘ Spec (.of k) = i ≫ X ↘ Spec (.of k) := by
    simp only [i, comp_over]
  obtain ⟨-, hfin⟩ := topologicalKrullDim_cartierIntersection k hJdim hIJ
  have : IsFinite (i ≫ X ↘ Spec (.of k)) := hbase ▸ hfin
  rw [classIntersectionNumber_eq_finrank_intersection k hI hJ hJdim hIJ default, hbase,
    i.finrank_comp_eq_finsum_of_isClosedImmersion _ _, ker_cartierIntersection I J]
  refine ((Nat.castAddMonoidHom ℤ).map_finsum_of_injective Nat.cast_injective _).trans ?_
  exact finsum_congr fun x ↦ by rw [stalkIdeal_sup]; exact Nat.cast_mul _ _

/-- **Transversal intersections.** If properly meeting effective Cartier divisors `C = V(I)` and
`D = V(J)` on a projective scheme over `k`, with `D` of dimension at most one, meet
transversally, so that `I_P + J_P` is the
maximal ideal of `𝒪_{X,P}` at every common point `P`, then `C · D = Σ_{P ∈ C ∩ D} [κ(P) : k]`. -/
theorem classIntersectionNumber_eq_finsum_residueDegree_of_stalkIdeal_sup_eq_maximalIdeal
    (hI : I.IsEffectiveCartier) (hJ : J.IsEffectiveCartier)
    (hJdim : topologicalKrullDim J.subscheme ≤ (1 : ℕ))
    (hIJ : (I.comap J.subschemeι).IsEffectiveCartier)
    (h : ∀ x ∈ (I ⊔ J).support,
      I.stalkIdeal x ⊔ J.stalkIdeal x = IsLocalRing.maximalIdeal (X.presheaf.stalk x)) :
    classIntersectionNumber k X (LineBundleClass.mk hI.toInvertibleSheaf)⁻¹
        (LineBundleClass.mk hJ.toInvertibleSheaf)⁻¹ =
      ∑ᶠ x ∈ ((I ⊔ J).support : Set X), ((X ↘ Spec (.of k)).residueDegree x : ℤ) := by
  rw [classIntersectionNumber_eq_finsum_residueDegree_mul_length k hI hJ hJdim hIJ]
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
theorem classIntersectionNumber_pos_iff_support_inter_nonempty
    (hI : I.IsEffectiveCartier) (hJ : J.IsEffectiveCartier)
    (hJdim : topologicalKrullDim J.subscheme ≤ (1 : ℕ))
    (hIJ : (I.comap J.subschemeι).IsEffectiveCartier) :
    0 < classIntersectionNumber k X (LineBundleClass.mk hI.toInvertibleSheaf)⁻¹
      (LineBundleClass.mk hJ.toInvertibleSheaf)⁻¹ ↔
        ((I.support : Set X) ∩ (J.support : Set X)).Nonempty := by
  let i := (I.comap J.subschemeι).subschemeι ≫ J.subschemeι
  obtain ⟨-, _⟩ := topologicalKrullDim_cartierIntersection k hJdim hIJ
  have hrange : Set.range i = (I.support : Set X) ∩ (J.support : Set X) := by
    rw [← TopologicalSpace.Closeds.coe_inf, ← support_sup, ← ker_cartierIntersection I J]
    exact (i.support_ker.trans i.isClosedEmbedding.isClosed_range.closure_eq).symm
  rw [classIntersectionNumber_eq_finrank_intersection k hI hJ hJdim hIJ default, Int.natCast_pos,
    Nat.pos_iff_ne_zero, Ne, Scheme.Hom.finrank_eq_zero_iff_notMem_range, not_not,
    ← hrange, Set.range_nonempty_iff_nonempty]
  exact ⟨fun ⟨z, _⟩ ↦ ⟨z⟩, fun ⟨z⟩ ↦ ⟨z, Subsingleton.elim _ _⟩⟩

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
  exact classIntersectionNumber_eq_finsum_residueDegree_mul_length k hp hq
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
    classIntersectionNumber_pos_iff_support_inter_nonempty k hp hq
      (hq.topologicalKrullDim_subscheme_le (d := 1) (by simpa using hX))
      (IsEffectiveCartier.comap_subschemeι_vanishingIdeal_closure_singleton_of_ne hp hpq.symm)

end PrimeDivisor

end TauCeti.AlgebraicGeometry.Chow
