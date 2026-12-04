/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.GroupScheme.Reduction
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.RingTheory.AdicCompletion.Basic
import Mathlib.Data.Nat.Factors
import TauCeti.AlgebraicGeometry.SpecialFiber.FinitePeriod
import TauCeti.CategoryTheory.Monoidal.Grp.Translation

/-!
# Torsion in the kernel of reduction of group-scheme points

Translation by a point of finite order in the reduction kernel fixes the special fibre. If
the order is invertible, finite-period invariance of sections forces the translation to fix
the identity section, so the point is the identity. Applying this to powers of prime order
bounds the order of every torsion point in the reduction kernel.

## References

* AxiomMath, *Mordell*, `Mordell/AbelianVariety/Reduction/Torsion.lean` at commit
  `5678849972bbad0fb58362c61b553f413a33c86a`, for the good-reduction torsion statement.
* J. H. Silverman, *The Arithmetic of Elliptic Curves*, Proposition VII.3.1.
* J. S. Milne, *Abelian Varieties*, proof of Theorem IV.3.5.
-/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
  CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

namespace TauCeti.GroupScheme

universe u

variable {R : Type u} [CommRing R] {G : Over (Spec (.of R))} [GrpObj G]

private noncomputable def translationEnd (x : 𝟙_ (Over (Spec (.of R))) ⟶ G) : End G.left :=
  End.of (leftTranslation x).hom.left

private theorem translationEnd_asHom (x : 𝟙_ (Over (Spec (.of R))) ⟶ G) :
    (translationEnd x).asHom = (leftTranslation x).hom.left := by rw [translationEnd]

private theorem translationEnd_periodic (x : 𝟙_ (Over (Spec (.of R))) ⟶ G) (n : ℕ)
    (hx : x ^ n = 1) : translationEnd x ^ n = 1 := by
  let m := (Over.forget (Spec (.of R))).mapEnd (X := G)
  have h : End.of (leftTranslation x).hom ^ n = 1 := by
    rw [leftTranslation_hom_pow, hx]
    apply End.ext
    rw [leftTranslation_one_hom, End.one_asHom]
  exact (map_pow m _ _).symm.trans ((congrArg m h).trans (map_one m))

section LocalRing

variable [IsLocalRing R]

private theorem specialFiberι_comp_translationEnd (x : 𝟙_ (Over (Spec (.of R))) ⟶ G)
    (hred : toUnit (Over.mk (Spec.map (CommRingCat.ofHom (IsLocalRing.residue R)))) ≫ x = 1) :
    specialFiberι R G.hom ≫ (translationEnd x).asHom = specialFiberι R G.hom := by
  let k := Over.mk (Spec.map (CommRingCat.ofHom (IsLocalRing.residue R)))
  let F := Over.mk (specialFiberι R G.hom ≫ G.hom)
  let i : F ⟶ G := Over.homMk (specialFiberι R G.hom) rfl
  let j : F ⟶ k := Over.homMk (specialFiber R G.hom).hom (pullback.condition.symm)
  have hj : j ≫ toUnit k = toUnit F := toUnit_unique _ _
  have hc : toUnit F ≫ x = 1 := by
    rw [← hj, Category.assoc, hred, MonObj.comp_one]
  have hi : i ≫ (leftTranslation x).hom = i := by
    rw [comp_leftTranslation_hom, hc, one_mul]
  exact congrArg Over.Hom.left hi

/-- Over a local ring separated for its maximal-ideal-adic topology, a point whose order
divides an invertible integer and whose reduction is the identity is itself the identity. -/
theorem eq_one_of_reductionHom_eq_one_of_pow_eq_one
    [IsHausdorff (IsLocalRing.maximalIdeal R) R]
    {P : Over.mk (𝟙 (Spec (.of R))) ⟶ G} {n : ℕ}
    (hn : IsUnit (n : R)) (hred : reductionHom G P = 1) (hpow : P ^ n = 1) : P = 1 := by
  let e : Spec (.of R) ⟶ G.left := (1 : Over.mk (𝟙 (Spec (.of R))) ⟶ G).left
  let t := translationEnd P
  have hbase : t.asHom ≫ G.hom = G.hom := Over.w (leftTranslation P).hom
  have hperiod : t ^ n = 1 := translationEnd_periodic P n hpow
  have hfib : specialFiberι R G.hom ≫ t.asHom = specialFiberι R G.hom := by
    apply specialFiberι_comp_translationEnd
    apply Over.OverMorphism.ext
    have h := congrArg Over.Hom.left hred
    rwa [reductionHom_apply_left] at h
  have he : e ≫ G.hom = 𝟙 _ := Over.w (1 : Over.mk (𝟙 (Spec (.of R))) ⟶ G)
  have hfix := section_comp_eq_of_pow_eq_one_of_specialFiber G.hom t hbase hn hperiod hfib e he
  have htranslate : (1 : 𝟙_ (Over (Spec (.of R))) ⟶ G) ≫ (leftTranslation P).hom = P := by
    rw [comp_leftTranslation_hom, mul_one, toUnit_unique (toUnit _) (𝟙 _), Category.id_comp]
  exact Over.OverMorphism.ext ((congrArg Over.Hom.left htranslate).symm.trans hfix)

/-- The order of a torsion point reducing to the identity is a power of the residue characteristic
exponent. Exponent one gives triviality of the torsion in residue characteristic zero. -/
theorem exists_orderOf_eq_pow_of_reductionHom_eq_one (G : Over (Spec (.of R))) [GrpObj G]
    [IsHausdorff (IsLocalRing.maximalIdeal R) R] (p : ℕ)
    [hκ : ExpChar (IsLocalRing.ResidueField R) p]
    (P : Over.mk (𝟙 (Spec (.of R))) ⟶ G) (hP : IsOfFinOrder P) (hred : reductionHom G P = 1) :
    ∃ m : ℕ, orderOf P = p ^ m := by
  have hpos := orderOf_ne_zero_iff.mpr hP
  refine ⟨_, Nat.eq_prime_pow_of_unique_prime_dvd hpos fun {q} hq hqd ↦ ?_⟩
  by_contra hqp
  have hu : IsUnit (q : R) := by
    apply (IsLocalRing.residue_ne_zero_iff_isUnit _).mp
    rw [map_natCast]
    cases hκ with
    | zero => exact Nat.cast_ne_zero.mpr hq.ne_zero
    | prime hp =>
      intro hcast
      have hdiv := (CharP.cast_eq_zero_iff (IsLocalRing.ResidueField R) p q).mp hcast
      exact hqp ((Nat.prime_dvd_prime_iff_eq hp hq).mp hdiv).symm
  let Q := P ^ (orderOf P / q)
  have hQ : orderOf Q = q := orderOf_pow_orderOf_div hpos hqd
  have hQred : reductionHom G Q = 1 := by
    simp only [Q, map_pow, hred, one_pow]
  have hQpow : Q ^ q = 1 := hQ ▸ pow_orderOf_eq_one Q
  have hQone := eq_one_of_reductionHom_eq_one_of_pow_eq_one hu hQred hQpow
  exact hq.ne_one (hQ.symm.trans (orderOf_eq_one_iff.mpr hQone))

end LocalRing

section FractionRing

variable {R : Type u} [CommRing R] [IsDomain R] [ValuationRing R] (G : Over (Spec (.of R)))
  [GrpObj G] (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]
  [UniversallyClosed G.hom] [IsSeparated G.hom]

/-- A point of the generic fibre killed by an invertible integer and reducing to the identity
is the identity. -/
theorem eq_one_of_fractionRingReductionHom_eq_one_of_pow_eq_one
    [IsHausdorff (IsLocalRing.maximalIdeal R) R]
    {P : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R K))) ⟶ G} {n : ℕ}
    (hn : IsUnit (n : R)) (hred : fractionRingReductionHom G K P = 1) (hpow : P ^ n = 1) :
    P = 1 := by
  let e := (fractionRingPointsMulEquiv G K).symm
  have he : e P ^ n = 1 := by rw [← map_pow, hpow, map_one]
  have h := eq_one_of_reductionHom_eq_one_of_pow_eq_one hn
    ((fractionRingReductionHom_apply G K P).symm.trans hred) he
  exact e.injective (h.trans (map_one e).symm)

/-- Commuting fraction-field points killed by an invertible integer agree if their reductions
agree. -/
theorem eq_of_fractionRingReductionHom_eq_of_pow_eq_one
    [IsHausdorff (IsLocalRing.maximalIdeal R) R]
    {P Q : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R K))) ⟶ G} {n : ℕ}
    (hn : IsUnit (n : R)) (hcomm : Commute P Q) (hP : P ^ n = 1) (hQ : Q ^ n = 1)
    (hred : fractionRingReductionHom G K P = fractionRingReductionHom G K Q) : P = Q := by
  apply div_eq_one.mp
  apply eq_one_of_fractionRingReductionHom_eq_one_of_pow_eq_one G K hn
  · rw [map_div, hred, div_self']
  · rw [hcomm.div_pow, hP, hQ, div_self']

end FractionRing

end TauCeti.GroupScheme
