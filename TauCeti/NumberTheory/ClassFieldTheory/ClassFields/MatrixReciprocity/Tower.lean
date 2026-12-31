/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.ClassFields.MatrixReciprocity.Basic

/-!
# Multiplication-matrix reciprocity between levels

Let `K` be a number field with a ring isomorphism `e : 𝓞 K ≃+* QuadraticAlgebra ℤ a b`, and let
`N ∣ N'`. The ray class fields `K_(N) ⊆ K_(N')` of the moduli `(N) ∣ (N')` carry the
multiplication-matrix actions `periodMatrixArtinHom e N` and `periodMatrixArtinHom e N'` over the
Hilbert class field. This file compares them through reduction of matrices modulo `N`
(`QuadraticAlgebra.periodMatrixGroupMap` along `ZMod.castHom`). Under
`unitsQuotientSpanNatCastPeriodEquivOfRingEquiv`, this reduction is the ray class transition map
`finiteUnitsMap` on residue units
(`TauCeti.ClassFieldTheory.unitsQuotientSpanNatCastPeriodEquivOfRingEquiv_finiteUnitsMap`, and
`TauCeti.ClassFieldTheory.finiteUnitsMap_unitsQuotientSpanNatCastPeriodEquivOfRingEquiv_symm` for
the inverse). Consequently:

* the automorphism of `K_(N')` attached to a level-`N'` matrix `M` restricts on `K_(N)` to the
  automorphism attached to the reduction of `M` modulo `N`
  (`TauCeti.ClassFieldTheory.periodMatrixArtinHom_apply_algebraMap`), so it fixes `K_(N)` exactly
  when that reduction is the reduction of a unit of `𝓞 K`
  (`TauCeti.ClassFieldTheory.forall_periodMatrixArtinHom_apply_algebraMap_eq_iff`);
* the level-`N'` matrices congruent to `1` modulo `N`, modulo the actual units of `𝓞 K`, are
  isomorphic to `Gal(K_(N') / K_(N))`
  (`TauCeti.ClassFieldTheory.kerPeriodMatrixGroupMapQuotientArtinEquiv`), and the relative norm
  from `K_(N')` to `K_(N)` is the product of the conjugates by these matrices
  (`TauCeti.ClassFieldTheory.algebraMap_norm_rayClassField_kerPeriodMatrixGroupMapQuotient`).

The second item is the matrix form of the relative reciprocity
`TauCeti.ClassFieldTheory.kerFiniteUnitsMapQuotientArtinEquiv` for the residue units modulo `N'`
congruent to one modulo `N`. For an imaginary quadratic field, it describes for instance
`Gal(K_(8) / K_(2))` and `Gal(K_(6) / K_(2))` by explicit level-`8` and level-`6` matrices.

## References

* D. H. Shin, *Generation of class fields by Siegel–Ramachandra invariants*, §2.
* J. Neukirch, *Algebraic Number Theory*, Chapter VI, §§1, 6.
-/

public noncomputable section

open NumberField QuadraticAlgebra TauCeti.GlobalNumberFields
open scoped NumberField

namespace TauCeti.ClassFieldTheory

variable {K : Type} [Field K] [NumberField K] {a b : ℤ} (e : 𝓞 K ≃+* QuadraticAlgebra ℤ a b)
  {N N' : ℕ} [NeZero N] [NeZero N'] (h : N ∣ N')

/-- **Change of level for residue units and matrices.** Under
`unitsQuotientSpanNatCastPeriodEquivOfRingEquiv`, reduction of residue units from `(N')` to `(N)`
(`finiteUnitsMap`) is reduction of multiplication matrices modulo `N`. -/
theorem unitsQuotientSpanNatCastPeriodEquivOfRingEquiv_finiteUnitsMap
    (u : (𝓞 K ⧸ (Modulus.spanNat K N').finitePart)ˣ) :
    unitsQuotientSpanNatCastPeriodEquivOfRingEquiv e N
        (finiteUnitsMap (Modulus.dvd_iff.mp (Modulus.spanNat_dvd_spanNat_iff (K := K).mpr h)).1
          u) =
      periodMatrixGroupMap (ZMod.castHom h (ZMod N)) (map_intCast _ a) (map_intCast _ b)
        (unitsQuotientSpanNatCastPeriodEquivOfRingEquiv e N' u) := by
  have hd := (Modulus.dvd_iff.mp (Modulus.spanNat_dvd_spanNat_iff (K := K).mpr h)).1
  have h₁ : finiteUnitsMap hd u =
      Units.map (Ideal.Quotient.factor (Ideal.le_of_dvd hd)).toMonoidHom u :=
    Units.ext (coe_finiteUnitsMap _ u)
  -- At `spanNat` moduli the finite parts are definitionally `Ideal.span {(N : 𝓞 K)}`, so the two
  -- transition maps agree by `rfl`; `rw` cannot cross this identification of types.
  have h₂ : Units.map (Ideal.Quotient.factor (Ideal.le_of_dvd hd)).toMonoidHom u =
      (Units.map (Ideal.Quotient.factor (Ideal.span_singleton_le_span_singleton.mpr
        (Nat.cast_dvd_cast h))).toMonoidHom u : (𝓞 K ⧸ Ideal.span {(N : 𝓞 K)})ˣ) :=
    rfl
  exact (congrArg _ (h₁.trans h₂)).trans
    (unitsQuotientSpanNatCastPeriodEquivOfRingEquiv_map_factor e h u)

/-- Reduction modulo `N` of residue units modulo `N'` is reduction of matrices modulo `N`, read
through the inverse of `unitsQuotientSpanNatCastPeriodEquivOfRingEquiv`. -/
theorem finiteUnitsMap_unitsQuotientSpanNatCastPeriodEquivOfRingEquiv_symm
    (M : periodMatrixGroup (a : ZMod N') (b : ZMod N')) :
    finiteUnitsMap (Modulus.dvd_iff.mp (Modulus.spanNat_dvd_spanNat_iff (K := K).mpr h)).1
        ((unitsQuotientSpanNatCastPeriodEquivOfRingEquiv e N').symm M) =
      (unitsQuotientSpanNatCastPeriodEquivOfRingEquiv e N).symm
        (periodMatrixGroupMap (ZMod.castHom h (ZMod N)) (map_intCast _ a) (map_intCast _ b) M) :=
  (unitsQuotientSpanNatCastPeriodEquivOfRingEquiv e N).injective
    ((unitsQuotientSpanNatCastPeriodEquivOfRingEquiv_finiteUnitsMap e h _).trans
      ((congrArg _ (MulEquiv.apply_symm_apply _ M)).trans
        (MulEquiv.apply_symm_apply (unitsQuotientSpanNatCastPeriodEquivOfRingEquiv e N) _).symm))

/-- **Restriction between levels.** For `N ∣ N'`, the automorphism of `K_(N')` attached to a
level-`N'` multiplication matrix `M` restricts on `K_(N)` to the automorphism attached to the
reduction of `M` modulo `N`. -/
theorem periodMatrixArtinHom_apply_algebraMap
    [Algebra (hilbertClassField K) (rayClassField (Modulus.spanNat K N))]
    [IsScalarTower K (hilbertClassField K) (rayClassField (Modulus.spanNat K N))]
    [Algebra (hilbertClassField K) (rayClassField (Modulus.spanNat K N'))]
    [IsScalarTower K (hilbertClassField K) (rayClassField (Modulus.spanNat K N'))]
    [Algebra (rayClassField (Modulus.spanNat K N)) (rayClassField (Modulus.spanNat K N'))]
    [IsScalarTower K (rayClassField (Modulus.spanNat K N))
      (rayClassField (Modulus.spanNat K N'))]
    (M : periodMatrixGroup (a : ZMod N') (b : ZMod N')) (y : rayClassField (Modulus.spanNat K N)) :
    periodMatrixArtinHom e N' M
        (algebraMap (rayClassField (Modulus.spanNat K N)) (rayClassField (Modulus.spanNat K N'))
          y) =
      algebraMap (rayClassField (Modulus.spanNat K N)) (rayClassField (Modulus.spanNat K N'))
        (periodMatrixArtinHom e N
          (periodMatrixGroupMap (ZMod.castHom h (ZMod N)) (map_intCast _ a) (map_intCast _ b) M)
          y) := by
  have hd := Modulus.spanNat_dvd_spanNat_iff (K := K).mpr h
  rw [periodMatrixArtinHom_apply, periodMatrixArtinHom_apply,
    periodMatrixQuotientArtinEquiv_mk_apply, periodMatrixQuotientArtinEquiv_mk_apply,
    ← AlgEquiv.restrictNormal_commutes]
  refine congrArg _ (DFunLike.congr_fun ?_ y)
  -- `AlgEquiv.restrictNormalHom E σ` is `σ.restrictNormal E` by definition.
  exact (restrictNormalHom_rayClassArtinEquiv hd _).trans (congrArg _
    ((classMap_residueRayClass hd _).trans (congrArg _
      (finiteUnitsMap_unitsQuotientSpanNatCastPeriodEquivOfRingEquiv_symm e h M))))

/-- **The matrices fixing the lower level.** For `N ∣ N'`, the automorphism of `K_(N')` attached
to a level-`N'` multiplication matrix `M` fixes `K_(N)` exactly when the reduction of `M` modulo
`N` is the reduction of a unit of `𝓞 K`. -/
theorem forall_periodMatrixArtinHom_apply_algebraMap_eq_iff
    [Algebra (hilbertClassField K) (rayClassField (Modulus.spanNat K N))]
    [IsScalarTower K (hilbertClassField K) (rayClassField (Modulus.spanNat K N))]
    [Algebra (hilbertClassField K) (rayClassField (Modulus.spanNat K N'))]
    [IsScalarTower K (hilbertClassField K) (rayClassField (Modulus.spanNat K N'))]
    [Algebra (rayClassField (Modulus.spanNat K N)) (rayClassField (Modulus.spanNat K N'))]
    [IsScalarTower K (rayClassField (Modulus.spanNat K N))
      (rayClassField (Modulus.spanNat K N'))]
    (M : periodMatrixGroup (a : ZMod N') (b : ZMod N')) :
    (∀ y : rayClassField (Modulus.spanNat K N),
      periodMatrixArtinHom e N' M
          (algebraMap (rayClassField (Modulus.spanNat K N))
            (rayClassField (Modulus.spanNat K N')) y) =
        algebraMap (rayClassField (Modulus.spanNat K N))
          (rayClassField (Modulus.spanNat K N')) y) ↔
      periodMatrixGroupMap (ZMod.castHom h (ZMod N)) (map_intCast _ a) (map_intCast _ b) M ∈
        unitPeriodMatrixSubgroup a b N := by
  simp_rw [periodMatrixArtinHom_apply_algebraMap e h,
    (algebraMap (rayClassField (Modulus.spanNat K N))
      (rayClassField (Modulus.spanNat K N'))).injective.eq_iff]
  rw [← ker_periodMatrixArtinHom e N, MonoidHom.mem_ker, AlgEquiv.ext_iff]
  simp only [AlgEquiv.one_apply]

/-- A level-`N'` matrix congruent to `1` modulo `N` corresponds to a residue unit modulo `N'`
congruent to one modulo `N`. -/
private theorem mem_ker_finiteUnitsMap_unitsQuotientSpanNatCastPeriodEquivOfRingEquiv_symm
    (M : (periodMatrixGroupMap (ZMod.castHom h (ZMod N)) (map_intCast _ a)
      (map_intCast _ b)).ker) :
    (unitsQuotientSpanNatCastPeriodEquivOfRingEquiv e N').symm M ∈
      (finiteUnitsMap
        (Modulus.dvd_iff.mp (Modulus.spanNat_dvd_spanNat_iff (K := K).mpr h)).1).ker :=
  MonoidHom.mem_ker.mpr
    ((finiteUnitsMap_unitsQuotientSpanNatCastPeriodEquivOfRingEquiv_symm e h M).trans
      ((congrArg _ (MonoidHom.mem_ker.mp M.property)).trans (map_one _)))

/-- **The relative multiplication-matrix action**: for `N ∣ N'`, a level-`N'` multiplication matrix
congruent to `1` modulo `N` acts on `K_(N')` over `K_(N)` as the Artin symbol of the corresponding
residue unit modulo `N'`. -/
def kerPeriodMatrixGroupMapArtinHom
    [Algebra (rayClassField (Modulus.spanNat K N)) (rayClassField (Modulus.spanNat K N'))]
    [IsScalarTower K (rayClassField (Modulus.spanNat K N))
      (rayClassField (Modulus.spanNat K N'))] :
    (periodMatrixGroupMap (ZMod.castHom h (ZMod N)) (map_intCast _ a) (map_intCast _ b)).ker →*
      Gal(rayClassField (Modulus.spanNat K N')/rayClassField (Modulus.spanNat K N)) :=
  (kerFiniteUnitsMapArtinHom (Modulus.spanNat_dvd_spanNat_iff (K := K).mpr h)).comp
    (((unitsQuotientSpanNatCastPeriodEquivOfRingEquiv e N').symm.toMonoidHom.comp
      (Subgroup.subtype _)).codRestrict _
        (mem_ker_finiteUnitsMap_unitsQuotientSpanNatCastPeriodEquivOfRingEquiv_symm e h))

/-- `kerPeriodMatrixGroupMapArtinHom e h M` is the relative Artin symbol
`kerFiniteUnitsMapArtinHom` of the residue unit modulo `N'` with multiplication matrix `M`. -/
private theorem kerPeriodMatrixGroupMapArtinHom_eq
    [Algebra (rayClassField (Modulus.spanNat K N)) (rayClassField (Modulus.spanNat K N'))]
    [IsScalarTower K (rayClassField (Modulus.spanNat K N))
      (rayClassField (Modulus.spanNat K N'))]
    (M : (periodMatrixGroupMap (ZMod.castHom h (ZMod N)) (map_intCast _ a)
      (map_intCast _ b)).ker) :
    kerPeriodMatrixGroupMapArtinHom e h M =
      kerFiniteUnitsMapArtinHom (Modulus.spanNat_dvd_spanNat_iff (K := K).mpr h)
        ⟨(unitsQuotientSpanNatCastPeriodEquivOfRingEquiv e N').symm M,
          mem_ker_finiteUnitsMap_unitsQuotientSpanNatCastPeriodEquivOfRingEquiv_symm e h M⟩ :=
  rfl

/-- Restricting scalars of `kerPeriodMatrixGroupMapArtinHom e h M` to `K` gives the Artin symbol
of the residue unit with multiplication matrix `M`. -/
@[simp]
theorem restrictScalars_kerPeriodMatrixGroupMapArtinHom
    [Algebra (rayClassField (Modulus.spanNat K N)) (rayClassField (Modulus.spanNat K N'))]
    [IsScalarTower K (rayClassField (Modulus.spanNat K N))
      (rayClassField (Modulus.spanNat K N'))]
    (M : (periodMatrixGroupMap (ZMod.castHom h (ZMod N)) (map_intCast _ a)
      (map_intCast _ b)).ker) :
    (kerPeriodMatrixGroupMapArtinHom e h M).restrictScalars K =
      rayClassArtinEquiv (Modulus.spanNat K N')
        (residueRayClass (Modulus.spanNat K N')
          ((unitsQuotientSpanNatCastPeriodEquivOfRingEquiv e N').symm M)) := by
  rw [kerPeriodMatrixGroupMapArtinHom_eq]
  -- The finite part of `Modulus.spanNat K N'` is `Ideal.span {(N' : 𝓞 K)}` by definition.
  exact restrictScalars_kerFiniteUnitsMapArtinHom _ _

/-- **The relative action is the multiplication-matrix action**: on `K_(N')`, the automorphism
`kerPeriodMatrixGroupMapArtinHom e h M` over `K_(N)` is `periodMatrixArtinHom e N' M`. -/
@[simp]
theorem kerPeriodMatrixGroupMapArtinHom_apply
    [Algebra (hilbertClassField K) (rayClassField (Modulus.spanNat K N'))]
    [IsScalarTower K (hilbertClassField K) (rayClassField (Modulus.spanNat K N'))]
    [Algebra (rayClassField (Modulus.spanNat K N)) (rayClassField (Modulus.spanNat K N'))]
    [IsScalarTower K (rayClassField (Modulus.spanNat K N))
      (rayClassField (Modulus.spanNat K N'))]
    (M : (periodMatrixGroupMap (ZMod.castHom h (ZMod N)) (map_intCast _ a)
      (map_intCast _ b)).ker) (y : rayClassField (Modulus.spanNat K N')) :
    kerPeriodMatrixGroupMapArtinHom e h M y = periodMatrixArtinHom e N' M y := by
  rw [← AlgEquiv.restrictScalars_apply K, restrictScalars_kerPeriodMatrixGroupMapArtinHom,
    periodMatrixArtinHom_apply, periodMatrixQuotientArtinEquiv_mk_apply]

/-- Every automorphism of `K_(N')` over `K_(N)` is the action of a level-`N'` multiplication
matrix congruent to `1` modulo `N`. -/
theorem kerPeriodMatrixGroupMapArtinHom_surjective
    [Algebra (rayClassField (Modulus.spanNat K N)) (rayClassField (Modulus.spanNat K N'))]
    [IsScalarTower K (rayClassField (Modulus.spanNat K N))
      (rayClassField (Modulus.spanNat K N'))] :
    Function.Surjective (kerPeriodMatrixGroupMapArtinHom e h) := by
  intro σ
  obtain ⟨⟨u, hu⟩, rfl⟩ := kerFiniteUnitsMapArtinHom_surjective
    (Modulus.spanNat_dvd_spanNat_iff (K := K).mpr h)
    (Modulus.spanNat_infinitePart (K := K) N' ▸ Finset.empty_subset _) σ
  have hM : unitsQuotientSpanNatCastPeriodEquivOfRingEquiv e N' u ∈
      (periodMatrixGroupMap (ZMod.castHom h (ZMod N)) (map_intCast _ a) (map_intCast _ b)).ker :=
    MonoidHom.mem_ker.mpr
      ((unitsQuotientSpanNatCastPeriodEquivOfRingEquiv_finiteUnitsMap e h u).symm.trans
        ((congrArg _ (MonoidHom.mem_ker.mp hu)).trans (map_one _)))
  exact ⟨⟨_, hM⟩, (kerPeriodMatrixGroupMapArtinHom_eq e h _).trans (congrArg _
    (Subtype.ext ((unitsQuotientSpanNatCastPeriodEquivOfRingEquiv e N').symm_apply_apply u)))⟩

/-- **The kernel of the relative action is the image of the actual units**: a level-`N'`
multiplication matrix congruent to `1` modulo `N` acts trivially on `K_(N')` exactly when it is the
reduction of a unit of `𝓞 K`. -/
theorem ker_kerPeriodMatrixGroupMapArtinHom
    [Algebra (rayClassField (Modulus.spanNat K N)) (rayClassField (Modulus.spanNat K N'))]
    [IsScalarTower K (rayClassField (Modulus.spanNat K N))
      (rayClassField (Modulus.spanNat K N'))] :
    (kerPeriodMatrixGroupMapArtinHom e h).ker =
      (unitPeriodMatrixSubgroup a b N').subgroupOf
        (periodMatrixGroupMap (ZMod.castHom h (ZMod N)) (map_intCast _ a)
          (map_intCast _ b)).ker := by
  ext M
  rw [MonoidHom.mem_ker, kerPeriodMatrixGroupMapArtinHom_eq, ← MonoidHom.mem_ker,
    ker_kerFiniteUnitsMapArtinHom _ (Modulus.spanNat_infinitePart N'), Subgroup.mem_subgroupOf,
    Subgroup.mem_subgroupOf, ← map_range_units_eq_unitPeriodMatrixSubgroup e N',
    Subgroup.mem_map_equiv]
  -- The finite part of `Modulus.spanNat K N'` is `Ideal.span {(N' : 𝓞 K)}` by definition.
  exact Iff.rfl

/-- **Relative multiplication-matrix reciprocity**: for `N ∣ N'`, the level-`N'` multiplication
matrices congruent to `1` modulo `N`, modulo the reductions of the units of `𝓞 K`, are isomorphic
to `Gal(K_(N') / K_(N))`. -/
def kerPeriodMatrixGroupMapQuotientArtinEquiv
    [Algebra (rayClassField (Modulus.spanNat K N)) (rayClassField (Modulus.spanNat K N'))]
    [IsScalarTower K (rayClassField (Modulus.spanNat K N))
      (rayClassField (Modulus.spanNat K N'))] :
    (periodMatrixGroupMap (ZMod.castHom h (ZMod N)) (map_intCast _ a) (map_intCast _ b)).ker ⧸
        (unitPeriodMatrixSubgroup a b N').subgroupOf
          (periodMatrixGroupMap (ZMod.castHom h (ZMod N)) (map_intCast _ a)
            (map_intCast _ b)).ker ≃*
      Gal(rayClassField (Modulus.spanNat K N')/rayClassField (Modulus.spanNat K N)) :=
  (QuotientGroup.quotientMulEquivOfEq (ker_kerPeriodMatrixGroupMapArtinHom e h).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective _ (kerPeriodMatrixGroupMapArtinHom_surjective e h))

/-- `kerPeriodMatrixGroupMapQuotientArtinEquiv` sends the coset of `M` to
`kerPeriodMatrixGroupMapArtinHom e h M`. -/
@[simp]
theorem kerPeriodMatrixGroupMapQuotientArtinEquiv_mk
    [Algebra (rayClassField (Modulus.spanNat K N)) (rayClassField (Modulus.spanNat K N'))]
    [IsScalarTower K (rayClassField (Modulus.spanNat K N))
      (rayClassField (Modulus.spanNat K N'))]
    (M : (periodMatrixGroupMap (ZMod.castHom h (ZMod N)) (map_intCast _ a)
      (map_intCast _ b)).ker) :
    kerPeriodMatrixGroupMapQuotientArtinEquiv e h M = kerPeriodMatrixGroupMapArtinHom e h M :=
  (rfl)

/-- **Relative norm between levels as a product over multiplication matrices**: for `N ∣ N'`, the
norm from `K_(N')` to `K_(N)` is the product of the conjugates by the level-`N'` multiplication
matrices congruent to `1` modulo `N`, taken modulo the reductions of the units of `𝓞 K`. -/
theorem algebraMap_norm_rayClassField_kerPeriodMatrixGroupMapQuotient
    [Algebra (rayClassField (Modulus.spanNat K N)) (rayClassField (Modulus.spanNat K N'))]
    [IsScalarTower K (rayClassField (Modulus.spanNat K N))
      (rayClassField (Modulus.spanNat K N'))]
    (y : rayClassField (Modulus.spanNat K N')) :
    algebraMap (rayClassField (Modulus.spanNat K N)) (rayClassField (Modulus.spanNat K N'))
        (Algebra.norm (rayClassField (Modulus.spanNat K N)) y) =
      ∏ᶠ M : (periodMatrixGroupMap (ZMod.castHom h (ZMod N)) (map_intCast _ a)
          (map_intCast _ b)).ker ⧸
          (unitPeriodMatrixSubgroup a b N').subgroupOf
            (periodMatrixGroupMap (ZMod.castHom h (ZMod N)) (map_intCast _ a)
              (map_intCast _ b)).ker,
        kerPeriodMatrixGroupMapQuotientArtinEquiv e h M y := by
  rw [algebraMap_norm_rayClassField_of_infinitePart_eq_empty
      (Modulus.spanNat_dvd_spanNat_iff (K := K).mpr h) (Modulus.spanNat_infinitePart N') y,
    ← finprod_comp_equiv ((kerPeriodMatrixGroupMapQuotientArtinEquiv e h).trans
      (kerFiniteUnitsMapQuotientArtinEquiv (Modulus.spanNat_dvd_spanNat_iff (K := K).mpr h)
        (Modulus.spanNat_infinitePart N')).symm).toEquiv]
  simp

end TauCeti.ClassFieldTheory
