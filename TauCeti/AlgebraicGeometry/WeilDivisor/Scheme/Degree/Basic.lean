/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.ResidueDegree
public import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.Basic
public import TauCeti.AlgebraicGeometry.WeilDivisor.FiniteSum
public import TauCeti.Data.Finsupp.Multiset

/-!
# Relative degrees of scheme-theoretic Weil divisors

This file specializes `WeilDivisor.weightedDegree` to the residue-degree weights associated to a
scheme morphism. For a curve over a field, applied to its structure morphism, this is the divisor
degree `Σ_x [κ(x) : k] · ord_x`. The lemma `degree_toAlgebraicCycle` compares it with the degree
of the associated cycle.

The composition formula records how these weights change through successive scheme morphisms. This
supplies the residue-field-weighted divisor degree.
-/

public section

open CategoryTheory AlgebraicGeometry

namespace TauCeti

namespace AlgebraicGeometry

universe u

namespace SchemeWeilDivisor

variable {X Y Z : Scheme.{u}}

noncomputable section

/-- The degree of a scheme-theoretic Weil divisor weighted by the residue degrees of `f`. -/
def relativeDegree (f : X ⟶ Y) : SchemeWeilDivisor X →+ ℤ :=
  WeilDivisor.weightedDegree fun x : CodimensionOnePoint X ↦ (f.residueDegree x : ℤ)

/-- The relative degree is the finite sum of coefficients times residue degrees. -/
lemma relativeDegree_apply (f : X ⟶ Y) (D : SchemeWeilDivisor X) :
    relativeDegree f D = D.sum fun x n ↦ n * (f.residueDegree x : ℤ) := by
  rw [relativeDegree, WeilDivisor.weightedDegree_apply]

/-- The relative degree of an effective divisor is the residue-weighted multiplicity sum. -/
lemma relativeDegree_ofFinsupp (f : X ⟶ Y) (m : CodimensionOnePoint X →₀ ℕ) :
    relativeDegree f (WeilDivisor.ofFinsupp m) =
      ((m.sum (fun x n ↦ f.residueDegree x * n) : ℕ) : ℤ) := by
  rw [relativeDegree, WeilDivisor.weightedDegree_ofFinsupp, Finsupp.sum]
  simp only [Nat.cast_sum, Nat.cast_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- Effective Weil divisors of prescribed residue-weighted degree along a morphism. -/
abbrev EffectiveDivisorOfRelativeDegree (f : X ⟶ Y) (d : ℕ) : Type _ :=
  {D : SchemeWeilDivisor X // 0 ≤ D ∧ relativeDegree f D = d}

/-- An effective divisor of relative degree `d` is a finitely supported multiplicity
function whose residue-degree-weighted sum is `d`. -/
def EffectiveDivisorOfRelativeDegree.equivFinsupp (f : X ⟶ Y) (d : ℕ) :
    EffectiveDivisorOfRelativeDegree f d ≃
      {m : CodimensionOnePoint X →₀ ℕ // m.sum (fun x n ↦ f.residueDegree x * n) = d} :=
  (Equiv.subtypeSubtypeEquivSubtypeInter _ _).symm.trans
    ((WeilDivisor.nonnegEquivFinsupp.symm.subtypeEquiv fun m ↦ by
      rw [WeilDivisor.nonnegEquivFinsupp_symm_apply, relativeDegree_ofFinsupp, Nat.cast_inj]).symm)

/-- The multiplicity at a point is the natural number given by its divisor coefficient. -/
@[simp]
theorem EffectiveDivisorOfRelativeDegree.equivFinsupp_apply {f : X ⟶ Y} {d : ℕ}
    (D : EffectiveDivisorOfRelativeDegree f d) (x : CodimensionOnePoint X) :
    (equivFinsupp f d D).val x = (WeilDivisor.coeff D.val x).toNat := by
  simp only [equivFinsupp, Equiv.trans_apply, Equiv.subtypeEquiv_symm, Equiv.symm_symm,
    Equiv.subtypeEquiv_apply]
  exact WeilDivisor.nonnegEquivFinsupp_apply ⟨D.val, D.property.1⟩ x

/-- The inverse weighted-degree equivalence builds the divisor with the given multiplicities. -/
@[simp]
theorem EffectiveDivisorOfRelativeDegree.equivFinsupp_symm_apply_coe {f : X ⟶ Y} {d : ℕ}
    (m : {m : CodimensionOnePoint X →₀ ℕ // m.sum (fun x n ↦ f.residueDegree x * n) = d}) :
    ((equivFinsupp f d).symm m).val = WeilDivisor.ofFinsupp m.val := by
  simp only [equivFinsupp, Equiv.symm_trans_apply, Equiv.symm_symm, Equiv.subtypeEquiv_apply,
    Equiv.subtypeSubtypeEquivSubtypeInter_apply_coe, WeilDivisor.nonnegEquivFinsupp_symm_apply]

/-- An effective divisor of relative degree `d` is a multiset of codimension-one points
whose total residue degree is `d`. -/
def EffectiveDivisorOfRelativeDegree.equivMultiset (f : X ⟶ Y) (d : ℕ) :
    EffectiveDivisorOfRelativeDegree f d ≃
      {s : Multiset (CodimensionOnePoint X) //
        (s.map (fun x : CodimensionOnePoint X ↦ f.residueDegree x)).sum = d} := by
  classical
  refine (equivFinsupp f d).trans (Multiset.toFinsupp.symm.toEquiv.subtypeEquiv fun m ↦ ?_)
  rw [AddEquiv.toEquiv_eq_coe, AddEquiv.coe_toEquiv, Multiset.toFinsupp_symm_apply]
  simp only [Finsupp.sum_map_toMultiset, nsmul_eq_mul, Nat.cast_id, mul_comm (f.residueDegree _)]

/-- The multiset of an effective divisor repeats each point according to its multiplicity. -/
@[simp]
theorem EffectiveDivisorOfRelativeDegree.equivMultiset_apply_coe (f : X ⟶ Y) (d : ℕ)
    (D : EffectiveDivisorOfRelativeDegree f d) :
    (equivMultiset f d D).val = (equivFinsupp f d D).val.toMultiset := by
  classical
  unfold equivMultiset
  simp only [Equiv.trans_apply, Equiv.subtypeEquiv_apply]
  exact Multiset.toFinsupp_symm_apply _

/-- The inverse multiset equivalence gives a divisor with the multiplicities of the multiset. -/
@[simp]
theorem EffectiveDivisorOfRelativeDegree.equivMultiset_symm_apply_coeff (f : X ⟶ Y) (d : ℕ)
    [DecidableEq (CodimensionOnePoint X)]
    (s : {s : Multiset (CodimensionOnePoint X) //
      (s.map (fun x : CodimensionOnePoint X ↦ f.residueDegree x)).sum = d})
    (x : CodimensionOnePoint X) :
    WeilDivisor.coeff ((equivMultiset f d).symm s).val x = s.val.count x := by
  have h := equivMultiset_apply_coe f d ((equivMultiset f d).symm s)
  rw [Equiv.apply_symm_apply] at h
  rw [h, Finsupp.count_toMultiset, equivFinsupp_apply,
    Int.toNat_of_nonneg (WeilDivisor.coeff_nonneg ((equivMultiset f d).symm s).property.1 x)]

open _root_.AlgebraicGeometry.AlgebraicCycle in
/-- The residue-weighted degree of a Weil divisor agrees with the degree of its associated cycle. -/
@[simp]
lemma degree_toAlgebraicCycle [CompactSpace X]
    (D : SchemeWeilDivisor X) (f : X ⟶ Y) :
    degree f D.toAlgebraicCycle = relativeDegree f D := by
  classical
  rw [degree_apply, relativeDegree_apply, Finsupp.sum]
  rw [finsum_eq_sum_of_support_subset _ (s := D.support.image Subtype.val)]
  · rw [Finset.sum_image Subtype.val_injective.injOn]
    exact Finset.sum_congr rfl fun x _ ↦ by
      rw [toAlgebraicCycle_apply D x, nsmul_eq_mul, mul_comm]
  · intro x hx
    have hD : x ∈ D.toAlgebraicCycle.support := fun h ↦ hx (by
      simp only [h, smul_zero])
    rw [support_toAlgebraicCycle] at hD
    exact Finset.mem_image.mpr hD

/-- A prime divisor has relative degree equal to the residue degree of its generic point. -/
@[simp]
lemma relativeDegree_ofPoint (f : X ⟶ Y) (x : CodimensionOnePoint X) :
    relativeDegree f (WeilDivisor.ofPoint x) = (f.residueDegree x : ℤ) := by
  simp [relativeDegree]

/-- Relative degree along a composite uses the product of the successive residue degrees. -/
@[simp]
lemma relativeDegree_comp (f : X ⟶ Y) (g : Y ⟶ Z) (D : SchemeWeilDivisor X) :
    relativeDegree (f ≫ g) D =
      WeilDivisor.weightedDegree
        (fun x : CodimensionOnePoint X ↦
          (g.residueDegree (f x) : ℤ) * f.residueDegree x) D := by
  simp only [relativeDegree, Scheme.Hom.residueDegree_comp, Nat.cast_mul]

/-- An effective divisor has nonnegative relative degree: residue degrees are nonnegative. -/
lemma relativeDegree_nonneg (f : X ⟶ Y) {D : SchemeWeilDivisor X}
    (hD : 0 ≤ D) : 0 ≤ relativeDegree f D :=
  WeilDivisor.weightedDegree_nonneg (fun _ _ ↦ Int.natCast_nonneg _) hD

end

/-- Transport along an isomorphism of source schemes preserves relative degree. -/
theorem relativeDegree_pullback_iso (e : Y ≅ X)
    (f : X ⟶ Z) (D : SchemeWeilDivisor X) :
    relativeDegree (e.hom ≫ f)
      (WeilDivisor.pullback (CodimensionOnePoint.isoCongr e).injective D) =
      relativeDegree f D := by
  rw [relativeDegree_apply, relativeDegree_apply,
    Finsupp.sum, Finsupp.sum]
  refine Finset.sum_equiv (CodimensionOnePoint.isoCongr e) (fun p ↦ ?_) fun p _ ↦ ?_
  · exact WeilDivisor.mem_support_pullback _
  · rw [← WeilDivisor.coeff_eq_apply, WeilDivisor.coeff_pullback, WeilDivisor.coeff_eq_apply,
      Scheme.Hom.residueDegree_comp, Scheme.Hom.residueDegree_eq_one_of_surjectiveOnStalks e.hom,
      mul_one, CodimensionOnePoint.coe_isoCongr_apply]

end SchemeWeilDivisor

end AlgebraicGeometry

end TauCeti
