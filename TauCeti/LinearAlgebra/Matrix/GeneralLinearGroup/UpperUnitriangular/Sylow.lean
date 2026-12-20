/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Sylow
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.ProjectiveLine
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Transvection
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperUnitriangular.Card
import TauCeti.LinearAlgebra.Matrix.UnitriangularP
import TauCeti.GroupTheory.GroupAction.Transitive
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.GroupTheory.GroupAction.FixedPoints

/-!
# Sylow subgroups of general linear groups in defining characteristic

Over a finite field of characteristic `p`, the upper-unitriangular group is a Sylow
`p`-subgroup and its normalizer is the upper-triangular group. In dimension two this
identifies Sylow subgroups equivariantly with points of the projective line. The subgroup
at a point is the unipotent radical of its stabilizer, so counting these subgroups gives
`q + 1` over a field of order `q`. See Serre (1972), §2.3, p. 280.
-/

public section

open Matrix OnePoint

namespace TauCeti

variable (ι : Type*) [Fintype ι] [LinearOrder ι]

/-- The normalizer of the upper-unitriangular group is the upper-triangular group. -/
theorem normalizer_upperUnitriangularGroup (R : Type*) [CommRing R] :
    Subgroup.normalizer (upperUnitriangularGroup ι R : Set (GL ι R)) =
      upperTriangularGroup ι R := by
  refine le_antisymm ?_ (UpperTriangularGroup.le_normalizer_upperUnitriangularGroup ι R)
  intro g hg
  apply UpperTriangularGroup.mem_iff.mpr
  intro i
  -- Descend through the rows. For j < i compare the (i,i) entries of g(1 + Eⱼᵢ) and ug.
  refine wellFounded_gt.induction (C := fun i ↦ ∀ ⦃j : ι⦄, j < i → g.val i j = 0) i ?_
  intro i ih j hji
  let t := transvectionUnit hji.ne (1 : R)
  let u := g * t * g⁻¹
  have hu := UpperUnitriangularGroup.mem_iff.mp ((Subgroup.mem_normalizer_iff.mp hg t).mp
    (transvectionUnit_mem_upperUnitriangularGroup hji 1))
  have hdiag : (u.val * g.val) i i = g.val i i := by
    rw [Matrix.mul_apply, Finset.sum_eq_single i]
    · exact (congrArg (· * g.val i i) (hu.apply_diag i)).trans (one_mul _)
    · intro k _ hki
      rcases lt_or_gt_of_ne hki with h | h
      · exact mul_eq_zero_of_left (hu.isUpperTriangular h) _
      · exact mul_eq_zero_of_right _ (ih k h h)
    · simp
  have he : u * g = g * t := inv_mul_cancel_right _ _
  rw [← Units.val_mul, he, Units.val_mul] at hdiag
  simpa only [t, coe_transvectionUnit_eq_one_add_single,
    Matrix.mul_add, Matrix.mul_one, Matrix.add_apply, Matrix.mul_single_apply_same,
    mul_one, add_eq_left] using hdiag

variable (K : Type*) [Field K] [Finite K] (p : ℕ) [hp : Fact p.Prime] [CharP K p]

/-- The index of the upper-unitriangular subgroup is prime to the characteristic. -/
theorem not_dvd_index_upperUnitriangularGroup :
    ¬ p ∣ (upperUnitriangularGroup ι K).index := by
  have hq : p ∣ Nat.card K := by
    let := Fintype.ofFinite K
    rw [Nat.card_eq_fintype_card, ← CharP.cast_eq_zero_iff K p]
    exact Nat.cast_card_eq_zero K
  rw [index_upperUnitriangularGroup, ← hp.out.coprime_iff_not_dvd]
  refine Nat.Coprime.prod_right fun i _ ↦ ?_
  exact Nat.Coprime.of_dvd_left (dvd_pow hq (Nat.succ_ne_zero i))
    ((Nat.coprime_self_sub_right (Nat.one_le_pow _ _ Nat.card_pos)).mpr (Nat.coprime_one_right _))

/-- The standard Sylow subgroup of `GLₙ(K)` in defining characteristic. -/
def upperUnitriangularSylow : Sylow p (GL ι K) :=
  isPGroup_upperUnitriangularGroup.toSylow (not_dvd_index_upperUnitriangularGroup ι K p)

@[simp]
theorem upperUnitriangularSylow_toSubgroup :
    (upperUnitriangularSylow ι K p).toSubgroup = upperUnitriangularGroup ι K := (rfl)

@[simp]
theorem mem_upperUnitriangularSylow {g : GL ι K} :
    g ∈ upperUnitriangularSylow ι K p ↔ g ∈ upperUnitriangularGroup ι K := (Iff.rfl)

/-- The stabilizer of the standard Sylow subgroup under conjugation is the Borel. -/
theorem stabilizer_upperUnitriangularSylow :
    MulAction.stabilizer (GL ι K) (upperUnitriangularSylow ι K p) =
      upperTriangularGroup ι K := by
  rw [Sylow.stabilizer_eq_normalizer, ← Sylow.coe_coe, upperUnitriangularSylow_toSubgroup,
    normalizer_upperUnitriangularGroup]

/-- There are `q + 1` Sylow subgroups in defining characteristic in `GL₂(𝔽_q)`. -/
theorem natCard_sylow_GL_fin_two :
    Nat.card (Sylow p (GL (Fin 2) K)) = Nat.card K + 1 := by
  let := Fintype.ofFinite K
  rw [(upperUnitriangularSylow (Fin 2) K p).card_eq_index_normalizer,
    ← Sylow.stabilizer_eq_normalizer, stabilizer_upperUnitriangularSylow,
    Nat.card_eq_fintype_card]
  exact GL2Borel.index_eq K

variable [DecidableEq K]

/-- Each point of the projective line determines the Sylow subgroup given by the
unipotent radical of its stabilizer. -/
noncomputable def onePointEquivSylow : OnePoint K ≃ Sylow p (GL (Fin 2) K) :=
  (GL2Borel.quotientEquivOnePoint K).symm.trans <|
    (Subgroup.quotientEquivOfEq (stabilizer_upperUnitriangularSylow (Fin 2) K p).symm).trans
      (quotientStabilizerEquiv _ (upperUnitriangularSylow (Fin 2) K p))

/-- The subgroup at the line spanned by the first column of `g` is `g U g⁻¹`. -/
private theorem onePointEquivSylow_smul_infty (g : GL (Fin 2) K) :
    onePointEquivSylow K p (g • (∞ : OnePoint K)) = g • upperUnitriangularSylow (Fin 2) K p := by
  rw [← GL2Borel.quotientEquivOnePoint_mk, onePointEquivSylow, Equiv.trans_apply,
    Equiv.symm_apply_apply, Equiv.trans_apply, Subgroup.quotientEquivOfEq_mk,
    quotientStabilizerEquiv_mk]

@[simp]
theorem onePointEquivSylow_infty :
    onePointEquivSylow K p ∞ = upperUnitriangularSylow (Fin 2) K p := by
  simpa using onePointEquivSylow_smul_infty K p 1

/-- The correspondence intertwines the projective action with conjugation. -/
@[simp]
theorem onePointEquivSylow_smul (g : GL (Fin 2) K) (x : OnePoint K) :
    onePointEquivSylow K p (g • x) = g • onePointEquivSylow K p x := by
  obtain ⟨q, rfl⟩ := (GL2Borel.quotientEquivOnePoint K).surjective x
  obtain ⟨h, rfl⟩ := QuotientGroup.mk_surjective q
  rw [GL2Borel.quotientEquivOnePoint_mk, ← mul_smul, onePointEquivSylow_smul_infty,
    onePointEquivSylow_smul_infty, mul_smul]

/-- The normalizer of the Sylow subgroup at a point is precisely the point stabilizer. -/
theorem normalizer_onePointEquivSylow (x : OnePoint K) :
    Subgroup.normalizer (onePointEquivSylow K p x : Set (GL (Fin 2) K)) =
      MulAction.stabilizer (GL (Fin 2) K) x := by
  ext g
  rw [← Sylow.smul_eq_iff_mem_normalizer, ← onePointEquivSylow_smul,
    Equiv.apply_eq_iff_eq, MulAction.mem_stabilizer_iff]

/-- A `p`-subgroup fixes a point exactly when it lies in the corresponding radical. -/
theorem mem_fixedPoints_iff_le_onePointEquivSylow {H : Subgroup (GL (Fin 2) K)}
    (hH : IsPGroup p H) (x : OnePoint K) :
    x ∈ MulAction.fixedPoints H (OnePoint K) ↔ H ≤ (onePointEquivSylow K p x).toSubgroup := by
  rw [MulAction.mem_fixedPoints_iff_le_stabilizer, ← normalizer_onePointEquivSylow K p,
    ← Subgroup.sylow_mem_fixedPoints_iff, hH.sylow_mem_fixedPoints_iff]

/-- The inverse correspondence sends a Sylow subgroup to its unique fixed point. -/
theorem fixedPoints_sylow_GL_fin_two (P : Sylow p (GL (Fin 2) K)) :
    MulAction.fixedPoints P.toSubgroup (OnePoint K) = {(onePointEquivSylow K p).symm P} := by
  ext x
  rw [mem_fixedPoints_iff_le_onePointEquivSylow K p P.isPGroup, Set.mem_singleton_iff,
    Equiv.eq_symm_apply, Sylow.ext_iff]
  exact ⟨P.maximal_isPGroup.eq_of_ge (onePointEquivSylow K p x).isPGroup, ge_of_eq⟩

end TauCeti
