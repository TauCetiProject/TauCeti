/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Sylow
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.ProjectiveLine
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperUnitriangular.Normalizer
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperUnitriangular.Card
import TauCeti.LinearAlgebra.Matrix.UnitriangularP
import TauCeti.GroupTheory.GroupAction.Transitive
import TauCeti.GroupTheory.GroupAction.Hom
import Mathlib.GroupTheory.GroupAction.FixedPoints

/-!
# Sylow subgroups of general linear groups in defining characteristic

Over a finite field of characteristic `p`, the upper-unitriangular group is a Sylow
`p`-subgroup and its normalizer is the upper-triangular group. In dimension two this
identifies Sylow subgroups equivariantly with points of the projective line. The subgroup
at a point is the unipotent radical of its stabilizer, so counting these subgroups gives
`q + 1` over a field of order `q`.

## References

* J.-P. Serre, *Propriétés galoisiennes des points d'ordre fini des courbes elliptiques*,
  Invent. Math. 15 (1972), 259–331, §2.3, p. 280.
-/

public section

open Matrix OnePoint

namespace TauCeti

variable (ι : Type*) [Fintype ι] [LinearOrder ι]

variable (K : Type*) [Field K] [Finite K] (p : ℕ) [CharP K p]

/-- The standard Sylow subgroup of `GLₙ(K)` in defining characteristic. -/
def upperUnitriangularSylow : Sylow p (GL ι K) :=
  haveI : Fact p.Prime := ⟨CharP.char_is_prime K p⟩
  (isPGroup_upperUnitriangularGroup (by simp)).toSylow
    (not_dvd_index_upperUnitriangularGroup ι K p)

@[simp]
theorem upperUnitriangularSylow_toSubgroup :
    (upperUnitriangularSylow ι K p).toSubgroup = upperUnitriangularGroup ι K := by
  simp only [upperUnitriangularSylow, IsPGroup.toSylow_coe]

@[simp]
theorem mem_upperUnitriangularSylow {g : GL ι K} :
    g ∈ upperUnitriangularSylow ι K p ↔ g ∈ upperUnitriangularGroup ι K := by
  simp only [upperUnitriangularSylow, IsPGroup.mem_toSylow]

/-- The stabilizer of the standard Sylow subgroup under conjugation is the Borel. -/
theorem stabilizer_upperUnitriangularSylow :
    MulAction.stabilizer (GL ι K) (upperUnitriangularSylow ι K p) =
      upperTriangularGroup ι K := by
  rw [Sylow.stabilizer_eq_normalizer, ← Sylow.coe_coe, upperUnitriangularSylow_toSubgroup,
    normalizer_upperUnitriangularGroup]

/-- There are `q + 1` Sylow subgroups in defining characteristic in `GL₂(𝔽_q)`. -/
theorem natCard_sylow_GL_fin_two :
    Nat.card (Sylow p (GL (Fin 2) K)) = Nat.card K + 1 := by
  have : Fact p.Prime := ⟨CharP.char_is_prime K p⟩
  let := Fintype.ofFinite K
  rw [(upperUnitriangularSylow (Fin 2) K p).card_eq_index_normalizer,
    ← Sylow.stabilizer_eq_normalizer, stabilizer_upperUnitriangularSylow,
    Nat.card_eq_fintype_card]
  exact GL2Borel.index_eq K

variable [DecidableEq K]

/-- Each point of the projective line determines the Sylow subgroup given by the
unipotent radical of its stabilizer. -/
noncomputable def onePointEquivSylow : OnePoint K ≃ Sylow p (GL (Fin 2) K) :=
  haveI : Fact p.Prime := ⟨CharP.char_is_prime K p⟩
  (GL2Borel.quotientEquivOnePoint K).symm.trans <|
    (Subgroup.quotientEquivOfEq (stabilizer_upperUnitriangularSylow (Fin 2) K p).symm).trans
      (quotientStabilizerEquiv _ (upperUnitriangularSylow (Fin 2) K p))

/-- The subgroup at the line spanned by the first column of `g` is `g U g⁻¹`. -/
private theorem onePointEquivSylow_smul_infty (g : GL (Fin 2) K) :
    onePointEquivSylow K p (g • (∞ : OnePoint K)) = g • upperUnitriangularSylow (Fin 2) K p := by
  have : Fact p.Prime := ⟨CharP.char_is_prime K p⟩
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
  rw [← Sylow.stabilizer_eq_normalizer]
  exact MulAction.stabilizer_eq_of_injective (onePointEquivSylow K p)
    (onePointEquivSylow K p).injective (onePointEquivSylow_smul K p · x)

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
