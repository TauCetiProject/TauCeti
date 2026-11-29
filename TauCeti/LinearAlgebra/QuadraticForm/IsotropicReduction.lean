/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.QuadraticForm.MaxIsotropic
public import TauCeti.LinearAlgebra.QuadraticForm.OrthogonalQuotient
import TauCeti.LinearAlgebra.Dimension.Submodule
import TauCeti.LinearAlgebra.QuadraticForm.Basic
import TauCeti.LinearAlgebra.SesquilinearForm.Orthogonal

/-!
# Isotropic reduction of maximal isotropic subspaces

For a finite-dimensional totally isotropic subspace `X`, a maximal isotropic subspace `W`
reduces to the image of `W ∩ Xᗮ` in the quadratic space `Xᗮ / X`. Each fibre has a unique
member containing `X`, obtained by pulling the quotient subspace back to the ambient space.
The full fibre consists of the subspaces `W` for which `(W ∩ Xᗮ) + X` equals this lift.

## References

* B. Poonen and E. Rains, *Random maximal isotropic subspaces and Selmer groups*,
  J. Amer. Math. Soc. 25 (2012), §2.1, Remark 2.4.
-/

public section

open Module LinearMap.BilinForm

namespace QuadraticMap

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
  {Q : QuadraticForm R V} {X : Submodule R V}

/-- A maximal isotropic subspace in the orthogonal quotient pulls back to a maximal
isotropic submodule of the original space. This direction needs no nondegeneracy hypothesis. -/
theorem IsMaxIsotropic.map_comap_orthogonalQuotient {hX : Q.IsTotallyIsotropic X}
    {U : Submodule R (Q.polarBilin.SymplecticNormal X)}
    (hU : (Q.orthogonalQuotientForm X hX).IsMaxIsotropic U) :
    Q.IsMaxIsotropic ((U.comap (X.comap (X.orthogonalBilin Q.polarBilin).subtype).mkQ).map
      (X.orthogonalBilin Q.polarBilin).subtype) := by
  let D := X.orthogonalBilin Q.polarBilin
  let p := (X.comap D.subtype).mkQ
  let S := (U.comap p).map D.subtype
  have hXS : X ≤ S := le_map_comap_orthogonalQuotient hX.le_orthogonal_polarBilin U
  have hS : Q.IsTotallyIsotropic S := by
    apply isTotallyIsotropic_iff.mpr
    rintro _ ⟨v, hv, rfl⟩
    exact (Q.orthogonalQuotientForm_mk X hX v).symm.trans (hU.isTotallyIsotropic.apply_eq_zero hv)
  apply isMaxIsotropic_iff.mpr
  refine ⟨hS, le_antisymm (fun v hv ↦ ?_) hS.le_orthogonal_polarBilin⟩
  have hvX : v ∈ D := orthogonal_le hXS hv
  refine ⟨⟨v, hvX⟩, ?_, rfl⟩
  have h := comap_orthogonal_orthogonalQuotientForm hX U
  have horth : U.orthogonalBilin _ = U := hU.orthogonal_polarBilin_eq
  rw [horth] at h
  exact h.symm.le (show (⟨v, hvX⟩ : D) ∈ (orthogonal Q.polarBilin S).comap D.subtype from hv)

/-- Reduction by a maximal isotropic submodule gives the zero module. -/
theorem IsMaxIsotropic.subsingleton_symplecticNormal (hX : Q.IsMaxIsotropic X) :
    Subsingleton (Q.polarBilin.SymplecticNormal X) := by
  apply Submodule.Quotient.subsingleton_iff.mpr
  exact top_unique fun x _ ↦ hX.orthogonal_polarBilin_eq.le x.property

/-- The canonical lift of a maximal isotropic subspace in `Xᗮ / X` is its preimage in `Xᗮ`,
viewed in the ambient space. -/
def isotropicReductionLift (hX : Q.IsTotallyIsotropic X)
    (U : (Q.orthogonalQuotientForm X hX).maxIsotropicSubspaces) : Q.maxIsotropicSubspaces :=
  ⟨_, mem_maxIsotropicSubspaces.mpr
    (mem_maxIsotropicSubspaces.mp U.property).map_comap_orthogonalQuotient⟩

/-- The underlying submodule of the canonical lift is the preimage under the projection. -/
@[simp]
theorem coe_isotropicReductionLift (hX : Q.IsTotallyIsotropic X)
    (U : (Q.orthogonalQuotientForm X hX).maxIsotropicSubspaces) :
    (isotropicReductionLift hX U : Submodule R V) =
      ((U : Submodule R (Q.polarBilin.SymplecticNormal X)).comap
        (X.comap (X.orthogonalBilin Q.polarBilin).subtype).mkQ).map
          (X.orthogonalBilin Q.polarBilin).subtype := (rfl)

section Field

variable {K M : Type*} [Field K] [AddCommGroup M] [Module K M]
  {Q : QuadraticForm K M} {X W : Submodule K M}

section

variable [FiniteDimensional K X]

/-- Reduction by a finite-dimensional totally isotropic subspace preserves maximal isotropy. -/
theorem IsMaxIsotropic.isotropicReductionSubspace (hW : Q.IsMaxIsotropic W)
    (hX : Q.IsTotallyIsotropic X) :
    (Q.orthogonalQuotientForm X hX).IsMaxIsotropic (Q.isotropicReductionSubspace X W) := by
  let D := X.orthogonalBilin Q.polarBilin
  have hself : W.orthogonalBilin Q.polarBilin = W := hW.orthogonal_polarBilin_eq
  have hXD : X ≤ D := hX.le_orthogonal_polarBilin
  have horth : (W ⊓ D).orthogonalBilin Q.polarBilin = W ⊔ X := by
    have hflip := LinearMap.isSymm_iff_eq_flip.mp (isSymm_iff.mp Q.isSymm_polarBilin)
    simpa only [← hflip, hself] using W.orthogonalBilin_inf_orthogonalBilin_flip Q.polarBilin X
  have hp := comap_orthogonal_orthogonalQuotientForm hX (Q.isotropicReductionSubspace X W)
  rw [map_comap_isotropicReductionSubspace, inf_eq_left.mpr hXD, Submodule.orthogonalBilin_sup,
    horth] at hp
  apply isMaxIsotropic_iff.mpr
  refine ⟨hW.isTotallyIsotropic.isotropicReductionSubspace hX, ?_⟩
  ext u
  obtain ⟨v, rfl⟩ := (X.comap D.subtype).mkQ_surjective u
  change v ∈ (Submodule.orthogonalBilin _ _).comap _ ↔ Submodule.Quotient.mk v ∈ _
  rw [hp, Submodule.mem_comap, mk_mem_isotropicReductionSubspace_iff]
  rw [sup_comm W X, sup_inf_assoc_of_le W hXD, sup_comm]
  rfl

/-- The isotropic reduction map on actual maximal isotropic subspaces. -/
def isotropicReduction (hX : Q.IsTotallyIsotropic X)
    (W : Q.maxIsotropicSubspaces) : (Q.orthogonalQuotientForm X hX).maxIsotropicSubspaces :=
  ⟨Q.isotropicReductionSubspace X W, mem_maxIsotropicSubspaces.mpr
    ((mem_maxIsotropicSubspaces.mp W.property).isotropicReductionSubspace hX)⟩

/-- The underlying subspace of isotropic reduction is the quotient image of `W ∩ Xᗮ`. -/
@[simp]
theorem coe_isotropicReduction
    (hX : Q.IsTotallyIsotropic X) (W : Q.maxIsotropicSubspaces) :
    (isotropicReduction hX W : Submodule K (Q.polarBilin.SymplecticNormal X)) =
      Q.isotropicReductionSubspace X W :=
  (rfl)

/-- Reducing the canonical lift recovers the given maximal isotropic subspace. -/
@[simp]
theorem isotropicReduction_isotropicReductionLift (hX : Q.IsTotallyIsotropic X)
    (U : (Q.orthogonalQuotientForm X hX).maxIsotropicSubspaces) :
    isotropicReduction hX (isotropicReductionLift hX U) = U := by
  apply Subtype.ext
  simp only [coe_isotropicReduction, coe_isotropicReductionLift,
    isotropicReductionSubspace_map_comap]

/-- The fibre over `U` consists of the maximal isotropics `W` for which
`(W ∩ Xᗮ) + X` equals the underlying submodule of the canonical lift of `U`. -/
theorem isotropicReduction_eq_iff (hX : Q.IsTotallyIsotropic X) (W : Q.maxIsotropicSubspaces)
    (U : (Q.orthogonalQuotientForm X hX).maxIsotropicSubspaces) :
    isotropicReduction hX W = U ↔
      ((W : Submodule K M) ⊓ X.orthogonalBilin Q.polarBilin) ⊔ X = isotropicReductionLift hX U := by
  have hXD : X ≤ X.orthogonalBilin Q.polarBilin := hX.le_orthogonal_polarBilin
  have hinj : Function.Injective (isotropicReductionLift hX) :=
    Function.LeftInverse.injective (isotropicReduction_isotropicReductionLift hX)
  rw [← hinj.eq_iff, Subtype.ext_iff]
  conv_lhs =>
    rw [coe_isotropicReductionLift, coe_isotropicReduction, map_comap_isotropicReductionSubspace,
      inf_eq_left.mpr hXD]

/-- Each quotient maximal isotropic has a unique maximal isotropic lift containing `X`. -/
theorem existsUnique_le_and_isotropicReduction_eq (hX : Q.IsTotallyIsotropic X)
    (U : (Q.orthogonalQuotientForm X hX).maxIsotropicSubspaces) :
    ∃! W : Q.maxIsotropicSubspaces, X ≤ (W : Submodule K M) ∧ isotropicReduction hX W = U := by
  refine ⟨isotropicReductionLift hX U,
    ⟨le_map_comap_orthogonalQuotient hX.le_orthogonal_polarBilin U,
      isotropicReduction_isotropicReductionLift hX U⟩, ?_⟩
  rintro W ⟨hXW, heq⟩
  apply Subtype.ext
  have hW := (mem_maxIsotropicSubspaces.mp W.property).isTotallyIsotropic
  rw [← hW.map_comap_isotropicReductionSubspace_of_le hXW]
  rw [← coe_isotropicReduction hX, heq, coe_isotropicReductionLift]

/-- Isotropic reduction is surjective on maximal isotropic subspaces. -/
theorem isotropicReduction_surjective (hX : Q.IsTotallyIsotropic X) :
    Function.Surjective (isotropicReduction hX) :=
  Function.RightInverse.surjective (isotropicReduction_isotropicReductionLift hX)

/-- A weakly metabolic space remains weakly metabolic after isotropic reduction. -/
theorem IsWeaklyMetabolic.orthogonalQuotientForm (hQ : Q.IsWeaklyMetabolic)
    (hX : Q.IsTotallyIsotropic X) : (Q.orthogonalQuotientForm X hX).IsWeaklyMetabolic := by
  obtain ⟨W, hW⟩ := hQ.exists_isMaxIsotropic
  apply isWeaklyMetabolic_iff.mpr
  exact ⟨nondegenerate_polarBilin_orthogonalQuotientForm hQ.nondegenerate_polarBilin hX,
    ⟨_, hW.isotropicReductionSubspace hX⟩⟩

end

variable [FiniteDimensional K M]

/-- In finite dimension, reduction lowers the dimension of a maximal isotropic
subspace by `dim X`. -/
theorem finrank_isotropicReduction (hX : Q.IsTotallyIsotropic X)
    (W : Q.maxIsotropicSubspaces) :
    finrank K (isotropicReduction hX W : Submodule K (Q.polarBilin.SymplecticNormal X)) =
      finrank K (W : Submodule K M) - finrank K X := by
  let U : Submodule K (Q.polarBilin.SymplecticNormal X) := isotropicReduction hX W
  let D := X.comap (X.orthogonalBilin Q.polarBilin).subtype
  let S := (U.comap D.mkQ).map (X.orthogonalBilin Q.polarBilin).subtype
  have hS : Q.IsMaxIsotropic S :=
    (mem_maxIsotropicSubspaces.mp (isotropicReduction hX W).property).map_comap_orthogonalQuotient
  have hdim (T : Submodule K M) (hT : Q.IsMaxIsotropic T) :
      finrank K T + finrank K T = finrank K M + finrank K (orthogonal Q.polarBilin ⊤) := by
    have hrad : orthogonal Q.polarBilin ⊤ ≤ T :=
      hT.orthogonal_polarBilin_eq ▸ orthogonal_le le_top
    have hd := finrank_add_finrank_orthogonal Q.isRefl_polarBilin T
    rw [hT.orthogonal_polarBilin_eq, inf_eq_right.mpr hrad] at hd
    exact hd
  have hXD : X ≤ X.orthogonalBilin Q.polarBilin := hX.le_orthogonal_polarBilin
  have hpre := LinearMap.finrank_comap_of_surjective D.mkQ_surjective U
  rw [Submodule.ker_mkQ, (Submodule.comapSubtypeEquivOfLe hXD).finrank_eq] at hpre
  have hmap := Submodule.finrank_map_subtype_eq (X.orthogonalBilin Q.polarBilin) (U.comap D.mkQ)
  have h₁ := hdim S hS
  have h₂ := hdim W (mem_maxIsotropicSubspaces.mp W.property)
  change finrank K S = _ at hmap
  change finrank K U = _
  rw [hmap, hpre] at h₁
  apply Nat.eq_sub_of_add_eq
  simpa only [← two_mul, Nat.mul_right_inj (by decide : 2 ≠ 0)] using h₁.trans (h₂.symm)

/-- In ambient dimension `2n` with trivial quadratic radical, a reduced maximal
isotropic subspace has dimension `n - dim X`. -/
theorem finrank_isotropicReduction_of_finrank_eq_two_mul (hQ : Q.radical = ⊥)
    (hX : Q.IsTotallyIsotropic X) {n : ℕ} (hM : finrank K M = 2 * n)
    (W : Q.maxIsotropicSubspaces) :
    finrank K (isotropicReduction hX W : Submodule K (Q.polarBilin.SymplecticNormal X)) =
      n - finrank K X := by
  have hW := (mem_maxIsotropicSubspaces.mp W.property).two_mul_finrank_eq hQ
  rw [finrank_isotropicReduction hX, Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) (hW.trans hM)]

end Field

end QuadraticMap
