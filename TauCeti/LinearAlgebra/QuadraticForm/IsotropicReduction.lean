/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.QuadraticForm.MaxIsotropic.Basic
public import TauCeti.LinearAlgebra.QuadraticForm.Orthogonal.IteratedQuotient
import TauCeti.LinearAlgebra.QuadraticForm.Basic
import TauCeti.LinearAlgebra.SesquilinearForm.Orthogonal
import TauCeti.LinearAlgebra.Submodule.Compl

/-!
# Isotropic reduction of maximal isotropic subspaces

For a finite-dimensional totally isotropic subspace `X`, a maximal isotropic subspace `W`
reduces to the image of `W ∩ Xᗮ` in the quadratic space `Xᗮ / X`. Each fibre has a unique
member containing `X`, obtained by pulling the quotient subspace back to the ambient space.
Over a commutative ring, reduction and lift give a bijection on maximal isotropics containing
`X`. The full fibre over a field consists of the subspaces `W` for which `(W ∩ Xᗮ) + X`
equals this lift. Each member `Z` of the fibre meets the lift in `Z ∩ Xᗮ`; when `X` is a line,
every member other than the lift meets it in a complement of `X`. For `X` inside a maximal
isotropic `W`, reduction lowers the dimension of `Z ∩ W` by `dim (Z ∩ X)`.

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
  have hXS : X ≤ S := LinearMap.le_map_comap_symplecticNormal hX.le_orthogonal_polarBilin U
  have hS : Q.IsTotallyIsotropic S :=
    isTotallyIsotropic_map_comap_orthogonalQuotient hU.isTotallyIsotropic
  apply isMaxIsotropic_iff.mpr
  refine ⟨hS, le_antisymm (fun v hv ↦ ?_) hS.le_orthogonal_polarBilin⟩
  have hvX : v ∈ D := orthogonal_le hXS hv
  refine ⟨⟨v, hvX⟩, ?_, rfl⟩
  have h := comap_orthogonal_orthogonalQuotientForm hX U
  have horth : U.orthogonalBilin _ = U := hU.orthogonal_polarBilin_eq
  rw [horth] at h
  rw [h, SetLike.mem_coe, Submodule.mem_comap, Submodule.subtype_apply]
  exact hv

/-- Reduction by a maximal isotropic submodule gives the zero module. -/
theorem IsMaxIsotropic.subsingleton_symplecticNormal (hX : Q.IsMaxIsotropic X) :
    Subsingleton (Q.polarBilin.SymplecticNormal X) :=
  LinearMap.subsingleton_symplecticNormal_iff_orthogonalBilin_le.mpr hX.orthogonal_polarBilin_eq.le

/-- The canonical lift of a maximal isotropic subspace in `Xᗮ / X` is its preimage in `Xᗮ`,
viewed in the ambient space. -/
def isotropicReductionLift (Q : QuadraticForm R V) (hX : Q.IsTotallyIsotropic X)
    (U : (Q.orthogonalQuotientForm X hX).maxIsotropicSubspaces) : Q.maxIsotropicSubspaces :=
  ⟨_, mem_maxIsotropicSubspaces.mpr
    (mem_maxIsotropicSubspaces.mp U.property).map_comap_orthogonalQuotient⟩

/-- The underlying submodule of the canonical lift is the preimage under the projection. -/
@[simp]
theorem coe_isotropicReductionLift (hX : Q.IsTotallyIsotropic X)
    (U : (Q.orthogonalQuotientForm X hX).maxIsotropicSubspaces) :
    (Q.isotropicReductionLift hX U : Submodule R V) =
      ((U : Submodule R (Q.polarBilin.SymplecticNormal X)).comap
        (X.comap (X.orthogonalBilin Q.polarBilin).subtype).mkQ).map
          (X.orthogonalBilin Q.polarBilin).subtype := (rfl)

/-- The canonical lift of every quotient maximal isotropic contains the reducing submodule. -/
theorem le_isotropicReductionLift (hX : Q.IsTotallyIsotropic X)
    (U : (Q.orthogonalQuotientForm X hX).maxIsotropicSubspaces) :
    X ≤ (Q.isotropicReductionLift hX U : Submodule R V) := by
  rw [coe_isotropicReductionLift]
  exact LinearMap.le_map_comap_symplecticNormal hX.le_orthogonal_polarBilin U

/-- The canonical lift of every quotient maximal isotropic lies in `Xᗮ`. -/
theorem isotropicReductionLift_le_orthogonalBilin (hX : Q.IsTotallyIsotropic X)
    (U : (Q.orthogonalQuotientForm X hX).maxIsotropicSubspaces) :
    (Q.isotropicReductionLift hX U : Submodule R V) ≤ X.orthogonalBilin Q.polarBilin :=
  (mem_maxIsotropicSubspaces.mp (Q.isotropicReductionLift hX U).property).isTotallyIsotropic
    |>.le_orthogonal_polarBilin.trans
      (Submodule.orthogonalBilin_le (le_isotropicReductionLift hX U))

/-- A maximal isotropic containing `X` reduces to a maximal isotropic over any commutative ring. -/
theorem IsMaxIsotropic.symplecticNormalSubmodule_of_le {W : Submodule R V}
    (hW : Q.IsMaxIsotropic W) (hXW : X ≤ W) :
    (Q.orthogonalQuotientForm X (hW.isTotallyIsotropic.mono hXW)).IsMaxIsotropic
      (Q.polarBilin.symplecticNormalSubmodule X W) := by
  let D := X.orthogonalBilin Q.polarBilin
  let p := (X.comap D.subtype).mkQ
  let U := Q.polarBilin.symplecticNormalSubmodule X W
  have hself : W.orthogonalBilin Q.polarBilin = W := hW.orthogonal_polarBilin_eq
  have hpre := hW.isTotallyIsotropic.map_comap_symplecticNormalSubmodule_of_le hXW
  refine isMaxIsotropic_iff.mpr ⟨hW.isTotallyIsotropic.symplecticNormalSubmodule _, ?_⟩
  apply Submodule.comap_injective_of_surjective (X.comap D.subtype).mkQ_surjective
  rw [orthogonal, comap_orthogonal_orthogonalQuotientForm, hpre, hself]
  have hp := Submodule.comap_map_eq_of_injective D.subtype_injective (U.comap p)
  rwa [hpre] at hp

/-- Reduction gives a bijection from the maximal isotropics containing `X` to those in
the orthogonal quotient. Its inverse is the canonical lift. -/
def isotropicReductionEquiv (Q : QuadraticForm R V) (hX : Q.IsTotallyIsotropic X) :
    {W : Q.maxIsotropicSubspaces // X ≤ (W : Submodule R V)} ≃
      (Q.orthogonalQuotientForm X hX).maxIsotropicSubspaces where
  toFun W := ⟨_, mem_maxIsotropicSubspaces.mpr
    ((mem_maxIsotropicSubspaces.mp W.val.property).symplecticNormalSubmodule_of_le W.property)⟩
  invFun U := ⟨Q.isotropicReductionLift hX U, le_isotropicReductionLift hX U⟩
  left_inv W := by
    have hW := (mem_maxIsotropicSubspaces.mp W.val.property).isTotallyIsotropic
    exact Subtype.ext (Subtype.ext (hW.map_comap_symplecticNormalSubmodule_of_le W.property))
  right_inv U := Subtype.ext (Q.polarBilin.symplecticNormalSubmodule_map_comap X U)

/-- On submodules, the reduction equivalence sends `W` to the image of its restriction to `Xᗮ`. -/
@[simp]
theorem coe_isotropicReductionEquiv_apply (hX : Q.IsTotallyIsotropic X)
    (W : {W : Q.maxIsotropicSubspaces // X ≤ (W : Submodule R V)}) :
    (Q.isotropicReductionEquiv hX W : Submodule R (Q.polarBilin.SymplecticNormal X)) =
      Q.polarBilin.symplecticNormalSubmodule X W.val := (rfl)

/-- The inverse reduction equivalence pulls each maximal isotropic back to the ambient module. -/
@[simp]
theorem coe_isotropicReductionEquiv_symm_apply (hX : Q.IsTotallyIsotropic X)
    (U : (Q.orthogonalQuotientForm X hX).maxIsotropicSubspaces) :
    ((Q.isotropicReductionEquiv hX).symm U).val = Q.isotropicReductionLift hX U := (rfl)

section Field

variable {K M : Type*} [Field K] [AddCommGroup M] [Module K M]
  {Q : QuadraticForm K M} {X Y W : Submodule K M}

section

variable [FiniteDimensional K X]

/-- Reduction by a finite-dimensional totally isotropic subspace preserves maximal isotropy. -/
theorem IsMaxIsotropic.symplecticNormalSubmodule (hW : Q.IsMaxIsotropic W)
    (hX : Q.IsTotallyIsotropic X) :
    (Q.orthogonalQuotientForm X hX).IsMaxIsotropic
      (Q.polarBilin.symplecticNormalSubmodule X W) := by
  let D := X.orthogonalBilin Q.polarBilin
  have hself : W.orthogonalBilin Q.polarBilin = W := hW.orthogonal_polarBilin_eq
  have hXD : X ≤ D := hX.le_orthogonal_polarBilin
  have horth : (W ⊓ D).orthogonalBilin Q.polarBilin = W ⊔ X := by
    simpa only [Q.flip_polarBilin, hself] using
      W.orthogonalBilin_inf_orthogonalBilin_flip Q.polarBilin X
  have hp := comap_orthogonal_orthogonalQuotientForm hX
    (Q.polarBilin.symplecticNormalSubmodule X W)
  rw [LinearMap.map_comap_symplecticNormalSubmodule, inf_eq_left.mpr hXD,
    Submodule.orthogonalBilin_sup, horth] at hp
  apply isMaxIsotropic_iff.mpr
  refine ⟨hW.isTotallyIsotropic.symplecticNormalSubmodule hX, ?_⟩
  apply Submodule.comap_injective_of_surjective (X.comap D.subtype).mkQ_surjective
  rw [orthogonal, hp]
  ext v
  simp only [Submodule.mem_comap, Submodule.mem_inf, Submodule.subtype_apply, Submodule.mkQ_apply]
  rw [and_iff_left v.property, LinearMap.mk_mem_symplecticNormalSubmodule_iff_of_le hXD]

/-- The isotropic reduction map on actual maximal isotropic subspaces. -/
def isotropicReduction (Q : QuadraticForm K M) (hX : Q.IsTotallyIsotropic X)
    (W : Q.maxIsotropicSubspaces) : (Q.orthogonalQuotientForm X hX).maxIsotropicSubspaces :=
  ⟨Q.polarBilin.symplecticNormalSubmodule X W, mem_maxIsotropicSubspaces.mpr
    ((mem_maxIsotropicSubspaces.mp W.property).symplecticNormalSubmodule hX)⟩

/-- The underlying subspace of isotropic reduction is the quotient image of `W ∩ Xᗮ`. -/
@[simp]
theorem coe_isotropicReduction
    (hX : Q.IsTotallyIsotropic X) (W : Q.maxIsotropicSubspaces) :
    (Q.isotropicReduction hX W : Submodule K (Q.polarBilin.SymplecticNormal X)) =
      Q.polarBilin.symplecticNormalSubmodule X W :=
  (rfl)

/-- On a maximal isotropic containing `X`, isotropic reduction agrees with the reduction
equivalence over the base ring. -/
theorem isotropicReduction_eq_isotropicReductionEquiv (hX : Q.IsTotallyIsotropic X)
    (W : Q.maxIsotropicSubspaces) (hXW : X ≤ (W : Submodule K M)) :
    Q.isotropicReduction hX W = Q.isotropicReductionEquiv hX ⟨W, hXW⟩ := (rfl)

/-- Reducing the canonical lift recovers the given maximal isotropic subspace. -/
@[simp]
theorem isotropicReduction_isotropicReductionLift (hX : Q.IsTotallyIsotropic X)
    (U : (Q.orthogonalQuotientForm X hX).maxIsotropicSubspaces) :
    Q.isotropicReduction hX (Q.isotropicReductionLift hX U) = U := by
  rw [isotropicReduction_eq_isotropicReductionEquiv hX _ (le_isotropicReductionLift hX U)]
  exact (Q.isotropicReductionEquiv hX).apply_symm_apply U

/-- Lifting the reduction recovers any maximal isotropic containing `X`. -/
@[simp]
theorem isotropicReductionLift_isotropicReduction_of_le (hX : Q.IsTotallyIsotropic X)
    (W : Q.maxIsotropicSubspaces) (hXW : X ≤ (W : Submodule K M)) :
    Q.isotropicReductionLift hX (Q.isotropicReduction hX W) = W := by
  rw [isotropicReduction_eq_isotropicReductionEquiv hX W hXW,
    ← coe_isotropicReductionEquiv_symm_apply, Equiv.symm_apply_apply]

/-- The fibre over `U` consists of the maximal isotropics `W` for which
`(W ∩ Xᗮ) + X` equals the underlying submodule of the canonical lift of `U`. -/
theorem isotropicReduction_eq_iff (hX : Q.IsTotallyIsotropic X) (W : Q.maxIsotropicSubspaces)
    (U : (Q.orthogonalQuotientForm X hX).maxIsotropicSubspaces) :
    Q.isotropicReduction hX W = U ↔
      ((W : Submodule K M) ⊓ X.orthogonalBilin Q.polarBilin) ⊔ X =
        Q.isotropicReductionLift hX U := by
  have hXD : X ≤ X.orthogonalBilin Q.polarBilin := hX.le_orthogonal_polarBilin
  have hinj : Function.Injective (Q.isotropicReductionLift hX) :=
    Function.LeftInverse.injective (isotropicReduction_isotropicReductionLift hX)
  rw [← hinj.eq_iff, Subtype.ext_iff]
  conv_lhs =>
    rw [coe_isotropicReductionLift, coe_isotropicReduction,
      LinearMap.map_comap_symplecticNormalSubmodule, inf_eq_left.mpr hXD]

/-- A maximal isotropic `Z` in the fibre over `U` meets the canonical lift of `U` in
`Z ∩ Xᗮ`. -/
theorem isotropicReductionLift_inf_eq_inf_orthogonalBilin (hX : Q.IsTotallyIsotropic X)
    {U : (Q.orthogonalQuotientForm X hX).maxIsotropicSubspaces} {Z : Q.maxIsotropicSubspaces}
    (hZ : Q.isotropicReduction hX Z = U) :
    (Q.isotropicReductionLift hX U : Submodule K M) ⊓ Z =
      (Z : Submodule K M) ⊓ X.orthogonalBilin Q.polarBilin := by
  have h := (isotropicReduction_eq_iff hX Z U).mp hZ
  exact le_antisymm
    (le_inf inf_le_right (inf_le_left.trans (isotropicReductionLift_le_orthogonalBilin hX U)))
    (le_inf (le_sup_left.trans h.le) inf_le_left)

/-- When `X` is a line, a member `Z` of the fibre over `U` other than the canonical lift `W` of
`U` meets `W` in a complement of `X` in `W`. -/
theorem isCompl_comap_of_isotropicReduction_eq (hX : Q.IsTotallyIsotropic X)
    (hX1 : finrank K X = 1) {U : (Q.orthogonalQuotientForm X hX).maxIsotropicSubspaces}
    {Z : Q.maxIsotropicSubspaces} (hZ : Q.isotropicReduction hX Z = U)
    (hZW : Z ≠ Q.isotropicReductionLift hX U) :
    IsCompl (X.comap (Q.isotropicReductionLift hX U : Submodule K M).subtype)
      ((Z : Submodule K M).comap (Q.isotropicReductionLift hX U : Submodule K M).subtype) := by
  have hXZ : ¬ X ≤ Z := fun hXZ ↦ hZW <|
    (isotropicReductionLift_isotropicReduction_of_le hX Z hXZ).symm.trans
      (congrArg (Q.isotropicReductionLift hX) hZ)
  rw [Submodule.isCompl_comap_subtype_iff, inf_eq_right.mpr (le_isotropicReductionLift hX U),
    isotropicReductionLift_inf_eq_inf_orthogonalBilin hX hZ]
  refine ⟨((Submodule.isAtom_iff_finrank_eq_one.mpr hX1).not_le_iff_disjoint.mp hXZ).mono_right
    inf_le_left, ?_⟩
  rw [sup_comm, (isotropicReduction_eq_iff hX Z U).mp hZ]

/-- Each quotient maximal isotropic has a unique maximal isotropic lift containing `X`. -/
theorem existsUnique_le_and_isotropicReduction_eq (hX : Q.IsTotallyIsotropic X)
    (U : (Q.orthogonalQuotientForm X hX).maxIsotropicSubspaces) :
    ∃! W : Q.maxIsotropicSubspaces, X ≤ (W : Submodule K M) ∧ Q.isotropicReduction hX W = U := by
  refine ⟨Q.isotropicReductionLift hX U,
    ⟨le_isotropicReductionLift hX U, isotropicReduction_isotropicReductionLift hX U⟩, ?_⟩
  rintro W ⟨hXW, rfl⟩
  exact (isotropicReductionLift_isotropicReduction_of_le hX W hXW).symm

/-- Isotropic reduction is surjective on maximal isotropic subspaces. -/
theorem isotropicReduction_surjective (hX : Q.IsTotallyIsotropic X) :
    Function.Surjective (Q.isotropicReduction hX) :=
  Function.RightInverse.surjective (isotropicReduction_isotropicReductionLift hX)

/-- Reduction by a finite-dimensional totally isotropic subspace preserves weak metabolicity. -/
theorem IsWeaklyMetabolic.orthogonalQuotientForm (hQ : Q.IsWeaklyMetabolic)
    (hX : Q.IsTotallyIsotropic X) : (Q.orthogonalQuotientForm X hX).IsWeaklyMetabolic := by
  obtain ⟨W, hW⟩ := hQ.exists_isMaxIsotropic
  apply isWeaklyMetabolic_iff.mpr
  refine ⟨(nondegenerate_polarBilin_orthogonalQuotientForm_iff hX).2 ?_,
    ⟨_, hW.symplecticNormalSubmodule hX⟩⟩
  rw [LinearMap.separatingLeft_iff_ker_eq_bot.mp hQ.nondegenerate_polarBilin.1]
  exact bot_le

end

/-- Transport under the canonical isometry identifies reduction by zero with the identity. -/
@[simp]
theorem orthogonalQuotientBotIsometry_maxIsotropicSubspacesEquiv_isotropicReduction
    (W : Q.maxIsotropicSubspaces) :
    Q.orthogonalQuotientBotIsometry.maxIsotropicSubspacesEquiv
      (Q.isotropicReduction isTotallyIsotropic_bot W) = W := by
  let D := (⊥ : Submodule K M).orthogonalBilin Q.polarBilin
  have hcomp : Q.orthogonalQuotientBotIsometry.toLinearMap.comp
      ((⊥ : Submodule K M).comap D.subtype).mkQ = D.subtype := by
    ext v
    exact Q.orthogonalQuotientBotIsometry_mk v
  apply Subtype.ext
  rw [IsometryEquiv.coe_maxIsotropicSubspacesEquiv_apply, coe_isotropicReduction,
    LinearMap.symplecticNormalSubmodule_eq_map, ← Submodule.map_comp, hcomp,
    Submodule.map_comap_subtype]
  simp only [D, Submodule.orthogonalBilin_bot, top_inf_eq]

/-- Isotropic reduction by nested subspaces composes, after identifying the orthogonal
quotients. The ambient space need not be nondegenerate or finite-dimensional. -/
@[simp]
theorem isotropicReduction_isotropicReduction [FiniteDimensional K X] [FiniteDimensional K Y]
    (hY : Q.IsTotallyIsotropic Y) (hXY : X ≤ Y) (W : Q.maxIsotropicSubspaces) :
    (Q.orthogonalQuotientForm X (hY.mono hXY)).isotropicReduction
      (hY.symplecticNormalSubmodule (hY.mono hXY)) (Q.isotropicReduction (hY.mono hXY) W) =
      (hY.orthogonalQuotientTowerIsometry hXY).maxIsotropicSubspacesEquiv
        (Q.isotropicReduction hY W) := by
  apply Subtype.ext
  simp only [coe_isotropicReduction, IsometryEquiv.coe_maxIsotropicSubspacesEquiv_apply,
    hY.map_orthogonalQuotientTowerIsometry_symplecticNormalSubmodule hXY]

variable [FiniteDimensional K M]

/-- In a finite-dimensional weakly metabolic space, reduction by a totally isotropic `X` lowers the
dimension by `2 dim X`. -/
theorem IsWeaklyMetabolic.finrank_symplecticNormal_add_two_mul_finrank (hQ : Q.IsWeaklyMetabolic)
    (hX : Q.IsTotallyIsotropic X) :
    finrank K (Q.polarBilin.SymplecticNormal X) + 2 * finrank K X = finrank K M :=
  LinearMap.finrank_symplecticNormal_add_two_mul_finrank
    (LinearMap.ker_eq_bot.mp (LinearMap.separatingLeft_iff_ker_eq_bot.mp
      hQ.nondegenerate_polarBilin.1)) (finrank_self K) hX.le_orthogonal_polarBilin

/-- In finite dimension, reduction lowers the dimension of a maximal isotropic
subspace by `dim X`. -/
theorem finrank_isotropicReduction (hX : Q.IsTotallyIsotropic X)
    (W : Q.maxIsotropicSubspaces) :
    finrank K (Q.isotropicReduction hX W : Submodule K (Q.polarBilin.SymplecticNormal X)) =
      finrank K (W : Submodule K M) - finrank K X := by
  let U := Q.isotropicReduction hX W
  have hlift : finrank K (Q.isotropicReductionLift hX U : Submodule K M) =
      finrank K U.val + finrank K X :=
    LinearMap.finrank_map_comap_symplecticNormal hX.le_orthogonal_polarBilin U.val
  have hU := mem_maxIsotropicSubspaces.mp (Q.isotropicReductionLift hX U).property
  have h₁ := hU.two_mul_finrank_eq_finrank_add_finrank_ker
  have h₂ := (mem_maxIsotropicSubspaces.mp W.property).two_mul_finrank_eq_finrank_add_finrank_ker
  rw [hlift] at h₁
  exact Nat.eq_sub_of_add_eq (Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) (h₁.trans h₂.symm))

/-- Passing from reduction by `X` to reduction by `Y` costs `dim Y - dim X` dimensions. -/
theorem finrank_isotropicReduction_of_le (hY : Q.IsTotallyIsotropic Y) (hXY : X ≤ Y)
    (W : Q.maxIsotropicSubspaces) :
    finrank K (Q.isotropicReduction hY W).val =
      finrank K (Q.isotropicReduction (hY.mono hXY) W).val - (finrank K Y - finrank K X) := by
  rw [finrank_isotropicReduction, finrank_isotropicReduction]
  have := Submodule.finrank_mono hXY
  omega

/-- Reducing by a totally isotropic `X ≤ W`, with `W` maximal isotropic, lowers the dimension of
the intersection of a maximal isotropic `Z` with `W` by `dim (Z ∩ X)`. -/
theorem finrank_isotropicReduction_inf_add_finrank_inf
    (hX : Q.IsTotallyIsotropic X) {W : Q.maxIsotropicSubspaces} (hXW : X ≤ (W : Submodule K M))
    (Z : Q.maxIsotropicSubspaces) :
    finrank K ↥((Q.isotropicReduction hX Z : Submodule K (Q.polarBilin.SymplecticNormal X)) ⊓
        Q.isotropicReduction hX W) + finrank K ↥((Z : Submodule K M) ⊓ X) =
      finrank K ↥((Z : Submodule K M) ⊓ W) := by
  rw [coe_isotropicReduction, coe_isotropicReduction]
  exact LinearMap.finrank_symplecticNormalSubmodule_inf_add_finrank_inf hXW
    ((mem_maxIsotropicSubspaces.mp W.property).isTotallyIsotropic.le_orthogonal_polarBilin.trans
      (Submodule.orthogonalBilin_le hXW)) Z

/-- In ambient dimension `2n` with trivial quadratic radical, a reduced maximal
isotropic subspace has dimension `n - dim X`. -/
theorem finrank_isotropicReduction_of_finrank_eq_two_mul (hQ : Q.radical = ⊥)
    (hX : Q.IsTotallyIsotropic X) {n : ℕ} (hM : finrank K M = 2 * n)
    (W : Q.maxIsotropicSubspaces) :
    finrank K (Q.isotropicReduction hX W : Submodule K (Q.polarBilin.SymplecticNormal X)) =
      n - finrank K X := by
  have hW := (mem_maxIsotropicSubspaces.mp W.property).two_mul_finrank_eq hQ
  rw [finrank_isotropicReduction hX, Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) (hW.trans hM)]

end Field

end QuadraticMap
