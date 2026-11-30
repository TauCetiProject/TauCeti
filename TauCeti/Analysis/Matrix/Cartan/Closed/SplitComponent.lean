/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.Cartan.Closed.Basic
public import TauCeti.Analysis.Matrix.Frobenius
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Analysis.SpecialFunctions.Exponential
import TauCeti.Topology.Algebra.Group.PositiveCharacterKernel

/-!
# The split component of a closed self-adjoint linear group

Let `H` be a **self-adjoint closed linear group** (`Subgroup.IsSelfAdjointLinearGroup`), i.e., a
closed subgroup of `GL(n, 𝕜)` (for `𝕜 = ℝ` or `ℂ`) stable under the conjugate transpose `g ↦ gᴴ`
(the transpose when `𝕜 = ℝ`) and having finitely many connected components. By
`Subgroup.cartanHomeomorphOfIsClosed`, `H` has a global Cartan decomposition `H = K_H exp 𝔭_H`,
where `K_H = Subgroup.unitaryPart H` is a maximal compact subgroup and
`𝔭_H = Subgroup.hermitianLieSubmodule H` is the Hermitian part of its Lie algebra
`𝔤 = Subgroup.linearLieSubalgebra H`.

This file isolates the **split component** of `H` in `𝔤` and constructs the canonical homomorphism
`Subgroup.splitComponentHom` onto the additive subgroup `Multiplicative F`:

* `Subgroup.IsSelfAdjointLinearGroup`: closed subgroup of `GL(n, 𝕜)` stable under `star` with
  finitely many connected components, characterized over `ℝ` via the transpose by
  `Subgroup.isSelfAdjointLinearGroup_iff_transpose`.
* `Subgroup.splitCenterLieSubmodule` (denoted `F`): the Hermitian elements of the centre of `𝔤`
  that commute with every `h ∈ H`.
* `Subgroup.splitCenterOrthogonalLieSubmodule` (denoted `𝔭₀`): the `Re tr(X Yᴴ)`-orthogonal
  complement of `F` inside `𝔭_H`, splitting `𝔭_H = F ⊔ 𝔭₀`
  (`Subgroup.sup_splitCenter_splitCenterOrthogonal`).
* `Subgroup.splitComponentHom`: the continuous homomorphism `H →ₜ* Multiplicative F` sending
  `k * exp X` to the orthogonal projection of `X` onto `F`.

See `TauCeti.Analysis.Matrix.Cartan.Closed.PositiveCharacterKernel` for the identification
`⁰H = ker splitComponentHom`, the product decomposition `H = ⁰H · exp F`, and closure properties
of `⁰H`.

## References

* A. W. Knapp, *Lie Groups Beyond an Introduction*, 2nd ed., Progress in Mathematics 140,
  Birkhäuser, 2002, Chapter VII, §2 (Proposition 7.19 / Theorem 7.21).
-/

public section

noncomputable section

open Matrix Matrix.GeneralLinearGroup NormedSpace Manifold

open scoped Manifold MatrixOrder Matrix.Norms.L2Operator

attribute [local instance] Matrix.l2OpNormedAlgebraReal TauCeti.normedAlgebraRatOfReal

attribute [local instance 100] LieRing.ofAssociativeRing

namespace Subgroup

variable {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-! ### Self-adjoint closed linear groups -/

/-- A **self-adjoint closed linear group**: a closed subgroup `H` of `GL n 𝕜` (for `𝕜 = ℝ` or
`ℂ`) that is stable under the conjugate transpose `g ↦ gᴴ` (`star`) and has finitely many
connected components. -/
@[mk_iff]
structure IsSelfAdjointLinearGroup (H : Subgroup (GL n 𝕜)) : Prop where
  isClosed : IsClosed (H : Set (GL n 𝕜))
  star_mem : ∀ g ∈ H, star g ∈ H
  finite_connectedComponents : Finite (ConnectedComponents H)

/-- Over `ℝ`, a subgroup of `GL n ℝ` is a self-adjoint closed linear group iff it is closed,
stable under matrix transpose, and has finitely many connected components. -/
theorem isSelfAdjointLinearGroup_iff_transpose {H : Subgroup (GL n ℝ)} :
    H.IsSelfAdjointLinearGroup ↔
      IsClosed (H : Set (GL n ℝ)) ∧
        (∀ g ∈ H, ∃ h ∈ H, (h : Matrix n n ℝ) = (g : Matrix n n ℝ)ᵀ) ∧
        Finite (ConnectedComponents H) := by
  rw [isSelfAdjointLinearGroup_iff]
  refine and_congr_right fun _ ↦ and_congr_left fun _ ↦ forall₂_congr fun g _ ↦ ?_
  constructor
  · intro hstar
    exact ⟨star g, hstar, by
      rw [Units.coe_star, Matrix.star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]⟩
  · rintro ⟨h, hh, hcoe⟩
    have hEq : star g = h := Units.ext <| by
      rw [Units.coe_star, Matrix.star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial, hcoe]
    rwa [hEq]

/-! ### The split central subspace and its orthogonal complement -/

section Subspaces

variable (H : Subgroup (GL n 𝕜))

/-- The **split central subspace** `F ⊆ 𝔭_H` of a subgroup `H ≤ GL n 𝕜`: the Hermitian matrices in
`H.linearLieSubalgebra` that commute with `H.linearLieSubalgebra` and with every element of `H`.
For a closed subgroup `H`, commuting with every element of `H` implies commuting with the Lie
algebra (`Subgroup.mem_splitCenterLieSubmodule_iff_commute_group`). -/
def splitCenterLieSubmodule : Submodule ℝ (Matrix n n 𝕜) where
  carrier := {Z | Z ∈ H.hermitianLieSubmodule ∧
    (∀ Y ∈ H.linearLieSubalgebra, Commute Z Y) ∧
    ∀ h ∈ H, Commute (h : Matrix n n 𝕜) Z}
  zero_mem' := ⟨zero_mem _, fun _ _ ↦ Commute.zero_left _, fun _ _ ↦ Commute.zero_right _⟩
  add_mem' ha hb :=
    ⟨add_mem ha.1 hb.1,
      fun Y hY ↦ (ha.2.1 Y hY).add_left (hb.2.1 Y hY),
      fun h hh ↦ (ha.2.2 h hh).add_right (hb.2.2 h hh)⟩
  smul_mem' c _ hx :=
    ⟨Submodule.smul_mem _ c hx.1,
      fun Y hY ↦ (hx.2.1 Y hY).smul_left c,
      fun h hh ↦ (hx.2.2 h hh).smul_right c⟩

variable {H}

/-- Membership in `H.splitCenterLieSubmodule`. -/
@[simp]
theorem mem_splitCenterLieSubmodule {Z : Matrix n n 𝕜} :
    Z ∈ H.splitCenterLieSubmodule ↔
      Z ∈ H.hermitianLieSubmodule ∧
        (∀ Y ∈ H.linearLieSubalgebra, Commute Z Y) ∧
        ∀ h ∈ H, Commute (h : Matrix n n 𝕜) Z :=
  Iff.rfl

/-- Every element of `F` lies in `𝔭_H`. -/
theorem splitCenterLieSubmodule_le_hermitianLieSubmodule :
    H.splitCenterLieSubmodule ≤ H.hermitianLieSubmodule :=
  fun _ hZ ↦ hZ.1

/-- Every element of `F` is self-adjoint (Hermitian). -/
theorem isSelfAdjoint_of_mem_splitCenterLieSubmodule {Z : Matrix n n 𝕜}
    (hZ : Z ∈ H.splitCenterLieSubmodule) : IsSelfAdjoint Z :=
  (mem_hermitianLieSubmodule.1 hZ.1).1

/-- Every element of `F` is Hermitian. -/
theorem isHermitian_of_mem_splitCenterLieSubmodule {Z : Matrix n n 𝕜}
    (hZ : Z ∈ H.splitCenterLieSubmodule) : Z.IsHermitian :=
  (isSelfAdjoint_of_mem_splitCenterLieSubmodule hZ).isHermitian

/-- Every element of `F` lies in the Lie algebra of `H`. -/
theorem mem_linearLieSubalgebra_of_mem_splitCenterLieSubmodule {Z : Matrix n n 𝕜}
    (hZ : Z ∈ H.splitCenterLieSubmodule) : Z ∈ H.linearLieSubalgebra :=
  (mem_hermitianLieSubmodule.1 hZ.1).2

/-- Every element of `F` lies in the centre of `H.linearLieSubalgebra`. -/
theorem mem_center_of_mem_splitCenterLieSubmodule {Z : Matrix n n 𝕜}
    (hZ : Z ∈ H.splitCenterLieSubmodule) :
    (⟨Z, mem_linearLieSubalgebra_of_mem_splitCenterLieSubmodule hZ⟩ : H.linearLieSubalgebra) ∈
      LieAlgebra.center ℝ H.linearLieSubalgebra :=
  (LieModule.mem_maxTrivSubmodule ℝ H.linearLieSubalgebra H.linearLieSubalgebra _).2 fun Y ↦
    Subtype.ext <| by
      change (Y : Matrix n n 𝕜) * Z - Z * Y = 0
      exact sub_eq_zero.2 (hZ.2.1 Y Y.property).symm.eq

/-- Every element of `F` commutes with every element of `H`. -/
theorem commute_of_mem_splitCenterLieSubmodule {Z : Matrix n n 𝕜}
    (hZ : Z ∈ H.splitCenterLieSubmodule) {h : GL n 𝕜} (hh : h ∈ H) :
    Commute (h : Matrix n n 𝕜) Z :=
  hZ.2.2 h hh

/-- For a closed subgroup `H ≤ GL n 𝕜`, `Z ∈ H.hermitianLieSubmodule` lies in `F` iff it commutes
with every element of `H`. -/
theorem mem_splitCenterLieSubmodule_iff_commute_group (hH : IsClosed (H : Set (GL n 𝕜)))
    {Z : Matrix n n 𝕜} :
    Z ∈ H.splitCenterLieSubmodule ↔
      Z ∈ H.hermitianLieSubmodule ∧ ∀ h ∈ H, Commute (h : Matrix n n 𝕜) Z := by
  refine ⟨fun h ↦ ⟨h.1, h.2.2⟩, fun ⟨hZp, hcomm⟩ ↦ ⟨hZp, fun Y hY ↦ ?_, hcomm⟩⟩
  have hline := mem_linearLieAlgebra_iff.1 ((H.mem_linearLieSubalgebra_iff hH).1 hY)
  have hconj (t : ℝ) : NormedSpace.exp (t • Y) * Z * NormedSpace.exp (t • (-Y)) = Z := by
    have hc := hcomm (TauCeti.expUnit (t • Y)) (hline t)
    rw [TauCeti.expUnit_coe] at hc
    rw [hc.eq, smul_neg, Matrix.mul_assoc,
      ← NormedSpace.exp_add_of_commute (Commute.refl (t • Y)).neg_right,
      add_neg_cancel, NormedSpace.exp_zero, Matrix.mul_one]
  let ℓ : Matrix n n 𝕜 →ₗ[ℝ] ℝ := TauCeti.reTraceForm 𝕜 n n (Y * Z - Z * Y)
  have hderiv :
      HasDerivAt (fun t : ℝ ↦ ℓ (NormedSpace.exp (t • Y) * Z * NormedSpace.exp (t • (-Y))))
        (ℓ (Y * Z - Z * Y)) 0 :=
    (LinearMap.toContinuousLinearMap ℓ).hasFDerivAt.comp_hasDerivAt 0
      (TauCeti.hasDerivAt_exp_mul_const_mul_exp_neg Y Z)
  have hconst : (fun t : ℝ ↦ ℓ (NormedSpace.exp (t • Y) * Z * NormedSpace.exp (t • (-Y)))) =
      fun _ ↦ ℓ Z := by
    ext t
    rw [hconj t]
  have hzero : HasDerivAt (fun t : ℝ ↦ ℓ (NormedSpace.exp (t • Y) * Z * NormedSpace.exp (t • (-Y))))
      0 0 := by
    rw [hconst]
    exact hasDerivAt_const (0 : ℝ) (ℓ Z)
  have heq : TauCeti.reTraceForm 𝕜 n n (Y * Z - Z * Y) (Y * Z - Z * Y) = 0 :=
    hderiv.unique hzero
  have h0 : Y * Z - Z * Y = 0 := by
    by_contra hne
    exact (TauCeti.posDef_reTraceForm 𝕜 n n _ hne).ne' heq
  exact (sub_eq_zero.1 h0).symm

/-- For closed `H`, `expUnit Z` lies in `H` for every `Z ∈ F`. -/
theorem expUnit_mem_of_mem_splitCenterLieSubmodule (hH : IsClosed (H : Set (GL n 𝕜)))
    {Z : Matrix n n 𝕜} (hZ : Z ∈ H.splitCenterLieSubmodule) :
    TauCeti.expUnit Z ∈ H := by
  have := mem_linearLieAlgebra_iff.1 ((H.mem_linearLieSubalgebra_iff hH).1
    (mem_linearLieSubalgebra_of_mem_splitCenterLieSubmodule hZ)) 1
  rwa [one_smul] at this

/-- For closed `H`, `expUnit Z` lies in the centre of `H` for every `Z ∈ F`. -/
theorem expUnit_mem_center_of_mem_splitCenterLieSubmodule (hH : IsClosed (H : Set (GL n 𝕜)))
    {Z : Matrix n n 𝕜} (hZ : Z ∈ H.splitCenterLieSubmodule) :
    (⟨TauCeti.expUnit Z, expUnit_mem_of_mem_splitCenterLieSubmodule hH hZ⟩ : H) ∈
      Subgroup.center H := by
  refine Subgroup.mem_center_iff.2 fun g ↦ Subtype.ext <| Units.ext ?_
  simp only [Subgroup.coe_mul, Units.val_mul, TauCeti.expUnit_coe]
  exact (commute_of_mem_splitCenterLieSubmodule hZ g.property).exp_right.eq

variable (H) in
/-- The `Re tr(X Yᴴ)`-orthogonal complement `𝔭₀` of `F` inside `𝔭_H`. -/
def splitCenterOrthogonalLieSubmodule : Submodule ℝ (Matrix n n 𝕜) :=
  H.hermitianLieSubmodule ⊓ (TauCeti.reTraceForm 𝕜 n n).orthogonal H.splitCenterLieSubmodule

/-- Membership in `𝔭₀`: elements of `𝔭_H` orthogonal to `F` under `Re tr(X Yᴴ)`. -/
@[simp]
theorem mem_splitCenterOrthogonalLieSubmodule {X : Matrix n n 𝕜} :
    X ∈ H.splitCenterOrthogonalLieSubmodule ↔
      X ∈ H.hermitianLieSubmodule ∧
        ∀ Z ∈ H.splitCenterLieSubmodule, TauCeti.reTraceForm 𝕜 n n Z X = 0 :=
  Iff.rfl

/-- Every element of `𝔭₀` lies in `𝔭_H`. -/
theorem splitCenterOrthogonalLieSubmodule_le_hermitianLieSubmodule :
    H.splitCenterOrthogonalLieSubmodule ≤ H.hermitianLieSubmodule :=
  inf_le_left

private theorem isCompl_splitCenterLieSubmodule_orthogonal :
    IsCompl H.splitCenterLieSubmodule
      ((TauCeti.reTraceForm 𝕜 n n).orthogonal H.splitCenterLieSubmodule) := by
  have hrestrict :
      ((TauCeti.reTraceForm 𝕜 n n).restrict H.splitCenterLieSubmodule).Nondegenerate := by
    rw [LinearMap.BilinForm.restrict_eq_compl₁₂]
    exact LinearMap.BilinForm.nondegenerate_of_anisotropic _
      ((TauCeti.reTraceForm 𝕜 n n).anisotropic_toQuadraticMap_compl₁₂
        (TauCeti.posDef_reTraceForm 𝕜 n n).anisotropic
        H.splitCenterLieSubmodule.subtype H.splitCenterLieSubmodule.injective_subtype)
  exact (TauCeti.reTraceForm 𝕜 n n).isCompl_orthogonal_of_restrict_nondegenerate
    (TauCeti.isSymm_reTraceForm 𝕜 n n).isRefl hrestrict

/-- `F` and `𝔭₀` are disjoint. -/
theorem disjoint_splitCenter_splitCenterOrthogonal :
    Disjoint H.splitCenterLieSubmodule H.splitCenterOrthogonalLieSubmodule :=
  (isCompl_splitCenterLieSubmodule_orthogonal (H := H)).disjoint.mono_right inf_le_right

/-- `𝔭_H` splits as `F ⊔ 𝔭₀`. -/
theorem sup_splitCenter_splitCenterOrthogonal :
    H.splitCenterLieSubmodule ⊔ H.splitCenterOrthogonalLieSubmodule = H.hermitianLieSubmodule := by
  refine le_antisymm
    (sup_le splitCenterLieSubmodule_le_hermitianLieSubmodule
      splitCenterOrthogonalLieSubmodule_le_hermitianLieSubmodule)
    fun X hX ↦ ?_
  have hcompl := isCompl_splitCenterLieSubmodule_orthogonal (H := H)
  obtain ⟨Z, hZ, X₀, hX₀, hZX⟩ := Submodule.mem_sup.1 (by rw [hcompl.sup_eq_top]; trivial : X ∈ _)
  refine Submodule.mem_sup.2 ⟨Z, hZ, X₀, ⟨?_, hX₀⟩, hZX⟩
  have hsub : X₀ = X - Z := eq_sub_of_add_eq' hZX
  rw [hsub]
  exact H.hermitianLieSubmodule.sub_mem hX (splitCenterLieSubmodule_le_hermitianLieSubmodule hZ)

variable (H) in
/-- The `Re tr(X Yᴴ)`-orthogonal projection onto `F = H.splitCenterLieSubmodule`. -/
private def splitCenterProj : Matrix n n 𝕜 →ₗ[ℝ] H.splitCenterLieSubmodule :=
  H.splitCenterLieSubmodule.projectionOnto _ isCompl_splitCenterLieSubmodule_orthogonal

@[simp]
private theorem splitCenterProj_apply_left (Z : H.splitCenterLieSubmodule) :
    splitCenterProj H Z = Z :=
  Submodule.projectionOnto_apply_left isCompl_splitCenterLieSubmodule_orthogonal Z

private theorem sub_splitCenterProj_mem_orthogonal (X : Matrix n n 𝕜) :
    X - (splitCenterProj H X : Matrix n n 𝕜) ∈
      (TauCeti.reTraceForm 𝕜 n n).orthogonal H.splitCenterLieSubmodule := by
  have hsum := Submodule.projection_add_projection_eq_self
    (isCompl_splitCenterLieSubmodule_orthogonal (H := H)) X
  have hsub : X - (splitCenterProj H X : Matrix n n 𝕜) =
      ((TauCeti.reTraceForm 𝕜 n n).orthogonal H.splitCenterLieSubmodule).projection
        H.splitCenterLieSubmodule (isCompl_splitCenterLieSubmodule_orthogonal (H := H)).symm X :=
    (eq_sub_of_add_eq' hsum).symm
  rw [hsub]
  exact Submodule.projection_apply_mem _ _

private theorem reTraceForm_splitCenterProj (Z : H.splitCenterLieSubmodule) (X : Matrix n n 𝕜) :
    TauCeti.reTraceForm 𝕜 n n (Z : Matrix n n 𝕜) (splitCenterProj H X : Matrix n n 𝕜) =
      TauCeti.reTraceForm 𝕜 n n Z X := by
  have horth : TauCeti.reTraceForm 𝕜 n n (Z : Matrix n n 𝕜)
      (X - (splitCenterProj H X : Matrix n n 𝕜)) = 0 :=
    sub_splitCenterProj_mem_orthogonal X Z Z.property
  rw [map_sub, sub_eq_zero] at horth
  exact horth.symm

@[simp]
private theorem splitCenterProj_eq_zero_iff {X : Matrix n n 𝕜} (hX : X ∈ H.hermitianLieSubmodule) :
    splitCenterProj H X = 0 ↔ X ∈ H.splitCenterOrthogonalLieSubmodule := by
  rw [splitCenterProj, Submodule.projectionOnto_apply_eq_zero_iff,
    mem_splitCenterOrthogonalLieSubmodule]
  exact ⟨fun h ↦ ⟨hX, h⟩, fun h ↦ h.2⟩

end Subspaces

/-! ### The split-component homomorphism -/

section SplitHom

variable {H : Subgroup (GL n 𝕜)}

/-- Helper turning a unitary element `k : H.unitaryPart` into an element of `H`. -/
private def unitaryPartToSubgroup (k : H.unitaryPart) : H :=
  ⟨Unitary.toUnits (k : unitaryGroup n 𝕜), mem_unitaryPart.1 k.property⟩

/-- Helper turning `X ∈ H.hermitianLieSubmodule` into `expUnit X ∈ H`. -/
private def hermitianExpToSubgroup (hH : IsClosed (H : Set (GL n 𝕜)))
    (X : H.hermitianLieSubmodule) : H :=
  ⟨TauCeti.expUnit (X : Matrix n n 𝕜), by
    have hX := mem_linearLieAlgebra_iff.1
      ((H.mem_linearLieSubalgebra_iff hH).1 (mem_hermitianLieSubmodule.1 X.property).2) 1
    rwa [one_smul] at hX⟩

private theorem cartan_factor_eq_mul (hH : IsClosed (H : Set (GL n 𝕜)))
    (hstar : ∀ g ∈ H, star g ∈ H) (hfin : Finite (ConnectedComponents H)) (g : H) :
    g = unitaryPartToSubgroup ((H.cartanHomeomorphOfIsClosed hH hstar hfin).symm g).1 *
      hermitianExpToSubgroup hH ((H.cartanHomeomorphOfIsClosed hH hstar hfin).symm g).2 := by
  let e := H.cartanHomeomorphOfIsClosed hH hstar hfin
  refine Subtype.ext <| Units.ext ?_
  have h1 := congrArg (fun x : H ↦ ((x : GL n 𝕜) : Matrix n n 𝕜)) (e.apply_symm_apply g)
  rw [val_cartanHomeomorphOfIsClosed_apply] at h1
  rw [← h1]
  simp [e, unitaryPartToSubgroup, hermitianExpToSubgroup, TauCeti.expUnit_coe]

/-- Restricting `Matrix.GeneralLinearGroup.centralizerSpectralChar` along `H` for `Z ∈ F`. -/
private def splitCenterSpectralChar (Z : H.splitCenterLieSubmodule) :
    ContinuousMonoidHom H (Multiplicative ℝ) :=
  let hZ := isHermitian_of_mem_splitCenterLieSubmodule Z.property
  let inc : ContinuousMonoidHom H (Submonoid.centralizer {(Z : Matrix n n 𝕜)}).units :=
    { toFun g := ⟨g.val, Submonoid.mem_units_centralizer_singleton_iff.2
        (commute_of_mem_splitCenterLieSubmodule Z.property g.property)⟩
      map_one' := rfl
      map_mul' _ _ := rfl
      continuous_toFun := continuous_subtypeVal.subtype_mk _ }
  (Matrix.GeneralLinearGroup.centralizerSpectralChar hZ).comp inc

private theorem toAdd_splitCenterSpectralChar_unitary
    (hH : IsClosed (H : Set (GL n 𝕜))) (hstar : ∀ g ∈ H, star g ∈ H)
    (hfin : Finite (ConnectedComponents H))
    (Z : H.splitCenterLieSubmodule) (k : H.unitaryPart) :
    Multiplicative.toAdd (splitCenterSpectralChar Z (unitaryPartToSubgroup k)) = 0 := by
  have hk_comp := (H.maximal_isCompact_unitarySubgroup_subgroupOf_of_isClosed hH hstar hfin).prop
  have hk_le := Subgroup.le_positiveCharacterKernel_of_isCompact hk_comp
  have hk_mem : unitaryPartToSubgroup k ∈ (unitarySubgroup (GL n 𝕜)).subgroupOf H := by
    rw [Subgroup.mem_subgroupOf, _root_.mem_unitarySubgroup_iff, TauCeti.mem_unitary_units_iff]
    exact (k : unitaryGroup n 𝕜).property
  have h1 := mem_positiveCharacterKernel.1 (hk_le hk_mem) (splitCenterSpectralChar Z).toMonoidHom
    (splitCenterSpectralChar Z).continuous
  rw [toAdd_eq_zero]
  exact h1

private theorem toAdd_splitCenterSpectralChar_expUnit
    (hH : IsClosed (H : Set (GL n 𝕜))) (Z : H.splitCenterLieSubmodule)
    (X : H.hermitianLieSubmodule) :
    Multiplicative.toAdd (splitCenterSpectralChar Z (hermitianExpToSubgroup hH X)) =
      TauCeti.reTraceForm 𝕜 n n (Z : Matrix n n 𝕜) (X : Matrix n n 𝕜) := by
  have hcomm : Commute (X : Matrix n n 𝕜) (Z : Matrix n n 𝕜) :=
    (Z.property.2.1 X (mem_hermitianLieSubmodule.1 X.property).2).symm
  have hval := Matrix.GeneralLinearGroup.toAdd_centralizerSpectralChar_expUnit
    (isHermitian_of_mem_splitCenterLieSubmodule Z.property) hcomm
  change Multiplicative.toAdd (Matrix.GeneralLinearGroup.centralizerSpectralChar
    (isHermitian_of_mem_splitCenterLieSubmodule Z.property)
    ⟨TauCeti.expUnit (X : Matrix n n 𝕜), _⟩) = _
  rw [hval, TauCeti.reTraceForm_apply, ← Matrix.star_eq_conjTranspose,
    (mem_hermitianLieSubmodule.1 X.property).1]

variable (H) in
/-- **The split-component homomorphism** `H →ₜ* Multiplicative F` sending `g = k * exp X` to the
`Re tr(X Yᴴ)`-orthogonal projection of `X` onto `F = H.splitCenterLieSubmodule`.

Multiplicativity follows from the spectral characters `centralizerSpectralChar` for `Z ∈ F`,
which detect the `Re tr(Z · X)` coordinates of the projection. -/
def splitComponentHom (hH : IsClosed (H : Set (GL n 𝕜)))
    (hstar : ∀ g ∈ H, star g ∈ H) (hfin : Finite (ConnectedComponents H)) :
    ContinuousMonoidHom H (Multiplicative H.splitCenterLieSubmodule) where
  toFun g := Multiplicative.ofAdd
    (splitCenterProj H (((H.cartanHomeomorphOfIsClosed hH hstar hfin).symm g).2 : Matrix n n 𝕜))
  map_one' := by
    let e := H.cartanHomeomorphOfIsClosed hH hstar hfin
    have he1 : e (1, 0) = (1 : H) := Subtype.ext <| Units.ext <| by
      simp [e, val_cartanHomeomorphOfIsClosed_apply]
    have hsymm : e.symm (1 : H) = (1, 0) := e.symm_apply_eq.2 he1.symm
    change Multiplicative.ofAdd (splitCenterProj H ((e.symm 1).2 : Matrix n n 𝕜)) = 1
    rw [hsymm]
    simp
  map_mul' g₁ g₂ := by
    rw [← ofAdd_add]
    refine congrArg Multiplicative.ofAdd <| Subtype.ext ?_
    let e := H.cartanHomeomorphOfIsClosed hH hstar hfin
    let p₁ := e.symm g₁
    let p₂ := e.symm g₂
    let p₁₂ := e.symm (g₁ * g₂)
    have hfactor (g : H) (Z : H.splitCenterLieSubmodule) :
        Multiplicative.toAdd (splitCenterSpectralChar Z g) =
          TauCeti.reTraceForm 𝕜 n n (Z : Matrix n n 𝕜) ((e.symm g).2 : Matrix n n 𝕜) := by
      conv_lhs => rw [cartan_factor_eq_mul hH hstar hfin g]
      rw [map_mul, toAdd_mul,
        toAdd_splitCenterSpectralChar_unitary hH hstar hfin Z _, zero_add,
        toAdd_splitCenterSpectralChar_expUnit hH Z _]
    have hre (Z : H.splitCenterLieSubmodule) :
        TauCeti.reTraceForm 𝕜 n n (Z : Matrix n n 𝕜)
          ((splitCenterProj H (p₁₂.2 : Matrix n n 𝕜) : Matrix n n 𝕜) -
            ((splitCenterProj H (p₁.2 : Matrix n n 𝕜) : Matrix n n 𝕜) +
              (splitCenterProj H (p₂.2 : Matrix n n 𝕜) : Matrix n n 𝕜))) = 0 := by
      have hf12 := hfactor (g₁ * g₂) Z
      have hf1 := hfactor g₁ Z
      have hf2 := hfactor g₂ Z
      rw [map_sub, map_add, reTraceForm_splitCenterProj, reTraceForm_splitCenterProj,
        reTraceForm_splitCenterProj, ← hf12, ← hf1, ← hf2, map_mul, toAdd_mul, sub_self]
    set diff : H.splitCenterLieSubmodule :=
      splitCenterProj H (p₁₂.2 : Matrix n n 𝕜) -
        (splitCenterProj H (p₁.2 : Matrix n n 𝕜) + splitCenterProj H (p₂.2 : Matrix n n 𝕜))
    have hzero : TauCeti.reTraceForm 𝕜 n n (diff : Matrix n n 𝕜) (diff : Matrix n n 𝕜) = 0 :=
      hre diff
    have hdiff0 : (diff : Matrix n n 𝕜) = 0 := by
      by_contra hne
      exact (TauCeti.posDef_reTraceForm 𝕜 n n (diff : Matrix n n 𝕜) hne).ne' hzero
    exact sub_eq_zero.1 hdiff0
  continuous_toFun := by
    refine continuous_ofAdd.comp ?_
    have hcont2 : Continuous (fun g : H ↦
        (((H.cartanHomeomorphOfIsClosed hH hstar hfin).symm g).2 : Matrix n n 𝕜)) :=
      continuous_subtypeVal.comp
        (continuous_snd.comp (H.cartanHomeomorphOfIsClosed hH hstar hfin).symm.continuous)
    exact (LinearMap.continuous_of_finiteDimensional (splitCenterProj H)).comp hcont2

private theorem toAdd_splitComponentHom_apply (hH : IsClosed (H : Set (GL n 𝕜)))
    (hstar : ∀ g ∈ H, star g ∈ H) (hfin : Finite (ConnectedComponents H)) (g : H) :
    Multiplicative.toAdd (H.splitComponentHom hH hstar hfin g) =
      splitCenterProj H (((H.cartanHomeomorphOfIsClosed hH hstar hfin).symm g).2 : Matrix n n 𝕜) :=
  rfl

private theorem toAdd_splitComponentHom_expUnit (hH : IsClosed (H : Set (GL n 𝕜)))
    (hstar : ∀ g ∈ H, star g ∈ H) (hfin : Finite (ConnectedComponents H))
    (X : H.hermitianLieSubmodule) :
    Multiplicative.toAdd (H.splitComponentHom hH hstar hfin (hermitianExpToSubgroup hH X)) =
      splitCenterProj H (X : Matrix n n 𝕜) := by
  let e := H.cartanHomeomorphOfIsClosed hH hstar hfin
  have he : e (1, X) = hermitianExpToSubgroup hH X := Subtype.ext <| Units.ext <| by
    simp [e, val_cartanHomeomorphOfIsClosed_apply, hermitianExpToSubgroup, TauCeti.expUnit_coe]
  have hsymm : e.symm (hermitianExpToSubgroup hH X) = (1, X) := e.symm_apply_eq.2 he.symm
  rw [toAdd_splitComponentHom_apply, hsymm]

/-- Pairing `Multiplicative.toAdd (splitComponentHom g)` against any `Z ∈ F` equals pairing `Z`
against the Cartan Hermitian exponent of `g`. -/
theorem reTraceForm_toAdd_splitComponentHom (hH : IsClosed (H : Set (GL n 𝕜)))
    (hstar : ∀ g ∈ H, star g ∈ H) (hfin : Finite (ConnectedComponents H))
    (Z : H.splitCenterLieSubmodule) (g : H) :
    TauCeti.reTraceForm 𝕜 n n (Z : Matrix n n 𝕜)
      ((Multiplicative.toAdd (H.splitComponentHom hH hstar hfin g) :
        H.splitCenterLieSubmodule) : Matrix n n 𝕜) =
      TauCeti.reTraceForm 𝕜 n n (Z : Matrix n n 𝕜)
        (((H.cartanHomeomorphOfIsClosed hH hstar hfin).symm g).2 : Matrix n n 𝕜) :=
  reTraceForm_splitCenterProj Z _

/-- `splitComponentHom` sends `expUnit Z` to `ofAdd Z` for `Z ∈ F`. -/
@[simp]
theorem splitComponentHom_expUnit_mem_splitCenter (hH : IsClosed (H : Set (GL n 𝕜)))
    (hstar : ∀ g ∈ H, star g ∈ H) (hfin : Finite (ConnectedComponents H))
    (Z : H.splitCenterLieSubmodule) :
    H.splitComponentHom hH hstar hfin ⟨TauCeti.expUnit (Z : Matrix n n 𝕜),
      expUnit_mem_of_mem_splitCenterLieSubmodule hH Z.property⟩ =
      Multiplicative.ofAdd Z := by
  apply Multiplicative.toAdd.injective
  have h := toAdd_splitComponentHom_expUnit hH hstar hfin
    ⟨Z, splitCenterLieSubmodule_le_hermitianLieSubmodule Z.property⟩
  simpa [hermitianExpToSubgroup] using h

/-- `splitComponentHom` vanishes on `expUnit X` when `X ∈ 𝔭₀`. -/
@[simp]
theorem splitComponentHom_expUnit_mem_splitCenterOrthogonal (hH : IsClosed (H : Set (GL n 𝕜)))
    (hstar : ∀ g ∈ H, star g ∈ H) (hfin : Finite (ConnectedComponents H))
    {X : Matrix n n 𝕜} (hX : X ∈ H.splitCenterOrthogonalLieSubmodule) :
    H.splitComponentHom hH hstar hfin ⟨TauCeti.expUnit X, by
      have := mem_linearLieAlgebra_iff.1 ((H.mem_linearLieSubalgebra_iff hH).1
        (mem_hermitianLieSubmodule.1
          (splitCenterOrthogonalLieSubmodule_le_hermitianLieSubmodule hX)).2) 1
      rwa [one_smul] at this⟩ = 1 := by
  apply Multiplicative.toAdd.injective
  rw [toAdd_one]
  have h := toAdd_splitComponentHom_expUnit hH hstar hfin
    ⟨X, splitCenterOrthogonalLieSubmodule_le_hermitianLieSubmodule hX⟩
  rw [(splitCenterProj_eq_zero_iff
    (splitCenterOrthogonalLieSubmodule_le_hermitianLieSubmodule hX)).2 hX] at h
  exact h

/-- `splitComponentHom` vanishes on the unitary part `K_H`. -/
@[simp]
theorem splitComponentHom_unitaryPart (hH : IsClosed (H : Set (GL n 𝕜)))
    (hstar : ∀ g ∈ H, star g ∈ H) (hfin : Finite (ConnectedComponents H)) (k : H.unitaryPart) :
    H.splitComponentHom hH hstar hfin ⟨Unitary.toUnits (k : unitaryGroup n 𝕜),
      mem_unitaryPart.1 k.property⟩ = 1 := by
  apply Multiplicative.toAdd.injective
  let e := H.cartanHomeomorphOfIsClosed hH hstar hfin
  have he : e (k, 0) = unitaryPartToSubgroup k := Subtype.ext <| Units.ext <| by
    simp [e, val_cartanHomeomorphOfIsClosed_apply, unitaryPartToSubgroup]
  have hsymm : e.symm (unitaryPartToSubgroup k) = (k, 0) := e.symm_apply_eq.2 he.symm
  change Multiplicative.toAdd (H.splitComponentHom hH hstar hfin (unitaryPartToSubgroup k)) = 0
  rw [toAdd_splitComponentHom_apply, hsymm]
  simp

/-- Membership in `ker (H.splitComponentHom)` means the Cartan Hermitian factor lies in `𝔭₀`. -/
theorem mem_ker_splitComponentHom_iff (hH : IsClosed (H : Set (GL n 𝕜)))
    (hstar : ∀ g ∈ H, star g ∈ H) (hfin : Finite (ConnectedComponents H)) (g : H) :
    g ∈ (H.splitComponentHom hH hstar hfin).toMonoidHom.ker ↔
      (((H.cartanHomeomorphOfIsClosed hH hstar hfin).symm g).2 : Matrix n n 𝕜) ∈
        H.splitCenterOrthogonalLieSubmodule := by
  rw [MonoidHom.mem_ker]
  change H.splitComponentHom hH hstar hfin g = 1 ↔ _
  rw [← toAdd_eq_zero, toAdd_splitComponentHom_apply,
    splitCenterProj_eq_zero_iff ((H.cartanHomeomorphOfIsClosed hH hstar hfin).symm g).2.property]


end SplitHom

end Subgroup
