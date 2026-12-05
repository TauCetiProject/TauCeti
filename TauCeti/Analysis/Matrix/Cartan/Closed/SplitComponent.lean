/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.Cartan.Closed.Basic
public import TauCeti.Analysis.Matrix.Frobenius
public import TauCeti.Topology.Algebra.Group.PositiveCharacterKernel
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Analysis.SpecialFunctions.Exponential
import TauCeti.Geometry.Lie.Exponential.OneParameter

/-!
# The split component of a closed self-adjoint linear group

Let `H` be a **self-adjoint closed linear group** (`Subgroup.IsSelfAdjointLinearGroup`), i.e., a
closed subgroup of `GL(n, 𝕜)` (for `𝕜 = ℝ` or `ℂ`) stable under the conjugate transpose `g ↦ gᴴ`
(the transpose when `𝕜 = ℝ`) and having finitely many connected components. By
`Subgroup.cartanHomeomorphOfIsClosed`, `H` has a global Cartan decomposition `H = K_H exp 𝔭_H`,
where `K_H = Subgroup.unitaryPart H` is a maximal compact subgroup and
`𝔭_H = Subgroup.hermitianLieSubmodule H` is the Hermitian part of its Lie algebra
`𝔤 = Subgroup.linearLieSubalgebra H`.

This file isolates the **split component** of `H` in `𝔤` and constructs the continuous
homomorphism `Subgroup.splitComponentHom : H →ₜ* Multiplicative F`:

* `Subgroup.splitCenterLieSubmodule` (denoted `F`): the Hermitian elements of the centre of `𝔤`
  that commute with every `h ∈ H`.
* `Subgroup.splitCenterOrthogonalLieSubmodule` (denoted `𝔭₀`): the `Re tr(X Yᴴ)`-orthogonal
  complement of `F` inside `𝔭_H`, splitting `𝔭_H = F ⊔ 𝔭₀`
  (`Subgroup.sup_splitCenterLieSubmodule_splitCenterOrthogonalLieSubmodule`).
* `Subgroup.splitComponentHom`: the continuous homomorphism `H →ₜ* Multiplicative F` sending
  `k * exp X` to the orthogonal projection of `X` onto `F`.
* `Subgroup.splitCenterExpHom`: the continuous section `Multiplicative F →ₜ* H`, `Z ↦ expUnit Z`,
  with image in the centre of `H`.

See `TauCeti.Analysis.Matrix.Cartan.Closed.PositiveCharacterKernel` for the identification
`⁰H = ker splitComponentHom`, the product decomposition `H = ⁰H · exp F`, and closure properties
of `⁰H`.

## References

* A. W. Knapp, *Lie Groups Beyond an Introduction*, 2nd ed., Progress in Mathematics 140,
  Birkhäuser, 2002, Chapter VII, §2 (for the classical reductive case where `Ad(H)` fixes the
  centre, so `F` is the entire Hermitian centre; the general `H`-fixed `F` treated here extends
  this to arbitrary closed self-adjoint linear groups with finitely many connected components).
-/

public section

noncomputable section

open Matrix Matrix.GeneralLinearGroup NormedSpace Manifold

open scoped Manifold MatrixOrder Matrix.Norms.L2Operator

attribute [local instance] Matrix.l2OpNormedAlgebraReal TauCeti.normedAlgebraRatOfReal

attribute [local instance 100] LieRing.ofAssociativeRing

namespace Subgroup

variable {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-! ### The split central subspace and its orthogonal complement -/

section Subspaces

variable (H : Subgroup (GL n 𝕜))

/-- The **split central subspace** `F ⊆ 𝔭_H` of a subgroup `H ≤ GL n 𝕜`: the Hermitian matrices in
`H.linearLieSubalgebra` that commute with `H.linearLieSubalgebra` and with every element of `H`.
Commuting with every element of `H` implies commuting with the Lie algebra
(`Subgroup.mem_splitCenterLieSubmodule_iff_commute_group`). -/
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
      rw [LieSubalgebra.coe_bracket, ZeroMemClass.coe_zero, Ring.lie_def]
      exact sub_eq_zero.2 (hZ.2.1 Y Y.property).symm.eq

/-- Every element of `F` commutes with every element of `H`. -/
theorem commute_of_mem_splitCenterLieSubmodule {Z : Matrix n n 𝕜}
    (hZ : Z ∈ H.splitCenterLieSubmodule) {h : GL n 𝕜} (hh : h ∈ H) :
    Commute (h : Matrix n n 𝕜) Z :=
  hZ.2.2 h hh

/-- For any subgroup `H ≤ GL n 𝕜`, `Z ∈ H.hermitianLieSubmodule` lies in `F` iff it commutes
with every element of `H`. -/
theorem mem_splitCenterLieSubmodule_iff_commute_group {Z : Matrix n n 𝕜} :
    Z ∈ H.splitCenterLieSubmodule ↔
      Z ∈ H.hermitianLieSubmodule ∧ ∀ h ∈ H, Commute (h : Matrix n n 𝕜) Z := by
  refine ⟨fun h ↦ ⟨h.1, h.2.2⟩, fun ⟨hZp, hcomm⟩ ↦ ⟨hZp, ?_, hcomm⟩⟩
  let C : LieSubalgebra ℝ (Matrix n n 𝕜) :=
    { carrier := {W | Commute Z W}
      zero_mem' := Commute.zero_right Z
      add_mem' ha hb := ha.add_right hb
      smul_mem' c _ ha := ha.smul_right c
      lie_mem' {X W} hX hW := by
        rw [Ring.lie_def]
        exact (hX.mul_right hW).sub_right (hW.mul_right hX) }
  have hle : H.linearLieSubalgebra ≤ C := by
    rw [Subgroup.linearLieSubalgebra_eq_map, LieSubalgebra.map_le_iff_le_comap,
      TauCeti.Lie.lieSubalgebraOfSubgroup_le_iff]
    intro X hX
    have hC : ∀ W, W ∈ C ↔ Commute Z W := fun _ ↦ Iff.rfl
    rw [LieSubalgebra.mem_comap, LieEquiv.coe_toLieHom, hC]
    refine TauCeti.forall_commute_exp_smul_iff.1 fun t ↦ ?_
    have hmem : ∀ s : ℝ, TauCeti.expUnit
        (s • TauCeti.Lie.unitsLieAlgebraLieEquiv (R := Matrix n n 𝕜) X) ∈ H := by
      rw [← TauCeti.Lie.forall_lieExp_unitsLieAlgebraLieEquiv_symm_smul_mem_iff]
      simpa only [map_smul, LieEquiv.symm_apply_apply] using hX
    have hc := hcomm _ (hmem t)
    rw [TauCeti.expUnit_coe] at hc
    exact hc.symm
  exact fun Y hY ↦ hle hY

/-- For closed `H`, `expUnit Z` lies in the centre of `H` for every `Z ∈ F`. -/
theorem expUnit_mem_center_of_mem_splitCenterLieSubmodule (hH : IsClosed (H : Set (GL n 𝕜)))
    {Z : Matrix n n 𝕜} (hZ : Z ∈ H.splitCenterLieSubmodule) :
    (⟨TauCeti.expUnit Z, expUnit_mem_of_mem_linearLieSubalgebra hH
      (mem_linearLieSubalgebra_of_mem_splitCenterLieSubmodule hZ)⟩ : H) ∈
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

/-- `F` and `𝔭₀` are disjoint. -/
theorem disjoint_splitCenterLieSubmodule_splitCenterOrthogonalLieSubmodule :
    Disjoint H.splitCenterLieSubmodule H.splitCenterOrthogonalLieSubmodule :=
  (TauCeti.isCompl_reTraceForm_orthogonal H.splitCenterLieSubmodule).disjoint.mono_right
    inf_le_right

/-- `𝔭_H` splits as `F ⊔ 𝔭₀`. -/
theorem sup_splitCenterLieSubmodule_splitCenterOrthogonalLieSubmodule :
    H.splitCenterLieSubmodule ⊔ H.splitCenterOrthogonalLieSubmodule = H.hermitianLieSubmodule := by
  refine le_antisymm
    (sup_le splitCenterLieSubmodule_le_hermitianLieSubmodule
      splitCenterOrthogonalLieSubmodule_le_hermitianLieSubmodule)
    fun X hX ↦ ?_
  have hcompl := TauCeti.isCompl_reTraceForm_orthogonal H.splitCenterLieSubmodule
  obtain ⟨Z, hZ, X₀, hX₀, hZX⟩ := Submodule.mem_sup.1 (by rw [hcompl.sup_eq_top]; trivial : X ∈ _)
  refine Submodule.mem_sup.2 ⟨Z, hZ, X₀, ⟨?_, hX₀⟩, hZX⟩
  have hsub : X₀ = X - Z := eq_sub_of_add_eq' hZX
  rw [hsub]
  exact H.hermitianLieSubmodule.sub_mem hX (splitCenterLieSubmodule_le_hermitianLieSubmodule hZ)

variable (H) in
/-- The `Re tr(X Yᴴ)`-orthogonal projection onto `F = H.splitCenterLieSubmodule`. -/
private def splitCenterProj : Matrix n n 𝕜 →ₗ[ℝ] H.splitCenterLieSubmodule :=
  H.splitCenterLieSubmodule.projectionOnto _
    (TauCeti.isCompl_reTraceForm_orthogonal H.splitCenterLieSubmodule)

@[simp]
private theorem splitCenterProj_apply_left (Z : H.splitCenterLieSubmodule) :
    splitCenterProj H Z = Z :=
  Submodule.projectionOnto_apply_left
    (TauCeti.isCompl_reTraceForm_orthogonal H.splitCenterLieSubmodule) Z

private theorem sub_splitCenterProj_mem_orthogonal (X : Matrix n n 𝕜) :
    X - (splitCenterProj H X : Matrix n n 𝕜) ∈
      (TauCeti.reTraceForm 𝕜 n n).orthogonal H.splitCenterLieSubmodule := by
  have hcompl := TauCeti.isCompl_reTraceForm_orthogonal H.splitCenterLieSubmodule
  have hsum := Submodule.projection_add_projection_eq_self hcompl X
  have hsub : X - (splitCenterProj H X : Matrix n n 𝕜) =
      ((TauCeti.reTraceForm 𝕜 n n).orthogonal H.splitCenterLieSubmodule).projection
        H.splitCenterLieSubmodule hcompl.symm X :=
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

/-- Every unitary element `k ∈ K_H` lies in the positive character kernel `⁰H`. -/
theorem unitaryPart_mem_positiveCharacterKernel (k : H.unitaryPart) :
    (⟨Unitary.toUnits (k : unitaryGroup n 𝕜), mem_unitaryPart.1 k.property⟩ : H) ∈
      Subgroup.positiveCharacterKernel H := by
  have hle : unitarySubgroup (GL n 𝕜) ⊓ H ≤ H.ambientPositiveCharacterKernel :=
    le_ambientPositiveCharacterKernel_of_subset_isCompact inf_le_right
      isCompact_unitarySubgroup inf_le_left
  rw [← ambientPositiveCharacterKernel_subgroupOf H, mem_subgroupOf]
  exact hle ⟨mem_unitarySubgroup_iff.2 (TauCeti.mem_unitary_units_iff.2 k.val.property),
    mem_unitaryPart.1 k.property⟩

/-- Every `g : H` factors inside `H` as the product of its `K_H` and `exp 𝔭_H` Cartan
components. -/
theorem unitaryPart_mul_expUnit_cartanHomeomorph_symm
    (hH : H.IsSelfAdjointLinearGroup) (g : H) :
    (⟨Unitary.toUnits (((H.cartanHomeomorphOfIsClosed hH.isClosed hH.star_mem
        hH.finite_connectedComponents).symm g).1 : unitaryGroup n 𝕜),
        mem_unitaryPart.1 ((H.cartanHomeomorphOfIsClosed hH.isClosed hH.star_mem
          hH.finite_connectedComponents).symm g).1.property⟩ : H) *
      H.expUnitMem hH.isClosed
        ⟨(((H.cartanHomeomorphOfIsClosed hH.isClosed hH.star_mem
            hH.finite_connectedComponents).symm g).2 : Matrix n n 𝕜),
          (mem_hermitianLieSubmodule.1 ((H.cartanHomeomorphOfIsClosed hH.isClosed hH.star_mem
            hH.finite_connectedComponents).symm g).2.property).2⟩ = g := by
  refine Subtype.ext <| Units.ext ?_
  have h1 := congrArg (fun x : H ↦ ((x : GL n 𝕜) : Matrix n n 𝕜))
    ((H.cartanHomeomorphOfIsClosed hH.isClosed hH.star_mem
      hH.finite_connectedComponents).apply_symm_apply g)
  rw [val_cartanHomeomorphOfIsClosed_apply] at h1
  simpa [TauCeti.expUnit_coe] using h1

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
    (Z : H.splitCenterLieSubmodule) (k : H.unitaryPart) :
    Multiplicative.toAdd (splitCenterSpectralChar Z
      ⟨Unitary.toUnits (k : unitaryGroup n 𝕜), mem_unitaryPart.1 k.property⟩) = 0 := by
  have h1 := mem_positiveCharacterKernel.1 (unitaryPart_mem_positiveCharacterKernel k)
    (splitCenterSpectralChar Z).toMonoidHom (splitCenterSpectralChar Z).continuous
  rw [toAdd_eq_zero]
  exact h1

private theorem toAdd_splitCenterSpectralChar_expUnit
    (hH : IsClosed (H : Set (GL n 𝕜))) (Z : H.splitCenterLieSubmodule)
    (X : H.hermitianLieSubmodule) :
    Multiplicative.toAdd (splitCenterSpectralChar Z
      (H.expUnitMem hH ⟨(X : Matrix n n 𝕜), (mem_hermitianLieSubmodule.1 X.property).2⟩)) =
      TauCeti.reTraceForm 𝕜 n n (Z : Matrix n n 𝕜) (X : Matrix n n 𝕜) := by
  have hcomm : Commute (X : Matrix n n 𝕜) (Z : Matrix n n 𝕜) :=
    (Z.property.2.1 X (mem_hermitianLieSubmodule.1 X.property).2).symm
  have hval := Matrix.GeneralLinearGroup.toAdd_centralizerSpectralChar_expUnit
    (isHermitian_of_mem_splitCenterLieSubmodule Z.property) hcomm
  rw [TauCeti.reTraceForm_apply, ← Matrix.star_eq_conjTranspose,
    (mem_hermitianLieSubmodule.1 X.property).1, ← hval]
  simp only [splitCenterSpectralChar, ContinuousMonoidHom.coe_comp, Function.comp_apply,
    ContinuousMonoidHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
  exact congrArg
    (fun u ↦ Multiplicative.toAdd (Matrix.GeneralLinearGroup.centralizerSpectralChar _ u))
    (Subtype.ext (Subgroup.coe_expUnitMem hH
      ⟨(X : Matrix n n 𝕜), (mem_hermitianLieSubmodule.1 X.property).2⟩))

private theorem splitCenterProj_cartan_mul (hH : H.IsSelfAdjointLinearGroup) (g₁ g₂ : H) :
    splitCenterProj H (((H.cartanHomeomorphOfIsClosed hH.isClosed hH.star_mem
        hH.finite_connectedComponents).symm (g₁ * g₂)).2 : Matrix n n 𝕜) =
      splitCenterProj H (((H.cartanHomeomorphOfIsClosed hH.isClosed hH.star_mem
        hH.finite_connectedComponents).symm g₁).2 : Matrix n n 𝕜) +
        splitCenterProj H (((H.cartanHomeomorphOfIsClosed hH.isClosed hH.star_mem
          hH.finite_connectedComponents).symm g₂).2 : Matrix n n 𝕜) := by
  refine Subtype.ext ?_
  let e := H.cartanHomeomorphOfIsClosed hH.isClosed hH.star_mem hH.finite_connectedComponents
  have hfactor (g : H) (Z : H.splitCenterLieSubmodule) :
      Multiplicative.toAdd (splitCenterSpectralChar Z g) =
        TauCeti.reTraceForm 𝕜 n n (Z : Matrix n n 𝕜) ((e.symm g).2 : Matrix n n 𝕜) := by
    conv_lhs => rw [← unitaryPart_mul_expUnit_cartanHomeomorph_symm hH g]
    rw [map_mul, toAdd_mul, toAdd_splitCenterSpectralChar_unitary Z _, zero_add]
    exact toAdd_splitCenterSpectralChar_expUnit hH.isClosed Z _
  set diff : H.splitCenterLieSubmodule :=
    splitCenterProj H ((e.symm (g₁ * g₂)).2 : Matrix n n 𝕜) -
      (splitCenterProj H ((e.symm g₁).2 : Matrix n n 𝕜) +
        splitCenterProj H ((e.symm g₂).2 : Matrix n n 𝕜))
  have hzero : TauCeti.reTraceForm 𝕜 n n (diff : Matrix n n 𝕜) (diff : Matrix n n 𝕜) = 0 := by
    have hcoe : (diff : Matrix n n 𝕜) =
        (splitCenterProj H ((e.symm (g₁ * g₂)).2 : Matrix n n 𝕜) : Matrix n n 𝕜) -
          ((splitCenterProj H ((e.symm g₁).2 : Matrix n n 𝕜) : Matrix n n 𝕜) +
            (splitCenterProj H ((e.symm g₂).2 : Matrix n n 𝕜) : Matrix n n 𝕜)) := by
      simp only [diff, Submodule.coe_sub, Submodule.coe_add]
    conv_lhs => rhs; rw [hcoe]
    rw [map_sub, map_add, reTraceForm_splitCenterProj, reTraceForm_splitCenterProj,
      reTraceForm_splitCenterProj, ← hfactor (g₁ * g₂) diff, ← hfactor g₁ diff, ← hfactor g₂ diff,
      map_mul, toAdd_mul, sub_self]
  exact sub_eq_zero.1 (TauCeti.reTraceForm_self_eq_zero_iff.1 hzero)

variable (H) in
/-- **The split-component homomorphism** `H →ₜ* Multiplicative F` sending `g = k * exp X` to the
`Re tr(X Yᴴ)`-orthogonal projection of `X` onto `F = H.splitCenterLieSubmodule`. -/
def splitComponentHom (hH : H.IsSelfAdjointLinearGroup) :
    ContinuousMonoidHom H (Multiplicative H.splitCenterLieSubmodule) where
  toFun g := Multiplicative.ofAdd
    (splitCenterProj H (((H.cartanHomeomorphOfIsClosed hH.isClosed hH.star_mem
      hH.finite_connectedComponents).symm g).2 : Matrix n n 𝕜))
  map_one' := by
    let e := H.cartanHomeomorphOfIsClosed hH.isClosed hH.star_mem hH.finite_connectedComponents
    have he1 : e (1, 0) = (1 : H) := Subtype.ext <| Units.ext <| by
      simp [e, val_cartanHomeomorphOfIsClosed_apply]
    rw [e.symm_apply_eq.2 he1.symm]
    simp
  map_mul' g₁ g₂ := by
    rw [← ofAdd_add]
    exact congrArg Multiplicative.ofAdd (splitCenterProj_cartan_mul hH g₁ g₂)
  continuous_toFun :=
    continuous_ofAdd.comp <|
      (LinearMap.continuous_of_finiteDimensional (splitCenterProj H)).comp <|
        continuous_subtypeVal.comp <| continuous_snd.comp
          (H.cartanHomeomorphOfIsClosed hH.isClosed hH.star_mem
            hH.finite_connectedComponents).symm.continuous

private theorem toAdd_splitComponentHom_eq_splitCenterProj
    (hH : H.IsSelfAdjointLinearGroup) (g : H) :
    Multiplicative.toAdd (H.splitComponentHom hH g) =
      splitCenterProj H (((H.cartanHomeomorphOfIsClosed hH.isClosed hH.star_mem
        hH.finite_connectedComponents).symm g).2 : Matrix n n 𝕜) :=
  rfl

/-- Evaluating `Multiplicative.toAdd (H.splitComponentHom hH g)` as the `Re tr(X Yᴴ)`-orthogonal
projection of the Cartan Hermitian factor of `g` onto `F`. -/
theorem toAdd_splitComponentHom_apply (hH : H.IsSelfAdjointLinearGroup) (g : H) :
    Multiplicative.toAdd (H.splitComponentHom hH g) =
      H.splitCenterLieSubmodule.projectionOnto _
        (TauCeti.isCompl_reTraceForm_orthogonal H.splitCenterLieSubmodule)
        (((H.cartanHomeomorphOfIsClosed hH.isClosed hH.star_mem
          hH.finite_connectedComponents).symm g).2 : Matrix n n 𝕜) := by
  rfl

/-- Evaluating `splitComponentHom` on a Cartan pair `(k, X) ∈ K_H × 𝔭_H`. -/
@[simp]
theorem toAdd_splitComponentHom_cartanHomeomorph (hH : H.IsSelfAdjointLinearGroup)
    (p : H.unitaryPart × H.hermitianLieSubmodule) :
    Multiplicative.toAdd (H.splitComponentHom hH
      (H.cartanHomeomorphOfIsClosed hH.isClosed hH.star_mem hH.finite_connectedComponents p)) =
      H.splitCenterLieSubmodule.projectionOnto _
        (TauCeti.isCompl_reTraceForm_orthogonal H.splitCenterLieSubmodule)
        (p.2 : Matrix n n 𝕜) := by
  rw [toAdd_splitComponentHom_apply,
    (H.cartanHomeomorphOfIsClosed hH.isClosed hH.star_mem
      hH.finite_connectedComponents).symm_apply_apply]

/-- Evaluating `splitComponentHom` at `k * exp X` for `k ∈ K_H` and `X ∈ 𝔭_H`. -/
theorem toAdd_splitComponentHom_mul_expUnit (hH : H.IsSelfAdjointLinearGroup)
    (k : H.unitaryPart) (X : H.hermitianLieSubmodule) :
    Multiplicative.toAdd (H.splitComponentHom hH
      (⟨Unitary.toUnits (k : unitaryGroup n 𝕜), mem_unitaryPart.1 k.property⟩ *
        H.expUnitMem hH.isClosed ⟨X, (mem_hermitianLieSubmodule.1 X.property).2⟩)) =
      H.splitCenterLieSubmodule.projectionOnto _
        (TauCeti.isCompl_reTraceForm_orthogonal H.splitCenterLieSubmodule)
        (X : Matrix n n 𝕜) := by
  have hcart :
      H.cartanHomeomorphOfIsClosed hH.isClosed hH.star_mem hH.finite_connectedComponents (k, X) =
        ⟨Unitary.toUnits (k : unitaryGroup n 𝕜), mem_unitaryPart.1 k.property⟩ *
          H.expUnitMem hH.isClosed ⟨X, (mem_hermitianLieSubmodule.1 X.property).2⟩ :=
    Subtype.ext <| Units.ext <| by simp [TauCeti.expUnit_coe]
  rw [← hcart, toAdd_splitComponentHom_cartanHomeomorph]

private theorem toAdd_splitComponentHom_expUnit (hH : H.IsSelfAdjointLinearGroup)
    (X : H.hermitianLieSubmodule) :
    Multiplicative.toAdd (H.splitComponentHom hH
      (H.expUnitMem hH.isClosed ⟨(X : Matrix n n 𝕜), (mem_hermitianLieSubmodule.1 X.property).2⟩)) =
      splitCenterProj H (X : Matrix n n 𝕜) := by
  have h := toAdd_splitComponentHom_mul_expUnit hH 1 X
  have h1 : (⟨Unitary.toUnits ((1 : H.unitaryPart) : unitaryGroup n 𝕜),
      mem_unitaryPart.1 (1 : H.unitaryPart).property⟩ : H) = 1 := Subtype.ext (by simp)
  rw [h1, one_mul] at h
  exact h

/-- Pairing `Multiplicative.toAdd (splitComponentHom g)` against any `Z ∈ F` equals pairing `Z`
against the Cartan Hermitian exponent of `g`. -/
theorem reTraceForm_toAdd_splitComponentHom (hH : H.IsSelfAdjointLinearGroup)
    (Z : H.splitCenterLieSubmodule) (g : H) :
    TauCeti.reTraceForm 𝕜 n n (Z : Matrix n n 𝕜)
      ((Multiplicative.toAdd (H.splitComponentHom hH g) : H.splitCenterLieSubmodule) :
        Matrix n n 𝕜) =
      TauCeti.reTraceForm 𝕜 n n (Z : Matrix n n 𝕜)
        (((H.cartanHomeomorphOfIsClosed hH.isClosed hH.star_mem
          hH.finite_connectedComponents).symm g).2 : Matrix n n 𝕜) :=
  reTraceForm_splitCenterProj Z _

/-- `splitComponentHom` sends `expUnit Z` to `ofAdd Z` for `Z ∈ F`. -/
@[simp]
theorem splitComponentHom_expUnit_of_mem_splitCenterLieSubmodule (hH : H.IsSelfAdjointLinearGroup)
    (Z : H.splitCenterLieSubmodule) :
    H.splitComponentHom hH
      (H.expUnitMem hH.isClosed
        ⟨(Z : Matrix n n 𝕜), mem_linearLieSubalgebra_of_mem_splitCenterLieSubmodule Z.property⟩) =
      Multiplicative.ofAdd Z := by
  apply Multiplicative.toAdd.injective
  have h := toAdd_splitComponentHom_expUnit hH
    ⟨Z, splitCenterLieSubmodule_le_hermitianLieSubmodule Z.property⟩
  simpa using h

/-- `splitComponentHom` vanishes on `expUnit X` when `X ∈ 𝔭₀`. -/
@[simp]
theorem splitComponentHom_expUnit_of_mem_splitCenterOrthogonalLieSubmodule
    (hH : H.IsSelfAdjointLinearGroup) {X : Matrix n n 𝕜}
    (hX : X ∈ H.splitCenterOrthogonalLieSubmodule) :
    H.splitComponentHom hH
      (H.expUnitMem hH.isClosed
        ⟨X, (mem_hermitianLieSubmodule.1
          (splitCenterOrthogonalLieSubmodule_le_hermitianLieSubmodule hX)).2⟩) = 1 := by
  apply Multiplicative.toAdd.injective
  rw [toAdd_one]
  have h := toAdd_splitComponentHom_expUnit hH
    ⟨X, splitCenterOrthogonalLieSubmodule_le_hermitianLieSubmodule hX⟩
  rw [(splitCenterProj_eq_zero_iff
    (splitCenterOrthogonalLieSubmodule_le_hermitianLieSubmodule hX)).2 hX] at h
  exact h

/-- `splitComponentHom` vanishes on the unitary part `K_H`. -/
@[simp]
theorem splitComponentHom_unitaryPart (hH : H.IsSelfAdjointLinearGroup) (k : H.unitaryPart) :
    H.splitComponentHom hH ⟨Unitary.toUnits (k : unitaryGroup n 𝕜),
      mem_unitaryPart.1 k.property⟩ = 1 := by
  apply Multiplicative.toAdd.injective
  let e := H.cartanHomeomorphOfIsClosed hH.isClosed hH.star_mem hH.finite_connectedComponents
  have he : e (k, 0) =
      (⟨Unitary.toUnits (k : unitaryGroup n 𝕜), mem_unitaryPart.1 k.property⟩ : H) :=
    Subtype.ext <| Units.ext <| by simp [e]
  have hsymm :
      e.symm ⟨Unitary.toUnits (k : unitaryGroup n 𝕜), mem_unitaryPart.1 k.property⟩ = (k, 0) :=
    e.symm_apply_eq.2 he.symm
  rw [toAdd_splitComponentHom_apply, hsymm]
  simp

/-- Membership in `ker (H.splitComponentHom)` means the Cartan Hermitian factor lies in `𝔭₀`. -/
theorem mem_ker_splitComponentHom_iff (hH : H.IsSelfAdjointLinearGroup) (g : H) :
    g ∈ (H.splitComponentHom hH).toMonoidHom.ker ↔
      (((H.cartanHomeomorphOfIsClosed hH.isClosed hH.star_mem
        hH.finite_connectedComponents).symm g).2 : Matrix n n 𝕜) ∈
        H.splitCenterOrthogonalLieSubmodule := by
  rw [MonoidHom.mem_ker, ContinuousMonoidHom.coe_toMonoidHom, MonoidHom.coe_ofClass,
    ← toAdd_eq_zero, toAdd_splitComponentHom_eq_splitCenterProj]
  exact splitCenterProj_eq_zero_iff
    ((H.cartanHomeomorphOfIsClosed hH.isClosed hH.star_mem
      hH.finite_connectedComponents).symm g).2.property

variable (H) in
/-- The continuous exponential homomorphism `Multiplicative F →ₜ* H` sending `Z ∈ F` to
`expUnit Z`. -/
def splitCenterExpHom (hH : IsClosed (H : Set (GL n 𝕜))) :
    ContinuousMonoidHom (Multiplicative H.splitCenterLieSubmodule) H where
  toFun Z := H.expUnitMem hH
    ⟨(Multiplicative.toAdd Z : H.splitCenterLieSubmodule),
      mem_linearLieSubalgebra_of_mem_splitCenterLieSubmodule (Multiplicative.toAdd Z).property⟩
  map_one' := Subtype.ext <| by simp
  map_mul' Z₁ Z₂ := Subtype.ext <| by
    simpa [TauCeti.expUnit_coe] using TauCeti.expUnit_add_of_commute
      ((mem_splitCenterLieSubmodule.1 (Multiplicative.toAdd Z₁).property).2.1
        ((Multiplicative.toAdd Z₂ : H.splitCenterLieSubmodule) : Matrix n n 𝕜)
        (mem_linearLieSubalgebra_of_mem_splitCenterLieSubmodule (Multiplicative.toAdd Z₂).property))
  continuous_toFun := continuous_induced_rng.2 <| by
    simpa only [Function.comp_def, Subgroup.coe_expUnitMem] using
      TauCeti.continuous_expUnit.comp (continuous_subtypeVal.comp continuous_toAdd)

/-- Coercion of `H.splitCenterExpHom` to `GL n 𝕜` is `TauCeti.expUnit`. -/
@[simp]
theorem coe_splitCenterExpHom (hH : IsClosed (H : Set (GL n 𝕜)))
    (Z : Multiplicative H.splitCenterLieSubmodule) :
    ((H.splitCenterExpHom hH Z : H) : GL n 𝕜) =
      TauCeti.expUnit ((Multiplicative.toAdd Z : H.splitCenterLieSubmodule) : Matrix n n 𝕜) := by
  simp [splitCenterExpHom]

/-- Every element in the image of `H.splitCenterExpHom` lies in the centre of `H`. -/
theorem splitCenterExpHom_mem_center (hH : IsClosed (H : Set (GL n 𝕜)))
    (Z : Multiplicative H.splitCenterLieSubmodule) :
    H.splitCenterExpHom hH Z ∈ Subgroup.center H := by
  have hmem :=
    expUnit_mem_center_of_mem_splitCenterLieSubmodule hH (Multiplicative.toAdd Z).property
  convert hmem
  exact coe_splitCenterExpHom hH Z

/-- `splitCenterExpHom` is a right inverse to `splitComponentHom`. -/
@[simp]
theorem splitComponentHom_splitCenterExpHom (hH : H.IsSelfAdjointLinearGroup)
    (Z : Multiplicative H.splitCenterLieSubmodule) :
    H.splitComponentHom hH (H.splitCenterExpHom hH.isClosed Z) = Z :=
  (splitComponentHom_expUnit_of_mem_splitCenterLieSubmodule hH
    (Multiplicative.toAdd Z)).trans (ofAdd_toAdd Z)

end SplitHom

end Subgroup
