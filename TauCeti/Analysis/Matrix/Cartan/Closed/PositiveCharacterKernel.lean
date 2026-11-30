/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.Cartan.Closed.SplitComponent
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Algebra.Lie.CartanInvolution.Matrix
import TauCeti.Geometry.Lie.Subgroup.Character

/-!
# The positive character kernel of a closed self-adjoint linear group

Let `H` be a **self-adjoint closed linear group** (`Subgroup.IsSelfAdjointLinearGroup`), i.e., a
closed subgroup of `GL(n, 𝕜)` (for `𝕜 = ℝ` or `ℂ`) stable under the conjugate transpose `g ↦ gᴴ`
and having finitely many connected components. Using `Subgroup.splitComponentHom` from
`TauCeti.Analysis.Matrix.Cartan.Closed.SplitComponent` and the linear-functional differentiation
`Subgroup.linearMapOfContinuousMonoidHom` from `TauCeti.Geometry.Lie.Subgroup.Character`, this file
identifies the positive character kernel `⁰H` (`Subgroup.positiveCharacterKernel H`) and
establishes its closure properties:

* `Subgroup.positiveCharacterKernel_eq_ker_splitComponentHom`: `⁰H = ker splitComponentHom`.
* `Subgroup.mem_ambientPositiveCharacterKernel_iff_splitCenterOrthogonal`: Cartan decomposition
  `⁰H = K_H · exp 𝔭₀` inside `GL(n, 𝕜)`.
* `Subgroup.positiveCharacterKernelProdContinuousMulEquiv`: `H ≃ₜ* ⁰H × Multiplicative F`.
* `Subgroup.existsUnique_ambientPositiveCharacterKernel_mul_exp_of_mem`: unique factorization
  `H = ⁰H · exp F`.
* `Subgroup.IsSelfAdjointLinearGroup.ambientPositiveCharacterKernel`: `⁰H` is itself a closed
  self-adjoint linear group, with trivial split component
  (`Subgroup.splitCenterLieSubmodule_ambientPositiveCharacterKernel_eq_bot`) and idempotence
  (`Subgroup.ambientPositiveCharacterKernel_ambientPositiveCharacterKernel`).

## References

* A. W. Knapp, *Lie Groups Beyond an Introduction*, 2nd ed., Progress in Mathematics 140,
  Birkhäuser, 2002, Chapter VII, §2 (for the classical reductive case where `Ad(H)` fixes the
  centre, so `F` is the entire Hermitian centre; the general `H`-fixed `F` treated here extends
  this to arbitrary closed self-adjoint linear groups with finitely many connected components via
  a Riesz-representative argument on the Hermitian centre).
-/

public section

noncomputable section

open Matrix Matrix.GeneralLinearGroup NormedSpace Manifold

open scoped Manifold MatrixOrder Matrix.Norms.L2Operator

attribute [local instance] Matrix.l2OpNormedAlgebraReal TauCeti.normedAlgebraRatOfReal

attribute [local instance 100] LieRing.ofAssociativeRing

namespace Subgroup

variable {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

section PositiveKernel

variable {H : Subgroup (GL n 𝕜)}

/-! ### Identification of the positive character kernel -/

/-- Auxiliary continuous real-valued character from `H` to `ℝ` obtained by pairing
`splitComponentHom` with a fixed `Z ∈ F`. -/
private def splitComponentPairingChar (hH : H.IsSelfAdjointLinearGroup)
    (Z : H.splitCenterLieSubmodule) :
    ContinuousMonoidHom H (Multiplicative ℝ) where
  toFun g := Multiplicative.ofAdd (TauCeti.reTraceForm 𝕜 n n (Z : Matrix n n 𝕜)
    ((Multiplicative.toAdd (H.splitComponentHom hH g) : H.splitCenterLieSubmodule) :
      Matrix n n 𝕜))
  map_one' := by
    rw [map_one, toAdd_one, ZeroMemClass.coe_zero, map_zero, ofAdd_zero]
  map_mul' g₁ g₂ := by
    rw [map_mul, toAdd_mul, Submodule.coe_add, map_add, ofAdd_add]
  continuous_toFun := by
    refine continuous_ofAdd.comp ?_
    have hZ : Continuous (fun A : Matrix n n 𝕜 ↦ TauCeti.reTraceForm 𝕜 n n (Z : Matrix n n 𝕜) A) :=
      LinearMap.continuous_of_finiteDimensional (TauCeti.reTraceForm 𝕜 n n (Z : Matrix n n 𝕜))
    exact hZ.comp (continuous_subtypeVal.comp
      (continuous_toAdd.comp (H.splitComponentHom hH).continuous))

variable (H) in
/-- The real subspace of Hermitian elements in the centre of `H.linearLieSubalgebra`. -/
private def selfAdjointCenter : Submodule ℝ (Matrix n n 𝕜) :=
  (LieAlgebra.center ℝ H.linearLieSubalgebra).toSubmodule.map
      H.linearLieSubalgebra.incl.toLinearMap ⊓
    selfAdjoint.submodule ℝ (Matrix n n 𝕜)

private theorem mem_linearLieSubalgebra_of_mem_selfAdjointCenter {v : Matrix n n 𝕜}
    (hv : v ∈ selfAdjointCenter H) : v ∈ H.linearLieSubalgebra := by
  obtain ⟨w, _, rfl⟩ := Submodule.mem_map.1 hv.1
  exact w.property

private theorem mem_center_of_mem_selfAdjointCenter {v : Matrix n n 𝕜}
    (hv : v ∈ selfAdjointCenter H) :
    (⟨v, mem_linearLieSubalgebra_of_mem_selfAdjointCenter hv⟩ : H.linearLieSubalgebra) ∈
      LieAlgebra.center ℝ H.linearLieSubalgebra := by
  obtain ⟨w, hw, hweq⟩ := Submodule.mem_map.1 hv.1
  have : (⟨v, mem_linearLieSubalgebra_of_mem_selfAdjointCenter hv⟩ : H.linearLieSubalgebra) = w :=
    Subtype.ext hweq.symm
  rwa [this]

/-- The centre of `H.linearLieSubalgebra` is stable under `Ad u` for `u ∈ H`. -/
private theorem conj_mem_center_linearLieSubalgebra {u : GL n 𝕜} (hu : u ∈ H)
    {v : Matrix n n 𝕜} (hv : v ∈ H.linearLieSubalgebra)
    (hvZ : (⟨v, hv⟩ : H.linearLieSubalgebra) ∈ LieAlgebra.center ℝ H.linearLieSubalgebra) :
    (⟨(u : Matrix n n 𝕜) * v * ((u⁻¹ : GL n 𝕜) : Matrix n n 𝕜),
        H.conj_mem_linearLieSubalgebra hu hv⟩ : H.linearLieSubalgebra) ∈
      LieAlgebra.center ℝ H.linearLieSubalgebra := by
  refine (LieModule.mem_maxTrivSubmodule ℝ H.linearLieSubalgebra
    H.linearLieSubalgebra _).2 fun Y ↦ Subtype.ext ?_
  -- Centrality of `v` with `u⁻¹ Y u ∈ 𝔤` gives `(u⁻¹ Y u) v = v (u⁻¹ Y u)`.
  have hc := (LieModule.mem_maxTrivSubmodule ℝ H.linearLieSubalgebra
    H.linearLieSubalgebra _).1 hvZ ⟨_, H.conj_mem_linearLieSubalgebra (H.inv_mem hu) Y.property⟩
  have hcEq : (((u⁻¹ : GL n 𝕜) : Matrix n n 𝕜) * Y * (u : Matrix n n 𝕜)) * v =
      v * (((u⁻¹ : GL n 𝕜) : Matrix n n 𝕜) * Y * (u : Matrix n n 𝕜)) :=
    sub_eq_zero.1 (congrArg Subtype.val hc)
  have hu1 : (u : Matrix n n 𝕜) * ((u⁻¹ : GL n 𝕜) : Matrix n n 𝕜) = 1 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hcomm : (Y : Matrix n n 𝕜) * ((u : Matrix n n 𝕜) * v * ((u⁻¹ : GL n 𝕜) : Matrix n n 𝕜)) =
      ((u : Matrix n n 𝕜) * v * ((u⁻¹ : GL n 𝕜) : Matrix n n 𝕜)) * Y := by
    calc (Y : Matrix n n 𝕜) * ((u : Matrix n n 𝕜) * v * ((u⁻¹ : GL n 𝕜) : Matrix n n 𝕜))
      _ = ((u : Matrix n n 𝕜) * ((u⁻¹ : GL n 𝕜) : Matrix n n 𝕜)) * Y *
            ((u : Matrix n n 𝕜) * v * ((u⁻¹ : GL n 𝕜) : Matrix n n 𝕜)) := by
          rw [hu1, Matrix.one_mul]
      _ = (u : Matrix n n 𝕜) *
            ((((u⁻¹ : GL n 𝕜) : Matrix n n 𝕜) * Y * (u : Matrix n n 𝕜)) * v) *
            ((u⁻¹ : GL n 𝕜) : Matrix n n 𝕜) := by
          simp only [Matrix.mul_assoc]
      _ = (u : Matrix n n 𝕜) *
            (v * (((u⁻¹ : GL n 𝕜) : Matrix n n 𝕜) * Y * (u : Matrix n n 𝕜))) *
            ((u⁻¹ : GL n 𝕜) : Matrix n n 𝕜) := by rw [hcEq]
      _ = ((u : Matrix n n 𝕜) * v * ((u⁻¹ : GL n 𝕜) : Matrix n n 𝕜)) *
            (Y * ((u : Matrix n n 𝕜) * ((u⁻¹ : GL n 𝕜) : Matrix n n 𝕜))) := by
          simp only [Matrix.mul_assoc]
      _ = ((u : Matrix n n 𝕜) * v * ((u⁻¹ : GL n 𝕜) : Matrix n n 𝕜)) * Y := by
          rw [hu1, Matrix.mul_one]
  rw [LieSubalgebra.coe_bracket, ZeroMemClass.coe_zero, Ring.lie_def, hcomm, sub_self]

private theorem conj_mem_selfAdjointCenter_of_unitary {u : GL n 𝕜} (hu : u ∈ H)
    (hustar : ((u⁻¹ : GL n 𝕜) : Matrix n n 𝕜) = (u : Matrix n n 𝕜)ᴴ) {v : Matrix n n 𝕜}
    (hv : v ∈ selfAdjointCenter H) :
    (u : Matrix n n 𝕜) * v * ((u⁻¹ : GL n 𝕜) : Matrix n n 𝕜) ∈ selfAdjointCenter H := by
  have hconj_v : (u : Matrix n n 𝕜) * v * ((u⁻¹ : GL n 𝕜) : Matrix n n 𝕜) ∈
      H.linearLieSubalgebra :=
    H.conj_mem_linearLieSubalgebra hu (mem_linearLieSubalgebra_of_mem_selfAdjointCenter hv)
  refine ⟨Submodule.mem_map.2 ⟨⟨_, hconj_v⟩,
    conj_mem_center_linearLieSubalgebra hu _ (mem_center_of_mem_selfAdjointCenter hv), rfl⟩, ?_⟩
  rw [SetLike.mem_coe, ← Submodule.mem_toAddSubgroup, selfAdjoint.toAddSubgroup_submodule,
    selfAdjoint.mem_iff]
  have hstar_inv : ((u⁻¹ : GL n 𝕜) : Matrix n n 𝕜)ᴴ = (u : Matrix n n 𝕜) := by
    rw [hustar, conjTranspose_conjTranspose]
  rw [Matrix.star_eq_conjTranspose, conjTranspose_mul, conjTranspose_mul,
    hstar_inv, ← hustar, hv.2.isHermitian.eq, Matrix.mul_assoc]

/-- Any Riesz representative `W` of `ℓ` on `selfAdjointCenter H` commutes with every `k ∈ K_H`. -/
private theorem commute_unitaryPart_riesz (hH : IsClosed (H : Set (GL n 𝕜)))
    (φ : ContinuousMonoidHom H (Multiplicative ℝ)) (W : selfAdjointCenter H)
    (hW : ∀ v : selfAdjointCenter H, TauCeti.reTraceForm 𝕜 n n (W : Matrix n n 𝕜) v =
      H.linearMapOfContinuousMonoidHom hH φ
        ⟨v.val, mem_linearLieSubalgebra_of_mem_selfAdjointCenter v.property⟩)
    (k : H.unitaryPart) :
    Commute ((Unitary.toUnits (k : unitaryGroup n 𝕜) : GL n 𝕜) : Matrix n n 𝕜)
      (W : Matrix n n 𝕜) := by
  let kU : GL n 𝕜 := Unitary.toUnits (k : unitaryGroup n 𝕜)
  have hkstar : ((kU⁻¹ : GL n 𝕜) : Matrix n n 𝕜) = (kU : Matrix n n 𝕜)ᴴ := by
    rw [← Matrix.star_eq_conjTranspose]
    exact (Units.mem_unitary_iff_star_eq_inv.1 (k : unitaryGroup n 𝕜).property).symm
  have hinvH : ((kU⁻¹ : GL n 𝕜) : Matrix n n 𝕜)ᴴ = kU := by rw [hkstar, conjTranspose_conjTranspose]
  -- Consider `dW = k W k⁻¹ - W ∈ selfAdjointCenter H` and its conjugate `v' = k⁻¹ dW k`.
  let kWk : selfAdjointCenter H :=
    ⟨(kU : Matrix n n 𝕜) * W * ((kU⁻¹ : GL n 𝕜) : Matrix n n 𝕜),
      conj_mem_selfAdjointCenter_of_unitary (mem_unitaryPart.1 k.property) hkstar W.property⟩
  let dW : selfAdjointCenter H := kWk - W
  let v' : selfAdjointCenter H :=
    ⟨((kU⁻¹ : GL n 𝕜) : Matrix n n 𝕜) * dW * kU, by
      simpa only [inv_inv] using conj_mem_selfAdjointCenter_of_unitary
        (H.inv_mem (mem_unitaryPart.1 k.property)) (by rw [inv_inv, hinvH]) dW.property⟩
  -- Cyclicity of the trace and `Ad(H)`-invariance of `ℓ` force `⟪dW, dW⟫ = 0`, hence `dW = 0`.
  have hW_v' : TauCeti.reTraceForm 𝕜 n n (W : Matrix n n 𝕜) v' =
      TauCeti.reTraceForm 𝕜 n n (kWk : Matrix n n 𝕜) dW := by
    simp only [TauCeti.reTraceForm_apply, v', kWk, conjTranspose_mul, ← hkstar, hinvH]
    congr 1
    simp only [← Matrix.mul_assoc]
    rw [trace_mul_comm _ (kU : Matrix n n 𝕜)]
    simp only [← Matrix.mul_assoc]
  have hconj_ℓ : H.linearMapOfContinuousMonoidHom hH φ
        ⟨v'.val, mem_linearLieSubalgebra_of_mem_selfAdjointCenter v'.property⟩ =
      H.linearMapOfContinuousMonoidHom hH φ
        ⟨dW.val, mem_linearLieSubalgebra_of_mem_selfAdjointCenter dW.property⟩ := by
    simpa only [v', inv_inv] using linearMapOfContinuousMonoidHom_conj hH φ (h := kU⁻¹)
      (H.inv_mem (mem_unitaryPart.1 k.property))
      ⟨dW.val, mem_linearLieSubalgebra_of_mem_selfAdjointCenter dW.property⟩
  have hzero : TauCeti.reTraceForm 𝕜 n n (dW : Matrix n n 𝕜) (dW : Matrix n n 𝕜) = 0 := by
    have hsub0 : TauCeti.reTraceForm 𝕜 n n (kWk : Matrix n n 𝕜) dW -
        TauCeti.reTraceForm 𝕜 n n (W : Matrix n n 𝕜) dW = 0 := by
      rw [← hW_v', hW v', hW dW, hconj_ℓ, sub_self]
    exact (congrFun (congrArg DFunLike.coe (map_sub (TauCeti.reTraceForm 𝕜 n n)
      (kWk : Matrix n n 𝕜) W)) (dW : Matrix n n 𝕜)).trans hsub0
  have hdW0 : (dW : Matrix n n 𝕜) = 0 := by
    by_contra hne
    exact (TauCeti.posDef_reTraceForm 𝕜 n n (dW : Matrix n n 𝕜) hne).ne' hzero
  rw [Commute, SemiconjBy]
  simpa [kWk, kU, Matrix.mul_assoc, ← Units.val_mul] using
    congrArg (· * (kU : Matrix n n 𝕜)) (sub_eq_zero.1 hdW0)

private theorem riesz_mem_splitCenterLieSubmodule (hH : H.IsSelfAdjointLinearGroup)
    (φ : ContinuousMonoidHom H (Multiplicative ℝ)) (W : selfAdjointCenter H)
    (hW : ∀ v : selfAdjointCenter H, TauCeti.reTraceForm 𝕜 n n (W : Matrix n n 𝕜) v =
      H.linearMapOfContinuousMonoidHom hH.isClosed φ
        ⟨v.val, mem_linearLieSubalgebra_of_mem_selfAdjointCenter v.property⟩) :
    (W : Matrix n n 𝕜) ∈ H.splitCenterLieSubmodule := by
  refine mem_splitCenterLieSubmodule.2 ⟨mem_hermitianLieSubmodule.2
      ⟨W.property.2, mem_linearLieSubalgebra_of_mem_selfAdjointCenter W.property⟩,
    fun Y hY ↦ ?_, fun h hh ↦ ?_⟩
  · have hcomm := (LieModule.mem_maxTrivSubmodule ℝ H.linearLieSubalgebra
      H.linearLieSubalgebra _).1 (mem_center_of_mem_selfAdjointCenter W.property) ⟨Y, hY⟩
    exact (sub_eq_zero.1 (congrArg Subtype.val hcomm)).symm
  · let p := hH.cartanHomeomorph.symm ⟨h, hh⟩
    have hcomm_exp : Commute (TauCeti.expUnit (p.2 : Matrix n n 𝕜) : Matrix n n 𝕜)
        (W : Matrix n n 𝕜) := by
      have hc := (LieModule.mem_maxTrivSubmodule ℝ H.linearLieSubalgebra
        H.linearLieSubalgebra _).1 (mem_center_of_mem_selfAdjointCenter W.property)
        ⟨p.2, (mem_hermitianLieSubmodule.1 p.2.property).2⟩
      have hcp : Commute (p.2 : Matrix n n 𝕜) (W : Matrix n n 𝕜) :=
        sub_eq_zero.1 (congrArg Subtype.val hc)
      rw [TauCeti.expUnit_coe]
      exact hcp.exp_left
    have h_eq : (h : Matrix n n 𝕜) =
        ((Unitary.toUnits (p.1 : unitaryGroup n 𝕜) : GL n 𝕜) : Matrix n n 𝕜) *
          (TauCeti.expUnit (p.2 : Matrix n n 𝕜) : Matrix n n 𝕜) := by
      have hfactor := congrArg (fun x : H ↦ ((x : GL n 𝕜) : Matrix n n 𝕜))
        (unitaryPart_mul_expUnit_cartanHomeomorph_symm hH ⟨h, hh⟩)
      simpa [p] using hfactor.symm
    rw [h_eq]
    exact (commute_unitaryPart_riesz hH.isClosed φ W hW p.1).mul_left hcomm_exp

/-- Construct the Riesz representative `W ∈ selfAdjointCenter H` of the restriction of
`H.linearMapOfContinuousMonoidHom hH φ` to `selfAdjointCenter H`. -/
private theorem exists_riesz_selfAdjointCenter (hH : IsClosed (H : Set (GL n 𝕜)))
    (φ : ContinuousMonoidHom H (Multiplicative ℝ)) :
    ∃ W : selfAdjointCenter H, ∀ v : selfAdjointCenter H,
      TauCeti.reTraceForm 𝕜 n n (W : Matrix n n 𝕜) v =
        H.linearMapOfContinuousMonoidHom hH φ
          ⟨v.val, mem_linearLieSubalgebra_of_mem_selfAdjointCenter v.property⟩ := by
  let ℓ := H.linearMapOfContinuousMonoidHom hH φ
  let ℓV : selfAdjointCenter H →ₗ[ℝ] ℝ :=
    { toFun v := ℓ ⟨v.val, mem_linearLieSubalgebra_of_mem_selfAdjointCenter v.property⟩
      map_add' u v := by
        simpa using ℓ.map_add ⟨u.val, mem_linearLieSubalgebra_of_mem_selfAdjointCenter u.property⟩
          ⟨v.val, mem_linearLieSubalgebra_of_mem_selfAdjointCenter v.property⟩
      map_smul' c v := by
        simpa using ℓ.map_smul c
          ⟨v.val, mem_linearLieSubalgebra_of_mem_selfAdjointCenter v.property⟩ }
  let BV := (TauCeti.reTraceForm 𝕜 n n).restrict (selfAdjointCenter H)
  let W := (BV.toDual (TauCeti.nondegenerate_reTraceForm_restrict (selfAdjointCenter H))).symm ℓV
  exact ⟨W, fun v ↦ LinearMap.BilinForm.apply_toDual_symm_apply (B := BV) ℓV v⟩

/-- Every continuous homomorphism `H →* Multiplicative ℝ` vanishes on `exp X` for every
`X ∈ 𝔭₀ = H.splitCenterOrthogonalLieSubmodule`. -/
private theorem positiveCharacterKernel_aux_exp_eq_zero (hH : H.IsSelfAdjointLinearGroup)
    {X : Matrix n n 𝕜} (hX : X ∈ H.splitCenterOrthogonalLieSubmodule)
    (φ : H →* Multiplicative ℝ) (hφ : Continuous φ) :
    Multiplicative.toAdd (φ (H.expUnitMem hH.isClosed
      ⟨X, (mem_hermitianLieSubmodule.1
        (splitCenterOrthogonalLieSubmodule_le_hermitianLieSubmodule hX)).2⟩)) = 0 := by
  let ψ : ContinuousMonoidHom H (Multiplicative ℝ) := ⟨φ, hφ⟩
  let ℓ := H.linearMapOfContinuousMonoidHom hH.isClosed ψ
  have h𝔤star : ∀ Y ∈ H.linearLieSubalgebra, Yᴴ ∈ H.linearLieSubalgebra := fun Y hY ↦ by
    simpa only [← Matrix.star_eq_conjTranspose] using
      H.star_mem_linearLieSubalgebra hH.isClosed hH.star_mem hY
  have hX𝔤 : X ∈ H.linearLieSubalgebra :=
    (mem_hermitianLieSubmodule.1 (splitCenterOrthogonalLieSubmodule_le_hermitianLieSubmodule hX)).2
  have hXsa : IsSelfAdjoint X :=
    (mem_hermitianLieSubmodule.1 (splitCenterOrthogonalLieSubmodule_le_hermitianLieSubmodule hX)).1
  -- Split `X = z + d` with `z` Hermitian in `Z(𝔤)` and `d ∈ [𝔤, 𝔤]`.
  obtain ⟨z, hz, d, hd, hzd, hz_sa⟩ :=
    H.linearLieSubalgebra.exists_center_add_derived_of_isSelfAdjoint h𝔤star (X := ⟨X, hX𝔤⟩) hXsa
  have hzV : (z : Matrix n n 𝕜) ∈ selfAdjointCenter H :=
    ⟨Submodule.mem_map.2 ⟨z, hz, rfl⟩, hz_sa⟩
  -- The Riesz representative `W` of `ℓ` on `selfAdjointCenter H` lies in `F`, hence is orthogonal
  -- to `X` and to `d ∈ [𝔤, 𝔤]`, forcing `ℓ z = ⟪W, z⟫ = 0`.
  obtain ⟨W, hW⟩ := exists_riesz_selfAdjointCenter hH.isClosed ψ
  have hWF := riesz_mem_splitCenterLieSubmodule hH ψ W hW
  have hW_X : TauCeti.reTraceForm 𝕜 n n (W : Matrix n n 𝕜) X = 0 :=
    (mem_splitCenterOrthogonalLieSubmodule.1 hX).2 W hWF
  have hW_d : TauCeti.reTraceForm 𝕜 n n (W : Matrix n n 𝕜) d = 0 :=
    H.linearLieSubalgebra.reTraceForm_center_derivedSeries_eq_zero h𝔤star
      (mem_center_of_mem_selfAdjointCenter W.property) hd
  have hW_z : TauCeti.reTraceForm 𝕜 n n (W : Matrix n n 𝕜) z = 0 := by
    have hX_eq : X = (z : Matrix n n 𝕜) + d := congrArg Subtype.val hzd
    rw [hX_eq, map_add, hW_d, add_zero] at hW_X
    exact hW_X
  have hℓX : ℓ ⟨X, hX𝔤⟩ = 0 := by
    rw [show (⟨X, hX𝔤⟩ : H.linearLieSubalgebra) = z + d from hzd, map_add,
      linearMapOfContinuousMonoidHom_eq_zero_of_mem_derivedSeries hH.isClosed ψ hd, add_zero]
    have hℓz : ℓ z =
        TauCeti.reTraceForm 𝕜 n n (W : Matrix n n 𝕜) (⟨z, hzV⟩ : selfAdjointCenter H) :=
      (hW ⟨z, hzV⟩).symm
    rw [hℓz, hW_z]
  simpa [ℓ, ψ] using hℓX

/-- **Knapp, Ch. VII §2 (generalized to arbitrary closed self-adjoint linear groups).** The
positive character kernel `⁰H` of a closed self-adjoint linear group `H ≤ GL n 𝕜` is the kernel of
`H.splitComponentHom`: `⁰H = ker (splitComponentHom H)`. -/
theorem positiveCharacterKernel_eq_ker_splitComponentHom (hH : H.IsSelfAdjointLinearGroup) :
    Subgroup.positiveCharacterKernel H = (H.splitComponentHom hH).toMonoidHom.ker := by
  refine le_antisymm ?_ ?_
  · intro g hg
    rw [MonoidHom.mem_ker, ContinuousMonoidHom.coe_toMonoidHom]
    apply Multiplicative.toAdd.injective
    rw [toAdd_one]
    apply Subtype.ext
    by_contra hne
    have hpos : 0 < TauCeti.reTraceForm 𝕜 n n
        ((Multiplicative.toAdd (H.splitComponentHom hH g) : H.splitCenterLieSubmodule) :
          Matrix n n 𝕜)
        ((Multiplicative.toAdd (H.splitComponentHom hH g) : H.splitCenterLieSubmodule) :
          Matrix n n 𝕜) :=
      TauCeti.posDef_reTraceForm 𝕜 n n _ hne
    let Z : H.splitCenterLieSubmodule := Multiplicative.toAdd (H.splitComponentHom hH g)
    let χ := splitComponentPairingChar hH Z
    have h0 : Multiplicative.toAdd (χ g) = 0 :=
      toAdd_eq_zero.2 (mem_positiveCharacterKernel.1 hg χ.toMonoidHom χ.continuous)
    have h0' : TauCeti.reTraceForm 𝕜 n n (Z : Matrix n n 𝕜) (Z : Matrix n n 𝕜) = 0 := by
      simpa only [χ, splitComponentPairingChar, ContinuousMonoidHom.coe_mk, MonoidHom.coe_mk,
        OneHom.coe_mk, toAdd_ofAdd] using h0
    exact hpos.ne' h0'
  · intro g hg
    rw [mem_ker_splitComponentHom_iff hH] at hg
    refine mem_positiveCharacterKernel.2 fun φ hφ ↦ ?_
    conv_lhs => rw [← unitaryPart_mul_expUnit_cartanHomeomorph_symm hH g]
    have hk1 : φ ⟨Unitary.toUnits ((hH.cartanHomeomorph.symm g).1 : unitaryGroup n 𝕜),
        mem_unitaryPart.1 (hH.cartanHomeomorph.symm g).1.property⟩ = 1 :=
      mem_positiveCharacterKernel.1 (unitaryPart_mem_positiveCharacterKernel hH.isClosed _) φ hφ
    have ha1 : φ (H.expUnitMem hH.isClosed
        ⟨((hH.cartanHomeomorph.symm g).2 : Matrix n n 𝕜),
          (mem_hermitianLieSubmodule.1 (hH.cartanHomeomorph.symm g).2.property).2⟩) = 1 :=
      Multiplicative.toAdd.injective <| by
        rw [toAdd_one]
        exact positiveCharacterKernel_aux_exp_eq_zero hH hg φ hφ
    rw [map_mul, hk1, ha1, mul_one]

/-- `splitComponentHom` vanishes on the positive character kernel `⁰H`. -/
@[simp]
theorem splitComponentHom_positiveCharacterKernel (hH : H.IsSelfAdjointLinearGroup) {x : H}
    (hx : x ∈ Subgroup.positiveCharacterKernel H) : H.splitComponentHom hH x = 1 :=
  MonoidHom.mem_ker.1 ((positiveCharacterKernel_eq_ker_splitComponentHom hH).le hx)

/-- Membership in the positive character kernel `⁰H`, viewed inside `GL n 𝕜`, is equivalent to
the Cartan Hermitian factor lying in `𝔭₀ = H.splitCenterOrthogonalLieSubmodule`. -/
theorem mem_ambientPositiveCharacterKernel_iff_splitCenterOrthogonal
    (hH : H.IsSelfAdjointLinearGroup) {g : GL n 𝕜} :
    g ∈ H.ambientPositiveCharacterKernel ↔
      ∃ k ∈ H.unitaryPart, ∃ X ∈ H.splitCenterOrthogonalLieSubmodule,
        (g : Matrix n n 𝕜) = ((k : unitaryGroup n 𝕜) : Matrix n n 𝕜) * NormedSpace.exp X := by
  constructor
  · intro hg
    obtain ⟨x, hx, rfl⟩ := mem_ambientPositiveCharacterKernel.1 hg
    rw [positiveCharacterKernel_eq_ker_splitComponentHom hH, mem_ker_splitComponentHom_iff hH] at hx
    let p := hH.cartanHomeomorph.symm x
    refine ⟨p.1, p.1.property, p.2, hx, ?_⟩
    have h1 := congrArg (fun u : H ↦ ((u : GL n 𝕜) : Matrix n n 𝕜))
      (hH.cartanHomeomorph.apply_symm_apply x)
    rw [hH.val_cartanHomeomorph_apply] at h1
    exact h1.symm
  · rintro ⟨k, hk, X, hX, hcoe⟩
    let p : H.unitaryPart × H.hermitianLieSubmodule :=
      (⟨k, hk⟩, ⟨X, splitCenterOrthogonalLieSubmodule_le_hermitianLieSubmodule hX⟩)
    let x : H := hH.cartanHomeomorph p
    have hx_coe : (x : GL n 𝕜) = g := Units.ext <| by
      rw [hH.val_cartanHomeomorph_apply]
      exact hcoe.symm
    refine mem_ambientPositiveCharacterKernel.2 ⟨x, ?_, hx_coe⟩
    rw [positiveCharacterKernel_eq_ker_splitComponentHom hH, mem_ker_splitComponentHom_iff hH]
    rw [hH.cartanHomeomorph.symm_apply_apply p]
    exact hX

private theorem prodMap_splitCenter_toFun_mem (hH : H.IsSelfAdjointLinearGroup) (g : H) :
    g * (H.splitCenterExpHom hH.isClosed (H.splitComponentHom hH g))⁻¹ ∈
      Subgroup.positiveCharacterKernel H := by
  rw [positiveCharacterKernel_eq_ker_splitComponentHom hH, MonoidHom.mem_ker]
  change H.splitComponentHom hH _ = 1
  rw [map_mul, map_inv, splitComponentHom_splitCenterExpHom, mul_inv_cancel]

private theorem prodMap_splitCenter_map_mul (hH : H.IsSelfAdjointLinearGroup) (g₁ g₂ : H) :
    g₁ * g₂ * (H.splitCenterExpHom hH.isClosed (H.splitComponentHom hH (g₁ * g₂)))⁻¹ =
      (g₁ * (H.splitCenterExpHom hH.isClosed (H.splitComponentHom hH g₁))⁻¹) *
        (g₂ * (H.splitCenterExpHom hH.isClosed (H.splitComponentHom hH g₂))⁻¹) := by
  let a₁ := H.splitCenterExpHom hH.isClosed (H.splitComponentHom hH g₁)
  let a₂ := H.splitCenterExpHom hH.isClosed (H.splitComponentHom hH g₂)
  have ha₁_inv_center : a₁⁻¹ ∈ Subgroup.center H :=
    (Subgroup.center H).inv_mem (splitCenterExpHom_mem_center hH.isClosed _)
  have ha₁_inv_comm : Commute a₁⁻¹ g₂ := (Subgroup.mem_center_iff.1 ha₁_inv_center g₂).symm
  have ha₁_inv_comm_a₂ : Commute a₁⁻¹ a₂⁻¹ :=
    (Subgroup.mem_center_iff.1 ha₁_inv_center a₂⁻¹).symm
  rw [map_mul, map_mul, _root_.mul_inv_rev]
  calc
    g₁ * g₂ * (a₂⁻¹ * a₁⁻¹) = g₁ * ((g₂ * a₂⁻¹) * a₁⁻¹) := by simp only [mul_assoc]
    _ = g₁ * (a₁⁻¹ * (g₂ * a₂⁻¹)) := by
      rw [(Commute.mul_right ha₁_inv_comm ha₁_inv_comm_a₂).symm.eq]
    _ = (g₁ * a₁⁻¹) * (g₂ * a₂⁻¹) := by simp only [mul_assoc]

/-- **Topological group decomposition `H ≃ₜ* ⁰H × Multiplicative F`:** every closed self-adjoint
linear group splits as the direct product of its positive character kernel `⁰H` and the vector
group `exp F`. -/
def positiveCharacterKernelProdContinuousMulEquiv (hH : H.IsSelfAdjointLinearGroup) :
    H ≃ₜ* Subgroup.positiveCharacterKernel H × Multiplicative H.splitCenterLieSubmodule where
  toFun g := (⟨g * (H.splitCenterExpHom hH.isClosed (H.splitComponentHom hH g))⁻¹,
    prodMap_splitCenter_toFun_mem hH g⟩, H.splitComponentHom hH g)
  invFun p := (p.1 : H) * H.splitCenterExpHom hH.isClosed p.2
  left_inv g := inv_mul_cancel_right g _
  right_inv p := by
    have hp1 : H.splitComponentHom hH (p.1 : H) = 1 :=
      splitComponentHom_positiveCharacterKernel hH p.1.property
    ext1
    · apply Subtype.ext
      simp [map_mul, hp1]
    · simp [map_mul, hp1]
  map_mul' g₁ g₂ := by
    ext1
    · exact Subtype.ext (prodMap_splitCenter_map_mul hH g₁ g₂)
    · exact map_mul _ g₁ g₂
  continuous_toFun := by
    refine Continuous.prodMk ?_ (H.splitComponentHom hH).continuous
    exact Continuous.subtype_mk
      (continuous_mul.comp (continuous_id.prodMk (continuous_inv.comp
        ((H.splitCenterExpHom hH.isClosed).continuous.comp (H.splitComponentHom hH).continuous))))
      _
  continuous_invFun := continuous_mul.comp
    ((continuous_subtypeVal.comp continuous_fst).prodMk
      ((H.splitCenterExpHom hH.isClosed).continuous.comp continuous_snd))

/-- The second coordinate of `positiveCharacterKernelProdContinuousMulEquiv` is
`splitComponentHom`. -/
@[simp]
theorem positiveCharacterKernelProdContinuousMulEquiv_apply_snd
    (hH : H.IsSelfAdjointLinearGroup) (g : H) :
    (H.positiveCharacterKernelProdContinuousMulEquiv hH g).2 = H.splitComponentHom hH g := by
  rfl

/-- The first coordinate of `positiveCharacterKernelProdContinuousMulEquiv` inside `H` is
`g * (splitCenterExpHom (splitComponentHom g))⁻¹`. -/
@[simp]
theorem coe_positiveCharacterKernelProdContinuousMulEquiv_apply_fst
    (hH : H.IsSelfAdjointLinearGroup) (g : H) :
    ((H.positiveCharacterKernelProdContinuousMulEquiv hH g).1 : H) =
      g * (H.splitCenterExpHom hH.isClosed (H.splitComponentHom hH g))⁻¹ := by
  rfl

/-- Evaluating the inverse of `positiveCharacterKernelProdContinuousMulEquiv`. -/
@[simp]
theorem positiveCharacterKernelProdContinuousMulEquiv_symm_apply
    (hH : H.IsSelfAdjointLinearGroup)
    (p : Subgroup.positiveCharacterKernel H × Multiplicative H.splitCenterLieSubmodule) :
    (H.positiveCharacterKernelProdContinuousMulEquiv hH).symm p =
      (p.1 : H) * H.splitCenterExpHom hH.isClosed p.2 := by
  rfl

/-- **Product decomposition of a closed self-adjoint linear group `H = ⁰H · exp F`.** Every
element `g ∈ H` factors uniquely as `g = h₀ * exp Z` with `h₀ ∈ ⁰H` and `Z ∈ F`. -/
theorem existsUnique_ambientPositiveCharacterKernel_mul_exp_of_mem
    (hH : H.IsSelfAdjointLinearGroup) {g : GL n 𝕜} (hg : g ∈ H) :
    ∃! p : H.ambientPositiveCharacterKernel × H.splitCenterLieSubmodule,
      (g : Matrix n n 𝕜) =
        ((p.1 : GL n 𝕜) : Matrix n n 𝕜) * NormedSpace.exp (p.2 : Matrix n n 𝕜) := by
  let e := H.positiveCharacterKernelProdContinuousMulEquiv hH
  have hcoe (q : Subgroup.positiveCharacterKernel H × Multiplicative H.splitCenterLieSubmodule) :
      (((e.symm q : H) : GL n 𝕜) : Matrix n n 𝕜) =
        (((q.1 : H) : GL n 𝕜) : Matrix n n 𝕜) *
          NormedSpace.exp
            ((Multiplicative.toAdd q.2 : H.splitCenterLieSubmodule) : Matrix n n 𝕜) := by
    simp [e, TauCeti.expUnit_coe]
  obtain ⟨q, hq, hq_uniq⟩ := e.symm.bijective.existsUnique ⟨g, hg⟩
  refine ⟨(⟨((q.1 : H) : GL n 𝕜), mem_ambientPositiveCharacterKernel.2 ⟨q.1, q.1.property, rfl⟩⟩,
      Multiplicative.toAdd q.2), ?_, ?_⟩
  · simpa [hq] using hcoe q
  · rintro ⟨⟨h₀, hh₀⟩, Z⟩ heq
    obtain ⟨x₀, hx₀, rfl⟩ := mem_ambientPositiveCharacterKernel.1 hh₀
    have hq' := hq_uniq (⟨x₀, hx₀⟩, Multiplicative.ofAdd Z)
      (Subtype.ext <| Units.ext <| by simpa [e, TauCeti.expUnit_coe] using heq.symm)
    obtain ⟨hx0, hZ⟩ := Prod.ext_iff.1 hq'
    exact Prod.ext (Subtype.ext (congrArg (fun x : Subgroup.positiveCharacterKernel H ↦
      ((x : H) : GL n 𝕜)) hx0)) (congrArg Multiplicative.toAdd hZ)

end PositiveKernel

/-! ### Closure properties of `⁰H` (§7.4) -/

section Closure

variable {H : Subgroup (GL n 𝕜)}

/-- If `H` is a closed self-adjoint linear group, then its positive character kernel `⁰H` is
again a closed self-adjoint linear group. -/
theorem IsSelfAdjointLinearGroup.ambientPositiveCharacterKernel
    (hH : H.IsSelfAdjointLinearGroup) :
    H.ambientPositiveCharacterKernel.IsSelfAdjointLinearGroup where
  isClosed := isClosed_ambientPositiveCharacterKernel hH.isClosed
  star_mem g hg := by
    let θ : H →* H :=
      { toFun x := ⟨(star x.val)⁻¹, H.inv_mem (hH.star_mem _ x.property)⟩
        map_one' := Subtype.ext (by simp)
        map_mul' x y := Subtype.ext (by simp [star_mul, _root_.mul_inv_rev]) }
    have hθ_cont : Continuous θ :=
      Continuous.subtype_mk (continuous_inv.comp (continuous_star.comp continuous_subtypeVal)) _
    obtain ⟨x, hx, rfl⟩ := mem_ambientPositiveCharacterKernel.1 hg
    have hθx : θ x ∈ Subgroup.positiveCharacterKernel H :=
      map_positiveCharacterKernel_le hθ_cont ⟨x, hx, rfl⟩
    have hinv : (θ x : GL n 𝕜) ∈ H.ambientPositiveCharacterKernel :=
      mem_ambientPositiveCharacterKernel.2 ⟨θ x, hθx, rfl⟩
    simpa [θ] using H.ambientPositiveCharacterKernel.inv_mem hinv
  finite_connectedComponents := by
    have : Finite (ConnectedComponents H) := hH.finite_connectedComponents
    let e := H.positiveCharacterKernelProdContinuousMulEquiv hH
    let q : H → H.ambientPositiveCharacterKernel := fun g ↦
      ⟨((e g).1 : H), mem_ambientPositiveCharacterKernel.2 ⟨(e g).1, (e g).1.property, rfl⟩⟩
    have hq_cont : Continuous q :=
      Continuous.subtype_mk
        (continuous_subtypeVal.comp (continuous_subtypeVal.comp (continuous_fst.comp e.continuous)))
        _
    have hq_surj : Function.Surjective q := by
      rintro ⟨g, hg⟩
      obtain ⟨x, hx, rfl⟩ := mem_ambientPositiveCharacterKernel.1 hg
      refine ⟨e.symm (⟨x, hx⟩, 1), Subtype.ext ?_⟩
      simp only [q, e.apply_symm_apply]
    exact Finite.of_surjective hq_cont.connectedComponentsMap
      (hq_cont.connectedComponentsMap_surjective hq_surj)

/-- For a closed self-adjoint linear group `H ≤ GL n 𝕜`, the positive character kernel `⁰H` has
trivial split component: `F(⁰H) = ⊥`. -/
theorem splitCenterLieSubmodule_ambientPositiveCharacterKernel_eq_bot
    (hH : H.IsSelfAdjointLinearGroup) :
    H.ambientPositiveCharacterKernel.splitCenterLieSubmodule = ⊥ := by
  rw [eq_bot_iff]
  intro Z hZ
  have h0_closed : IsClosed (H.ambientPositiveCharacterKernel : Set (GL n 𝕜)) :=
    isClosed_ambientPositiveCharacterKernel hH.isClosed
  have hZp0 : Z ∈ H.ambientPositiveCharacterKernel.hermitianLieSubmodule :=
    splitCenterLieSubmodule_le_hermitianLieSubmodule hZ
  have hZpH : Z ∈ H.hermitianLieSubmodule := by
    obtain ⟨hZh, hZexp⟩ := (mem_hermitianLieSubmodule_iff h0_closed).1 hZp0
    exact (mem_hermitianLieSubmodule_iff hH.isClosed).2
      ⟨hZh, fun t ↦ let ⟨h, hh, hcoe⟩ := hZexp t; ⟨h, ambientPositiveCharacterKernel_le H hh, hcoe⟩⟩
  have hZ_H : Z ∈ H.splitCenterLieSubmodule := by
    refine mem_splitCenterLieSubmodule_iff_commute_group.2 ⟨hZpH, fun g hg ↦ ?_⟩
    obtain ⟨⟨⟨h₀, hh₀⟩, W⟩, hdecomp, -⟩ :=
      existsUnique_ambientPositiveCharacterKernel_mul_exp_of_mem hH hg
    have hcomm0 : Commute (h₀ : Matrix n n 𝕜) Z :=
      commute_of_mem_splitCenterLieSubmodule hZ hh₀
    have hcommW : Commute (NormedSpace.exp (W : Matrix n n 𝕜)) Z :=
      ((mem_splitCenterLieSubmodule.1 W.property).2.1 Z
        (mem_hermitianLieSubmodule.1 hZpH).2).exp_left
    rw [hdecomp]
    exact hcomm0.mul_left hcommW
  have hexpZ0 : TauCeti.expUnit Z ∈ H.ambientPositiveCharacterKernel :=
    expUnit_mem_of_mem_splitCenterLieSubmodule h0_closed hZ
  obtain ⟨x, hx, hx_coe⟩ := mem_ambientPositiveCharacterKernel.1 hexpZ0
  have hx_eq : x = H.expUnitMem hH.isClosed
      ⟨Z, mem_linearLieSubalgebra_of_mem_splitCenterLieSubmodule hZ_H⟩ :=
    Subtype.ext (hx_coe.trans (Subgroup.coe_expUnitMem hH.isClosed
      ⟨Z, mem_linearLieSubalgebra_of_mem_splitCenterLieSubmodule hZ_H⟩).symm)
  have hx_ker : H.splitComponentHom hH x = 1 :=
    splitComponentHom_positiveCharacterKernel hH hx
  rw [hx_eq, splitComponentHom_expUnit_of_mem_splitCenterLieSubmodule hH ⟨Z, hZ_H⟩] at hx_ker
  exact congrArg Subtype.val (Multiplicative.ofAdd.injective hx_ker)

/-- Taking the positive character kernel of a closed self-adjoint linear group is idempotent:
`⁰(⁰H) = ⁰H`. -/
theorem ambientPositiveCharacterKernel_ambientPositiveCharacterKernel
    (hH : H.IsSelfAdjointLinearGroup) :
    H.ambientPositiveCharacterKernel.ambientPositiveCharacterKernel =
      H.ambientPositiveCharacterKernel := by
  refine le_antisymm (ambientPositiveCharacterKernel_le _) fun g hg ↦ ?_
  obtain ⟨⟨p, Z⟩, hp, -⟩ :=
    existsUnique_ambientPositiveCharacterKernel_mul_exp_of_mem hH.ambientPositiveCharacterKernel hg
  have hZ0 : (Z : Matrix n n 𝕜) = 0 := by
    have hbot := splitCenterLieSubmodule_ambientPositiveCharacterKernel_eq_bot hH
    have hmem : (Z : Matrix n n 𝕜) ∈ (⊥ : Submodule ℝ (Matrix n n 𝕜)) := by
      rw [← hbot]
      exact Z.property
    exact (Submodule.mem_bot ℝ).1 hmem
  have hg_eq : g = (p : GL n 𝕜) := Units.ext <| by
    rw [hp, hZ0, NormedSpace.exp_zero, Matrix.mul_one]
  exact hg_eq ▸ p.property

end Closure

end Subgroup
