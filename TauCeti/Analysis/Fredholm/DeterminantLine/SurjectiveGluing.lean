/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fredholm.DeterminantLine.Gluing
public import TauCeti.LinearAlgebra.Determinant.Surjective
import TauCeti.LinearAlgebra.ExteriorPower.Basic

/-!
# Gluing surjective operators without stabilizers

The determinant line of a surjective operator `D` is the determinant line of its kernel
(`LinearMap.detLineEquivOfSurjective`), so an orientation of a regular operator is an orientation
of its kernel. This file shows that, for surjective operators, the stabilized constructions of
`TauCeti.Analysis.Fredholm.DeterminantLine.Basic` and
`TauCeti.Analysis.Fredholm.DeterminantLine.Gluing` reduce to the kernels when the stabilizing
spaces are zero, as for the stabilizations by the zero maps on `Unit` that are used for regular
pieces.

* **Stabilization** (`ContinuousLinearMap.detLineEquivOfSurjective_detLineStabilizationEquiv`).
  If the stabilizing space `Λ` of `D` is zero, the inclusion `x ↦ (x, 0)` is an isomorphism
  `ker D ≃ ker (D.coprod D₂)` (`ContinuousLinearMap.kerCoprodHomEquiv`), and the normalized
  stabilization isomorphism sends `a ⊗ φ`, for `a ∈ det (ker D)` transported along it, to `a`
  times the value of `φ` at the empty exterior product of `Λ`.
* **Gluing** (`ContinuousLinearMap.detLineEquivOfSurjective_detLineGluingEquiv`). If the
  operators `D₁`, `D₂` and `D` are onto and their stabilizing spaces are zero, a gluing map
  `g : ker (D₁.coprod ι₁) × ker (D₂.coprod ι₂) ≃ ker (D.coprod j)` is an isomorphism
  `g' : ker D₁ × ker D₂ ≃ ker D` on the kernels themselves, and the gluing isomorphism
  `det D₁ ⊗ det D₂ ≃ det D` (`ContinuousLinearMap.detLineGluingEquiv`) is, read through the
  kernels, the exterior product `det (ker D₁) ⊗ det (ker D₂) ≃ det (ker D₁ × ker D₂)`
  (`TauCeti.detLineProdEquiv`) transported along `g'`. No sign appears.

So the orientation glued from orientations `a` of `ker D₁` and `b` of `ker D₂` is the orientation
of `ker D` given by the images under `g'` of an oriented basis of `ker D₁` followed by one of
`ker D₂`. For a rigid piece, `ker D₁ = 0`, this is the transport of `b` along the gluing map
`ker D₂ ≃ ker D`: at a boundary point of a one-dimensional moduli space it is the orientation
given by the glued kernel vector.

## References

* D. McDuff, D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition,
  AMS Colloquium Publications 52, 2012, Section A.2 (determinant line bundles and stabilization).
-/

public section

open Module TensorProduct

namespace ContinuousLinearMap

section Stabilization

variable {𝕜 E Λ F : Type*} [Field 𝕜] [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
  [AddCommGroup Λ] [Module 𝕜 Λ] [TopologicalSpace Λ] [AddCommGroup F] [Module 𝕜 F]
  [TopologicalSpace F] [ContinuousAdd F] [Subsingleton Λ]

variable (D₁ : E →L[𝕜] F) (D₂ : Λ →L[𝕜] F) in
/-- **The kernel of an operator stabilized by a zero space.** If `Λ` is zero, the inclusion
`x ↦ (x, 0)` of `ker D₁` into the kernel of `D₁.coprod D₂ : E × Λ →L[𝕜] F`
(`ContinuousLinearMap.kerCoprodHom`) is an isomorphism. -/
noncomputable def kerCoprodHomEquiv : D₁.ker ≃ₗ[𝕜] (D₁.coprod D₂).ker :=
  LinearEquiv.ofBijective (kerCoprodHom D₁ D₂ : D₁.ker →ₗ[𝕜] (D₁.coprod D₂).ker)
    ⟨kerCoprodHom_injective D₁ D₂, fun y ↦ ⟨⟨(y : E × Λ).1, by
      have hy := y.property
      rw [show (y : E × Λ) = ((y : E × Λ).1, 0) from Prod.ext rfl (Subsingleton.elim _ _),
        LinearMap.mem_ker] at hy
      simpa [LinearMap.mem_ker] using hy⟩,
      Subtype.ext (Prod.ext (by simp) (Subsingleton.elim _ _))⟩⟩

/-- `ContinuousLinearMap.kerCoprodHomEquiv` sends `x` to the pair `(x, 0)`. -/
@[simp]
theorem coe_kerCoprodHomEquiv_apply (D₁ : E →L[𝕜] F) (D₂ : Λ →L[𝕜] F) (x : D₁.ker) :
    (kerCoprodHomEquiv D₁ D₂ x : E × Λ) = ((x : E), 0) :=
  kerCoprodHom_apply D₁ D₂ x

variable {D₁ : E →L[𝕜] F} {D₂ : Λ →L[𝕜] F} [FiniteDimensional 𝕜 D₁.ker] [FiniteDimensional 𝕜 Λ]

/-- **Stabilizing a surjective operator by a zero space.** Let `D₁` be onto, with
finite-dimensional kernel, and let `Λ` be zero. Read through the identification of the determinant
line of `D₁` with that of its kernel (`LinearMap.detLineEquivOfSurjective`), the normalized
stabilization isomorphism (`ContinuousLinearMap.detLineStabilizationEquiv`) sends `a ⊗ φ`, for `a`
in the determinant line of `ker D₁` transported to the stabilized kernel along
`ContinuousLinearMap.kerCoprodHomEquiv`, to `a` times the value of `φ` at the empty exterior
product of `Λ`. -/
theorem detLineEquivOfSurjective_detLineStabilizationEquiv (hD₁ : Function.Surjective D₁)
    (h : Function.Surjective (D₁.coprod D₂)) (a : TauCeti.detLine 𝕜 D₁.ker)
    (φ : Dual 𝕜 (TauCeti.detLine 𝕜 Λ)) :
    LinearMap.detLineEquivOfSurjective (f := (D₁ : E →ₗ[𝕜] F)) hD₁
        (detLineStabilizationEquiv D₁ D₂ h ((kerCoprodHomEquiv D₁ D₂).detLineCongr a ⊗ₜ φ)) =
      φ ((TauCeti.detLineEquivOfFinrankEqZero finrank_zero_of_subsingleton).symm 1) • a := by
  have hcoker := LinearMap.finrank_quotient_range_eq_zero_of_surjective
    (f := (D₁ : E →ₗ[𝕜] F)) hD₁
  have hpar : finrank 𝕜 (parameterProj D₁ D₂).range = 0 := finrank_zero_of_subsingleton
  have hΛ : finrank 𝕜 Λ = 0 := finrank_zero_of_subsingleton
  -- The determinant line of `ker D₁` is spanned by exterior products, on which both sides are
  -- computed by `ContinuousLinearMap.detLineCoprodEquiv_tmul`.
  have hmem : a ∈ Submodule.span 𝕜 (Set.range (exteriorPower.ιMulti 𝕜 (M := D₁.ker) _)) := by
    rw [exteriorPower.ιMulti_span]
    trivial
  induction hmem using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨u, rfl⟩ := ha
    let v : Fin (finrank 𝕜 (parameterProj D₁ D₂).range) → (D₁.coprod D₂).ker :=
      fun i ↦ (Fin.cast hpar i).elim0
    let z : Fin (finrank 𝕜 (F ⧸ D₁.range)) → Λ := fun i ↦ (Fin.cast hcoker i).elim0
    have h₁ := detLineCoprodEquiv_tmul h u v z
      (β := (kerCoprodHomEquiv D₁ D₂).detLineCongr (exteriorPower.ιMulti 𝕜 _ u))
      (γ := (TauCeti.detLineEquivOfFinrankEqZero hΛ).symm 1) ?_ ?_ φ
    · rw [detLineStabilizationEquiv_apply, map_smul,
        LinearMap.detLineEquivOfSurjective_apply hD₁ (parameterToCoker D₁ D₂ ∘ z), h₁, hcoker,
        zero_mul, pow_zero, one_smul]
    · rw [LinearEquiv.coe_detLineCongr_of_coe_eq_ιMulti _ (exteriorPower.ιMulti_apply_coe _ _ u),
        TauCeti.ExteriorAlgebra.ιMulti_append_of_eq_zero_right hpar]
      rfl
    · rw [TauCeti.detLineEquivOfFinrankEqZero_symm_one, exteriorPower.ιMulti_apply_coe,
        TauCeti.ExteriorAlgebra.ιMulti_of_eq_zero hΛ, TauCeti.ExteriorAlgebra.ιMulti_of_eq_zero]
      rw [hpar, hcoker]
  | zero =>
    rw [LinearEquiv.map_zero, TensorProduct.zero_tmul, LinearEquiv.map_zero, LinearEquiv.map_zero,
      smul_zero]
  | add a b _ _ ha hb =>
    rw [LinearEquiv.map_add, TensorProduct.add_tmul, LinearEquiv.map_add, LinearEquiv.map_add, ha,
      hb, smul_add]
  | smul c a _ ha =>
    rw [LinearEquiv.map_smul, ← TensorProduct.smul_tmul', LinearEquiv.map_smul,
      LinearEquiv.map_smul, ha, smul_comm]

end Stabilization

section Gluing

-- Stabilized kernels `(D₁.coprod D₂).ker` are finite-dimensional when `D₁.ker` and `Λ` are.
attribute [local instance] finiteDimensional_ker_coprod

variable {𝕜 E₁ S₁ F₁ E₂ S₂ F₂ E F : Type*} [Field 𝕜]
  [AddCommGroup E₁] [Module 𝕜 E₁] [TopologicalSpace E₁]
  [AddCommGroup S₁] [Module 𝕜 S₁] [TopologicalSpace S₁]
  [AddCommGroup F₁] [Module 𝕜 F₁] [TopologicalSpace F₁] [ContinuousAdd F₁]
  [AddCommGroup E₂] [Module 𝕜 E₂] [TopologicalSpace E₂]
  [AddCommGroup S₂] [Module 𝕜 S₂] [TopologicalSpace S₂]
  [AddCommGroup F₂] [Module 𝕜 F₂] [TopologicalSpace F₂] [ContinuousAdd F₂]
  [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
  [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] [ContinuousAdd F]
  {D₁ : E₁ →L[𝕜] F₁} {ι₁ : S₁ →L[𝕜] F₁} {D₂ : E₂ →L[𝕜] F₂} {ι₂ : S₂ →L[𝕜] F₂}
  {D : E →L[𝕜] F} {j : S₁ × S₂ →L[𝕜] F}
  [FiniteDimensional 𝕜 D₁.ker] [FiniteDimensional 𝕜 D₂.ker] [FiniteDimensional 𝕜 D.ker]
  [Subsingleton S₁] [Subsingleton S₂] [FiniteDimensional 𝕜 S₁] [FiniteDimensional 𝕜 S₂]

/-- **Gluing surjective operators stabilized by zero spaces.** Let `D₁`, `D₂` and `D` be onto,
with finite-dimensional kernels, and stabilized by zero spaces `S₁`, `S₂` and `S₁ × S₂`. Let
`g : ker (D₁.coprod ι₁) × ker (D₂.coprod ι₂) ≃ ker (D.coprod j)` be a gluing isomorphism of the
stabilized kernels, and `g' : ker D₁ × ker D₂ ≃ ker D` the isomorphism it induces on the kernels:
the first component of `g ((k₁, 0), (k₂, 0))` is `g' (k₁, k₂)`. Then, read through the
identifications of the determinant lines of `D₁`, `D₂` and `D` with those of their kernels
(`LinearMap.detLineEquivOfSurjective`), the gluing isomorphism
(`ContinuousLinearMap.detLineGluingEquiv`) sends `a ⊗ b` to the exterior product
`TauCeti.detLineProdEquiv` of `a` and `b` transported along `g'`, with no sign. -/
theorem detLineEquivOfSurjective_detLineGluingEquiv (hD₁ : Function.Surjective D₁)
    (hD₂ : Function.Surjective D₂) (hD : Function.Surjective D)
    (h₁ : Function.Surjective (D₁.coprod ι₁)) (h₂ : Function.Surjective (D₂.coprod ι₂))
    (h : Function.Surjective (D.coprod j))
    (g : ((D₁.coprod ι₁).ker × (D₂.coprod ι₂).ker) ≃ₗ[𝕜] (D.coprod j).ker)
    (g' : (D₁.ker × D₂.ker) ≃ₗ[𝕜] D.ker)
    (hg : ∀ k : D₁.ker × D₂.ker,
      (g (kerCoprodHom D₁ ι₁ k.1, kerCoprodHom D₂ ι₂ k.2) : E × (S₁ × S₂)).1 = (g' k : E))
    (a : TauCeti.detLine 𝕜 D₁.ker) (b : TauCeti.detLine 𝕜 D₂.ker) :
    LinearMap.detLineEquivOfSurjective (f := (D : E →ₗ[𝕜] F)) hD
        (detLineGluingEquiv h₁ h₂ h g
          ((LinearMap.detLineEquivOfSurjective (f := (D₁ : E₁ →ₗ[𝕜] F₁)) hD₁).symm a ⊗ₜ
            (LinearMap.detLineEquivOfSurjective (f := (D₂ : E₂ →ₗ[𝕜] F₂)) hD₂).symm b)) =
      g'.detLineCongr (TauCeti.detLineProdEquiv 𝕜 _ _ (a ⊗ₜ b)) := by
  have hS₁ : finrank 𝕜 S₁ = 0 := finrank_zero_of_subsingleton
  have hS₂ : finrank 𝕜 S₂ = 0 := finrank_zero_of_subsingleton
  -- The functionals taking the value `1` at the empty exterior products of the stabilizing spaces.
  set φ₁ : Dual 𝕜 (TauCeti.detLine 𝕜 S₁) := (TauCeti.detLineEquivOfFinrankEqZero hS₁).toLinearMap
  set φ₂ : Dual 𝕜 (TauCeti.detLine 𝕜 S₂) := (TauCeti.detLineEquivOfFinrankEqZero hS₂).toLinearMap
  -- Each piece is the stabilization of its kernel line tensored with that functional.
  have hpiece₁ : (LinearMap.detLineEquivOfSurjective (f := (D₁ : E₁ →ₗ[𝕜] F₁)) hD₁).symm a =
      detLineStabilizationEquiv D₁ ι₁ h₁ ((kerCoprodHomEquiv D₁ ι₁).detLineCongr a ⊗ₜ φ₁) := by
    rw [LinearEquiv.symm_apply_eq, detLineEquivOfSurjective_detLineStabilizationEquiv hD₁ h₁]
    simp [φ₁]
  have hpiece₂ : (LinearMap.detLineEquivOfSurjective (f := (D₂ : E₂ →ₗ[𝕜] F₂)) hD₂).symm b =
      detLineStabilizationEquiv D₂ ι₂ h₂ ((kerCoprodHomEquiv D₂ ι₂).detLineCongr b ⊗ₜ φ₂) := by
    rw [LinearEquiv.symm_apply_eq, detLineEquivOfSurjective_detLineStabilizationEquiv hD₂ h₂]
    simp [φ₂]
  -- The stabilized gluing map restricts to `g'` on the kernels.
  have hgg : ((kerCoprodHomEquiv D₁ ι₁).prodCongr (kerCoprodHomEquiv D₂ ι₂)).trans g =
      g'.trans (kerCoprodHomEquiv D j) :=
    LinearEquiv.ext fun k ↦ Subtype.ext (Prod.ext (by
      rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, coe_kerCoprodHomEquiv_apply]
      exact hg k) (Subsingleton.elim _ _))
  -- The product of the two functionals takes the value `1` at the empty exterior product.
  have hφ : TauCeti.detLineDualProdEquiv 𝕜 S₁ S₂ (φ₁ ⊗ₜ φ₂)
      ((TauCeti.detLineEquivOfFinrankEqZero finrank_zero_of_subsingleton).symm 1) = 1 := by
    have hprod : (TauCeti.detLineEquivOfFinrankEqZero (finrank_zero_of_subsingleton :
        finrank 𝕜 (S₁ × S₂) = 0)).symm 1 = TauCeti.detLineProdEquiv 𝕜 S₁ S₂
          ((TauCeti.detLineEquivOfFinrankEqZero hS₁).symm 1 ⊗ₜ
            (TauCeti.detLineEquivOfFinrankEqZero hS₂).symm 1) := by
      refine Subtype.ext ?_
      rw [TauCeti.detLineEquivOfFinrankEqZero_symm_one,
        TauCeti.detLineEquivOfFinrankEqZero_symm_one, TauCeti.detLineEquivOfFinrankEqZero_symm_one,
        TauCeti.coe_detLineProdEquiv_tmul,
        exteriorPower.ιMulti_apply_coe, TauCeti.ExteriorAlgebra.ιMulti_of_eq_zero,
        TauCeti.ExteriorAlgebra.ιMulti_of_eq_zero]
      · rw [hS₁, hS₂]
      · exact finrank_zero_of_subsingleton
    rw [hprod, TauCeti.detLineDualProdEquiv_tmul_apply]
    simp [φ₁, φ₂]
  rw [hpiece₁, hpiece₂, detLineGluingEquiv_detLineStabilizationEquiv_tmul]
  simp only [hS₁, zero_mul, pow_zero, one_smul]
  have hnat := TauCeti.detLineCongr_prodCongr_detLineProdEquiv (kerCoprodHomEquiv D₁ ι₁)
    (kerCoprodHomEquiv D₂ ι₂) (a ⊗ₜ b)
  rw [TensorProduct.congr_tmul] at hnat
  -- Transporting along `g` after the inclusions of the kernels is transporting along `g'`.
  have hk : ∀ x, g.detLineCongr
      (((kerCoprodHomEquiv D₁ ι₁).prodCongr (kerCoprodHomEquiv D₂ ι₂)).detLineCongr x) =
        (kerCoprodHomEquiv D j).detLineCongr (g'.detLineCongr x) := fun x ↦ by
    rw [← LinearEquiv.trans_apply, ← LinearEquiv.detLineCongr_trans, hgg,
      LinearEquiv.detLineCongr_trans, LinearEquiv.trans_apply]
  rw [TauCeti.detLineTensorDualProdEquiv_tmul, LinearEquiv.rTensor_tmul, ← hnat, hk,
    detLineEquivOfSurjective_detLineStabilizationEquiv hD h, hφ, one_smul]

end Gluing

end ContinuousLinearMap
