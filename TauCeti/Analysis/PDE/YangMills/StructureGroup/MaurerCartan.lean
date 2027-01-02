/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.FDeriv.MaurerCartan
public import TauCeti.Analysis.PDE.YangMills.StructureGroup.MatrixInclusion
public import TauCeti.Geometry.Lie.Subgroup.Unitary.Matrix
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Normed.Module.FiniteDimension
import TauCeti.Geometry.Lie.Subgroup.Unitary.TangentSpace

/-!
# The Maurer–Cartan form of a gauge transformation as a Lie algebra valued form

Let `S` be a compact matrix structure group with group `G ⊆ U(n)` and Lie algebra `𝔤`, and let `O`
be a map from a real normed space into the matrices. On an open set where `O` takes values in `G`,
the form `O;x = (∂O) O⁻¹` takes values in `𝔤`. This file gives `O;x` as a one-form with values in
`S.NormedLieAlgebra`, the type in which connection one-forms take their values. For maps that are
homogeneous of degree zero, its size at infinity is computed in
`TauCeti.Analysis.PDE.YangMills.SobolevGauge.Homogeneous`.

The form of a product is `(PO);x = P;x + Ad(P)(O;x)`. To state this for maps `P` with values in the
matrices, the file also defines `Ad(Y)` for every matrix `Y`.

## Main declarations

* `TauCeti.CompactMatrixStructureGroup.rightLieMaurerCartan`: the form `O;x`, with
  `TauCeti.CompactMatrixStructureGroup.coe_rightLieMaurerCartan_apply`.
* `TauCeti.CompactMatrixStructureGroup.rightLieMaurerCartan_const_mul`: `(gO);x = Ad(g)(O;x)` for a
  constant `g ∈ G` and a map `O` with values in `G`, and
  `TauCeti.CompactMatrixStructureGroup.rightLieMaurerCartan_mul_const`: `(Oc);x = O;x` for an
  invertible constant matrix `c`.
* `TauCeti.CompactMatrixStructureGroup.rightLieMaurerCartan_mul`: the product rule.
* `TauCeti.CompactMatrixStructureGroup.contDiffOn_rightLieMaurerCartan`: the regularity of `O;x`.
* `TauCeti.CompactMatrixStructureGroup.AdMatrixCLM`: the operator `Ad(Y)` on `𝔤` for a matrix `Y`,
  equal to `S.Ad` on `G` (`TauCeti.CompactMatrixStructureGroup.AdMatrixCLM_coe`), with its norm
  bound `TauCeti.CompactMatrixStructureGroup.norm_AdMatrixCLM_le` and its regularity
  `TauCeti.CompactMatrixStructureGroup.contDiffOn_AdMatrixCLM`.

## References

* S.-J. Oh and D. Tataru, *The hyperbolic Yang–Mills equation for connections in an arbitrary
  topological class*, Comm. Math. Phys. 365 (2019), arXiv:1709.08604, Section 1.
-/

public section

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing

open Filter Set
open scoped ContDiff Matrix.Norms.Frobenius NNReal Ring Topology

namespace TauCeti.CompactMatrixStructureGroup

variable {n E : Type*} [Fintype n] [DecidableEq n] (S : CompactMatrixStructureGroup n)
  [NormedAddCommGroup E] [NormedSpace ℝ E] {O : E → Matrix n n ℂ} {x : E}

/-! ### The adjoint action of a matrix -/

/-- **The adjoint action in terms of matrices.** The map `X ↦ Y X Y⁻¹` followed by the projection
`S.ofMatrixCLM` of the matrices onto `𝔤`. For `Y ∈ G` it is `Ad(Y)`
(`TauCeti.CompactMatrixStructureGroup.AdMatrixCLM_coe`). It is defined for all matrices `Y`, so that
`Ad(P)` can be differentiated for a matrix-valued map `P`. -/
def AdMatrixCLM (Y : Matrix n n ℂ) : S.NormedLieAlgebra →L[ℝ] S.NormedLieAlgebra :=
  S.ofMatrixCLM ∘L ContinuousLinearMap.mulLeftRight ℝ (Matrix n n ℂ) Y Y⁻¹ʳ ∘L S.toMatrixCLM

/-- `S.AdMatrixCLM Y X` is the projection of the matrix `Y X Y⁻¹` onto `𝔤`. -/
theorem AdMatrixCLM_apply (Y : Matrix n n ℂ) (X : S.NormedLieAlgebra) :
    S.AdMatrixCLM Y X = S.ofMatrixCLM (Y * (X : Matrix n n ℂ) * Y⁻¹) := by
  rw [Matrix.nonsing_inv_eq_ringInverse]
  simp [AdMatrixCLM]

/-- On the structure group, `S.AdMatrixCLM` is the adjoint action `S.Ad`. -/
@[simp]
theorem AdMatrixCLM_coe (g : S.group) :
    S.AdMatrixCLM ((g : Matrix.unitaryGroup n ℂ) : Matrix n n ℂ) =
      (S.Ad g).toContinuousLinearEquiv.toContinuousLinearMap := by
  have hAd (X : S.NormedLieAlgebra) : (S.Ad g X : Matrix n n ℂ) =
      ((g : Matrix.unitaryGroup n ℂ) : Matrix n n ℂ) * (X : Matrix n n ℂ) *
        ((g : Matrix.unitaryGroup n ℂ) : Matrix n n ℂ)⁻¹ := by
    simp [Matrix.UnitaryGroup.coe_nonsing_inv]
  ext1 X
  rw [AdMatrixCLM_apply, ← hAd]
  exact S.ofMatrixCLM_coe (S.Ad g X)

/-- For `Y ∈ G`, the matrix underlying `S.AdMatrixCLM Y X` is `Y X Y⁻¹`. -/
theorem coe_AdMatrixCLM_apply {Y : Matrix n n ℂ}
    (hY : Y ∈ ((↑) : Matrix.unitaryGroup n ℂ → Matrix n n ℂ) '' S.group) (X : S.NormedLieAlgebra) :
    (S.AdMatrixCLM Y X : Matrix n n ℂ) = Y * (X : Matrix n n ℂ) * Y⁻¹ := by
  obtain ⟨g, hg, rfl⟩ := hY
  rw [S.AdMatrixCLM_coe ⟨g, hg⟩]
  simp [Matrix.UnitaryGroup.coe_nonsing_inv]

/-- For `Y ∈ G`, the operator `S.AdMatrixCLM Y` has norm at most one. -/
theorem norm_AdMatrixCLM_le {Y : Matrix n n ℂ}
    (hY : Y ∈ ((↑) : Matrix.unitaryGroup n ℂ → Matrix n n ℂ) '' S.group) :
    ‖S.AdMatrixCLM Y‖ ≤ 1 := by
  obtain ⟨g, hg, rfl⟩ := hY
  rw [S.AdMatrixCLM_coe ⟨g, hg⟩]
  exact (S.Ad ⟨g, hg⟩).toLinearIsometry.norm_toContinuousLinearMap_le

/-- If `P` is `C^m` with invertible values on a set, then so is `x ↦ S.AdMatrixCLM (P x)`. -/
theorem contDiffOn_AdMatrixCLM {m : ℕ∞ω} {P : E → Matrix n n ℂ} {s : Set E}
    (hP : ContDiffOn ℝ m P s) (hunit : ∀ y ∈ s, IsUnit (P y)) :
    ContDiffOn ℝ m (fun y ↦ S.AdMatrixCLM (P y)) s := by
  have : CompleteSpace (Matrix n n ℂ) := FiniteDimensional.completeSpace ℝ (Matrix n n ℂ)
  refine contDiffOn_clm_apply.2 fun X ↦ ?_
  refine (S.ofMatrixCLM.contDiff.comp_contDiffOn
    ((hP.mul (contDiffOn_const (c := (X : Matrix n n ℂ)))).mul (hP.inverse hunit))).congr
      fun y _ ↦ ?_
  rw [AdMatrixCLM_apply, Matrix.nonsing_inv_eq_ringInverse]
  rfl

/-! ### The Maurer–Cartan form -/

/-- **The Maurer–Cartan form `O;x = (∂O) O⁻¹` as a `𝔤`-valued one-form.** At every point it
is the image of the matrix-valued form `(∂O) O⁻¹` under the projection `S.ofMatrixCLM` of the
matrices onto `𝔤`. If `O` takes values in the structure group on a neighbourhood of `x`, then
`(∂O) O⁻¹` is already `𝔤`-valued at `x` and the projection does not change it
(`TauCeti.CompactMatrixStructureGroup.coe_rightLieMaurerCartan_apply`). -/
def rightLieMaurerCartan (O : E → Matrix n n ℂ) (x : E) : E →L[ℝ] S.NormedLieAlgebra :=
  S.ofMatrixCLM ∘L rightMaurerCartan ℝ O x

/-- `O;x` is the matrix-valued form `rightMaurerCartan` followed by the projection onto `𝔤`. -/
theorem rightLieMaurerCartan_def (O : E → Matrix n n ℂ) (x : E) :
    S.rightLieMaurerCartan O x = S.ofMatrixCLM ∘L rightMaurerCartan ℝ O x :=
  (rfl)

/-- `O;x v` is the projection of the matrix `(∂ᵥO) O⁻¹` onto `𝔤`. -/
theorem rightLieMaurerCartan_apply (O : E → Matrix n n ℂ) (x v : E) :
    S.rightLieMaurerCartan O x v = S.ofMatrixCLM (fderiv ℝ O x v * (O x)⁻¹) :=
  congrArg S.ofMatrixCLM ((rightMaurerCartan_apply O x v).trans
    (congrArg (_ * ·) (Matrix.nonsing_inv_eq_ringInverse (O x)).symm))

/-- If `O` takes values in the structure group on a neighbourhood of `x`, the matrix underlying
`O;x v` at `x` is `(∂ᵥO) O⁻¹`. -/
theorem coe_rightLieMaurerCartan_apply
    (hG : ∀ᶠ y in 𝓝 x, O y ∈ ((↑) : Matrix.unitaryGroup n ℂ → Matrix n n ℂ) '' S.group) (v : E) :
    (S.rightLieMaurerCartan O x v : Matrix n n ℂ) = fderiv ℝ O x v * (O x)⁻¹ := by
  obtain ⟨g, -, hgx⟩ := hG.self_of_nhds
  have hinv : (O x)⁻¹ = star (O x) := by rw [← hgx, Matrix.UnitaryGroup.coe_nonsing_inv]
  rw [rightLieMaurerCartan_apply, hinv]
  exact S.coe_ofMatrixCLM (ClosedSubgroup.fderiv_apply_mul_star_mem_matrixLieAlgebra hG v)

/-- The Maurer–Cartan form of a constant map vanishes. -/
@[simp]
theorem rightLieMaurerCartan_const (c : Matrix n n ℂ) :
    S.rightLieMaurerCartan (fun _ : E ↦ c) = 0 := by
  funext x
  rw [rightLieMaurerCartan_def, rightMaurerCartan_const, Pi.zero_apply,
    ContinuousLinearMap.comp_zero, Pi.zero_apply]

/-- Right multiplication by an invertible constant matrix `c` does not change the Maurer–Cartan
form: `(Oc);x = O;x`. -/
@[simp]
theorem rightLieMaurerCartan_mul_const {c : Matrix n n ℂ} (hc : IsUnit c) :
    S.rightLieMaurerCartan (fun y ↦ O y * c) x = S.rightLieMaurerCartan O x := by
  rw [rightLieMaurerCartan_def, hc.rightMaurerCartan_mul_const, rightLieMaurerCartan_def]

/-- If `O` takes values in the structure group `G` on a neighbourhood of `x`, then left
multiplication by a constant `g ∈ G` acts on the Maurer–Cartan form at `x` by the adjoint action:
`(gO);x = Ad(g)(O;x)`. -/
theorem rightLieMaurerCartan_const_mul (g : S.group)
    (hG : ∀ᶠ y in 𝓝 x, O y ∈ ((↑) : Matrix.unitaryGroup n ℂ → Matrix n n ℂ) '' S.group) :
    S.rightLieMaurerCartan (fun y ↦ ((g : Matrix.unitaryGroup n ℂ) : Matrix n n ℂ) * O y) x =
      (S.Ad g).toContinuousLinearEquiv.toContinuousLinearMap ∘L S.rightLieMaurerCartan O x := by
  have hG' : ∀ᶠ y in 𝓝 x, ((g : Matrix.unitaryGroup n ℂ) : Matrix n n ℂ) * O y ∈
      ((↑) : Matrix.unitaryGroup n ℂ → Matrix n n ℂ) '' S.group :=
    hG.mono fun y hy ↦
      ClosedSubgroup.mul_mem_image_coe_matrix (mem_image_of_mem _ g.property) hy
  rw [← AdMatrixCLM_coe]
  ext1 v
  refine NormedLieAlgebra.coe_injective S ?_
  have hg : IsUnit ((g : Matrix.unitaryGroup n ℂ) : Matrix n n ℂ) := Unitary.isUnit_coe
  refine (S.coe_rightLieMaurerCartan_apply hG' v).trans <|
    Eq.trans ?_ (S.coe_AdMatrixCLM_apply (mem_image_of_mem _ g.property)
      (S.rightLieMaurerCartan O x v)).symm
  rw [S.coe_rightLieMaurerCartan_apply hG]
  have h := DFunLike.congr_fun (hg.rightMaurerCartan_const_mul (𝕜 := ℝ) (O := O) (x := x)) v
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.mulLeftRight_apply,
    rightMaurerCartan_apply, ← Matrix.nonsing_inv_eq_ringInverse] at h
  exact h

/-- **The product rule.** If `P` and `O` are differentiable at `x` and take values in the structure
group on a neighbourhood of `x`, then `(PO);x = P;x + Ad(P)(O;x)` at `x`. -/
theorem rightLieMaurerCartan_mul {P : E → Matrix n n ℂ} (hP : DifferentiableAt ℝ P x)
    (hO : DifferentiableAt ℝ O x)
    (hPG : ∀ᶠ y in 𝓝 x, P y ∈ ((↑) : Matrix.unitaryGroup n ℂ → Matrix n n ℂ) '' S.group)
    (hOG : ∀ᶠ y in 𝓝 x, O y ∈ ((↑) : Matrix.unitaryGroup n ℂ → Matrix n n ℂ) '' S.group) :
    S.rightLieMaurerCartan (fun y ↦ P y * O y) x =
      S.rightLieMaurerCartan P x + S.AdMatrixCLM (P x) ∘L S.rightLieMaurerCartan O x := by
  have hPOG : ∀ᶠ y in 𝓝 x, P y * O y ∈
      ((↑) : Matrix.unitaryGroup n ℂ → Matrix n n ℂ) '' S.group := by
    filter_upwards [hPG, hOG] with y h₁ h₂ using ClosedSubgroup.mul_mem_image_coe_matrix h₁ h₂
  ext1 v
  refine NormedLieAlgebra.coe_injective S ?_
  have hmul := DFunLike.congr_fun (rightMaurerCartan_mul hP hO
    (ClosedSubgroup.isUnit_of_mem_image_coe_matrix hOG.self_of_nhds)) v
  simp only [rightMaurerCartan_apply, add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.mulLeftRight_apply, ← Matrix.nonsing_inv_eq_ringInverse] at hmul
  have h₁ := S.coe_rightLieMaurerCartan_apply hPG v
  have h₂ := S.coe_rightLieMaurerCartan_apply hOG v
  have h₃ := S.coe_AdMatrixCLM_apply hPG.self_of_nhds (S.rightLieMaurerCartan O x v)
  have key : ((S.rightLieMaurerCartan P x v +
      S.AdMatrixCLM (P x) (S.rightLieMaurerCartan O x v) : S.NormedLieAlgebra) : Matrix n n ℂ) =
        fderiv ℝ P x v * (P x)⁻¹ + P x * (fderiv ℝ O x v * (O x)⁻¹) * (P x)⁻¹ := by
    rw [← h₁, ← h₂, ← h₃]
    simp
  -- The products in `hmul` are those of the normed algebra of matrices.
  exact ((S.coe_rightLieMaurerCartan_apply hPOG v).trans hmul).trans key.symm

/-- **Dilations.** If `c ≠ 0` and `O (c • y) = O y` for `y` near `x`, then `O;x` at `c • x` is
`c⁻¹` times its value at `x`. -/
theorem rightLieMaurerCartan_smul_of_eventuallyEq {c : ℝ} (hc : c ≠ 0)
    (h : (fun y ↦ O (c • y)) =ᶠ[𝓝 x] O) :
    S.rightLieMaurerCartan O (c • x) = c⁻¹ • S.rightLieMaurerCartan O x := by
  rw [rightLieMaurerCartan_def, rightLieMaurerCartan_def,
    rightMaurerCartan_smul_of_eventuallyEq hc h, ContinuousLinearMap.comp_smul]

/-- On an open set where `O` is `C^m` with invertible values, `O;x` is `C^k` for `k + 1 ≤ m`. -/
theorem contDiffOn_rightLieMaurerCartan {k m : ℕ∞ω} {s : Set E} (hO : ContDiffOn ℝ m O s)
    (hs : IsOpen s) (hunit : ∀ y ∈ s, IsUnit (O y)) (hkm : k + 1 ≤ m) :
    ContDiffOn ℝ k (S.rightLieMaurerCartan O) s := by
  have : CompleteSpace (Matrix n n ℂ) := FiniteDimensional.completeSpace ℝ (Matrix n n ℂ)
  exact ((contDiffOn_const (c := S.ofMatrixCLM)).clm_comp
    (hO.rightMaurerCartan hs hunit hkm)).congr fun x _ ↦ S.rightLieMaurerCartan_def O x

end TauCeti.CompactMatrixStructureGroup
