/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Moments.Covariance
public import TauCeti.Analysis.Matrix.PosSemidef.Block
public import TauCeti.Probability.RandomField.Basic

/-!
# The covariance matrix of finitely many observations

For a field `Z : T → Ω → ℝ` observed at sites `x : ι → T`, `obsCov P Z x` is the covariance
matrix `𝐊 = (Cov(Z(xᵢ), Z(xⱼ)))ᵢⱼ` of the observations. A finite family `Y : ι → Ω → ℝ` of random
variables is the case `obsCov P Y id`. This matrix is used by simple kriging and by control
variates.

## Main definitions

* `TauCeti.obsCov P Z x`: the covariance matrix `𝐊` of the observations.

## Main results

* `TauCeti.posSemidef_obsCov`, `TauCeti.posDef_obsCov_of_isUnit_det`: `𝐊` is positive
  semidefinite, and positive definite when nonsingular.
* `TauCeti.dotProduct_obsCov_mulVec`: `wᵀ𝐊w = Var(∑ wᵢ Z(xᵢ))`.
* `TauCeti.variance_sub_sum_mul`: `Var(ψ − wᵀY) = Var ψ − 2 wᵀc + wᵀ𝐊w`, with
  `c = (Cov(Yᵢ, ψ))ᵢ`.
* `TauCeti.variance_sub_sum_mul_eq_add_of_obsCov_mulVec_eq`: completing the square around a
  solution `v` of `𝐊v = c`, `Var(ψ − wᵀY) = (Var ψ − vᵀc) + (w − v)ᵀ𝐊(w − v)`.
* `TauCeti.exists_obsCov_mulVec_eq_of_memLp`: `c` lies in the column space of `𝐊`, whatever the
  rank of `𝐊`.
-/

public section

open MeasureTheory ProbabilityTheory Matrix

namespace TauCeti

variable {Ω T ι : Type*} [MeasurableSpace Ω]

/-- The covariance matrix `𝐊 = (Cov(Z(xᵢ), Z(xⱼ)))ᵢⱼ` of the observations of a field `Z` at the
sites `x`. -/
noncomputable def obsCov (P : Measure Ω) (Z : T → Ω → ℝ) (x : ι → T) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ cov[Z (x i), Z (x j); P]

@[simp]
theorem obsCov_apply (P : Measure Ω) (Z : T → Ω → ℝ) (x : ι → T) (i j : ι) :
    obsCov P Z x i j = cov[Z (x i), Z (x j); P] :=
  (rfl)

/-- The observations of `Z` at the sites `x` form the finite family `i ↦ Z (x i)`, whose
covariance matrix is the same. -/
theorem obsCov_comp_id (P : Measure Ω) (Z : T → Ω → ℝ) (x : ι → T) :
    obsCov P (fun i ↦ Z (x i)) id = obsCov P Z x :=
  (rfl)

/-- If the covariance of `Z` is invariant under the translation by `h`, the observation
covariance matrix at the sites `xᵢ + h` is the one at the sites `xᵢ`. -/
theorem obsCov_add_const {G : Type*} [Add G] {P : Measure Ω} {Z : G → Ω → ℝ} {h : G}
    (hcov : ∀ s t, cov[Z (s + h), Z (t + h); P] = cov[Z s, Z t; P]) (x : ι → G) :
    obsCov P Z (fun i ↦ x i + h) = obsCov P Z x := by
  ext i j
  simp only [obsCov_apply, hcov]

/-- The covariance matrix of the observations is symmetric, with no integrability hypothesis. -/
@[simp]
theorem obsCov_transpose (P : Measure Ω) (Z : T → Ω → ℝ) (x : ι → T) :
    (obsCov P Z x)ᵀ = obsCov P Z x :=
  Matrix.ext fun _ _ ↦ covariance_comm _ _

/-- The covariance matrix of the observations of a second-order field is positive
semidefinite. -/
theorem posSemidef_obsCov [Finite ι] {P : Measure Ω} [IsFiniteMeasure P] {Z : T → Ω → ℝ}
    (hZ : IsSecondOrderField Z P) (x : ι → T) : (obsCov P Z x).PosSemidef :=
  posSemidef_covariance fun i ↦ hZ.memLp (x i)

/-- A nonsingular observation covariance matrix of a second-order field is positive definite. -/
theorem posDef_obsCov_of_isUnit_det [Fintype ι] [DecidableEq ι] {P : Measure Ω}
    [IsFiniteMeasure P] {Z : T → Ω → ℝ} (hZ : IsSecondOrderField Z P) (x : ι → T)
    (hK : IsUnit (obsCov P Z x).det) : (obsCov P Z x).PosDef :=
  (posSemidef_obsCov hZ x).posDef_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 hK)

/-- The quadratic form of the covariance matrix at `w` is the variance of `∑ wᵢ Z(xᵢ)`. -/
theorem dotProduct_obsCov_mulVec [Fintype ι] {P : Measure Ω} [IsFiniteMeasure P]
    {Z : T → Ω → ℝ} (hZ : IsSecondOrderField Z P) (x : ι → T) (w : ι → ℝ) :
    w ⬝ᵥ obsCov P Z x *ᵥ w = Var[fun ω ↦ ∑ i, w i * Z (x i) ω; P] :=
  (variance_fun_sum_mul (fun i ↦ hZ.memLp (x i)) w).symm

variable [Fintype ι] {P : Measure Ω} [IsFiniteMeasure P] {Y : ι → Ω → ℝ} {ψ : Ω → ℝ}

/-- **The variance of `ψ − ∑ wᵢ Yᵢ`** is the quadratic `Var ψ − 2 wᵀc + wᵀ𝐊w`, with
`𝐊 = (Cov(Yᵢ, Yⱼ))ᵢⱼ` and `c = (Cov(Yᵢ, ψ))ᵢ`. -/
theorem variance_sub_sum_mul (hψ : MemLp ψ 2 P) (hY : ∀ i, MemLp (Y i) 2 P) (w : ι → ℝ) :
    Var[fun ω ↦ ψ ω - ∑ i, w i * Y i ω; P] =
      Var[ψ; P] - 2 * (w ⬝ᵥ fun i ↦ cov[Y i, ψ; P]) + w ⬝ᵥ (obsCov P Y id *ᵥ w) := by
  have hYw : ∀ i, MemLp (fun ω ↦ w i * Y i ω) 2 P := fun i ↦ (hY i).const_mul (w i)
  rw [variance_fun_sub hψ (memLp_finsetSum _ fun i _ ↦ hYw i),
    covariance_fun_sum_right hYw hψ, dotProduct_obsCov_mulVec (isSecondOrderField_iff.2 hY)]
  simp [covariance_const_mul_left, covariance_comm ψ, dotProduct]

/-- **Completing the square**: if `𝐊v = c`, then
`Var(ψ − wᵀY) = (Var ψ − vᵀc) + (w − v)ᵀ𝐊(w − v)`, with `𝐊 = (Cov(Yᵢ, Yⱼ))ᵢⱼ` and
`c = (Cov(Yᵢ, ψ))ᵢ`. -/
theorem variance_sub_sum_mul_eq_add_of_obsCov_mulVec_eq (hψ : MemLp ψ 2 P)
    (hY : ∀ i, MemLp (Y i) 2 P) {v : ι → ℝ} (hv : obsCov P Y id *ᵥ v = fun i ↦ cov[Y i, ψ; P])
    (w : ι → ℝ) :
    Var[fun ω ↦ ψ ω - ∑ i, w i * Y i ω; P] =
      (Var[ψ; P] - v ⬝ᵥ fun i ↦ cov[Y i, ψ; P]) + (w - v) ⬝ᵥ (obsCov P Y id *ᵥ (w - v)) := by
  -- `vᵀ𝐊w = (𝐊v)ᵀw = cᵀw`, by symmetry of `𝐊`.
  have hvw : v ⬝ᵥ (obsCov P Y id *ᵥ w) = w ⬝ᵥ fun i ↦ cov[Y i, ψ; P] := by
    rw [dotProduct_mulVec, ← mulVec_transpose, obsCov_transpose, hv, dotProduct_comm]
  rw [variance_sub_sum_mul hψ hY, mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, hvw,
    hv]
  ring

/-- At a solution `v` of `𝐊v = c`, the variance of `ψ − vᵀY` is `Var ψ − vᵀc`. -/
theorem variance_sub_sum_mul_of_obsCov_mulVec_eq (hψ : MemLp ψ 2 P) (hY : ∀ i, MemLp (Y i) 2 P)
    {v : ι → ℝ} (hv : obsCov P Y id *ᵥ v = fun i ↦ cov[Y i, ψ; P]) :
    Var[fun ω ↦ ψ ω - ∑ i, v i * Y i ω; P] = Var[ψ; P] - v ⬝ᵥ fun i ↦ cov[Y i, ψ; P] := by
  simp [variance_sub_sum_mul_eq_add_of_obsCov_mulVec_eq hψ hY hv]

/-- **The cross-covariance lies in the column space** of the covariance matrix, for
square-integrable `Y` and `ψ`: `(Cov(Yᵢ, Yⱼ))ᵢⱼ v = (Cov(Yᵢ, ψ))ᵢ` has a solution, whatever the
rank of the matrix. -/
theorem exists_obsCov_mulVec_eq_of_memLp (hY : ∀ i, MemLp (Y i) 2 P) (hψ : MemLp ψ 2 P) :
    ∃ v, obsCov P Y id *ᵥ v = fun i ↦ cov[Y i, ψ; P] := by
  classical
  -- The joint covariance matrix of `(ψ, Y)`, indexed by `Unit ⊕ ι`, is positive semidefinite;
  -- its lower-left block is `c` and its lower-right block is `𝐊`.
  let X : Unit ⊕ ι → Ω → ℝ := Sum.elim (fun _ ↦ ψ) Y
  let S : Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℝ := Matrix.of fun a b ↦ cov[X a, X b; P]
  have hS : S.PosSemidef := posSemidef_covariance
    ((isSecondOrderField_iff.2 fun _ : Unit ↦ hψ).sumElim (isSecondOrderField_iff.2 hY)).memLp
  have h₂₂ : S.toBlocks₂₂ = obsCov P Y id := by
    ext i j
    simp [S, X, toBlocks₂₂]
  have h₂₁ : S.toBlocks₂₁ *ᵥ (fun _ ↦ 1) = fun i ↦ cov[Y i, ψ; P] := by
    ext i
    simp [S, X, toBlocks₂₁, mulVec, dotProduct]
  obtain ⟨y, hy⟩ := hS.range_toEuclideanLin_toBlocks₂₁_le
    (LinearMap.mem_range_self _ (WithLp.toLp 2 fun _ ↦ 1))
  refine ⟨WithLp.ofLp y, ?_⟩
  have := congrArg WithLp.ofLp hy
  simp only [ofLp_toLpLin] at this
  rwa [h₂₂, h₂₁] at this

end TauCeti
