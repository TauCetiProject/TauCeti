/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Geometry.Manifold.Algebra.SMul
public import Mathlib.Geometry.Manifold.Instances.UnitsOfNormedAlgebra
public import Mathlib.Geometry.Manifold.MFDeriv.Defs
public import Mathlib.Topology.Compactification.OnePoint.ProjectiveLine
public import TauCeti.Analysis.Matrix.Normed
public import TauCeti.Geometry.Manifold.Algebra.SMul.Basic
public import TauCeti.Geometry.Manifold.ContMDiff.RestrictScalars
public import TauCeti.Geometry.Manifold.Instances.OnePoint.Basic
public import TauCeti.Topology.Compactification.OnePoint.ProjectiveLine
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Geometry.Manifold.MFDeriv.Basic
import TauCeti.Geometry.Manifold.Diffeomorph.Basic

/-!
# Möbius transformations of the projective line are analytic

Mathlib identifies the projective line `OnePoint 𝕜` with the projectivization `ℙ 𝕜 (Fin 2 → 𝕜)`
(`OnePoint.equivProjectivization`) and lets `GL (Fin 2) 𝕜` act on it through this identification
(`OnePoint.instGLAction`), by the Möbius transformations
`z ↦ (a * z + b) / (c * z + d)`. This file relates that description to the two charts of the
analytic manifold `OnePoint 𝕜`, and shows that the Möbius transformation `g • z` is analytic
jointly in the matrix `g` and the point `z`, including at `∞`. Here `GL (Fin 2) 𝕜` is the open
subset of invertible matrices, an analytic Lie group modelled on the matrices with the `L∞`
operator norm (`Matrix.Norms.Operator`), whose topology is the entrywise one.

In homogeneous coordinates, the affine chart reads the point `[v₀ : v₁]` as `v₀ / v₁` where
`v₁ ≠ 0`, and the inverted chart reads it as `v₁ / v₀` where `v₀ ≠ 0`. The inverse of the inverted
chart is itself the Möbius transformation of the matrix `!![0, 1; 1, 0]`, restricted to `𝕜`.

Analyticity is checked on `GL (Fin 2) 𝕜 × 𝕜` first: near a pair `(g₀, z₀)` where
`c₀ * z₀ + d₀ ≠ 0` the transformation is the function `(a * z + b) / (c * z + d)` of the
entries of `g` and of `z`, followed by the inclusion `𝕜 → OnePoint 𝕜`, and near a pole it is
`(c * z + d) / (a * z + b)` followed by the inverse of the inverted chart, the numerator
`a₀ * z₀ + b₀` being nonzero there because the matrix is invertible. Near `∞`, the inverse of the
inverted chart is itself a Möbius transformation `σ`, so `g • x` is `(g * σ) • w` for the inverted
coordinate `w` of `x`, which is analytic in `(g, w)`.

Hence the action `GL (Fin 2) 𝕜 × OnePoint 𝕜 → OnePoint 𝕜` is analytic
(`OnePoint.instContMDiffSMul`). In particular `GL (Fin 2) 𝕜` acts on `OnePoint 𝕜` by analytic maps
(`OnePoint.instContMDiffConstSMul`), and so does `PSL(2, 𝕜)`, which acts through representatives
(`OnePoint.instContMDiffConstSMulPSL`).
For `𝕜 = ℂ`, each Möbius transformation is therefore a biholomorphism of the Riemann sphere, with
inverse the transformation of the inverse matrix: this is `Diffeomorph.constSmul 𝓘(ℂ) ω g`.
Restricting scalars, the Möbius transformations are also smooth maps of the underlying real
surface, and in the affine coordinate the transformation of `!![a, b; c, d]` has derivative
`det / (c * z + d) ^ 2`.

## Main results

* `OnePoint.affineChart_equivProjectivization_symm_mk` and
  `OnePoint.invChart_equivProjectivization_symm_mk`: the two charts in homogeneous coordinates.
* `OnePoint.invChart_symm_eq_smul`: the inverse of the inverted chart is a Möbius transformation.
* `OnePoint.affineChart_chartMoebius_smul`: each chart is the affine chart composed with a Möbius
  transformation `OnePoint.chartMoebius x`, the identity or the inversion `OnePoint.inversion`
  (`OnePoint.affineChart_inversion_smul`).
* `Matrix.GeneralLinearGroup.contMDiff_smul_coe_prod`: a Möbius transformation restricted to `𝕜`
  is analytic jointly in the matrix and the point.
* `Matrix.GeneralLinearGroup.contMDiff_smul_coe`: a Möbius transformation restricted to `𝕜` is
  analytic.
* `OnePoint.instContMDiffSMul`: the action of `GL (Fin 2) 𝕜` on `OnePoint 𝕜` is jointly analytic.
* `OnePoint.instContMDiffConstSMul`: `GL (Fin 2) 𝕜` acts on `OnePoint 𝕜` by analytic maps.
* `OnePoint.instContMDiffConstSMulPGL`: so does `PGL(2, 𝕜)`.
* `OnePoint.instContinuousConstSMulGL`, `OnePoint.instContinuousConstSMulPGL`: in particular
  `GL (Fin 2) 𝕜` and `PGL(2, 𝕜)` act by homeomorphisms.
* `OnePoint.instContMDiffConstSMulPSL`: `PSL(2, 𝕜)` acts on `OnePoint 𝕜` by analytic maps.
* `OnePoint.invSubChart`, `OnePoint.invSubChart_mem_maximalAtlas`: the Möbius coordinate
  `z ↦ 1 / (z - a)`, of the Möbius transformation `OnePoint.invSubGL a`, is a chart of the maximal
  atlas on the projective line minus `a`. In homogeneous coordinates the transformation sends
  `[v₀ : v₁]` to `[v₁ : v₀ - a v₁]` (`OnePoint.equivProjectivization_invSubGL_smul`).
* `OnePoint.instContMDiffConstSMulGLReal`, `OnePoint.instContMDiffConstSMulPSLReal`: `GL(2, ℂ)`
  and `PSL(2, ℂ)` act on the Riemann sphere by smooth maps of the underlying real surface.
* `OnePoint.mfderiv_smul_coe_apply`: the derivative of a Möbius transformation in the affine
  coordinate.

## References

* Otto Forster, *Lectures on Riemann Surfaces*, Graduate Texts in Mathematics 81,
  Springer, 1981, §§1–2.
-/

public noncomputable section

open Filter Matrix Set Topology

open scoped ContDiff Manifold MatrixGroups

namespace OnePoint

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [DecidableEq 𝕜]

/-! ### The charts in homogeneous coordinates

These lemmas are `simp↓` (pre-simp) lemmas: as ordinary simp lemmas they would never fire, since
`simp` first rewrites the inner point with Mathlib's `equivProjectivization_symm_apply_mk`. -/

/-- The point `[v₀ : v₁]` of the projective line lies in the source of the affine chart exactly
when `v₁ ≠ 0`. -/
@[simp↓]
theorem equivProjectivization_symm_mk_mem_affineChart_source_iff {v : Fin 2 → 𝕜} (hv : v ≠ 0) :
    (equivProjectivization 𝕜).symm (.mk 𝕜 v hv) ∈ affineChart.source ↔ v 1 ≠ 0 := by
  by_cases h : v 1 = 0 <;> simp [h]

/-- The affine chart reads the point `[v₀ : v₁]` of the projective line as `v₀ / v₁`. Off its
source, where `v₁ = 0`, both sides are `0`. -/
@[simp↓]
theorem affineChart_equivProjectivization_symm_mk {v : Fin 2 → 𝕜} (hv : v ≠ 0) :
    affineChart ((equivProjectivization 𝕜).symm (.mk 𝕜 v hv)) = v 0 / v 1 := by
  by_cases h : v 1 = 0 <;> simp [h, div_eq_inv_mul]

section Proper

variable [ProperSpace 𝕜]

/-- The point `[v₀ : v₁]` of the projective line lies in the source of the inverted chart exactly
when `v₀ ≠ 0`. -/
@[simp↓]
theorem equivProjectivization_symm_mk_mem_invChart_source_iff {v : Fin 2 → 𝕜} (hv : v ≠ 0) :
    (equivProjectivization 𝕜).symm (.mk 𝕜 v hv) ∈ invChart.source ↔ v 0 ≠ 0 := by
  by_cases h : v 1 = 0
  · have h0 : v 0 ≠ 0 := fun h0 ↦ hv (funext fun i ↦ by fin_cases i <;> assumption)
    simp [h, h0]
  · simp [h]

/-- The inverted chart reads the point `[v₀ : v₁]` of the projective line as `v₁ / v₀`. Off its
source, where `v₀ = 0`, both sides are `0`. -/
@[simp↓]
theorem invChart_equivProjectivization_symm_mk {v : Fin 2 → 𝕜} (hv : v ≠ 0) :
    invChart ((equivProjectivization 𝕜).symm (.mk 𝕜 v hv)) = v 1 / v 0 := by
  by_cases h1 : v 1 = 0 <;> simp [h1, div_eq_inv_mul]

/-! ### Möbius transformations -/

/-- The inverse of the inverted chart, `0 ↦ ∞` and `w ↦ w⁻¹` for `w ≠ 0`, is the Möbius
transformation `z ↦ 1 / z` of the matrix `!![0, 1; 1, 0]`, restricted to `𝕜`. -/
theorem invChart_symm_eq_smul (w : 𝕜) :
    invChart.symm w = GeneralLinearGroup.mkOfDetNeZero (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) 𝕜)
      (by simp) • (w : OnePoint 𝕜) := by
  rw [smul_some_eq_ite]
  by_cases hw : w = 0 <;> simp [hw]

end Proper

/-! ### The charts as Möbius transformations of the affine chart -/

omit [DecidableEq 𝕜] in
/-- The Möbius transformation `h` with `chartAt 𝕜 x = affineChart ∘ (h • ·)`
(`OnePoint.affineChart_chartMoebius_smul`): the identity at a finite point and the inversion
`z ↦ 1 / z` at `∞`. -/
def chartMoebius (x : OnePoint 𝕜) : PGL(2, 𝕜) :=
  x.elim inversion fun _ ↦ 1

omit [DecidableEq 𝕜] in
@[simp]
theorem chartMoebius_infty : chartMoebius (∞ : OnePoint 𝕜) = inversion :=
  (rfl)

omit [DecidableEq 𝕜] in
@[simp]
theorem chartMoebius_coe (z : 𝕜) : chartMoebius (z : OnePoint 𝕜) = 1 :=
  (rfl)

section Proper

variable [ProperSpace 𝕜]

/-- The inverted chart is the affine chart composed with the inversion `z ↦ 1 / z`. -/
theorem affineChart_inversion_smul (y : OnePoint 𝕜) :
    affineChart ((inversion (K := 𝕜)) • y) = invChart y := by
  induction y using OnePoint.rec with
  | infty => simp
  | coe z => by_cases hz : z = 0 <;> simp [hz]

/-- **Each chart of the projective line is a Möbius transformation followed by the affine
chart.** -/
theorem affineChart_chartMoebius_smul (x y : OnePoint 𝕜) :
    affineChart (chartMoebius x • y) = chartAt 𝕜 x y := by
  induction x using OnePoint.rec with
  | infty => exact affineChart_inversion_smul y
  | coe z => simp

/-- The Möbius transformation `OnePoint.chartMoebius x` sends the source of the chart at `x`, and
only that, into the affine line. -/
theorem chartMoebius_smul_ne_infty_iff (x y : OnePoint 𝕜) :
    chartMoebius x • y ≠ (∞ : OnePoint 𝕜) ↔ y ∈ (chartAt 𝕜 x).source := by
  induction x using OnePoint.rec with
  | infty => simpa using (inversion_smul_eq_infty_iff y).not
  | coe z => simp

end Proper

end OnePoint

section JointAction

/-! ### The joint action

The general linear group `GL (Fin 2) 𝕜` is an open subset of the matrices
(`Units.isOpenEmbedding_val`), which are a complete normed algebra with the `L∞` operator norm.
This norm is scoped, and its topology is selected locally so that the topology of
`GL (Fin 2) 𝕜` is literally that of the normed algebra; it is the entrywise topology
(`Matrix.linftyOpTopologicalSpace_eq`). -/

open scoped Matrix.Norms.Operator

attribute [local instance] Matrix.linftyOpTopologicalSpace

namespace Matrix.GeneralLinearGroup

open OnePoint

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [DecidableEq 𝕜] [ProperSpace 𝕜]

/-- **A Möbius transformation restricted to `𝕜` depends analytically on the matrix and the
point.** For `g = !![a, b; c, d]`, the map `(g, z) ↦ g • z` is
`(a * z + b) / (c * z + d)` away from the pole and sends the pole to `∞`. Here `GL (Fin 2) 𝕜` is
an open subset of the matrices, with the norm `Matrix.Norms.Operator`. -/
theorem contMDiff_smul_coe_prod :
    ContMDiff (𝓘(𝕜, Matrix (Fin 2) (Fin 2) 𝕜).prod 𝓘(𝕜)) 𝓘(𝕜) ω
      fun p : GL (Fin 2) 𝕜 × 𝕜 ↦ p.1 • (p.2 : OnePoint 𝕜) := by
  rintro ⟨g₀, z₀⟩
  -- Read `(g, z)` in the model space, where the transformation is the quotient of the affine
  -- forms `a * z + b` and `c * z + d`, analytic in the entries of `g` and in `z`.
  let v : GL (Fin 2) 𝕜 × 𝕜 → Matrix (Fin 2) (Fin 2) 𝕜 × 𝕜 := fun p ↦ (p.1, p.2)
  have hv : ContMDiff (𝓘(𝕜, Matrix (Fin 2) (Fin 2) 𝕜).prod 𝓘(𝕜))
      𝓘(𝕜, Matrix (Fin 2) (Fin 2) 𝕜 × 𝕜) ω v :=
    (Units.contMDiff_val.comp contMDiff_fst).prodMk_space contMDiff_snd
  have he (i j : Fin 2) : ContDiff 𝕜 ω fun q : Matrix (Fin 2) (Fin 2) 𝕜 × 𝕜 ↦ q.1 i j :=
    (Matrix.entryLinearMap 𝕜 𝕜 i j).toContinuousLinearMap.contDiff.comp contDiff_fst
  have hpc : ContDiff 𝕜 ω fun q : Matrix (Fin 2) (Fin 2) 𝕜 × 𝕜 ↦ q.1 0 0 * q.2 + q.1 0 1 :=
    ((he 0 0).mul contDiff_snd).add (he 0 1)
  have hqc : ContDiff 𝕜 ω fun q : Matrix (Fin 2) (Fin 2) 𝕜 × 𝕜 ↦ q.1 1 0 * q.2 + q.1 1 1 :=
    ((he 1 0).mul contDiff_snd).add (he 1 1)
  by_cases hq₀ : g₀ 1 0 * z₀ + g₀ 1 1 = 0
  · -- At the pole, the transformation is the reciprocal quotient read in the inverted chart.
    have hp₀ : g₀ 0 0 * z₀ + g₀ 0 1 ≠ 0 := by
      intro hp₀
      apply g₀.det_ne_zero
      rw [det_fin_two]
      linear_combination g₀ 0 0 * hq₀ - g₀ 1 0 * hp₀
    have hev : (fun p : GL (Fin 2) 𝕜 × 𝕜 ↦ p.1 • (p.2 : OnePoint 𝕜)) =ᶠ[𝓝 (g₀, z₀)]
        fun p ↦ invChart.symm ((p.1 1 0 * p.2 + p.1 1 1) / (p.1 0 0 * p.2 + p.1 0 1)) := by
      filter_upwards [(hpc.continuous.comp hv.continuous).continuousAt.eventually_ne hp₀]
        with p (hp : p.1 0 0 * p.2 + p.1 0 1 ≠ 0)
      rw [smul_some_eq_ite]
      split_ifs with h
      · rw [h, zero_div, invChart_symm_zero]
      · rw [invChart_symm_of_ne_zero (div_ne_zero h hp), inv_div]
    exact (((contMDiff_invChart_symm _).comp _
      (hqc.contDiffAt.div hpc.contDiffAt hp₀).contMDiffAt).comp _ (hv _)).congr_of_eventuallyEq
        hev
  · -- Away from the pole, the transformation is the quotient followed by the inclusion.
    have hev : (fun p : GL (Fin 2) 𝕜 × 𝕜 ↦ p.1 • (p.2 : OnePoint 𝕜)) =ᶠ[𝓝 (g₀, z₀)]
        fun p ↦ (((p.1 0 0 * p.2 + p.1 0 1) / (p.1 1 0 * p.2 + p.1 1 1) : 𝕜) : OnePoint 𝕜) := by
      filter_upwards [(hqc.continuous.comp hv.continuous).continuousAt.eventually_ne hq₀]
        with p (hp : p.1 1 0 * p.2 + p.1 1 1 ≠ 0)
      rw [smul_some_eq_ite]
      split_ifs with h
      exacts [absurd h hp, rfl]
    exact (((contMDiff_coe _).comp _
      (hpc.contDiffAt.div hqc.contDiffAt hq₀).contMDiffAt).comp _ (hv _)).congr_of_eventuallyEq
        hev

/-- **A Möbius transformation restricted to `𝕜` is analytic.** For `g = !![a, b; c, d]`, it is
`z ↦ (a * z + b) / (c * z + d)` away from the pole and sends the pole to `∞`. -/
theorem contMDiff_smul_coe (g : GL (Fin 2) 𝕜) :
    ContMDiff 𝓘(𝕜) 𝓘(𝕜) ω fun z : 𝕜 ↦ g • (z : OnePoint 𝕜) :=
  (contMDiff_smul_coe_prod (𝕜 := 𝕜)).comp (contMDiff_const.prodMk contMDiff_id)

end Matrix.GeneralLinearGroup

namespace OnePoint

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [DecidableEq 𝕜] [ProperSpace 𝕜]

/-- **The Möbius action on the projective line is jointly analytic.** The map
`(g, x) ↦ g • x` from `GL (Fin 2) 𝕜 × OnePoint 𝕜` to `OnePoint 𝕜` is analytic, including at
`∞`, where `GL (Fin 2) 𝕜` is an open subset of the matrices with the norm
`Matrix.Norms.Operator`. For `𝕜 = ℂ` this is the holomorphic action of `GL(2, ℂ)` on the Riemann
sphere. -/
instance instContMDiffSMul :
    ContMDiffSMul 𝓘(𝕜, Matrix (Fin 2) (Fin 2) 𝕜) 𝓘(𝕜) ω (GL (Fin 2) 𝕜) (OnePoint 𝕜) where
  contMDiff_smul := by
    rintro ⟨g₀, x₀⟩
    induction x₀ using OnePoint.rec with
    | infty =>
      -- Near `∞`, read the point through the inverted chart, whose inverse is itself a Möbius
      -- transformation `σ`, and absorb `σ` into the matrix.
      obtain ⟨σ, hσ⟩ : ∃ σ : GL (Fin 2) 𝕜, ∀ w : 𝕜, invChart.symm w = σ • (w : OnePoint 𝕜) :=
        ⟨_, invChart_symm_eq_smul⟩
      have hev : (fun p : GL (Fin 2) 𝕜 × OnePoint 𝕜 ↦ p.1 • p.2) =ᶠ[𝓝 (g₀, (∞ : OnePoint 𝕜))]
          (fun p : GL (Fin 2) 𝕜 × 𝕜 ↦ p.1 • (p.2 : OnePoint 𝕜)) ∘
            fun p ↦ (p.1 * σ, invChart p.2) := by
        filter_upwards [prod_mem_nhds univ_mem (invChart.open_source.mem_nhds (by simp))]
          with p hp
        rw [Function.comp_apply, mul_smul, ← hσ, invChart.left_inv hp.2]
      have hc : ContMDiffAt 𝓘(𝕜) 𝓘(𝕜) ω invChart (∞ : OnePoint 𝕜) :=
        contMDiffAt_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas (Or.inr rfl)) (by simp)
      exact ((GeneralLinearGroup.contMDiff_smul_coe_prod (𝕜 := 𝕜) _).comp _
        ((contMDiff_fst.mul contMDiff_const).contMDiffAt.prodMk
          (hc.comp _ contMDiffAt_snd))).congr_of_eventuallyEq hev
    | coe z =>
      -- Near a finite point, read the point through the affine chart.
      have hev : (fun p : GL (Fin 2) 𝕜 × OnePoint 𝕜 ↦ p.1 • p.2) =ᶠ[𝓝 (g₀, (z : OnePoint 𝕜))]
          (fun p : GL (Fin 2) 𝕜 × 𝕜 ↦ p.1 • (p.2 : OnePoint 𝕜)) ∘
            fun p ↦ (p.1, affineChart p.2) := by
        filter_upwards [prod_mem_nhds univ_mem (affineChart.open_source.mem_nhds (by simp))]
          with p hp
        rw [Function.comp_apply, ← affineChart_symm_apply, affineChart.left_inv hp.2]
      have hc : ContMDiffAt 𝓘(𝕜) 𝓘(𝕜) ω affineChart (z : OnePoint 𝕜) :=
        contMDiffAt_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas (Or.inl rfl)) (by simp)
      exact ((GeneralLinearGroup.contMDiff_smul_coe_prod (𝕜 := 𝕜) _).comp _
        (contMDiffAt_fst.prodMk (hc.comp (g₀, (z : OnePoint 𝕜)) contMDiffAt_snd)))
          |>.congr_of_eventuallyEq hev

/-- **Möbius transformations of the projective line are analytic.** For `𝕜 = ℂ`, every
transformation `z ↦ (a * z + b) / (c * z + d)` of the Riemann sphere is holomorphic, and hence a
biholomorphism `Diffeomorph.constSmul 𝓘(ℂ) ω g` with inverse the transformation of `g⁻¹`. -/
instance instContMDiffConstSMul : ContMDiffConstSMul 𝓘(𝕜) ω (GL (Fin 2) 𝕜) (OnePoint 𝕜) :=
  ContMDiffSMul.contMDiffConstSMul 𝓘(𝕜, Matrix (Fin 2) (Fin 2) 𝕜)

end OnePoint

end JointAction

namespace OnePoint

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [DecidableEq 𝕜] [ProperSpace 𝕜]

/-- **The Möbius transformations of `PGL(2, 𝕜)` are analytic**, since the class of a matrix acts
as the matrix does. -/
instance instContMDiffConstSMulPGL : ContMDiffConstSMul 𝓘(𝕜) ω PGL(2, 𝕜) (OnePoint 𝕜) where
  contMDiff_const_smul g := by
    induction g using ProjGenLinGroup.induction_on with
    | mk g => simpa only [pglMk_smul] using contMDiff_const_smul (I := 𝓘(𝕜)) (n := ω) g

/-- Möbius transformations are homeomorphisms of the projective line. -/
instance instContinuousConstSMulGL : ContinuousConstSMul (GL (Fin 2) 𝕜) (OnePoint 𝕜) :=
  ContMDiffConstSMul.continuousConstSMul (I := 𝓘(𝕜)) ω

/-- The Möbius transformations of `PGL(2, 𝕜)` are homeomorphisms of the projective line. -/
instance instContinuousConstSMulPGL : ContinuousConstSMul PGL(2, 𝕜) (OnePoint 𝕜) :=
  ContMDiffConstSMul.continuousConstSMul (I := 𝓘(𝕜)) ω

/-- `PSL(2, 𝕜)` acts on the projective line by analytic maps, through representatives. -/
instance instContMDiffConstSMulPSL : ContMDiffConstSMul 𝓘(𝕜) ω PSL(2, 𝕜) (OnePoint 𝕜) where
  contMDiff_const_smul g := by
    induction g using QuotientGroup.induction_on with
    | H A =>
      simpa only [pslMk_smul] using contMDiff_const_smul (I := 𝓘(𝕜)) (n := ω) (A : GL (Fin 2) 𝕜)

/-! ### The Möbius coordinate `z ↦ 1 / (z - a)` -/

omit [DecidableEq 𝕜] [ProperSpace 𝕜] in
/-- The Möbius transformation `z ↦ 1 / (z - a)` of the matrix `!![0, 1; 1, -a]`, sending `a` to
`∞` and `∞` to `0`. -/
def invSubGL (a : 𝕜) : GL (Fin 2) 𝕜 :=
  GeneralLinearGroup.mkOfDetNeZero !![0, 1; 1, -a] (by simp [det_fin_two])

omit [DecidableEq 𝕜] [ProperSpace 𝕜] in
@[simp]
theorem coe_invSubGL (a : 𝕜) : (invSubGL a : Matrix (Fin 2) (Fin 2) 𝕜) = !![0, 1; 1, -a] :=
  (rfl)

omit [ProperSpace 𝕜] in
/-- The Möbius transformation `z ↦ 1 / (z - a)` sends exactly the point `a` to `∞`. -/
@[simp]
theorem invSubGL_smul_eq_infty_iff (a : 𝕜) (x : OnePoint 𝕜) :
    invSubGL a • x = (∞ : OnePoint 𝕜) ↔ x = a := by
  induction x using OnePoint.rec with
  | infty => simp [smul_infty_eq_ite]
  | coe z => simp [smul_some_eq_ite, sub_eq_zero, ← sub_eq_add_neg]

omit [DecidableEq 𝕜] [ProperSpace 𝕜] in
/-- The homogeneous coordinates `(v₁, v₀ - a v₁)` of the image of `[v₀ : v₁]` under
`z ↦ 1 / (z - a)` are nonzero. -/
theorem invSub_vec_ne_zero (a : 𝕜) {v : Fin 2 → 𝕜} (hv : v ≠ 0) :
    ![v 1, v 0 - a * v 1] ≠ 0 := by
  intro h
  have h1 : v 1 = 0 := by simpa using congrFun h 0
  have h0 : v 0 = 0 := by simpa [h1] using congrFun h 1
  exact hv (funext fun i => by fin_cases i <;> simp [h0, h1])

omit [ProperSpace 𝕜] in
/-- In homogeneous coordinates the Möbius transformation `z ↦ 1 / (z - a)` sends `[v₀ : v₁]` to
`[v₁ : v₀ - a v₁]`. -/
theorem equivProjectivization_invSubGL_smul (a : 𝕜) {v : Fin 2 → 𝕜} (hv : v ≠ 0) :
    equivProjectivization 𝕜 (invSubGL a • (equivProjectivization 𝕜).symm (.mk 𝕜 v hv)) =
      .mk 𝕜 ![v 1, v 0 - a * v 1] (invSub_vec_ne_zero a hv) := by
  rw [equivProjectivization_smul, Equiv.apply_symm_apply, Projectivization.smul_mk]
  congr 1
  funext i
  fin_cases i <;>
    simp [Units.smul_def, mulVec, dotProduct, Fin.sum_univ_two, sub_eq_add_neg, mul_comm]

/-- The analytic coordinate `z ↦ 1 / (z - a)` on the projective line minus `a`: the Möbius
transformation `OnePoint.invSubGL a` followed by the affine chart. Unlike the charts
`chartAt 𝕜 x`, centred at `0` or `∞`, these coordinates cover the complement of any finite point.
-/
def invSubChart (a : 𝕜) : OpenPartialHomeomorph (OnePoint 𝕜) 𝕜 :=
  (Diffeomorph.constSmul 𝓘(𝕜) ω (invSubGL a)).toHomeomorph.toOpenPartialHomeomorph.trans
    affineChart

theorem invSubChart_apply (a : 𝕜) (x : OnePoint 𝕜) :
    invSubChart a x = affineChart (invSubGL a • x) := by
  simp [invSubChart]

/-- The coordinate `z ↦ 1 / (z - a)` is defined exactly away from `a`. -/
@[simp]
theorem invSubChart_source (a : 𝕜) : (invSubChart a).source = {(a : OnePoint 𝕜)}ᶜ := by
  ext x
  simp [invSubChart]

theorem mem_invSubChart_source {a : 𝕜} {x : OnePoint 𝕜} :
    x ∈ (invSubChart a).source ↔ x ≠ a := by
  simp

/-- The coordinate `z ↦ 1 / (z - a)` takes every value. -/
@[simp]
theorem invSubChart_target (a : 𝕜) : (invSubChart a).target = univ := by
  simp [invSubChart]

@[simp]
theorem invSubChart_infty (a : 𝕜) : invSubChart a ∞ = 0 := by
  simp [invSubChart_apply, smul_infty_eq_ite]

/-- The coordinate `z ↦ 1 / (z - a)` of a finite point `z`. At `z = a`, outside the source, both
sides are `0`. -/
@[simp]
theorem invSubChart_coe (a z : 𝕜) : invSubChart a z = (z - a)⁻¹ := by
  by_cases h : z = a
  · rw [h, invSubChart_apply, (invSubGL_smul_eq_infty_iff a a).2 rfl, sub_self, _root_.inv_zero,
      affineChart_infty]
  · have h' : z + -a ≠ 0 := by rwa [← sub_eq_add_neg, sub_ne_zero]
    simp [invSubChart_apply, smul_some_eq_ite, sub_eq_add_neg, h']

/-- The point with coordinate `0` is `∞`. -/
@[simp]
theorem invSubChart_symm_zero (a : 𝕜) : (invSubChart a).symm 0 = (∞ : OnePoint 𝕜) := by
  rw [← invSubChart_infty a, (invSubChart a).left_inv (by simp)]

/-- The point with coordinate `w ≠ 0` is `a + 1 / w`. -/
@[simp]
theorem invSubChart_symm_of_ne_zero (a : 𝕜) {w : 𝕜} (hw : w ≠ 0) :
    (invSubChart a).symm w = ((a + w⁻¹ : 𝕜) : OnePoint 𝕜) := by
  have h : ((a + w⁻¹ : 𝕜) : OnePoint 𝕜) ∈ (invSubChart a).source := by simp [hw]
  rw [← (invSubChart a).left_inv h, invSubChart_coe, add_sub_cancel_left, inv_inv]

/-- The coordinate `z ↦ 1 / (z - a)` belongs to the maximal atlas of `OnePoint 𝕜` at every
regularity. -/
theorem invSubChart_mem_maximalAtlas {m : ℕ∞ω} (a : 𝕜) :
    invSubChart a ∈ IsManifold.maximalAtlas 𝓘(𝕜) m (OnePoint 𝕜) :=
  (Diffeomorph.constSmul 𝓘(𝕜) ω (invSubGL a)).trans_mem_maximalAtlas le_top
    affineChart_mem_maximalAtlas

/-- Away from `a`, the coordinate `z ↦ 1 / (z - a)` is the Möbius transformation itself. -/
theorem coe_invSubChart {a : 𝕜} {x : OnePoint 𝕜} (hx : x ≠ a) :
    ((invSubChart a x : 𝕜) : OnePoint 𝕜) = invSubGL a • x := by
  rw [invSubChart_apply]
  exact coe_affineChart_of_ne_infty ((invSubGL_smul_eq_infty_iff a x).not.2 hx)

/-! ### Möbius transformations as smooth maps of the real surface -/

/-- `GL(2, ℂ)` acts on the Riemann sphere, regarded as a real surface, by smooth (indeed
real-analytic) maps: each Möbius transformation is holomorphic. -/
instance instContMDiffConstSMulGLReal {n : WithTop ℕ∞} :
    ContMDiffConstSMul 𝓘(ℝ, ℂ) n (GL (Fin 2) ℂ) (OnePoint ℂ) where
  contMDiff_const_smul g := by
    simpa only [modelWithCornersSelf_restrictScalars] using
      ((contMDiff_const_smul (I := 𝓘(ℂ)) (n := ω) g).restrictScalars ℝ).of_le le_top

/-- `PSL(2, ℂ)` acts on the Riemann sphere, regarded as a real surface, by smooth (indeed
real-analytic) maps. -/
instance instContMDiffConstSMulPSLReal {n : WithTop ℕ∞} :
    ContMDiffConstSMul 𝓘(ℝ, ℂ) n PSL(2, ℂ) (OnePoint ℂ) where
  contMDiff_const_smul g := by
    simpa only [modelWithCornersSelf_restrictScalars] using
      ((contMDiff_const_smul (I := 𝓘(ℂ)) (n := ω) g).restrictScalars ℝ).of_le le_top

/-- **The derivative of a Möbius transformation in the affine coordinate.** At a finite point `z`
which `g = !![a, b; c, d]` does not send to `∞`, the derivative of `g` on the Riemann sphere,
read in the affine charts, is multiplication by `det g / (c * z + d) ^ 2`. -/
theorem mfderiv_smul_coe_apply (g : GL (Fin 2) ℂ) {z : ℂ} (hz : g 1 0 * z + g 1 1 ≠ 0)
    (v : ℂ) :
    mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (g • · : OnePoint ℂ → OnePoint ℂ) z v =
      (g : Matrix (Fin 2) (Fin 2) ℂ).det / (g 1 0 * z + g 1 1) ^ 2 * v := by
  -- Near `z`, the transformation read in the affine charts is `w ↦ (a w + b) / (c w + d)`.
  have hq : ContinuousAt (fun w : ℂ ↦ g 1 0 * w + g 1 1) z := by fun_prop
  have hev : (fun w : ℂ ↦ affineChart (g • (w : OnePoint ℂ)))
      =ᶠ[𝓝 z] fun w ↦ (g 0 0 * w + g 0 1) / (g 1 0 * w + g 1 1) := by
    filter_upwards [hq.eventually_ne hz] with w hw
    simp [smul_some_eq_ite, hw]
  have hd : HasDerivAt (fun w ↦ (g 0 0 * w + g 0 1) / (g 1 0 * w + g 1 1))
      ((g : Matrix (Fin 2) (Fin 2) ℂ).det / (g 1 0 * z + g 1 1) ^ 2) z := by
    refine ((((hasDerivAt_id' z).const_mul (g 0 0)).add_const (g 0 1)).div
      (((hasDerivAt_id' z).const_mul (g 1 0)).add_const (g 1 1)) hz).congr_deriv ?_
    rw [det_fin_two]
    ring
  have hF := (hd.hasFDerivAt.restrictScalars ℝ).congr_of_eventuallyEq hev
  have hgz : g • (z : OnePoint ℂ) =
      (((g 0 0 * z + g 0 1) / (g 1 0 * z + g 1 1) : ℂ) : OnePoint ℂ) := by
    simp [smul_some_eq_ite, hz]
  have hmd : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (g • · : OnePoint ℂ → OnePoint ℂ) z :=
    (contMDiff_const_smul (I := 𝓘(ℝ, ℂ)) (n := 1) g).mdifferentiableAt one_ne_zero
  rw [hmd.mfderiv]
  simp only [writtenInExtChartAt, hgz, chartAt_coe, affineChart_symm_apply, affineChart_coe,
    fderivWithin_univ, Function.comp_def, mfld_simps]
  rw [hF.fderiv]
  -- The casts `tangentSpaceCastModel` between the tangent spaces and `ℂ` are identities.
  change ContinuousLinearMap.toSpanSingleton ℂ (_ : ℂ) v = _
  rw [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, mul_comm]

end OnePoint
