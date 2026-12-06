/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Harmonic.Basic
public import TauCeti.Analysis.InnerProductSpace.Harmonic.LogNorm
public import TauCeti.Analysis.InnerProductSpace.Laplacian.ParametricIntegral
public import TauCeti.Analysis.InnerProductSpace.NormPow
public import TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.Basic
public import TauCeti.Analysis.PDE.FundamentalSolution.Planar.Basic

/-!
# The fundamental solution of the Laplace equation and the layer potentials

On a real inner product space `F` of dimension `m = 2` (the plane) or `m = 3` (space), this file
defines the fundamental solution of the negative Laplacian with the normalisation of boundary
integral equations,

`Φ(z) = -(2π)⁻¹ log ‖z‖` for `m = 2` and `Φ(z) = (4π ‖z‖)⁻¹` for `m = 3`,

the double-layer kernel `∂Φ(x - y)/∂ν(y) = ⟪ν y, x - y⟫ / (ω ‖x - y‖^m)`, the derivative of
`Φ(x - y)` at the source point `y` in the direction of a vector field `ν` (the normal of a
surface), with `ω` the area `2π` or `4π` of the unit sphere, and the single- and double-layer
potentials of a density `φ` against a measure `σ` (the surface measure of a boundary):

`S φ x = ∫ Φ(x - y) φ y dσ(y)`, `D φ x = ∫ ∂Φ(x - y)/∂ν(y) φ y dσ(y)`.

The kernels vanish at coincident points (`log 0 = 0` and `0⁻¹ = 0`). The main results are that
`Φ` is harmonic off the origin and that both potentials are harmonic off every compact set
carrying `σ`. These are the starting point of the jump relations and of the boundary integral
equations of potential theory, where `σ` is the surface measure of a bounded boundary.

The kernel `Φ` agrees with Tau Ceti's `TauCeti.planarNewtonianKernel` and
`TauCeti.newtonianKernel 3` after a linear isometry onto `ℂ` or `ℝ³`
(`TauCeti.laplaceKernel_eq_planarNewtonianKernel`,
`TauCeti.laplaceKernel_eq_newtonianKernel_three`).
Stating it on an arbitrary space of the right dimension lets it be used directly on the ambient
spaces of Lipschitz domains, `WithLp 2 (ℝ × E)`.

## Main declarations

* `TauCeti.laplaceKernel`: the fundamental solution `Φ`.
* `TauCeti.harmonicOnNhd_laplaceKernel`: `Φ` is harmonic off the origin.
* `TauCeti.hasFDerivAt_laplaceKernel`: the derivative `-(ω ‖z‖^m)⁻¹ ⟪z, ·⟫` of `Φ`.
* `TauCeti.doubleLayerKernel`: the double-layer kernel, and
  `TauCeti.doubleLayerKernel_eq_fderiv`: it is the derivative of `Φ(x - ·)` at the source point.
* `TauCeti.singleLayerPotential`, `TauCeti.doubleLayerPotential`: the layer potentials.
* `TauCeti.harmonicOnNhd_singleLayerPotential`, `TauCeti.harmonicOnNhd_doubleLayerPotential`:
  the potentials are harmonic off a compact set carrying the measure.

## References

* R. Kress, *Linear Integral Equations*, 3rd ed., Springer, 2014: Theorem 6.2 (the fundamental
  solution), Definition 6.14 and the remark after it (the potentials are harmonic off the
  boundary).
* S. A. Sauter and C. Schwab, *Boundary Element Methods*, Springer, 2011, (3.4)–(3.5).
-/

public section

noncomputable section

namespace TauCeti

open InnerProductSpace MeasureTheory Module Real Set
open scoped RealInnerProductSpace

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-! ### The fundamental solution -/

variable (F) in
/-- **The fundamental solution of the Laplace equation** in the plane and in space:
`Φ(z) = -(2π)⁻¹ log ‖z‖` if `F` has dimension two and `Φ(z) = (4π ‖z‖)⁻¹` otherwise, so that
`-Δ Φ = δ₀` in dimensions two and three. In other dimensions the second formula is not a
fundamental solution, and results about `Φ` assume dimension two or three. The value at the
origin is the junk value `0`. -/
def laplaceKernel (z : F) : ℝ :=
  if finrank ℝ F = 2 then -(2 * π)⁻¹ * Real.log ‖z‖ else (4 * π * ‖z‖)⁻¹

theorem laplaceKernel_def (z : F) :
    laplaceKernel F z =
      if finrank ℝ F = 2 then -(2 * π)⁻¹ * Real.log ‖z‖ else (4 * π * ‖z‖)⁻¹ := by
  rw [laplaceKernel]

/-- In the plane the fundamental solution is `-(2π)⁻¹ log ‖z‖`. -/
theorem laplaceKernel_of_finrank_eq_two (hF : finrank ℝ F = 2) (z : F) :
    laplaceKernel F z = -(2 * π)⁻¹ * Real.log ‖z‖ := by
  simp [laplaceKernel, hF]

/-- Outside the plane (in particular in space) the fundamental solution is `(4π ‖z‖)⁻¹`. -/
theorem laplaceKernel_of_finrank_ne_two (hF : finrank ℝ F ≠ 2) (z : F) :
    laplaceKernel F z = (4 * π * ‖z‖)⁻¹ := by
  simp [laplaceKernel, hF]

/-- The fundamental solution takes the junk value `0` at its pole. -/
@[simp]
theorem laplaceKernel_zero : laplaceKernel F 0 = 0 := by
  simp [laplaceKernel]

/-- The fundamental solution is radial. -/
theorem laplaceKernel_eq_of_norm_eq {z w : F} (h : ‖z‖ = ‖w‖) :
    laplaceKernel F z = laplaceKernel F w := by
  simp only [laplaceKernel, h]

@[simp]
theorem laplaceKernel_neg (z : F) : laplaceKernel F (-z) = laplaceKernel F z :=
  laplaceKernel_eq_of_norm_eq (norm_neg z)

/-- The fundamental solution is symmetric under exchanging a point and its pole. -/
theorem laplaceKernel_sub_comm (x y : F) : laplaceKernel F (x - y) = laplaceKernel F (y - x) := by
  rw [← neg_sub, laplaceKernel_neg]

/-- **In the plane the fundamental solution is Tau Ceti's planar Newtonian kernel**, after any
linear isometry onto `ℂ`. -/
theorem laplaceKernel_eq_planarNewtonianKernel (e : F ≃ₗᵢ[ℝ] ℂ) (z : F) :
    laplaceKernel F z = planarNewtonianKernel (e z) := by
  rw [laplaceKernel_of_finrank_eq_two
      (e.toLinearEquiv.finrank_eq.trans Complex.finrank_real_complex),
    planarNewtonianKernel_def, e.norm_map]

/-- **In space the fundamental solution is Tau Ceti's Newtonian kernel**, after any linear
isometry onto `ℝ³`. -/
theorem laplaceKernel_eq_newtonianKernel_three (e : F ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)) (z : F) :
    laplaceKernel F z = newtonianKernel 3 (e z) := by
  have hF : finrank ℝ F = 3 := e.toLinearEquiv.finrank_eq.trans finrank_euclideanSpace_fin
  rw [laplaceKernel_of_finrank_ne_two (by omega), newtonianKernel_three, e.norm_map]

section FiniteDimensional

variable [FiniteDimensional ℝ F]

/-- **The fundamental solution is harmonic off the origin** in the plane and in space (Kress,
Theorem 6.2). -/
theorem harmonicAt_laplaceKernel (hF : finrank ℝ F = 2 ∨ finrank ℝ F = 3) {z : F} (hz : z ≠ 0) :
    HarmonicAt (laplaceKernel F) z := by
  rcases hF with hF | hF
  · have h := (harmonicAt_log_norm_sub_of_finrank_eq_two hF (a := 0) hz).const_smul
      (c := -(2 * π)⁻¹)
    simp only [sub_zero] at h
    convert h using 1
    ext w
    simp [laplaceKernel_of_finrank_eq_two hF]
  · have h := (harmonicAt_norm_rpow_two_sub_finrank hz).const_smul (c := (4 * π)⁻¹)
    convert h using 1
    ext w
    rw [laplaceKernel_of_finrank_ne_two (by omega), hF, Pi.smul_apply, smul_eq_mul,
      show (2 : ℝ) - ((3 : ℕ) : ℝ) = -1 by norm_num, Real.rpow_neg_one, mul_inv]

/-- **The fundamental solution is harmonic on the punctured space** in the plane and in space. -/
theorem harmonicOnNhd_laplaceKernel (hF : finrank ℝ F = 2 ∨ finrank ℝ F = 3) :
    HarmonicOnNhd (laplaceKernel F) {0}ᶜ :=
  fun _ hz ↦ harmonicAt_laplaceKernel hF hz

/-- The fundamental solution with pole at `y` is harmonic off `y`. -/
theorem harmonicOnNhd_laplaceKernel_sub (hF : finrank ℝ F = 2 ∨ finrank ℝ F = 3) (y : F) :
    HarmonicOnNhd (fun x ↦ laplaceKernel F (x - y)) {y}ᶜ :=
  fun _ hx ↦ harmonicAt_comp_sub_right_iff.2 (harmonicAt_laplaceKernel hF (sub_ne_zero.2 hx))

end FiniteDimensional

/-! ### The double-layer kernel -/

variable (F) in
/-- The constant `ω` of the double-layer kernel: the area `2π` of the unit circle if `F` has
dimension two, and the area `4π` of the unit sphere of `ℝ³` otherwise. It is the constant for
which the gradient of `TauCeti.laplaceKernel` is `-z / (ω ‖z‖^m)`
(`TauCeti.hasFDerivAt_laplaceKernel`). -/
def laplaceFluxConst : ℝ :=
  if finrank ℝ F = 2 then 2 * π else 4 * π

theorem laplaceFluxConst_def :
    laplaceFluxConst F = if finrank ℝ F = 2 then 2 * π else 4 * π := by
  rw [laplaceFluxConst]

theorem laplaceFluxConst_of_finrank_eq_two (hF : finrank ℝ F = 2) :
    laplaceFluxConst F = 2 * π := by
  simp [laplaceFluxConst, hF]

theorem laplaceFluxConst_of_finrank_ne_two (hF : finrank ℝ F ≠ 2) :
    laplaceFluxConst F = 4 * π := by
  simp [laplaceFluxConst, hF]

theorem laplaceFluxConst_pos : 0 < laplaceFluxConst F := by
  unfold laplaceFluxConst
  split_ifs <;> positivity

/-- **The derivative of the fundamental solution** in the plane and in space:
`DΦ(z) = -(ω ‖z‖^m)⁻¹ ⟪z, ·⟫` off the origin. -/
theorem hasFDerivAt_laplaceKernel (hF : finrank ℝ F = 2 ∨ finrank ℝ F = 3) {z : F} (hz : z ≠ 0) :
    HasFDerivAt (laplaceKernel F)
      (-(laplaceFluxConst F * ‖z‖ ^ finrank ℝ F)⁻¹ • innerSL ℝ z) z := by
  have hz' : 0 < ‖z‖ := norm_pos_iff.2 hz
  rcases hF with hF | hF
  · have h := (hasFDerivAt_log_norm_of_ne hz).const_mul (-(2 * π)⁻¹)
    convert h using 1
    · ext w
      rw [laplaceKernel_of_finrank_eq_two hF]
    · rw [laplaceFluxConst_of_finrank_eq_two hF, hF, smul_smul]
      congr 1
      rw [mul_inv]
      ring
  · have h := (hasFDerivAt_norm_rpow_of_ne (-1) hz).const_mul (4 * π)⁻¹
    convert h using 1
    · ext w
      rw [laplaceKernel_of_finrank_ne_two (by omega), Real.rpow_neg_one, mul_inv]
    · rw [laplaceFluxConst_of_finrank_ne_two (by omega), hF, smul_smul]
      congr 1
      rw [show (-1 : ℝ) - 2 = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg hz'.le,
        Real.rpow_natCast, mul_inv]
      ring

/-- **The double-layer kernel** `∂Φ(x - y)/∂ν(y) = ⟪ν y, x - y⟫ / (ω ‖x - y‖^m)`: the derivative
of the fundamental solution `Φ(x - ·)` at the source point `y` in the direction `ν y`
(`TauCeti.doubleLayerKernel_eq_fderiv`). For `ν` the outer normal of a surface it is the kernel
of the double-layer potential; exchanging `x` and `y` gives the kernel of its adjoint, with the
normal taken at the target point. It vanishes at coincident points. -/
def doubleLayerKernel (ν : F → F) (x y : F) : ℝ :=
  ⟪ν y, x - y⟫ / (laplaceFluxConst F * ‖x - y‖ ^ finrank ℝ F)

theorem doubleLayerKernel_def (ν : F → F) (x y : F) :
    doubleLayerKernel ν x y = ⟪ν y, x - y⟫ / (laplaceFluxConst F * ‖x - y‖ ^ finrank ℝ F) := by
  rw [doubleLayerKernel]

/-- The double-layer kernel takes the junk value `0` at coincident points. -/
@[simp]
theorem doubleLayerKernel_self (ν : F → F) (x : F) : doubleLayerKernel ν x x = 0 := by
  simp [doubleLayerKernel]

/-- **The double-layer kernel is the normal derivative of the fundamental solution at the source
point**: `∂Φ(x - y)/∂ν(y)` is the derivative of `Φ(x - ·)` at `y` in the direction `ν y`. -/
theorem doubleLayerKernel_eq_fderiv (hF : finrank ℝ F = 2 ∨ finrank ℝ F = 3) (ν : F → F)
    {x y : F} (hxy : x ≠ y) :
    doubleLayerKernel ν x y = fderiv ℝ (fun y' ↦ laplaceKernel F (x - y')) y (ν y) := by
  have h : HasFDerivAt (fun y' ↦ laplaceKernel F (x - y')) _ y :=
    (hasFDerivAt_laplaceKernel hF (sub_ne_zero.2 hxy)).comp y ((hasFDerivAt_id y).const_sub x)
  rw [h.fderiv, doubleLayerKernel]
  simp only [ContinuousLinearMap.comp_apply, neg_apply,
    ContinuousLinearMap.id_apply, smul_apply, innerSL_apply_apply,
    inner_neg_right, smul_eq_mul, real_inner_comm (ν y)]
  ring

/-- The double-layer kernel as a dipole: `(ω)⁻¹ ⟪ν y, x - y⟫ ‖x - y‖^(-m)`. -/
private theorem doubleLayerKernel_eq_inner_mul_rpow (ν : F → F) (x y : F) :
    doubleLayerKernel ν x y =
      (laplaceFluxConst F)⁻¹ * (⟪ν y, x - y⟫ * ‖x - y‖ ^ (-(finrank ℝ F : ℝ))) := by
  rw [doubleLayerKernel, Real.rpow_neg (norm_nonneg _), Real.rpow_natCast, div_eq_mul_inv,
    mul_inv]
  ring

/-- The double-layer kernel `(x, y) ↦ ∂Φ(x - y)/∂ν(y)` for a constant direction `n`, as a
function of `x - y`. -/
private theorem doubleLayerKernel_const_eq (n x y : F) :
    doubleLayerKernel (fun _ ↦ n) x y = doubleLayerKernel (fun _ ↦ n) (x - y) 0 := by
  simp only [doubleLayerKernel, sub_zero]

section FiniteDimensional

variable [FiniteDimensional ℝ F]

/-- For a fixed direction `n`, the dipole `z ↦ ⟪n, z⟫ / (ω ‖z‖^m)` is harmonic off the origin. -/
private theorem harmonicAt_doubleLayerKernel_const (n : F) {z : F} (hz : z ≠ 0) :
    HarmonicAt (fun z ↦ doubleLayerKernel (fun _ ↦ n) z 0) z := by
  have h := (harmonicAt_inner_mul_norm_rpow_neg_finrank n hz).const_smul
    (c := (laplaceFluxConst F)⁻¹)
  convert h using 1
  ext w
  rw [doubleLayerKernel_eq_inner_mul_rpow, sub_zero, Pi.smul_apply, smul_eq_mul]

/-- **The double-layer kernel is harmonic in the target point** off the source point, in every
dimension. -/
theorem harmonicOnNhd_doubleLayerKernel (ν : F → F) (y : F) :
    HarmonicOnNhd (fun x ↦ doubleLayerKernel ν x y) {y}ᶜ := by
  intro x hx
  have h := harmonicAt_comp_sub_right_iff.2
    (harmonicAt_doubleLayerKernel_const (ν y) (sub_ne_zero.2 hx))
  convert h using 1
  ext w
  simp only [doubleLayerKernel, sub_zero]

end FiniteDimensional

/-! ### The layer potentials -/

/-- **The single-layer potential** `S φ x = ∫ Φ(x - y) φ y dσ(y)` of a density `φ` against a
measure `σ`, typically the surface measure of a boundary (Kress, Definition 6.14). -/
def singleLayerPotential [MeasurableSpace F] (σ : Measure F) (φ : F → ℝ) (x : F) : ℝ :=
  ∫ y, laplaceKernel F (x - y) * φ y ∂σ

theorem singleLayerPotential_def [MeasurableSpace F] (σ : Measure F) (φ : F → ℝ) (x : F) :
    singleLayerPotential σ φ x = ∫ y, laplaceKernel F (x - y) * φ y ∂σ := by
  rw [singleLayerPotential]

/-- **The double-layer potential** `D φ x = ∫ ∂Φ(x - y)/∂ν(y) φ y dσ(y)` of a density `φ`
against a measure `σ`, for a vector field `ν`, typically the outer normal of a boundary carrying
the surface measure `σ` (Kress, Definition 6.14). At a point of the boundary it is the boundary
double-layer operator. -/
def doubleLayerPotential [MeasurableSpace F] (σ : Measure F) (ν : F → F) (φ : F → ℝ) (x : F) :
    ℝ :=
  ∫ y, doubleLayerKernel ν x y * φ y ∂σ

theorem doubleLayerPotential_def [MeasurableSpace F] (σ : Measure F) (ν : F → F) (φ : F → ℝ)
    (x : F) : doubleLayerPotential σ ν φ x = ∫ y, doubleLayerKernel ν x y * φ y ∂σ := by
  rw [doubleLayerPotential]

/-- An integral against a measure carried by a measurable set `K` is an integral over the
subtype `K`. -/
private theorem integral_eq_integral_subtype {X : Type*} [MeasurableSpace X] {σ : Measure X}
    {K : Set X} (hK : MeasurableSet K) (hσ : σ Kᶜ = 0) (f : X → ℝ) :
    ∫ y, f y ∂σ = ∫ y : K, f y ∂σ.comap Subtype.val := by
  rw [integral_subtype_comap hK, Measure.restrict_eq_self_of_ae_mem (ae_iff.2 hσ)]

section Harmonic

variable [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] {σ : Measure F} {K : Set F}

omit [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F]
  [BorelSpace F] in
private theorem mem_ne_of_notMem {x : F} (hx : x ∈ Kᶜ) (y : K) :
    (x, (y : F)) ∈ {p : F × F | p.1 ≠ p.2} :=
  show x ≠ (y : F) from fun h ↦ hx (h ▸ y.property)

/-- **The single-layer potential is harmonic off the boundary** in the plane and in space: for a
measure `σ` carried by a compact set `K` and an integrable density `φ`, the potential `S φ` is
harmonic on the complement of `K` (Kress, the remark after Definition 6.14). -/
theorem harmonicOnNhd_singleLayerPotential (hF : finrank ℝ F = 2 ∨ finrank ℝ F = 3)
    (hK : IsCompact K) (hσ : σ Kᶜ = 0) {φ : F → ℝ} (hφ : Integrable φ σ) :
    HarmonicOnNhd (singleLayerPotential σ φ) Kᶜ := by
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  have hS : singleLayerPotential σ φ =
      fun x ↦ ∫ y : K, φ y • laplaceKernel F (x - y) ∂σ.comap Subtype.val := by
    ext x
    simp_rw [singleLayerPotential, integral_eq_integral_subtype hK.measurableSet hσ, smul_eq_mul,
      mul_comm (φ _)]
  rw [hS]
  refine harmonicOnNhd_integral_smul_of_contDiffOn
    (F := fun p : F × F ↦ laplaceKernel F (p.1 - p.2))
    ((integrableOn_iff_comap_subtypeVal hK.measurableSet).1 hφ.integrableOn)
    continuous_subtypeVal (isOpen_ne_fun continuous_fst continuous_snd) (fun p hp ↦ ?_)
    hK.isClosed.isOpen_compl (fun x hx y ↦ mem_ne_of_notMem hx y)
    (fun y ↦ (harmonicOnNhd_laplaceKernel_sub hF y).mono fun x hx ↦ (mem_ne_of_notMem hx y : _))
  exact ((harmonicAt_laplaceKernel hF (sub_ne_zero.2 hp)).1.comp p
    (contDiff_fst.sub contDiff_snd).contDiffAt).contDiffWithinAt

omit [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] in
/-- The double-layer kernel against a density, expanded in an orthonormal basis `b`:
`∂Φ(x - y)/∂ν(y) φ y = ∑ᵢ ⟪b i, φ y • ν y⟫ ∂Φ(x - y)/∂bᵢ`. -/
private theorem doubleLayerKernel_mul_eq_sum {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ F) (ν : F → F) (φ : F → ℝ) (x y : F) :
    doubleLayerKernel ν x y * φ y =
      ∑ i, ⟪b i, φ y • ν y⟫ • doubleLayerKernel (fun _ ↦ b i) x y := by
  simp only [doubleLayerKernel, smul_eq_mul, inner_smul_right]
  rw [← b.sum_inner_mul_inner (ν y) (x - y), Finset.sum_div, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [real_inner_comm (ν y) (b i)]
  ring

/-- **The double-layer potential is harmonic off the boundary**: for a measure `σ` carried by a
compact set `K`, a density `φ` and a vector field `ν` with `φ • ν` integrable, the potential
`D φ` is harmonic on the complement of `K` (Kress, the remark after Definition 6.14). This holds
in every dimension. -/
theorem harmonicOnNhd_doubleLayerPotential (hK : IsCompact K) (hσ : σ Kᶜ = 0) {φ : F → ℝ}
    {ν : F → F} (hφν : Integrable (fun y ↦ φ y • ν y) σ) :
    HarmonicOnNhd (doubleLayerPotential σ ν φ) Kᶜ := by
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  let b := stdOrthonormalBasis ℝ F
  -- The kernel for a constant direction `b i`, as a function on `F × F`; it is `C²` off the
  -- diagonal.
  set G : Fin (finrank ℝ F) → F × F → ℝ := fun i p ↦ doubleLayerKernel (fun _ ↦ b i) p.1 p.2
  have hG : ∀ i, ContDiffOn ℝ 2 (G i) {p : F × F | p.1 ≠ p.2} := fun i p hp ↦ by
    have h := ((harmonicAt_doubleLayerKernel_const (b i) (sub_ne_zero.2 hp)).1.comp p
      (contDiff_fst.sub contDiff_snd).contDiffAt).contDiffWithinAt (s := {p : F × F | p.1 ≠ p.2})
    simpa only [G, Function.comp_def, ← doubleLayerKernel_const_eq] using h
  -- The weights `⟪b i, φ y • ν y⟫` are integrable.
  have hg : ∀ i, Integrable (fun y : K ↦ ⟪b i, φ y • ν y⟫) (σ.comap Subtype.val) := fun i ↦
    (integrableOn_iff_comap_subtypeVal hK.measurableSet).1
      ((innerSL ℝ (b i)).integrable_comp hφν).integrableOn
  -- Off `K` the potential is a finite sum of integrals of harmonic kernels.
  have hD : EqOn (doubleLayerPotential σ ν φ)
      (fun x ↦ ∑ i, ∫ y : K, ⟪b i, φ y • ν y⟫ • G i (x, y) ∂σ.comap Subtype.val) Kᶜ := by
    intro x hx
    simp only [doubleLayerPotential, integral_eq_integral_subtype hK.measurableSet hσ,
      doubleLayerKernel_mul_eq_sum b]
    exact integral_finsetSum _ fun i _ ↦ integrable_smul_of_continuousOn (hg i)
      continuous_subtypeVal (hG i).continuousOn fun y ↦ mem_ne_of_notMem hx y
  have hsum : HarmonicOnNhd
      (fun x ↦ ∑ i, ∫ y : K, ⟪b i, φ y • ν y⟫ • G i (x, y) ∂σ.comap Subtype.val) Kᶜ := by
    refine HarmonicOnNhd.sum fun i _ ↦ harmonicOnNhd_integral_smul_of_contDiffOn (hg i)
      continuous_subtypeVal (isOpen_ne_fun continuous_fst continuous_snd) (hG i)
      hK.isClosed.isOpen_compl (fun x hx y ↦ mem_ne_of_notMem hx y) fun y ↦ ?_
    exact (harmonicOnNhd_doubleLayerKernel (fun _ ↦ b i) y).mono fun x hx ↦
      (mem_ne_of_notMem hx y : _)
  intro x hx
  exact (harmonicAt_congr_nhds (hD.eventuallyEq_of_mem
    (hK.isClosed.isOpen_compl.mem_nhds hx))).2 (hsum x hx)

end Harmonic

end TauCeti
