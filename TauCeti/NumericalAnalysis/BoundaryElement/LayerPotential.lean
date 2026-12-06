/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Laplacian.ParametricIntegral
public import TauCeti.Analysis.PDE.FundamentalSolution.InnerProductSpace.Basic
public import TauCeti.MeasureTheory.Integral.ComapSubtype

/-!
# The layer potentials of the Laplace equation

Let `Φ = TauCeti.laplaceFundamentalSolution F` be the fundamental solution of the negative
Laplacian on a real inner product space `F` of dimension `m = 2` (the plane) or `m = 3` (space),
and `G = TauCeti.divergenceKernel volume` the field `z / (ω ‖z‖^m)`, `ω` the area of the unit
sphere, so that `∇Φ = -G`. This file defines the double-layer kernel

`∂Φ(x - y)/∂ν(y) = ⟪ν y, G (x - y)⟫ = ⟪ν y, x - y⟫ / (ω ‖x - y‖^m)`,

the derivative of `Φ(x - y)` at the source point `y` in the direction of a vector field `ν` (the
normal of a surface), and the single- and double-layer potentials of a density `φ` against a
measure `σ` (the surface measure of a boundary):

`S φ x = ∫ Φ(x - y) φ y dσ(y)`, `D φ x = ∫ ∂Φ(x - y)/∂ν(y) φ y dσ(y)`.

The kernels vanish at coincident points (`log 0 = 0` and `0⁻¹ = 0`). The main results are that
both potentials are harmonic off every compact set carrying `σ`. These are the starting point of
the jump relations and of the boundary integral equations of potential theory, where `σ` is the
surface measure of a bounded boundary.

## Main declarations

* `TauCeti.doubleLayerKernel`: the double-layer kernel;
  `TauCeti.doubleLayerKernel_eq_inner_div`: its explicit form, and
  `TauCeti.doubleLayerKernel_eq_fderiv`: it is the derivative of `Φ(x - ·)` at the source point.
* `TauCeti.singleLayerPotential`, `TauCeti.doubleLayerPotential`: the layer potentials.
* `TauCeti.harmonicOnNhd_singleLayerPotential`, `TauCeti.harmonicOnNhd_doubleLayerPotential`:
  the potentials are harmonic off a compact set carrying the measure.

## References

* R. Kress, *Linear Integral Equations*, 3rd ed., Springer, 2014: Definition 6.14 and the remark
  after it (the potentials are harmonic off the boundary).
* S. A. Sauter and C. Schwab, *Boundary Element Methods*, Springer, 2011, (3.4)–(3.5).
-/

public section

noncomputable section

namespace TauCeti

open InnerProductSpace MeasureTheory Metric Module Real Set
open scoped RealInnerProductSpace

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-! ### The double-layer kernel -/

section DoubleLayerKernel

variable [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]

/-- **The double-layer kernel** `∂Φ(x - y)/∂ν(y) = ⟪ν y, G (x - y)⟫`, with
`G = TauCeti.divergenceKernel volume`; explicitly `⟪ν y, x - y⟫ / (ω ‖x - y‖^m)`
(`TauCeti.doubleLayerKernel_eq_inner_div`). It is the derivative of the fundamental solution
`Φ(x - ·)` at the source point `y` in the direction `ν y` (`TauCeti.doubleLayerKernel_eq_fderiv`).
For `ν` the outer normal of a surface it is the kernel of the double-layer potential; exchanging
`x` and `y` gives the kernel of its adjoint, with the normal taken at the target point. It
vanishes at coincident points. -/
def doubleLayerKernel (ν : F → F) (x y : F) : ℝ :=
  ⟪ν y, divergenceKernel volume (x - y)⟫

theorem doubleLayerKernel_def (ν : F → F) (x y : F) :
    doubleLayerKernel ν x y = ⟪ν y, divergenceKernel volume (x - y)⟫ := by
  rw [doubleLayerKernel]

/-- **The explicit double-layer kernel** `⟪ν y, x - y⟫ / (ω ‖x - y‖^m)`, where `ω` is the area of
the unit sphere: `2π` in the plane and `4π` in space (`TauCeti.roundSphereVolume_one`,
`TauCeti.roundSphereVolume_two`). -/
theorem doubleLayerKernel_eq_inner_div [Nontrivial F] (ν : F → F) (x y : F) :
    doubleLayerKernel ν x y =
      ⟪ν y, x - y⟫ / (roundSphereVolume (finrank ℝ F - 1) * ‖x - y‖ ^ finrank ℝ F) := by
  rw [doubleLayerKernel, divergenceKernel_apply,
    finrank_mul_volume_real_ball_eq_roundSphereVolume, inner_smul_right, inner_smul_right,
    Real.rpow_neg (norm_nonneg _), Real.rpow_natCast, div_eq_mul_inv, mul_inv]
  ring

/-- The double-layer kernel takes the junk value `0` at coincident points. -/
@[simp]
theorem doubleLayerKernel_self (ν : F → F) (x : F) : doubleLayerKernel ν x x = 0 := by
  simp [doubleLayerKernel]

/-- **The double-layer kernel is the normal derivative of the fundamental solution at the source
point**: `∂Φ(x - y)/∂ν(y)` is the derivative of `Φ(x - ·)` at `y` in the direction `ν y`. -/
theorem doubleLayerKernel_eq_fderiv (hF : finrank ℝ F = 2 ∨ finrank ℝ F = 3) (ν : F → F)
    {x y : F} (hxy : x ≠ y) :
    doubleLayerKernel ν x y =
      fderiv ℝ (fun y' ↦ laplaceFundamentalSolution F (x - y')) y (ν y) := by
  have h : HasFDerivAt (fun y' ↦ laplaceFundamentalSolution F (x - y')) _ y :=
    (hasFDerivAt_laplaceFundamentalSolution hF (sub_ne_zero.2 hxy)).comp y
      ((hasFDerivAt_id y).const_sub x)
  rw [h.fderiv, doubleLayerKernel]
  simp [real_inner_comm (ν y)]

/-- The double-layer kernel `(x, y) ↦ ∂Φ(x - y)/∂ν(y)` for a constant direction `n`, as a
function of `x - y`. -/
private theorem doubleLayerKernel_const_eq (n x y : F) :
    doubleLayerKernel (fun _ ↦ n) x y = doubleLayerKernel (fun _ ↦ n) (x - y) 0 := by
  simp only [doubleLayerKernel, sub_zero]

/-- For a fixed direction `n`, the dipole `z ↦ ⟪n, z⟫ / (ω ‖z‖^m)` is harmonic off the origin. -/
private theorem harmonicAt_doubleLayerKernel_const (n : F) {z : F} (hz : z ≠ 0) :
    HarmonicAt (fun z ↦ doubleLayerKernel (fun _ ↦ n) z 0) z := by
  have h := (harmonicAt_inner_mul_norm_rpow_neg_finrank n hz).const_smul
    (c := ((finrank ℝ F : ℝ) * volume.real (ball (0 : F) 1))⁻¹)
  convert h using 1
  ext w
  rw [Pi.smul_apply, smul_eq_mul, doubleLayerKernel, sub_zero, divergenceKernel_apply,
    inner_smul_right, inner_smul_right]
  ring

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

/-- **The double-layer potential** `D φ x = ∫ ∂Φ(x - y)/∂ν(y) φ y dσ(y)` of a density `φ`
against a measure `σ`, for a vector field `ν`, typically the outer normal of a boundary carrying
the surface measure `σ` (Kress, Definition 6.14). At a point of the boundary it is the boundary
double-layer operator. -/
def doubleLayerPotential (σ : Measure F) (ν : F → F) (φ : F → ℝ) (x : F) : ℝ :=
  ∫ y, doubleLayerKernel ν x y * φ y ∂σ

theorem doubleLayerPotential_def (σ : Measure F) (ν : F → F) (φ : F → ℝ) (x : F) :
    doubleLayerPotential σ ν φ x = ∫ y, doubleLayerKernel ν x y * φ y ∂σ := by
  rw [doubleLayerPotential]

end DoubleLayerKernel

/-! ### The single-layer potential -/

/-- **The single-layer potential** `S φ x = ∫ Φ(x - y) φ y dσ(y)` of a density `φ` against a
measure `σ`, typically the surface measure of a boundary (Kress, Definition 6.14). -/
def singleLayerPotential [MeasurableSpace F] (σ : Measure F) (φ : F → ℝ) (x : F) : ℝ :=
  ∫ y, laplaceFundamentalSolution F (x - y) * φ y ∂σ

theorem singleLayerPotential_def [MeasurableSpace F] (σ : Measure F) (φ : F → ℝ) (x : F) :
    singleLayerPotential σ φ x = ∫ y, laplaceFundamentalSolution F (x - y) * φ y ∂σ := by
  rw [singleLayerPotential]

/-! ### Harmonicity off the boundary -/

section Harmonic

variable [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] {σ : Measure F} {K : Set F}

/-- **The single-layer potential is harmonic off the boundary** in the plane and in space: for a
measure `σ` carried by a compact set `K` and an integrable density `φ`, the potential `S φ` is
harmonic on the complement of `K` (Kress, the remark after Definition 6.14). -/
theorem harmonicOnNhd_singleLayerPotential (hF : finrank ℝ F = 2 ∨ finrank ℝ F = 3)
    (hK : IsCompact K) (hσ : σ Kᶜ = 0) {φ : F → ℝ} (hφ : Integrable φ σ) :
    HarmonicOnNhd (singleLayerPotential σ φ) Kᶜ := by
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  -- A point off `K` differs from every point of `K`.
  have hne : ∀ x ∈ Kᶜ, ∀ y : K, x ≠ y := fun x hx y ↦
    (ne_of_mem_of_not_mem y.property (notMem_of_mem_compl hx)).symm
  have hS : singleLayerPotential σ φ =
      fun x ↦ ∫ y : K, φ y • laplaceFundamentalSolution F (x - y) ∂σ.comap Subtype.val := by
    ext x
    rw [singleLayerPotential, integral_eq_subtype_comap_of_ae_eq_zero hK.measurableSet
      (by rw [Measure.restrict_eq_zero.2 hσ, ae_zero]; exact Filter.eventually_bot)]
    simp_rw [smul_eq_mul, mul_comm (φ _)]
  rw [hS]
  refine harmonicOnNhd_integral_smul_of_contDiffOn
    (F := fun p : F × F ↦ laplaceFundamentalSolution F (p.1 - p.2))
    ((integrableOn_iff_comap_subtypeVal hK.measurableSet).1 hφ.integrableOn)
    continuous_subtypeVal (isOpen_ne_fun continuous_fst continuous_snd) (fun p hp ↦ ?_)
    hK.isClosed.isOpen_compl (fun x hx y ↦ mem_ofPred.2 (hne x hx y))
    (fun y ↦ (harmonicOnNhd_laplaceFundamentalSolution_sub hF y).mono fun x hx ↦
      mem_compl_singleton_iff.2 (hne x hx y))
  exact ((harmonicAt_laplaceFundamentalSolution hF (sub_ne_zero.2 hp)).1.comp p
    (contDiff_fst.sub contDiff_snd).contDiffAt).contDiffWithinAt

/-- The double-layer kernel against a density, expanded in an orthonormal basis `b`:
`∂Φ(x - y)/∂ν(y) φ y = ∑ᵢ ⟪b i, φ y • ν y⟫ ∂Φ(x - y)/∂bᵢ`. -/
private theorem doubleLayerKernel_mul_eq_sum {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ F)
    (ν : F → F) (φ : F → ℝ) (x y : F) :
    doubleLayerKernel ν x y * φ y =
      ∑ i, ⟪b i, φ y • ν y⟫ • doubleLayerKernel (fun _ ↦ b i) x y := by
  simp only [doubleLayerKernel, smul_eq_mul, inner_smul_right]
  rw [← b.sum_inner_mul_inner (ν y) (divergenceKernel volume (x - y)), Finset.sum_mul]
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
  -- A point off `K` differs from every point of `K`.
  have hne : ∀ x ∈ Kᶜ, ∀ y : K, x ≠ y := fun x hx y ↦
    (ne_of_mem_of_not_mem y.property (notMem_of_mem_compl hx)).symm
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
    rw [doubleLayerPotential, integral_eq_subtype_comap_of_ae_eq_zero hK.measurableSet
      (by rw [Measure.restrict_eq_zero.2 hσ, ae_zero]; exact Filter.eventually_bot)]
    simp only [doubleLayerKernel_mul_eq_sum b]
    exact integral_finsetSum _ fun i _ ↦ integrable_smul_of_continuousOn (hg i)
      continuous_subtypeVal (hG i).continuousOn fun y ↦ mem_ofPred.2 (hne x hx y)
  have hsum : HarmonicOnNhd
      (fun x ↦ ∑ i, ∫ y : K, ⟪b i, φ y • ν y⟫ • G i (x, y) ∂σ.comap Subtype.val) Kᶜ := by
    refine HarmonicOnNhd.sum fun i _ ↦ harmonicOnNhd_integral_smul_of_contDiffOn (hg i)
      continuous_subtypeVal (isOpen_ne_fun continuous_fst continuous_snd) (hG i)
      hK.isClosed.isOpen_compl (fun x hx y ↦ mem_ofPred.2 (hne x hx y)) fun y ↦ ?_
    exact (harmonicOnNhd_doubleLayerKernel (fun _ ↦ b i) y).mono fun x hx ↦
      mem_compl_singleton_iff.2 (hne x hx y)
  intro x hx
  exact (harmonicAt_congr_nhds (hD.eventuallyEq_of_mem
    (hK.isClosed.isOpen_compl.mem_nhds hx))).2 (hsum x hx)

end Harmonic

end TauCeti
