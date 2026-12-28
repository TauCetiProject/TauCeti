/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.LatticeGraph.Green
public import TauCeti.Probability.LatticeFieldTheory.Gaussian
import TauCeti.Data.Pi.Interval

/-!
# The free lattice field on `ℤ^d`

Let `d ≥ 1` and let `m ≥ 0` be the mass term, written `m = μ²` in the physics literature. The
**free lattice field** on a finite set `S ⊆ ℤ^d` is the lattice field with the nearest-neighbour
coupling of strength `1` (`TauCeti.LatticeFieldTheory.nearestNeighborCoupling`) and the Gaussian
single-site measure `γ_b`, `b = -(d + m / 2)`. The matrix `2 |b| I - J⁰` of this field is
`m - Δ_S`, where `-Δ_S = 2d - A_S` is the Dirichlet Laplacian of `S`: free boundary conditions of
the lattice field are Dirichlet boundary conditions of the Laplacian. This matrix is positive
definite, also in the massless case `m = 0`, so the field is stable for every finite `S`. It is the
centred Gaussian field whose covariance is the Dirichlet Green function `G_S = (m - Δ_S)⁻¹`.

The two-point function is non-decreasing in `S`. As `S` increases to `ℤ^d` it converges, for
`m > 0` in every dimension and for `m = 0` when `d ≥ 3`, to

`G_m (x - y) = (2π)^{-d} ∫_{[-π,π]^d} e^{i p·(x - y)} / (E p + m) dp`, `E p = 2 ∑ⱼ (1 - cos pⱼ)`.

To compare different sets `S`, configurations on `S` are extended by zero to `ℤ^d`.

## Main declarations

In the namespace `TauCeti.LatticeFieldTheory`:

* `nearestNeighborCoupling`: the nearest-neighbour coupling of strength `1`.
* `partitionFunction_nearestNeighborCoupling_ne_top`: stability on every finite set.
* `partitionFunction_smul_nearestNeighborCoupling_ne_top`: stability on every finite set for the
  coupling of strength `J ≥ 0` and the Gaussian single-site measure `γ_b`, `b ≤ -(d J)`.
* `gibbsMeasure_nearestNeighborCoupling`: the field is Gaussian with covariance `(m - Δ_S)⁻¹`.
* `integral_extend_mul_extend_gibbsMeasure_nearestNeighborCoupling`: its two-point function is the
  Dirichlet Green function.
* `monotone_integral_extend_mul_extend_gibbsMeasure_nearestNeighborCoupling`: the two-point function
  is non-decreasing in the volume.
* `tendsto_integral_extend_mul_extend_gibbsMeasure_nearestNeighborCoupling`: it converges to the
  lattice Green function as the finite set `S` increases to `ℤ^d`; the version with the suffix
  `_box` is along the boxes `[-R, R]^d`.

## References

* A. D. Sokal, *An alternate constructive approach to the φ⁴₃ quantum field theory, and a possible
  destructive approach to φ⁴₄*, Ann. Inst. H. Poincaré A 37 (1982), Section 2.2 (free boundary
  conditions of the field as Dirichlet conditions of the Laplacian).
* J. Fröhlich, *On the triviality of λφ⁴_d theories and the approach to the critical point in
  d ≥ 4 dimensions*, Nucl. Phys. B 200 (1982), the free lattice field.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Finset Matrix
open scoped ENNReal

namespace TauCeti.LatticeFieldTheory

variable {d : ℕ}

/-- The **nearest-neighbour coupling** of strength `1` on `ℤ^d`: the coupling is `1` on the edges of
the nearest-neighbour graph and `0` on the other pairs. -/
def nearestNeighborCoupling (d : ℕ) : Sym2 (Fin d → ℤ) → ℝ := (latticeGraph d).edgeSet.indicator 1

@[simp]
theorem nearestNeighborCoupling_mk (x y : Fin d → ℤ) :
    nearestNeighborCoupling d s(x, y) = if (latticeGraph d).Adj x y then 1 else 0 := by
  simp only [nearestNeighborCoupling, Set.indicator_apply, SimpleGraph.mem_edgeSet, Pi.one_apply]

/-- The nearest-neighbour coupling is ferromagnetic. -/
theorem nearestNeighborCoupling_nonneg (e : Sym2 (Fin d → ℤ)) : 0 ≤ nearestNeighborCoupling d e :=
  Set.indicator_nonneg (fun _ _ ↦ zero_le_one) e

variable {m : ℝ}

private theorem two_mul_abs_neg_add (hm : 0 ≤ m) : 2 * |-(d + m / 2)| = 2 * d + m := by
  rw [abs_neg, abs_of_nonneg (by positivity)]
  ring

/-- **The matrix of the free lattice field.** For `b = -(d + m / 2)` and the nearest-neighbour
coupling `J` on a finite set `S ⊆ ℤ^d`, the matrix `2 |b| I - J⁰` is `m - Δ_S`, with `-Δ_S` the
Dirichlet Laplacian of `S`. -/
theorem smul_one_sub_weightMatrix_nearestNeighborCoupling (hm : 0 ≤ m) (S : Finset (Fin d → ℤ)) :
    (2 * |-(d + m / 2)|) • (1 : Matrix S S ℝ) -
        (⊤ : SimpleGraph S).weightMatrix (nearestNeighborCoupling d ∘ Sym2.map (↑)) =
      (latticeGraph d).dirichletMatrix S m := by
  rw [two_mul_abs_neg_add hm]
  ext x y
  rcases eq_or_ne x y with rfl | hxy
  · simp
  · simp [hxy, SimpleGraph.adjMatrix_apply]

section

variable [NeZero d] (hm : 0 ≤ m) (S : Finset (Fin d → ℤ))
include hm

private theorem neg_add_div_two_neg : -(d + m / 2) < 0 := by
  have : (0 : ℝ) < d := by exact_mod_cast NeZero.pos d
  linarith

private theorem posDef_smul_one_sub_weightMatrix_nearestNeighborCoupling :
    ((2 * |-(d + m / 2)|) • (1 : Matrix S S ℝ) -
      (⊤ : SimpleGraph S).weightMatrix (nearestNeighborCoupling d ∘ Sym2.map (↑))).PosDef := by
  rw [smul_one_sub_weightMatrix_nearestNeighborCoupling hm S]
  exact SimpleGraph.posDef_dirichletMatrix connected_latticeGraph hm S

/-- **Stability of the free lattice field**, massive or massless: with the nearest-neighbour
coupling and `b = -(d + m / 2)`, `m ≥ 0`, the partition function on every finite `S ⊆ ℤ^d` is
finite. -/
theorem partitionFunction_nearestNeighborCoupling_ne_top :
    partitionFunction (nearestNeighborCoupling d ∘ Sym2.map ((↑) : S → Fin d → ℤ))
      (phi4Measure 0 (-(d + m / 2))) ≠ ∞ :=
  (partitionFunction_phi4Measure_zero_left_ne_top_iff (neg_add_div_two_neg hm)).2
    (posDef_smul_one_sub_weightMatrix_nearestNeighborCoupling hm S)

/-- **The free lattice field is Gaussian**, centred with covariance `(m - Δ_S)⁻¹`, the inverse of
`m - Δ_S`, with `-Δ_S` the Dirichlet Laplacian of `S`. -/
theorem gibbsMeasure_nearestNeighborCoupling :
    gibbsMeasure (nearestNeighborCoupling d ∘ Sym2.map ((↑) : S → Fin d → ℤ))
        (phi4Measure 0 (-(d + m / 2))) =
      (multivariateGaussian 0 ((latticeGraph d).dirichletMatrix S m)⁻¹).map WithLp.ofLp := by
  rw [gibbsMeasure_phi4Measure_zero_left (neg_add_div_two_neg hm)
    (posDef_smul_one_sub_weightMatrix_nearestNeighborCoupling hm S),
    smul_one_sub_weightMatrix_nearestNeighborCoupling hm S]

/-- **The two-point function of the free lattice field** on `S`, with configurations extended by
zero, is the Dirichlet Green function `G_S(x, y)`. -/
theorem integral_extend_mul_extend_gibbsMeasure_nearestNeighborCoupling (x y : Fin d → ℤ) :
    ∫ φ, Function.extend Subtype.val φ 0 x * Function.extend Subtype.val φ 0 y
      ∂gibbsMeasure (nearestNeighborCoupling d ∘ Sym2.map ((↑) : S → Fin d → ℤ))
        (phi4Measure 0 (-(d + m / 2))) = (latticeGraph d).dirichletGreen S m x y := by
  by_cases hx : x ∈ S
  · by_cases hy : y ∈ S
    · lift x to S using hx
      lift y to S using hy
      simp_rw [Subtype.val_injective.extend_apply]
      rw [integral_mul_gibbsMeasure_phi4Measure_zero_left (neg_add_div_two_neg hm)
        (posDef_smul_one_sub_weightMatrix_nearestNeighborCoupling hm S),
        smul_one_sub_weightMatrix_nearestNeighborCoupling hm S, SimpleGraph.dirichletGreen_coe_coe]
    · simp [hy]
  · simp [hx]

omit S in
/-- **Monotonicity in the volume.** The two-point function of the free lattice field on `S` is
non-decreasing in the finite set `S`. -/
theorem monotone_integral_extend_mul_extend_gibbsMeasure_nearestNeighborCoupling (x y : Fin d → ℤ) :
    Monotone fun S : Finset (Fin d → ℤ) ↦
      ∫ φ, Function.extend Subtype.val φ 0 x * Function.extend Subtype.val φ 0 y
        ∂gibbsMeasure (nearestNeighborCoupling d ∘ Sym2.map ((↑) : S → Fin d → ℤ))
          (phi4Measure 0 (-(d + m / 2))) := by
  simp_rw [integral_extend_mul_extend_gibbsMeasure_nearestNeighborCoupling hm]
  exact SimpleGraph.dirichletGreen_mono connected_latticeGraph hm x y

omit S in
/-- **Infinite-volume limit of the free lattice field.** For `m > 0`, or `m = 0` and `d ≥ 3`, the
two-point function of the field on `S` converges to the lattice Green function `G_m (x - y)` as the
finite set `S` increases to `ℤ^d`. -/
theorem tendsto_integral_extend_mul_extend_gibbsMeasure_nearestNeighborCoupling
    (h : 0 < m ∨ 3 ≤ d) (x y : Fin d → ℤ) :
    Tendsto (fun S : Finset (Fin d → ℤ) ↦
      ∫ φ, Function.extend Subtype.val φ 0 x * Function.extend Subtype.val φ 0 y
        ∂gibbsMeasure (nearestNeighborCoupling d ∘ Sym2.map ((↑) : S → Fin d → ℤ))
          (phi4Measure 0 (-(d + m / 2)))) atTop (𝓝 (latticeGreen m (x - y))) := by
  simp_rw [integral_extend_mul_extend_gibbsMeasure_nearestNeighborCoupling hm]
  exact tendsto_dirichletGreen_latticeGraph hm h x y

omit S in
/-- **Infinite-volume limit along boxes.** For `m > 0`, or `m = 0` and `d ≥ 3`, the two-point
function of the free lattice field on the boxes `[-R, R]^d` converges as `R → ∞` to the lattice
Green function `G_m (x - y)`. -/
theorem tendsto_integral_extend_mul_extend_gibbsMeasure_nearestNeighborCoupling_box
    (h : 0 < m ∨ 3 ≤ d) (x y : Fin d → ℤ) :
    Tendsto (fun R : ℕ ↦ ∫ φ, Function.extend Subtype.val φ 0 x * Function.extend Subtype.val φ 0 y
      ∂gibbsMeasure (nearestNeighborCoupling d ∘
        Sym2.map ((↑) : Icc (-(R : Fin d → ℤ)) R → Fin d → ℤ))
          (phi4Measure 0 (-(d + m / 2)))) atTop (𝓝 (latticeGreen m (x - y))) :=
  (tendsto_integral_extend_mul_extend_gibbsMeasure_nearestNeighborCoupling hm h x y).comp
    Pi.tendsto_Icc_neg_natCast_atTop

end

/-- **Stability of nearest-neighbour Gaussian lattice fields.** For the nearest-neighbour coupling
of strength `J ≥ 0` and the Gaussian single-site measure `γ_b` with `b ≤ -(d J)`, the partition
function on every finite `S ⊆ ℤ^d` is finite. -/
theorem partitionFunction_smul_nearestNeighborCoupling_ne_top {J b : ℝ} (hJ : 0 ≤ J)
    (hbJ : b ≤ -(d * J)) (S : Finset (Fin d → ℤ)) :
    partitionFunction ((J • nearestNeighborCoupling d) ∘ Sym2.map ((↑) : S → Fin d → ℤ))
      (phi4Measure 0 b) ≠ ∞ := by
  rcases hJ.eq_or_lt with rfl | hJ
  · rw [zero_smul, Pi.zero_comp, partitionFunction_zero_left]
    exact ENNReal.pow_ne_top (measure_ne_top _ _)
  rcases eq_zero_or_neZero d with rfl | hd
  · rw [partitionFunction_of_subsingleton]
    exact ENNReal.pow_ne_top (measure_ne_top _ _)
  have hb : b < 0 := by
    have := mul_pos (Nat.cast_pos'.mpr (NeZero.pos d) : (0 : ℝ) < d) hJ
    linarith
  -- The matrix is `J (m - Δ_S)` with mass `m = 2 (-b / J - d) ≥ 0`.
  have hm : 0 ≤ 2 * (-b / J - d) := by
    have : (d : ℝ) ≤ -b / J := (le_div_iff₀ hJ).mpr (by linarith)
    linarith
  refine (partitionFunction_phi4Measure_zero_left_ne_top_iff hb).mpr ?_
  convert (posDef_smul_one_sub_weightMatrix_nearestNeighborCoupling hm S).smul hJ using 1
  have habs : 2 * |b| = J * (2 * |-(d + 2 * (-b / J - d) / 2)|) := by
    rw [abs_of_neg hb, abs_of_nonpos (by linarith [div_pos (neg_pos.mpr hb) hJ])]
    field_simp
    ring
  ext x y
  simp [habs, mul_sub, mul_assoc, SimpleGraph.weightMatrix_apply, Sym2.map_mk]

end TauCeti.LatticeFieldTheory
