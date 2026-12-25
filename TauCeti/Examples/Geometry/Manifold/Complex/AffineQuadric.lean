/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Sphere
public import TauCeti.Geometry.Manifold.Complex.CWModel
public import TauCeti.RingTheory.MvPolynomial.AffineQuadric
import TauCeti.AlgebraicTopology.Cellular.Dimension
import TauCeti.Topology.Homotopy.DeformationRetract

/-!
# The affine quadric and its sphere model

The affine quadric `Q = {z ∈ ℂ^ι | ∑ i, z i ^ 2 = 1}`, cut out by
`TauCeti.affineQuadricEquation`, is a smooth hypersurface of complex dimension `n` when
`card ι = n + 1`. By the Andreotti–Frankel theorem it is homotopy equivalent to a CW complex
without cells above dimension `n`
(`TauCeti.exists_cwComplex_homotopyEquiv_affineZeroLocus_affineQuadricEquation`). This file shows
that the bound is attained, by computing the homotopy type of `Q`: it is the sphere `Sⁿ`.

Write `z = x + i y` with `x, y ∈ ℝ^ι`. The equation `∑ i, z i ^ 2 = 1` says `‖x‖² = 1 + ‖y‖²` and
`⟨x, y⟩ = 0`, so `x ≠ 0`, and the unit sphere of `ℝ^ι` is the set of real points `y = 0` of `Q`.
Moving `x + i y` to `a x + i t y`, with `a = √(1 + t² ‖y‖²) / ‖x‖`, stays on `Q` for every real `t`;
for `t` from `0` to `1` this deforms the radial projection `x / ‖x‖` of the real part onto the
sphere into the identity. So `Q` deformation retracts onto its real sphere
(`TauCeti.affineQuadricHomotopyEquiv`). Classically `Q` is even diffeomorphic to the tangent
bundle of `Sⁿ`, with the real sphere as zero section; only the deformation retraction is used
here.

Hence `Q` has the homology of `Sⁿ`: its Betti numbers are `1` in degrees `0` and `n` and zero
otherwise (`TauCeti.finrank_singularHomology_affineZeroLocus_affineQuadricEquation`), and for
`n ≥ 1` its top homology `Hₙ(Q; ℤ)` is `ℤ`
(`TauCeti.nonempty_singularHomology_affineZeroLocus_affineQuadricEquation_iso`). So every CW model
of `Q` has an `n`-cell
(`TauCeti.nonempty_cell_of_cwComplex_homotopyEquiv_affineZeroLocus_affineQuadricEquation`), and the
dimension bound of the Andreotti–Frankel theorem is sharp
(`TauCeti.le_of_cwComplex_homotopyEquiv_affineZeroLocus_affineQuadricEquation`).

For `n = 1` the quadric is the conic `z₀² + z₁² = 1`, isomorphic to `ℂ*` by
`(z₀, z₁) ↦ z₀ + i z₁`, with the homotopy type of the circle; for `n = 0` it is the two points
`±1` of `ℂ`.

## Main declarations

* `TauCeti.affineQuadricHomotopyEquiv`: the affine quadric in `ℂ^ι` is homotopy equivalent to the
  unit sphere of `ℝ^ι`.
* `TauCeti.finrank_singularHomology_affineZeroLocus_affineQuadricEquation`: its Betti numbers are
  those of `Sⁿ`.
* `TauCeti.nonempty_cell_of_cwComplex_homotopyEquiv_affineZeroLocus_affineQuadricEquation`: every
  CW model has a cell of dimension `n`.
* `TauCeti.exists_cwComplex_homotopyEquiv_affineZeroLocus_affineQuadricEquation`: it has a CW model
  with no cells above dimension `n`.

## References

* J. Milnor, *Morse Theory*, Annals of Mathematics Studies 51, Princeton University Press, 1963,
  Section 7.
* A. Andreotti and T. Frankel, *The Lefschetz theorem on hyperplane sections*, Annals of
  Mathematics (2) 69 (1959), 713–717.
-/

public section

noncomputable section

open AlgebraicTopology CategoryTheory Function Limits Metric Module MvPolynomial Set Topology
open Topology.RelCWComplex
open scoped ContinuousMap unitInterval

universe u

namespace TauCeti

variable (ι : Type u) [Fintype ι]

variable {ι} in
/-- On the affine quadric, the real parts `x` and imaginary parts `y` of the coordinates satisfy
`‖x‖² = 1 + ‖y‖²` and `⟨x, y⟩ = 0`. -/
private lemma sum_re_sq_and_sum_re_mul_im {z : ι → ℂ} (hz : ∑ i, z i ^ 2 = 1) :
    ∑ i, (z i).re ^ 2 = 1 + ∑ i, (z i).im ^ 2 ∧ ∑ i, (z i).re * (z i).im = 0 := by
  have hre := congrArg Complex.re hz
  have him := congrArg Complex.im hz
  simp only [Complex.re_sum, Complex.im_sum, sq, Complex.mul_re, Complex.mul_im, Complex.one_re,
    Complex.one_im, Finset.sum_sub_distrib, Finset.sum_add_distrib] at hre him
  simp only [mul_comm (Complex.im _) (Complex.re _)] at him
  exact ⟨by simp only [sq]; linarith, by linarith⟩

variable {ι} in
/-- On the affine quadric, the vector of real parts of the coordinates has norm
`√(1 + ∑ i, (z i).im ^ 2)`; in particular it is nonzero. -/
private lemma norm_toLp_re {z : ι → ℂ} (hz : ∑ i, z i ^ 2 = 1) :
    ‖WithLp.toLp 2 (fun i ↦ (z i).re : ι → ℝ)‖ = √(1 + ∑ i, (z i).im ^ 2) := by
  rw [← (sum_re_sq_and_sum_re_mul_im hz).1, EuclideanSpace.norm_eq]
  simp

variable {ι} in
/-- On the affine quadric, the vector of real parts of the coordinates is nonzero. -/
private lemma toLp_re_ne_zero {z : ι → ℂ} (hz : ∑ i, z i ^ 2 = 1) :
    WithLp.toLp 2 (fun i ↦ (z i).re : ι → ℝ) ≠ 0 := by
  rw [← norm_ne_zero_iff, norm_toLp_re hz]
  positivity

variable {ι} in
/-- On the affine quadric, the point `a x + i b y`, for real numbers `a` and `b`, has
`∑ i, (a xᵢ + i b yᵢ)² = a² ‖x‖² - b² ‖y‖²`, where `x` and `y` are the real and imaginary parts
of the coordinates. -/
private lemma sum_sq_re_add_im {z : ι → ℂ} (hz : ∑ i, z i ^ 2 = 1) (a b : ℝ) :
    ∑ i, ((a * (z i).re : ℝ) + (b * (z i).im : ℝ) * Complex.I : ℂ) ^ 2 =
      (a ^ 2 * (1 + ∑ i, (z i).im ^ 2) - b ^ 2 * ∑ i, (z i).im ^ 2 : ℝ) := by
  obtain ⟨h₁, h₂⟩ := sum_re_sq_and_sum_re_mul_im hz
  apply Complex.ext
  · rw [Complex.re_sum, Complex.ofReal_re, ← h₁, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [sq]; ring
  · rw [Complex.im_sum, Complex.ofReal_im]
    calc _ = 2 * a * b * ∑ i, (z i).re * (z i).im := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ by simp [sq]; ring
      _ = 0 := by rw [h₂, mul_zero]

/-- The vector of real parts of a point of the affine quadric depends continuously on the
point. -/
private lemma continuous_toLp_re : Continuous fun z : affineZeroLocus (affineQuadricEquation ℂ ι) ↦
    WithLp.toLp 2 (fun i ↦ ((z : ι → ℂ) i).re) :=
  (PiLp.continuous_toLp 2 _).comp <| continuous_pi fun i ↦
    Complex.continuous_re.comp ((continuous_apply i).comp continuous_subtypeVal)

variable {ι} in
/-- The vector of real parts of a point of the affine quadric has nonzero norm. -/
private lemma norm_toLp_re_ne_zero (z : affineZeroLocus (affineQuadricEquation ℂ ι)) :
    ‖WithLp.toLp 2 (fun i ↦ ((z : ι → ℂ) i).re)‖ ≠ 0 :=
  norm_ne_zero_iff.2 <| toLp_re_ne_zero <| mem_affineZeroLocus_affineQuadricEquation.1 z.property

/-- The radial projection `z ↦ x / ‖x‖` of the real part `x` of a point `z` of the affine
quadric onto the unit sphere. -/
private def quadricRetraction :
    C(affineZeroLocus (affineQuadricEquation ℂ ι), sphere (0 : EuclideanSpace ℝ ι) 1) where
  toFun z := ⟨‖WithLp.toLp 2 (fun i ↦ ((z : ι → ℂ) i).re)‖⁻¹ •
    WithLp.toLp 2 (fun i ↦ ((z : ι → ℂ) i).re), mem_sphere_zero_iff_norm.2 <|
      norm_smul_inv_norm <| toLp_re_ne_zero <|
        mem_affineZeroLocus_affineQuadricEquation.1 z.property⟩
  continuous_toFun := (((continuous_toLp_re ι).norm.inv₀ norm_toLp_re_ne_zero).smul
    (continuous_toLp_re ι)).subtype_mk _

variable {ι} in
/-- A point of the unit sphere of `ℝ^ι` is a real point of the affine quadric in `ℂ^ι`. -/
private lemma ofReal_mem_affineZeroLocus_affineQuadricEquation
    (x : sphere (0 : EuclideanSpace ℝ ι) 1) :
    (fun i ↦ ((x : EuclideanSpace ℝ ι) i : ℂ)) ∈ affineZeroLocus (affineQuadricEquation ℂ ι) := by
  rw [mem_affineZeroLocus_affineQuadricEquation]
  have hx : ‖(x : EuclideanSpace ℝ ι)‖ ^ 2 = 1 := by simp [norm_eq_of_mem_sphere x]
  rw [EuclideanSpace.real_norm_sq_eq] at hx
  exact_mod_cast hx

/-- The inclusion of the unit sphere of `ℝ^ι` into the affine quadric in `ℂ^ι`, as its real
points. -/
private def sphereToQuadric :
    C(sphere (0 : EuclideanSpace ℝ ι) 1, affineZeroLocus (affineQuadricEquation ℂ ι)) where
  toFun x := ⟨_, ofReal_mem_affineZeroLocus_affineQuadricEquation x⟩
  continuous_toFun := (continuous_pi fun i ↦ Complex.continuous_ofReal.comp
    ((PiLp.continuous_apply 2 _ i).comp continuous_subtypeVal)).subtype_mk _

variable {ι} in
/-- On the affine quadric, the point `a x + i t y` with `a = √(1 + t² ‖y‖²) / ‖x‖`, where `x` and
`y` are the real and imaginary parts of the coordinates, stays on the affine quadric. -/
private lemma deformation_mem_affineZeroLocus {z : ι → ℂ} (hz : ∑ i, z i ^ 2 = 1) (t : ℝ) :
    (fun i ↦ ((√(1 + t ^ 2 * ∑ j, (z j).im ^ 2) / ‖WithLp.toLp 2 (fun j ↦ (z j).re : ι → ℝ)‖ *
        (z i).re : ℝ) : ℂ) + ((t * (z i).im : ℝ) : ℂ) * Complex.I) ∈
      affineZeroLocus (affineQuadricEquation ℂ ι) := by
  rw [mem_affineZeroLocus_affineQuadricEquation, sum_sq_re_add_im hz, norm_toLp_re hz, div_pow,
    Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
    div_mul_cancel₀ _ (by positivity : 1 + ∑ j, (z j).im ^ 2 ≠ 0)]
  norm_num

/-- The deformation of the affine quadric onto its real points: at time `t` the point `x + i y`
moves to `a x + i t y` with `a = √(1 + t² ‖y‖²) / ‖x‖`. At `t = 0` this is the radial projection
of `x` onto the unit sphere, and at `t = 1` it is the identity, as `‖x‖² = 1 + ‖y‖²`. -/
private def quadricHomotopy :
    ((sphereToQuadric ι).comp (quadricRetraction ι)).Homotopy (ContinuousMap.id _) where
  toFun p := ⟨_, deformation_mem_affineZeroLocus
    (mem_affineZeroLocus_affineQuadricEquation.1 p.2.property) p.1⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_pi fun i ↦ ?_) _
    have hz : ∀ j, Continuous fun p : I × affineZeroLocus (affineQuadricEquation ℂ ι) ↦
        (p.2 : ι → ℂ) j := fun j ↦ (continuous_apply j).comp (continuous_subtypeVal.comp
      continuous_snd)
    have ht : Continuous fun p : I × affineZeroLocus (affineQuadricEquation ℂ ι) ↦ (p.1 : ℝ) :=
      continuous_subtypeVal.comp continuous_fst
    have ha : Continuous fun p : I × affineZeroLocus (affineQuadricEquation ℂ ι) ↦
        √(1 + (p.1 : ℝ) ^ 2 * ∑ j, ((p.2 : ι → ℂ) j).im ^ 2) /
          ‖WithLp.toLp 2 (fun j ↦ ((p.2 : ι → ℂ) j).re)‖ :=
      Continuous.div (continuous_const.add ((ht.pow 2).mul (continuous_finsetSum _ fun j _ ↦
        (Complex.continuous_im.comp (hz j)).pow 2))).sqrt ((continuous_toLp_re ι).norm.comp
        continuous_snd) fun p ↦ norm_toLp_re_ne_zero p.2
    exact (Complex.continuous_ofReal.comp (ha.mul (Complex.continuous_re.comp (hz i)))).add
      ((Complex.continuous_ofReal.comp (ht.mul (Complex.continuous_im.comp (hz i)))).mul
        continuous_const)
  map_zero_left z := Subtype.ext <| funext fun i ↦ by
    simp [sphereToQuadric, quadricRetraction, div_eq_inv_mul]
  map_one_left z := Subtype.ext <| funext fun i ↦ by
    have hz := mem_affineZeroLocus_affineQuadricEquation.1 z.property
    have hpos : 0 < √(1 + ∑ j, ((z : ι → ℂ) j).im ^ 2) := by positivity
    simp [norm_toLp_re hz, hpos.ne', Complex.re_add_im]

/-- **The sphere model of the affine quadric.** The affine quadric `∑ i, z i ^ 2 = 1` in `ℂ^ι` is
homotopy equivalent to the unit sphere of `ℝ^ι`: a point `z = x + i y` maps to the radial
projection `x / ‖x‖` of its real part, and the homotopy inverse includes the sphere as the real
points of the quadric. -/
def affineQuadricHomotopyEquiv :
    affineZeroLocus (affineQuadricEquation ℂ ι) ≃ₕ sphere (0 : EuclideanSpace ℝ ι) 1 :=
  (ContinuousMap.HomotopyEquiv.ofDeformationRetraction (sphereToQuadric ι) (quadricRetraction ι)
    (fun x ↦ Subtype.ext <| by simp [sphereToQuadric, quadricRetraction,
      norm_eq_of_mem_sphere x]) ⟨quadricHomotopy ι⟩).symm

/-- The homotopy equivalence `TauCeti.affineQuadricHomotopyEquiv` projects the real part `x` of a
point of the affine quadric radially onto the unit sphere. -/
@[simp]
theorem coe_affineQuadricHomotopyEquiv_apply (z : affineZeroLocus (affineQuadricEquation ℂ ι)) :
    (affineQuadricHomotopyEquiv ι z : EuclideanSpace ℝ ι) =
      ‖WithLp.toLp 2 (fun i ↦ ((z : ι → ℂ) i).re)‖⁻¹ •
        WithLp.toLp 2 (fun i ↦ ((z : ι → ℂ) i).re) := by
  simp [affineQuadricHomotopyEquiv, quadricRetraction]

/-- The homotopy inverse of `TauCeti.affineQuadricHomotopyEquiv` includes the unit sphere of
`ℝ^ι` into the affine quadric as its real points. -/
@[simp]
theorem coe_affineQuadricHomotopyEquiv_symm_apply (x : sphere (0 : EuclideanSpace ℝ ι) 1)
    (i : ι) :
    ((affineQuadricHomotopyEquiv ι).symm x : ι → ℂ) i = ((x : EuclideanSpace ℝ ι) i : ℂ) := by
  simp [affineQuadricHomotopyEquiv, sphereToQuadric]

/-- **The Betti numbers of the affine quadric.** If `card ι = n + 1`, then over a ring with the
strong rank condition, with coefficients in a free module `M` of finite rank, the affine quadric
`∑ i, z i ^ 2 = 1` in `ℂ^ι` has the homology of the sphere `Sⁿ`: `rank H_q(Q; M)` is `rank M` in
degree `n`, plus `rank M` in degree `0`, and zero in every other degree. -/
theorem finrank_singularHomology_affineZeroLocus_affineQuadricEquation (k : Type u) [Ring k]
    [StrongRankCondition k] (M : ModuleCat.{u} k) [Free k M] [Module.Finite k M] {n : ℕ}
    (hn : Fintype.card ι = n + 1) (q : ℕ) :
    finrank k (((singularHomologyFunctor (ModuleCat.{u} k) q).obj M).obj
      (TopCat.of (affineZeroLocus (affineQuadricEquation ℂ ι)))) =
      (if q = n then finrank k M else 0) + if q = 0 then finrank k M else 0 := by
  rw [((affineQuadricHomotopyEquiv ι).singularHomologyIso M q).toLinearEquiv.finrank_eq,
    ModuleCat.finrank_singularHomology_sphere_of_finrank_eq_succ M
      (by rw [finrank_euclideanSpace, hn]) q]

/-- **The top homology of the affine quadric.** If `card ι = n + 1` with `n ≥ 1`, then for any
coefficient object `R` of an abelian category, `Hₙ(Q; R) ≅ R` for the affine quadric
`Q = {∑ i, z i ^ 2 = 1}` in `ℂ^ι`; in particular `Hₙ(Q; ℤ) ≅ ℤ`. For `n = 0` the quadric is the
two points `±1` of `ℂ`, whose homology in degree `0` is `R ⊕ R`. -/
theorem nonempty_singularHomology_affineZeroLocus_affineQuadricEquation_iso {C : Type*}
    [Category C] [HasCoproducts.{u} C] [Abelian C] (R : C) {n : ℕ}
    (hn : Fintype.card ι = n + 1) (h1 : 1 ≤ n) :
    Nonempty (((singularHomologyFunctor C n).obj R).obj
      (TopCat.of (affineZeroLocus (affineQuadricEquation ℂ ι))) ≅ R) :=
  ⟨(affineQuadricHomotopyEquiv ι).singularHomologySphereIso R
    (by rw [finrank_euclideanSpace, hn]) h1⟩

/-- **Every CW model of the affine quadric has a top cell.** If `card ι = n + 1` and the affine
quadric `∑ i, z i ^ 2 = 1` in `ℂ^ι` is homotopy equivalent to a CW complex, then that complex has
a cell of dimension `n`: the homology group `Hₙ` of the quadric does not vanish. -/
theorem nonempty_cell_of_cwComplex_homotopyEquiv_affineZeroLocus_affineQuadricEquation {n : ℕ}
    (hn : Fintype.card ι = n + 1) {X : Type u} [TopologicalSpace X] [T2Space X]
    [CWComplex (univ : Set X)] (e : affineZeroLocus (affineQuadricEquation ℂ ι) ≃ₕ X) :
    Nonempty (cell (univ : Set X) n) := by
  -- A missing cell in degree `n` would kill the nonzero rational homology in degree `n`.
  by_contra! h
  let K := ULift.{u} ℚ
  have h0 := ModuleCat.finrank_eq_zero_of_isZero
    ((e.trans (Homeomorph.Set.univ X).symm.toHomotopyEquiv).isZero_singularHomology_of_isEmpty_cell
      (ModuleCat.of K K) n)
  rw [finrank_singularHomology_affineZeroLocus_affineQuadricEquation ι K _ hn] at h0
  simp at h0

/-- **The affine quadric has no CW model of dimension less than its complex dimension.** If
`card ι = n + 1` and the affine quadric `∑ i, z i ^ 2 = 1` in `ℂ^ι` is homotopy equivalent to a CW
complex without cells above dimension `d`, then `n ≤ d`. -/
theorem le_of_cwComplex_homotopyEquiv_affineZeroLocus_affineQuadricEquation {n : ℕ}
    (hn : Fintype.card ι = n + 1) {X : Type u} [TopologicalSpace X] [T2Space X]
    [CWComplex (univ : Set X)] (e : affineZeroLocus (affineQuadricEquation ℂ ι) ≃ₕ X) {d : ℕ}
    (hd : ∀ m, d < m → IsEmpty (cell (univ : Set X) m)) :
    n ≤ d := by
  by_contra! hlt
  obtain ⟨c⟩ :=
    nonempty_cell_of_cwComplex_homotopyEquiv_affineZeroLocus_affineQuadricEquation ι hn e
  exact (hd _ hlt).false c

/-- **The Andreotti–Frankel bound for the affine quadric.** The affine quadric
`∑ i, z i ^ 2 = 1` in `ℂ^ι`, a smooth hypersurface of complex dimension `card ι - 1`, is homotopy
equivalent to a finite-dimensional Hausdorff CW complex without cells above dimension
`card ι - 1`. The bound is sharp by
`TauCeti.le_of_cwComplex_homotopyEquiv_affineZeroLocus_affineQuadricEquation`. -/
theorem exists_cwComplex_homotopyEquiv_affineZeroLocus_affineQuadricEquation :
    ∃ (X : Type u) (_ : TopologicalSpace X) (_ : T2Space X) (_ : CWComplex (univ : Set X)),
      RelCWComplex.FiniteDimensional (univ : Set X) ∧
        Nonempty (affineZeroLocus (affineQuadricEquation ℂ ι) ≃ₕ X) ∧
        ∀ m, Fintype.card ι - 1 < m → IsEmpty (cell (univ : Set X) m) := by
  simpa using exists_cwComplex_homotopyEquiv_affineZeroLocus fun _ hz ↦
    mulVec_surjective_jacobiMatrixAt_affineQuadricEquation (by norm_num) hz

/- Check: the conic `z₀² + z₁² = 1` in `ℂ²` has rational Betti numbers `1, 1, 0`, those of the
circle, and the quadric `z² = 1` in `ℂ` is two points. -/
example : (List.range 3).map (fun q ↦ finrank ℚ (((singularHomologyFunctor (ModuleCat.{0} ℚ) q).obj
    (ModuleCat.of ℚ ℚ)).obj (TopCat.of (affineZeroLocus (affineQuadricEquation ℂ (Fin 2)))))) =
      [1, 1, 0] := by
  simp [List.range_succ, finrank_singularHomology_affineZeroLocus_affineQuadricEquation (Fin 2) ℚ
    (ModuleCat.of ℚ ℚ) (n := 1) rfl]

example : finrank ℚ (((singularHomologyFunctor (ModuleCat.{0} ℚ) 0).obj (ModuleCat.of ℚ ℚ)).obj
    (TopCat.of (affineZeroLocus (affineQuadricEquation ℂ (Fin 1))))) = 2 := by
  simp [finrank_singularHomology_affineZeroLocus_affineQuadricEquation (Fin 1) ℚ
    (ModuleCat.of ℚ ℚ) (n := 0) rfl]

end TauCeti
