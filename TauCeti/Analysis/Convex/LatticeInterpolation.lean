/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Hat
public import Mathlib.Topology.Algebra.Monoid
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Tensor-hat interpolation on the integer lattice

The products of the translates of `max (1 - |t|) 0` form a locally finite partition of
unity on a finite product of real lines. Their weighted sum extends arbitrary lattice
data continuously, agrees with the data at every lattice point, and on each closed unit
cube uses only its vertices. Every interpolated value is a convex combination of the
vertex values, so interpolation preserves convex constraints and uniform norm bounds.

This construction applies in particular to operator-valued lattice symbols, whose
interpolation is used to transfer multiplier estimates from Euclidean space to a torus.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, proof of Theorem 5.7.11 (tensor-hat extension).
-/

public noncomputable section

open Set Function Filter
open scoped Topology BigOperators ContDiff

namespace TauCeti

variable {ι E : Type*} [Fintype ι]

/-- The tensor-hat weight at the lattice point `n`. -/
def latticeHatWeight (n : ι → ℤ) (x : ι → ℝ) : ℝ :=
  ∏ i, hatFunction (x i - n i)

/-- The product formula for a tensor-hat weight. -/
theorem latticeHatWeight_def (n : ι → ℤ) (x : ι → ℝ) :
    latticeHatWeight n x = ∏ i, hatFunction (x i - n i) := (rfl)

/-- Tensor-hat weights are nonnegative. -/
theorem latticeHatWeight_nonneg (n : ι → ℤ) (x : ι → ℝ) :
    0 ≤ latticeHatWeight n x := Finset.prod_nonneg fun _ _ ↦ hatFunction_nonneg _

/-- Each tensor-hat weight is continuous. -/
@[fun_prop]
theorem continuous_latticeHatWeight (n : ι → ℤ) : Continuous (latticeHatWeight n) := by
  unfold latticeHatWeight
  fun_prop

/-- A weight is nonzero precisely in the open cube of half-width one centered at its
lattice point. -/
@[simp]
theorem latticeHatWeight_ne_zero_iff (n : ι → ℤ) (x : ι → ℝ) :
    latticeHatWeight n x ≠ 0 ↔ ∀ i, |x i - n i| < 1 := by
  simp [latticeHatWeight_def, Finset.prod_ne_zero_iff, hatFunction_eq_zero_iff]

/-- On a closed unit cube, only the hats centered at its vertices can be nonzero. -/
theorem support_latticeHatWeight_subset_vertices [DecidableEq ι] (b : ι → ℤ)
    {x : ι → ℝ} (hx : ∀ i, x i ∈ Icc (b i : ℝ) (b i + 1)) :
    support (fun n ↦ latticeHatWeight n x) ⊆
      (Fintype.piFinset fun i ↦ ({b i, b i + 1} : Finset ℤ)) := by
  intro n hn
  simp only [Finset.mem_coe, Fintype.mem_piFinset, Finset.mem_insert, Finset.mem_singleton]
  intro i
  by_contra! hi
  exact hn (Finset.prod_eq_zero (Finset.mem_univ i)
    (hatFunction_sub_intCast_eq_zero (hx i).1 (hx i).2 hi.1 hi.2))

/-- The supports of all the lattice hats form a locally finite family. -/
theorem locallyFinite_support_latticeHatWeight :
    LocallyFinite (fun n : ι → ℤ ↦ support (latticeHatWeight n)) := by
  classical
  intro x
  let U := Set.univ.pi (fun i ↦ Ioo (x i - 1) (x i + 1))
  refine ⟨U, ?_, ?_⟩
  · exact (isOpen_set_pi finite_univ fun _ _ ↦ isOpen_Ioo).mem_nhds
      (by intro i _; constructor <;> linarith)
  · have hfin : (Set.univ.pi (fun i ↦ Icc (⌊x i⌋ - 3) (⌊x i⌋ + 3))).Finite :=
      Set.Finite.pi fun _ ↦ Set.finite_Icc _ _
    apply hfin.subset
    rintro n ⟨y, hy, hyU⟩ i _
    have ha := abs_lt.mp ((latticeHatWeight_ne_zero_iff n y).mp hy i)
    have hb := hyU i (mem_univ i)
    have hl := Int.floor_le (x i)
    have hu := Int.lt_floor_add_one (x i)
    have hlo : (⌊x i⌋ : ℝ) - 3 ≤ n i := by linarith [hb.1, hb.2]
    have hhi : (n i : ℝ) ≤ (⌊x i⌋ : ℝ) + 3 := by linarith [hb.1, hb.2]
    constructor
    · exact_mod_cast hlo
    · exact_mod_cast hhi

/-- At every point the tensor-hat weights sum to one. -/
@[simp]
theorem finsum_latticeHatWeight (x : ι → ℝ) : ∑ᶠ n, latticeHatWeight n x = 1 := by
  classical
  let s : Finset (ι → ℤ) := Fintype.piFinset fun i ↦ {⌊x i⌋, ⌊x i⌋ + 1}
  have hs : support (fun n ↦ latticeHatWeight n x) ⊆ s :=
    support_latticeHatWeight_subset_vertices _
      (fun _ ↦ Set.Ico_subset_Icc_self (Int.floor_eq_iff.mp rfl))
  rw [finsum_eq_sum_of_support_subset _ hs]
  simp only [latticeHatWeight_def, s]
  rw [← Finset.prod_univ_sum (fun i ↦ ({⌊x i⌋, ⌊x i⌋ + 1} : Finset ℤ))
    (fun i n ↦ hatFunction (x i - (n : ℝ)))]
  simp only [sum_hatFunction_sub_intCast_floor, Finset.prod_const_one]

/-- At a lattice point, exactly its own hat has weight one. -/
@[simp]
theorem latticeHatWeight_intCast (n m : ι → ℤ) :
    latticeHatWeight n (fun i ↦ (m i : ℝ)) = if n = m then 1 else 0 := by
  classical
  split_ifs with h
  · subst n
    simp [latticeHatWeight_def]
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    rw [latticeHatWeight_def]
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simpa only [Int.cast_sub] using
      hatFunction_intCast_eq_zero (sub_ne_zero.mpr hi.symm)

section Algebra

variable [AddCommGroup E] [Module ℝ E]

/-- The tensor-hat extension of data on the integer lattice. Its defining sum is locally
finite. In a topological real module it is continuous, without a completeness assumption. -/
def latticeHatExtension (a : (ι → ℤ) → E) (x : ι → ℝ) : E :=
  ∑ᶠ n, latticeHatWeight n x • a n

/-- The locally finite weighted-sum formula for tensor-hat interpolation. -/
theorem latticeHatExtension_def (a : (ι → ℤ) → E) (x : ι → ℝ) :
    latticeHatExtension a x = ∑ᶠ n, latticeHatWeight n x • a n := (rfl)

/-- On a closed unit cube, interpolation uses only that cube's vertices. This includes
points on faces shared by several cubes. -/
theorem latticeHatExtension_eq_sum_vertices [DecidableEq ι] (a : (ι → ℤ) → E) (b : ι → ℤ)
    {x : ι → ℝ} (hx : ∀ i, x i ∈ Icc (b i : ℝ) (b i + 1)) :
    latticeHatExtension a x =
      ∑ n ∈ Fintype.piFinset (fun i ↦ ({b i, b i + 1} : Finset ℤ)),
        latticeHatWeight n x • a n := by
  classical
  apply finsum_eq_sum_of_support_subset
  exact (support_smul_subset_left _ _).trans
    (support_latticeHatWeight_subset_vertices b hx)

/-- Interpolation at any point uses the vertices of the cube based at its coordinate floors. -/
theorem latticeHatExtension_eq_sum_floor_vertices [DecidableEq ι]
    (a : (ι → ℤ) → E) (x : ι → ℝ) :
    latticeHatExtension a x =
      ∑ n ∈ Fintype.piFinset (fun i ↦ ({⌊x i⌋, ⌊x i⌋ + 1} : Finset ℤ)),
        latticeHatWeight n x • a n :=
  latticeHatExtension_eq_sum_vertices a (fun i ↦ ⌊x i⌋)
    (fun _ ↦ Set.Ico_subset_Icc_self (Int.floor_eq_iff.mp rfl))

/-- On a closed unit cube each nonzero hat is a product of the usual affine vertex weights. -/
theorem latticeHatWeight_of_mem_unitCube (b n : ι → ℤ) {x : ι → ℝ}
    (hx : ∀ i, x i ∈ Icc (b i : ℝ) (b i + 1))
    (hn : ∀ i, n i = b i ∨ n i = b i + 1) :
    latticeHatWeight n x =
      ∏ i, if n i = b i then (b i : ℝ) + 1 - x i else x i - b i := by
  classical
  rw [latticeHatWeight_def]
  apply Finset.prod_congr rfl
  intro i _
  have h0 := sub_nonneg.mpr (hx i).1
  have h1 : x i - b i ≤ 1 := by linarith [(hx i).2]
  rcases hn i with h | h
  · rw [h, ite_eq_left rfl, hatFunction_of_mem_Icc h0 h1]
    ring
  · rw [h, ite_eq_right (by omega)]
    simpa only [Int.cast_add, Int.cast_one, ← sub_sub] using hatFunction_sub_one h0 h1

/-- Tensor-hat interpolation is continuous for arbitrary lattice data. -/
@[fun_prop]
theorem continuous_latticeHatExtension [TopologicalSpace E] [ContinuousAdd E]
    [ContinuousSMul ℝ E] (a : (ι → ℤ) → E) :
    Continuous (latticeHatExtension a) := by
  apply continuous_finsum (fun n ↦ (continuous_latticeHatWeight n).smul continuous_const)
  exact locallyFinite_support_latticeHatWeight.subset fun n ↦ support_smul_subset_left _ _

/-- The extension agrees exactly with its lattice data. -/
@[simp]
theorem latticeHatExtension_intCast (a : (ι → ℤ) → E) (m : ι → ℤ) :
    latticeHatExtension a (fun i ↦ (m i : ℝ)) = a m := by
  classical
  rw [latticeHatExtension_def, finsum_eq_single _ m]
  · simp
  · intro n hn
    simp [latticeHatWeight_intCast, hn]

/-- Interpolation of zero data is zero. -/
@[simp]
theorem latticeHatExtension_zero : latticeHatExtension (0 : (ι → ℤ) → E) = 0 := by
  ext x
  simp [latticeHatExtension_def]

/-- Tensor-hat interpolation is additive in the lattice data. -/
@[simp]
theorem latticeHatExtension_add (a c : (ι → ℤ) → E) :
    latticeHatExtension (a + c) = latticeHatExtension a + latticeHatExtension c := by
  classical
  ext x
  simp only [latticeHatExtension_eq_sum_floor_vertices,
    Pi.add_apply, smul_add, Finset.sum_add_distrib]

/-- Tensor-hat interpolation commutes with scalar actions that commute with real scalars. -/
@[simp]
theorem latticeHatExtension_smul {𝕜 : Type*} [DistribSMul 𝕜 E] [SMulCommClass ℝ 𝕜 E]
    (c : 𝕜) (a : (ι → ℤ) → E) :
    latticeHatExtension (c • a) = c • latticeHatExtension a := by
  classical
  ext x
  simp only [latticeHatExtension_eq_sum_floor_vertices,
    Pi.smul_apply, Finset.smul_sum, smul_comm _ c]

/-- Constant lattice data have constant interpolation. -/
@[simp]
theorem latticeHatExtension_const (v : E) : latticeHatExtension (fun _ : ι → ℤ ↦ v) =
    fun _ ↦ v := by
  ext x
  rw [latticeHatExtension_def,
    ← finsum_smul' (locallyFinite_support_latticeHatWeight.point_finite x),
    finsum_latticeHatWeight, one_smul]

/-- Every interpolated value lies in the convex hull of the lattice values. -/
theorem latticeHatExtension_mem_convexHull (a : (ι → ℤ) → E) (x : ι → ℝ) :
    latticeHatExtension a x ∈ convexHull ℝ (range a) := by
  apply (convex_convexHull ℝ (range a)).finsum_mem
    (fun n ↦ latticeHatWeight_nonneg n x) (finsum_latticeHatWeight x)
  exact fun n _ ↦ subset_convexHull ℝ (range a) (mem_range_self n)

end Algebra

section ContinuousLinearMap

variable {𝕜 X Y : Type*} [Ring 𝕜]
  [AddCommGroup X] [TopologicalSpace X] [Module 𝕜 X]
  [AddCommGroup Y] [TopologicalSpace Y] [IsTopologicalAddGroup Y]
  [Module 𝕜 Y] [Module ℝ Y] [ContinuousConstSMul ℝ Y] [SMulCommClass 𝕜 ℝ Y]

/-- Evaluating an interpolated continuous linear map is the same as interpolating its values. -/
@[simp]
theorem latticeHatExtension_apply (a : (ι → ℤ) → X →L[𝕜] Y) (ξ : ι → ℝ) (x : X) :
    latticeHatExtension a ξ x = latticeHatExtension (fun n ↦ a n x) ξ := by
  classical
  simp only [latticeHatExtension_eq_sum_floor_vertices,
    sum_apply, smul_apply]

end ContinuousLinearMap

section Normed

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Interpolation is smooth within each closed unit cube, with derivatives understood
relative to the cube at its boundary. Globally, derivatives may jump across its faces. -/
theorem contDiffOn_latticeHatExtension_unitCube (a : (ι → ℤ) → E) (b : ι → ℤ) :
    ContDiffOn ℝ ∞ (latticeHatExtension a)
      (Set.univ.pi fun i ↦ Icc (b i : ℝ) (b i + 1)) := by
  classical
  let g : (ι → ℝ) → E := fun x ↦
    ∑ n ∈ Fintype.piFinset (fun i ↦ ({b i, b i + 1} : Finset ℤ)),
      (∏ i, if n i = b i then (b i : ℝ) + 1 - x i else x i - b i) • a n
  have hg : ContDiff ℝ ∞ g := by
    dsimp only [g]
    apply ContDiff.sum
    intro n _
    apply ContDiff.smul ?_ contDiff_const
    apply contDiff_prod
    intro i _
    split_ifs <;> fun_prop
  apply hg.contDiffOn.congr
  intro x hx
  rw [latticeHatExtension_eq_sum_vertices a b (fun i ↦ hx i (mem_univ i))]
  apply Finset.sum_congr rfl
  intro n hn
  rw [latticeHatWeight_of_mem_unitCube b n (fun i ↦ hx i (mem_univ i))]
  simpa only [Fintype.mem_piFinset, Finset.mem_insert, Finset.mem_singleton] using hn

end Normed

variable [SeminormedAddCommGroup E] [NormedSpace ℝ E] in
/-- A uniform norm bound on lattice data holds everywhere on their tensor-hat extension. -/
theorem norm_latticeHatExtension_le (a : (ι → ℤ) → E) {C : ℝ}
    (ha : ∀ n, ‖a n‖ ≤ C) (x : ι → ℝ) : ‖latticeHatExtension a x‖ ≤ C := by
  have hsub : range a ⊆ Metric.closedBall (0 : E) C := by
    rintro _ ⟨n, rfl⟩
    simpa only [Metric.mem_closedBall, dist_zero_right] using ha n
  have h := convexHull_min hsub (convex_closedBall (0 : E) C)
    (latticeHatExtension_mem_convexHull a x)
  simpa only [Metric.mem_closedBall, dist_zero_right] using h

section LinearMap

variable {F 𝓕 : Type*}
  [AddCommGroup E] [Module ℝ E]
  [AddCommGroup F] [Module ℝ F]
  [FunLike 𝓕 E F] [LinearMapClass 𝓕 ℝ E F]

/-- Real-linear maps commute with tensor-hat interpolation. -/
theorem map_latticeHatExtension (T : 𝓕) (a : (ι → ℤ) → E) (x : ι → ℝ) :
    T (latticeHatExtension a x) = latticeHatExtension (fun n ↦ T (a n)) x := by
  classical
  simp only [latticeHatExtension_eq_sum_floor_vertices,
    map_sum, map_smul]

end LinearMap

end TauCeti
