/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SymmetricHyperbolic.Lattice.Interpolation.Basic
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Order.Interval.Finset.Basic
import Mathlib.Topology.Algebra.Monoid.Defs
import Mathlib.Tactic.Linarith

/-!
# The hat-function representation and continuity of multilinear interpolation

The multilinear interpolant `interp h v` of a lattice function is a tensor product of
one-dimensional hat functions `φ t = max 0 (1 − |t|)`:

    interp h v x = Σ_k (Π_i φ (xᵢ/h − kᵢ)) • v k,

where the sum may run over any finite set of lattice points containing the vertices `j + 1_s`
of the cell of `x` (`interp_eq_sum_latticeHat`): the other terms vanish, and on the vertex `j + 1_s`
the product of hats is the weight `Π_{i ∈ s} θᵢ Π_{i ∉ s} (1 − θᵢ)`.

Near a point `x₀`, the vertices of the cells of nearby points lie in a fixed finite box, so
the interpolant agrees near `x₀` with a finite sum of continuous functions. Hence `interp h v`
is continuous (`continuous_interp`): the formulas on neighbouring cells agree on
their common faces.
-/

public section

namespace TauCeti.SymmetricHyperbolic.LatticeGrid

variable {n : ℕ}

/-- The one-dimensional hat function `φ t = max 0 (1 − |t|)`, supported in `[-1, 1]`. -/
noncomputable def latticeHat (t : ℝ) : ℝ := max 0 (1 - |t|)

/-- The defining formula of the hat function. -/
theorem latticeHat_def (t : ℝ) : latticeHat t = max 0 (1 - |t|) := by
  rw [latticeHat]

/-- The hat function is continuous. -/
@[fun_prop] theorem continuous_latticeHat : Continuous latticeHat := by
  unfold latticeHat
  fun_prop

/-- The hat function is nonnegative. -/
theorem latticeHat_nonneg (t : ℝ) : 0 ≤ latticeHat t :=
  le_max_left _ _

/-- The hat function is at most one. -/
theorem latticeHat_le_one (t : ℝ) : latticeHat t ≤ 1 := by
  rw [latticeHat]
  exact max_le zero_le_one (sub_le_self _ (abs_nonneg t))

/-- The hat function is even. -/
@[simp] theorem latticeHat_neg (t : ℝ) : latticeHat (-t) = latticeHat t := by
  rw [latticeHat, latticeHat, abs_neg]

/-- The hat function takes the value one at the origin. -/
@[simp] theorem latticeHat_zero : latticeHat 0 = 1 := by
  rw [latticeHat, abs_zero, sub_zero, max_eq_right zero_le_one]

/-- The hat function vanishes exactly outside `(-1, 1)`. -/
theorem latticeHat_eq_zero_iff {t : ℝ} : latticeHat t = 0 ↔ 1 ≤ |t| := by
  rw [latticeHat, max_eq_left_iff, sub_nonpos]

/-- On `[0, 1]`, the hat function is `1 − t`. -/
theorem latticeHat_of_mem_Icc {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : latticeHat t = 1 - t := by
  rw [latticeHat, abs_of_nonneg h0, max_eq_right (by linarith)]

/-- On `[0, 1]`, the hat function at `t − 1` is `t`. -/
theorem latticeHat_sub_one {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : latticeHat (t - 1) = t := by
  rw [latticeHat, abs_of_nonpos (by linarith), max_eq_right (by linarith)]
  ring

/-- The product of hat functions at the vertex `j + 1_s` of the cell of `x` is the interpolation
weight of `s`. -/
theorem prod_latticeHat_interpIndex_add (h : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (s : Finset (Fin n)) :
    ∏ i, latticeHat (x i / h - (interpIndex h x + latticeIndicator s) i) =
      interpWeight (interpFrac h x) s := by
  classical
  have hθ (i : Fin n) : x i / h - interpIndex h x i = interpFrac h x i := by
    rw [← interpIndex_add_interpFrac h x i]
    ring
  have h0 := interpFrac_nonneg h x
  have h1 := fun i ↦ (interpFrac_lt_one h x i).le
  have hfac (i : Fin n) :
      latticeHat (x i / h - (interpIndex h x + latticeIndicator s) i) =
        if i ∈ s then interpFrac h x i else 1 - interpFrac h x i := by
    simp only [Pi.add_apply, latticeIndicator_apply, Int.cast_add]
    split_ifs
    · rw [Int.cast_one, ← sub_sub, hθ, latticeHat_sub_one (h0 i) (h1 i)]
    · rw [Int.cast_zero, add_zero, hθ, latticeHat_of_mem_Icc (h0 i) (h1 i)]
  rw [Finset.prod_congr rfl fun i _ ↦ hfac i, Finset.prod_ite, interpWeight_def]
  congr 2
  · ext i
    simp
  · ext i
    simp

/-- The product of hat functions vanishes at lattice points that are not vertices of the cell of
`x`. -/
theorem prod_latticeHat_eq_zero (h : ℝ) (x : EuclideanSpace ℝ (Fin n)) {k : Fin n → ℤ}
    (hk : ∀ s, interpIndex h x + latticeIndicator s ≠ k) :
    ∏ i, latticeHat (x i / h - k i) = 0 := by
  classical
  obtain ⟨i, hi⟩ : ∃ i, k i ≠ interpIndex h x i ∧ k i ≠ interpIndex h x i + 1 := by
    by_contra! hall
    refine hk {i | k i ≠ interpIndex h x i} (funext fun i ↦ ?_)
    by_cases hki : k i = interpIndex h x i
    · simp [hki]
    · simp [hall i hki]
  refine Finset.prod_eq_zero (Finset.mem_univ i) (latticeHat_eq_zero_iff.2 ?_)
  have hfl := Int.floor_le (x i / h)
  have hlt := Int.lt_floor_add_one (x i / h)
  rw [← interpIndex_apply] at hfl hlt
  rcases lt_or_gt_of_ne hi.1 with hlo | hhi
  · have : (k i : ℝ) + 1 ≤ interpIndex h x i := by exact_mod_cast hlo
    rw [abs_of_nonneg (by linarith)]
    linarith
  · have : (interpIndex h x i : ℝ) + 2 ≤ k i := by
      have : interpIndex h x i + 2 ≤ k i := by omega
      exact_mod_cast this
    rw [abs_of_nonpos (by linarith)]
    linarith

/-- Points whose `i`-th coordinates differ by less than `h` lie in lattice cells whose `i`-th
indices differ by at most one. -/
theorem interpIndex_mem_Icc_of_abs_lt {h : ℝ} {x x₀ : EuclideanSpace ℝ (Fin n)} {i : Fin n}
    (hx : |x i / h - x₀ i / h| < 1) :
    interpIndex h x i ∈ Finset.Icc (interpIndex h x₀ i - 1) (interpIndex h x₀ i + 1) := by
  have h1 := Int.floor_le (x i / h)
  have h2 := Int.lt_floor_add_one (x i / h)
  have h3 := Int.floor_le (x₀ i / h)
  have h4 := Int.lt_floor_add_one (x₀ i / h)
  have hxi := abs_lt.1 hx
  simp only [interpIndex_apply, Finset.mem_Icc]
  have hlo : ⌊x₀ i / h⌋ - 2 < ⌊x i / h⌋ := by
    have : (⌊x₀ i / h⌋ : ℝ) - 2 < ⌊x i / h⌋ := by linarith
    exact_mod_cast this
  have hhi : ⌊x i / h⌋ < ⌊x₀ i / h⌋ + 2 := by
    have : (⌊x i / h⌋ : ℝ) < ⌊x₀ i / h⌋ + 2 := by linarith
    exact_mod_cast this
  omega

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- **Hat-function representation.** The interpolant is
`interp h v x = Σ_{k ∈ K} (Π_i φ (xᵢ/h − kᵢ)) • v k` for every finite set `K` of lattice points
containing the vertices `j + 1_s` of the cell of `x`. -/
theorem interp_eq_sum_latticeHat (h : ℝ) (v : (Fin n → ℤ) → E) (x : EuclideanSpace ℝ (Fin n))
    {K : Finset (Fin n → ℤ)} (hK : ∀ s, interpIndex h x + latticeIndicator s ∈ K) :
    interp h v x = ∑ k ∈ K, (∏ i, latticeHat (x i / h - k i)) • v k := by
  classical
  have hinj : Set.InjOn (fun s : Finset (Fin n) ↦ interpIndex h x + latticeIndicator s)
      (Finset.univ : Finset (Finset (Fin n))) :=
    ((add_right_injective _).comp latticeIndicator_injective).injOn
  rw [interp_def, ← Finset.sum_subset (s₁ := Finset.univ.image
      fun s : Finset (Fin n) ↦ interpIndex h x + latticeIndicator s),
    Finset.sum_image hinj]
  · exact Finset.sum_congr rfl fun s _ ↦ by rw [prod_latticeHat_interpIndex_add]
  · intro k hk
    obtain ⟨s, -, rfl⟩ := Finset.mem_image.1 hk
    exact hK s
  · intro k _ hk
    rw [prod_latticeHat_eq_zero h x fun s hs ↦ hk (Finset.mem_image.2 ⟨s, by simp, hs⟩),
      zero_smul]

/-- **Continuity of the interpolant.** The multilinear interpolant of any lattice function is
continuous. -/
theorem continuous_interp [TopologicalSpace E] [ContinuousAdd E] [ContinuousSMul ℝ E]
    (h : ℝ) (v : (Fin n → ℤ) → E) : Continuous (interp h v) := by
  classical
  refine continuous_iff_continuousAt.2 fun x₀ ↦ ?_
  set K : Finset (Fin n → ℤ) := Fintype.piFinset fun i ↦
    Finset.Icc (interpIndex h x₀ i - 1) (interpIndex h x₀ i + 2)
  have hnear : ∀ᶠ x in nhds x₀, ∀ i, |x i / h - x₀ i / h| < 1 := by
    refine Filter.eventually_all.2 fun i ↦ ?_
    have hc : Continuous fun x : EuclideanSpace ℝ (Fin n) ↦ x i / h - x₀ i / h := by fun_prop
    exact hc.continuousAt.eventually (isOpen_lt continuous_abs continuous_const |>.mem_nhds
      (by simp))
  have heq : interp h v =ᶠ[nhds x₀] fun x ↦ ∑ k ∈ K, (∏ i, latticeHat (x i / h - k i)) • v k := by
    filter_upwards [hnear] with x hx
    refine interp_eq_sum_latticeHat h v x fun s ↦ Fintype.mem_piFinset.2 fun i ↦ ?_
    have hj := Finset.mem_Icc.1 (interpIndex_mem_Icc_of_abs_lt (hx i))
    have hind : latticeIndicator s i = 0 ∨ latticeIndicator s i = 1 := by
      simp only [latticeIndicator_apply]
      split_ifs <;> simp
    rw [Finset.mem_Icc, Pi.add_apply]
    omega
  refine ContinuousAt.congr ?_ heq.symm
  exact (continuous_finsetSum _ fun k _ ↦ (continuous_finsetProd _ fun i _ ↦
    continuous_latticeHat.comp (by fun_prop)).smul continuous_const).continuousAt

end TauCeti.SymmetricHyperbolic.LatticeGrid
