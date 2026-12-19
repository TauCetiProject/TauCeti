/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.InformationTheory.PartitionEntropy.Code
import TauCeti.MeasureTheory.MeasurableSpace.Sigma
import Mathlib.MeasureTheory.Function.Floor

/-!
# Finite labels at each mesh depth

At depth `n`, record the integer part of each shifted coordinate multiplied
by `q^n`. Points with equal labels have close coordinates. Away from the
grid boundaries, small perturbations preserve all coordinates of the label.

See Margulis and Tomanov, *Invariant measures for actions of unipotent
groups over local fields on homogeneous spaces* (1994), Lemma 9.2 and
Proposition 9.3.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace TauCeti

variable {q : ℕ} (hq : 1 < q)

include hq in
/-- A shifted coordinate below two has a grid index below the next power of the base. -/
theorem floor_scaled_lt {x t : ℝ} (hx : x ≤ 1) (ht : t < 1) (n : ℕ) :
    ⌊(x + t) * (q : ℝ) ^ n⌋₊ < q ^ (n + 1) := by
  rw [Nat.floor_lt' (by positivity), Nat.cast_pow, pow_succ']
  have h2 : (2 : ℝ) ≤ q := by exact_mod_cast (show 2 ≤ q from hq)
  exact mul_lt_mul_of_pos_right (by linarith) (by positivity)

/-- Equal grid cells force the shifted coordinates to differ by less than one cell. -/
theorem abs_sub_lt_of_floor_eq {x y t u : ℝ} (hu : 0 < u)
    (hx : 0 ≤ x + t) (hy : 0 ≤ y + t)
    (h : ⌊(y + t) * u⌋₊ = ⌊(x + t) * u⌋₊) :
    |y - x| < u⁻¹ := by
  have hxl := Nat.floor_le (mul_nonneg hx hu.le)
  have hxu := Nat.lt_floor_add_one ((x + t) * u)
  have hyl := Nat.floor_le (mul_nonneg hy hu.le)
  have hyu := Nat.lt_floor_add_one ((y + t) * u)
  rw [h] at hyl hyu
  rw [← one_div, lt_div_iff₀ hu, ← abs_of_pos hu, ← abs_mul, abs_lt]
  constructor <;> linarith

include hq in
/-- A point farther from the grid than its perturbation stays in its cell. -/
theorem floor_eq_of_mesh_margin {x y t r : ℝ} (hx : x ≤ 1) (ht : t < 1) {n : ℕ}
    (h : ∀ i : Fin (q ^ (n + 2)), r ≤ |x + t - i.val / (q : ℝ) ^ n|)
    (hxy : |y - x| < r) :
    ⌊(y + t) * (q : ℝ) ^ n⌋₊ = ⌊(x + t) * (q : ℝ) ^ n⌋₊ := by
  have hp : 0 < (q : ℝ) ^ n := by positivity
  rw [abs_lt] at hxy
  by_cases hneg : x + t < 0
  · have h₀ : r ≤ |x + t| := by simpa using h ⟨0, by positivity⟩
    rw [abs_of_neg hneg] at h₀
    have hy : y + t ≤ 0 := by linarith
    rw [Nat.floor_of_nonpos (mul_nonpos_of_nonpos_of_nonneg hy hp.le),
      Nat.floor_of_nonpos (mul_nonpos_of_nonpos_of_nonneg hneg.le hp.le)]
  have hpos := le_of_not_gt hneg
  let m := ⌊(x + t) * (q : ℝ) ^ n⌋₊
  have hm : m + 1 < q ^ (n + 2) :=
    lt_of_le_of_lt (floor_scaled_lt hq hx ht n)
      (pow_lt_pow_right₀ hq (Nat.lt_succ_self _))
  have h₁ : (m : ℝ) / (q : ℝ) ^ n ≤ x + t :=
    (div_le_iff₀ hp).mpr (Nat.floor_le (mul_nonneg hpos hp.le))
  have h₂ : x + t < ((m : ℝ) + 1) / (q : ℝ) ^ n :=
    (lt_div_iff₀ hp).mpr (Nat.lt_floor_add_one _)
  have h₃ : r ≤ |x + t - m / (q : ℝ) ^ n| := h ⟨m, by omega⟩
  have h₄ : r ≤ |x + t - ((m : ℝ) + 1) / (q : ℝ) ^ n| := by
    simpa only [Nat.cast_add, Nat.cast_one] using h ⟨m + 1, hm⟩
  rw [abs_of_nonneg (sub_nonneg.mpr h₁)] at h₃
  rw [abs_of_neg (sub_neg.mpr h₂)] at h₄
  apply Nat.floor_eq_on_Ico m
  rw [mem_Ico, ← div_le_iff₀ hp, ← lt_div_iff₀ hp]
  constructor <;> linarith

/-- At depth `n` there are at most `q^(n+1)` cells per coordinate. -/
abbrev MeshLabel (q : ℕ) (ι : Type*) := Σ n : ℕ, ι → Fin (q ^ (n + 1))

variable {X ι : Type*} {f : ι → X → ℝ} {t : ι → ℝ}
  (hf : ∀ i x, f i x ∈ Icc (0 : ℝ) 1) (ht : ∀ i, t i ∈ Ioo (0 : ℝ) 1)
  (d : X → ℕ)

/-- The shifted grid observation with variable depth. -/
noncomputable def meshLabel (x : X) : MeshLabel q ι :=
  ⟨d x, fun i ↦ ⟨_, floor_scaled_lt hq (hf i x).2 (ht i).2 (d x)⟩⟩

private theorem meshLabel_ext {y x : MeshLabel q ι} (he : y.1 = x.1)
    (h : ∀ i, (y.2 i).val = (x.2 i).val) : y = x := by
  obtain ⟨ny, cy⟩ := y
  obtain ⟨nx, cx⟩ := x
  change ny = nx at he
  subst ny
  have : cy = cx := funext fun i ↦ Fin.ext (h i)
  rw [this]

/-- A mesh label records the depth and the integer coordinate codes. -/
theorem meshLabel_eq_iff {x y : X} :
    meshLabel hq hf ht d y = meshLabel hq hf ht d x ↔ d y = d x ∧
      ∀ i, ⌊(f i y + t i) * (q : ℝ) ^ d x⌋₊ = ⌊(f i x + t i) * (q : ℝ) ^ d x⌋₊ := by
  constructor
  · intro h
    have he : d y = d x := congrArg Sigma.fst h
    refine ⟨he, fun i ↦ ?_⟩
    have hv := congrArg (fun p : MeshLabel q ι ↦ (p.2 i).val) h
    simp only [meshLabel, he] at hv
    exact hv
  · rintro ⟨he, h⟩
    refine meshLabel_ext he fun i ↦ ?_
    simpa only [meshLabel, he] using h i

/-- With finitely many coordinates, every set of mesh labels is measurable. -/
theorem discreteMeasurableSpace_meshLabel (q : ℕ) (ι : Type*) [Finite ι] :
    DiscreteMeasurableSpace (MeshLabel q ι) :=
  ⟨fun _ ↦ measurableSet_sigma_iff.mpr fun _ ↦ .of_discrete⟩

variable [MeasurableSpace X]

/-- The mesh is measurable for any family of coordinates and any measurable depth. -/
theorem measurable_meshLabel (hm : ∀ i, Measurable (f i)) (hd : Measurable d) :
    Measurable (meshLabel hq hf ht d) := by
  let g (n : ℕ) (x : X) (i : ι) : Fin (q ^ (n + 1)) :=
    ⟨_, floor_scaled_lt hq (hf i x).2 (ht i).2 n⟩
  have hg (n : ℕ) : Measurable (g n) := by
    apply measurable_pi_iff.mpr
    intro i
    apply measurable_to_countable'
    intro k
    have he : (fun x ↦ g n x i) ⁻¹' {k} =
        {x | ⌊(f i x + t i) * (q : ℝ) ^ n⌋₊ = k.val} := by
      ext x
      simp only [mem_preimage, mem_singleton_iff, Fin.ext_iff, g, mem_ofPred_eq]
    rw [he]
    exact measurableSet_eq_fun (((hm i).add measurable_const).mul measurable_const).nat_floor
      measurable_const
  intro s hs
  have he : meshLabel hq hf ht d ⁻¹' s =
      ⋃ n, {x | d x = n} ∩ g n ⁻¹' ((fun v ↦ (⟨n, v⟩ : MeshLabel q ι)) ⁻¹' s) := by
    ext x
    simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_ofPred_eq]
    constructor
    · exact fun hx ↦ ⟨d x, rfl, hx⟩
    · rintro ⟨n, rfl, hx⟩
      exact hx
  rw [he]
  exact MeasurableSet.iUnion fun n ↦ (measurableSet_eq_fun hd measurable_const).inter
    (hg n (measurableSet_sigma_iff.mp hs n))

/-- Integrability of the depth gives finite entropy for the mesh. -/
theorem countablePartitionEntropy_meshLabel_ne_top [Finite ι] {μ : Measure X}
    [IsProbabilityMeasure μ]
    (hm : ∀ i, Measurable (f i)) (hd : Measurable d)
    (hfin : (∫⁻ x, (d x : ℝ≥0∞) ∂μ) ≠ ∞) :
    TauCeti.countablePartitionEntropy μ (meshLabel hq hf ht d) ≠ ∞ := by
  classical
  let := Fintype.ofFinite ι
  have := discreteMeasurableSpace_meshLabel q ι
  apply countablePartitionEntropy_ne_top_of_depth (d := q ^ Fintype.card ι)
    _ (measurable_meshLabel hq hf ht d hm hd) hfin
  intro n
  rw [Fintype.card_fun, Fintype.card_fin, ← pow_mul, ← pow_mul, Nat.mul_comm]

end TauCeti
