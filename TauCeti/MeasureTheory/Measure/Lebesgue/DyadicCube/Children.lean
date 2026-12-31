/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.Lebesgue.DyadicCube

/-!
# The children of a dyadic cube

The immediate children of a dyadic cube in `ι → ℝ` are indexed by choosing one of two
halves in each coordinate. Their indices form `TauCeti.dyadicChildIndices m`, a finite set
of cardinality `2 ^ Fintype.card ι`. These cubes partition the parent exactly, including its
half-open boundary convention, and all have the same Lebesgue measure.

The finite partition describes a generation of the Euclidean dyadic filtration as a
`2 ^ Fintype.card ι`-ary split. Integrals over the parent are finite sums over its children;
its average is the arithmetic mean of their averages.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, §3.1, pp. 168–170 (dyadic and Paley–Walsh filtrations).
-/

public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace TauCeti

variable {ι : Type*} [Fintype ι] {k : ℤ} {m n : ι → ℤ}

/-- The indices of the immediate children of a dyadic cube at index `m`: each coordinate
is either `2 * m i` or `2 * m i + 1`. -/
def dyadicChildIndices (m : ι → ℤ) : Finset (ι → ℤ) := by
  classical
  exact Fintype.piFinset fun i ↦ {2 * m i, 2 * m i + 1}

/-- An index is a child index exactly when halving each coordinate and rounding down gives
the parent index. -/
@[simp]
theorem mem_dyadicChildIndices : n ∈ dyadicChildIndices m ↔ ∀ i, n i / 2 = m i := by
  classical
  rw [dyadicChildIndices, Fintype.mem_piFinset]
  refine forall_congr' fun i ↦ ?_
  rw [Finset.mem_insert, Finset.mem_singleton]
  omega

/-- The child indices are parametrized by the binary choices `ε : ι → Fin 2`, where `ε i`
selects the lower or upper half in coordinate `i`. -/
theorem dyadicChildIndices_eq_image [DecidableEq ι] (m : ι → ℤ) :
    dyadicChildIndices m =
      Finset.univ.image fun ε : ι → Fin 2 ↦ fun i ↦ 2 * m i + (ε i : ℕ) := by
  have h := Fintype.piFinset_image (fun i (e : Fin 2) ↦ 2 * m i + (e : ℕ)) fun _ ↦ Finset.univ
  rw [Fintype.piFinset_univ] at h
  rw [← h]
  ext n
  simp only [dyadicChildIndices, Fintype.mem_piFinset, Finset.univ_fin2, Finset.image_insert,
    Finset.image_singleton, Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one, add_zero]

/-- In dimension `d`, a dyadic cube has exactly `2 ^ d` child indices. -/
@[simp]
theorem card_dyadicChildIndices (m : ι → ℤ) :
    (dyadicChildIndices m).card = 2 ^ Fintype.card ι := by
  classical
  have h (i : ι) : ({2 * m i, 2 * m i + 1} : Finset ℤ).card = 2 :=
    Finset.card_pair (by omega)
  simp only [dyadicChildIndices, Fintype.card_piFinset, h, Finset.prod_const, Finset.card_univ]

/-- A cube of the immediately finer level lies in a given parent exactly when its index
is one of the parent's child indices. -/
theorem dyadicCube_subset_parent_iff :
    dyadicCube k n ⊆ dyadicCube (k + 1) m ↔ n ∈ dyadicChildIndices m := by
  rw [mem_dyadicChildIndices]
  constructor
  · intro h i
    obtain ⟨x, hx⟩ := dyadicCube_nonempty k n
    have hp := mem_dyadicCube.1 (h hx)
    rw [dyadicIndex_add_one, mem_dyadicCube.1 hx] at hp
    exact congrFun hp i
  · intro h x hx
    rw [mem_dyadicCube, dyadicIndex_add_one, mem_dyadicCube.1 hx]
    exact funext h

/-- A dyadic cube is the disjoint union of the cubes indexed by its child indices. -/
theorem dyadicCube_eq_biUnion_children (k : ℤ) (m : ι → ℤ) :
    dyadicCube (k + 1) m = ⋃ n ∈ dyadicChildIndices m, dyadicCube k n := by
  rw [dyadicCube_eq_biUnion_dyadicCube_subset (by omega : k ≤ k + 1) m]
  simp only [mem_ofPred_eq, dyadicCube_subset_parent_iff]

/-- The integral of a nonnegative function over a parent cube is the finite sum of its
integrals over the children, for every measure. -/
theorem setLIntegral_dyadicCube_eq_sum_children {μ : Measure (ι → ℝ)} (k : ℤ)
    (m : ι → ℤ) (f : (ι → ℝ) → ℝ≥0∞) :
    ∫⁻ x in dyadicCube (k + 1) m, f x ∂μ =
      ∑ n ∈ dyadicChildIndices m, ∫⁻ x in dyadicCube k n, f x ∂μ := by
  classical
  rw [dyadicCube_eq_biUnion_children]
  exact lintegral_biUnion_finset (fun _ _ _ _ h ↦ disjoint_dyadicCube.2 h)
    (fun n _ ↦ measurableSet_dyadicCube k n) f

/-- The Bochner integral over a parent cube is the finite sum of the integrals over its
children. Integrability is required only on the parent. -/
theorem _root_.MeasureTheory.IntegrableOn.setIntegral_dyadicCube_eq_sum_children
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure (ι → ℝ)} {f : (ι → ℝ) → E}
    (hf : IntegrableOn f (dyadicCube (k + 1) m) μ) :
    ∫ x in dyadicCube (k + 1) m, f x ∂μ =
      ∑ n ∈ dyadicChildIndices m, ∫ x in dyadicCube k n, f x ∂μ := by
  classical
  rw [dyadicCube_eq_biUnion_children]
  exact integral_biUnion_finset _ (fun n _ ↦ measurableSet_dyadicCube k n)
    (fun _ _ _ _ h ↦ disjoint_dyadicCube.2 h)
    (fun _ hn ↦ hf.mono_set (dyadicCube_subset_parent_iff.2 hn))

/-- The Lebesgue average of a nonnegative function over a dyadic cube is the arithmetic
mean of its averages over the `2 ^ d` children. No integrability assumption is needed. -/
theorem setLAverage_dyadicCube_eq_inv_mul_sum_children (k : ℤ) (m : ι → ℤ)
    (f : (ι → ℝ) → ℝ≥0∞) :
    ⨍⁻ x in dyadicCube (k + 1) m, f x ∂volume =
      ((2 : ℝ≥0∞) ^ Fintype.card ι)⁻¹ *
        ∑ n ∈ dyadicChildIndices m, ⨍⁻ x in dyadicCube k n, f x ∂volume := by
  classical
  simp_rw [setLAverage_eq]
  rw [setLIntegral_dyadicCube_eq_sum_children, volume_dyadicCube_add_one k 0 m]
  simp_rw [div_eq_mul_inv]
  rw [ENNReal.mul_inv (.inl (by positivity)) (.inl (by simp))]
  simp_rw [volume_dyadicCube, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- The Lebesgue Bochner average over a parent cube is the arithmetic mean of the averages
over its children. -/
theorem _root_.MeasureTheory.IntegrableOn.setAverage_dyadicCube_eq_inv_smul_sum_children
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : (ι → ℝ) → E}
    (hf : IntegrableOn f (dyadicCube (k + 1) m) volume) :
    ⨍ x in dyadicCube (k + 1) m, f x ∂volume =
      ((2 : ℝ) ^ Fintype.card ι)⁻¹ •
        ∑ n ∈ dyadicChildIndices m, ⨍ x in dyadicCube k n, f x ∂volume := by
  classical
  simp_rw [setAverage_eq]
  rw [hf.setIntegral_dyadicCube_eq_sum_children]
  have hvol : volume.real (dyadicCube (k + 1) m) =
      (2 : ℝ) ^ Fintype.card ι * volume.real (dyadicCube k (0 : ι → ℤ)) := by
    rw [measureReal_def, volume_dyadicCube_add_one k 0 m, ENNReal.toReal_mul]
    simp [measureReal_def]
  rw [hvol, mul_inv, Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  have hv : volume.real (dyadicCube k n) = volume.real (dyadicCube k (0 : ι → ℤ)) := by
    simp [measureReal_def, volume_dyadicCube]
  simp only [hv, smul_smul]

end TauCeti
