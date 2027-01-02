/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.BilinearForm.Enriques.IsotropicTenSequence

/-!
# Intersection coordinates of an isotropic 10-sequence

The pairings with the ten isotropic vectors and their integral third sum `δ`
recover each lattice vector and express its square as a difference of squares.
These coordinates characterize the sequence as the isotropic vectors of height three,
so the stabilizer of `δ` acts on the sequence.

## References

* I. Dolgachev, *A brief introduction to Enriques surfaces*, §3.
-/

public section

open Module Submodule

namespace LinearMap.BilinForm.IsotropicTenSequence

variable {M : Type*} [AddCommGroup M] {B : LinearMap.BilinForm ℤ M} (s : IsotropicTenSequence B)

/-- The isotropic vectors as elements of the lattice of the sequence. -/
def latticeF (i : Fin 10) : s.lattice := ⟨s.f i, s.f_mem_lattice i⟩

/-- The integral third of the sum, as an element of the lattice of the sequence. -/
def latticeDelta : s.lattice := ⟨s.δ, s.δ_mem_lattice⟩

@[simp]
theorem coe_latticeF (i : Fin 10) : (s.latticeF i : M) = s.f i := (rfl)

@[simp]
theorem coe_latticeDelta : (s.latticeDelta : M) = s.δ := (rfl)

/-- The ten isotropic vectors are distinct in the sequence lattice. -/
theorem latticeF_injective : Function.Injective s.latticeF := by
  intro i j he
  have h : s.f i = s.f j := by simpa using congrArg Subtype.val he
  by_contra hn
  simpa [h] using s.apply_f_f_of_ne hn

/-- The defining sum relation inside the sequence lattice. -/
theorem three_smul_latticeDelta : (3 : ℤ) • s.latticeDelta = ∑ i, s.latticeF i :=
  Subtype.ext (by simp [s.three_smul_δ])

/-! ### Intersection coordinates -/

/-- The sum of the ten intersection numbers is three times the height. -/
theorem sum_apply_f (x : M) : ∑ i, B x (s.f i) = 3 * B x s.δ := by
  rw [← map_sum, ← three_smul_δ, map_smul, smul_eq_mul]

/-- Recover a vector in the sequence lattice from its intersection numbers. -/
theorem eq_smul_δ_sub_sum {x : M} (hx : x ∈ s.lattice) :
    x = B x s.δ • s.δ - ∑ i, B x (s.f i) • s.f i := by
  rw [lattice_def] at hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    rcases hx with rfl | ⟨j, rfl⟩
    · simp only [apply_δ_δ, apply_δ_f, ← Finset.smul_sum, ← three_smul_δ]
      abel
    · have h (i : Fin 10) :
          B (s.f j) (s.f i) • s.f i = s.f i - if j = i then s.f i else 0 := by
        by_cases hj : j = i <;> simp [s.apply_f_f, hj]
      simp [h, Finset.sum_sub_distrib, s.three_smul_δ]
  | zero => simp
  | add x y _ _ hx hy =>
    simp only [map_add, LinearMap.add_apply, add_smul, Finset.sum_add_distrib]
    rw [add_sub_add_comm, ← hx, ← hy]
  | smul a x _ hx =>
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum,
      ← smul_sub, ← hx]

/-- In height and intersection coordinates the form is Lorentzian. -/
theorem apply_eq_mul_sub_sum {y : M} (hy : y ∈ s.lattice) (x : M) :
    B x y = B x s.δ * B y s.δ - ∑ i, B x (s.f i) * B y (s.f i) := by
  conv_lhs => rw [s.eq_smul_δ_sub_sum hy]
  simp only [map_sub, map_sum, map_smul, smul_eq_mul, mul_comm]

/-- The restriction to the sequence lattice is symmetric even if the ambient form is not. -/
theorem isSymm_restrict_lattice : (B.restrict s.lattice).IsSymm := by
  refine ⟨fun x y ↦ ?_⟩
  simp only [restrict_apply, domRestrict_apply, s.apply_eq_mul_sub_sum x.property,
    s.apply_eq_mul_sub_sum y.property, mul_comm]

/-- The orthogonal complement of `δ` in the sequence lattice is negative semidefinite. -/
theorem apply_self_nonpos_of_apply_δ_eq_zero {x : M} (hx : x ∈ s.lattice) (h : B x s.δ = 0) :
    B x x ≤ 0 := by
  rw [s.apply_eq_mul_sub_sum hx, h, zero_mul, sub_nonpos]
  exact Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _

/-- The restricted form is nonpositive on the orthogonal complement of `latticeDelta`. -/
theorem apply_self_nonpos_of_apply_latticeDelta_eq_zero (y : s.lattice)
    (hy : (B.restrict s.lattice) y s.latticeDelta = 0) : (B.restrict s.lattice) y y ≤ 0 := by
  simp only [restrict_apply, domRestrict_apply, coe_latticeDelta] at hy ⊢
  exact s.apply_self_nonpos_of_apply_δ_eq_zero y.property hy

/-- The only isotropic vector orthogonal to `δ` in the sequence lattice is zero. -/
theorem eq_zero_of_apply_δ_eq_zero {x : M} (hx : x ∈ s.lattice) (h : B x s.δ = 0)
    (hxx : B x x = 0) : x = 0 := by
  have hs : ∑ i, B x (s.f i) * B x (s.f i) = 0 := by
    rw [s.apply_eq_mul_sub_sum hx, h, zero_mul, zero_sub, neg_eq_zero] at hxx
    exact hxx
  have hd (i : Fin 10) : B x (s.f i) = 0 :=
    mul_self_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
      mul_self_nonneg _).mp hs i (Finset.mem_univ i))
  rw [s.eq_smul_δ_sub_sum hx]
  simp [h, hd]

/-- A lattice vector of nonnegative square and positive height has height at least three. -/
theorem three_le_apply_δ {x : M} (hx : x ∈ s.lattice) (hxx : 0 ≤ B x x)
    (h : 0 < B x s.δ) : 3 ≤ B x s.δ := by
  have hle : ∑ i, B x (s.f i) ≤ ∑ i, B x (s.f i) * B x (s.f i) :=
    Finset.sum_le_sum fun _ _ ↦ by rw [← sq]; exact Int.le_self_sq _
  rw [sum_apply_f] at hle
  rw [s.apply_eq_mul_sub_sum hx] at hxx
  exact le_of_mul_le_mul_right (hle.trans (sub_nonneg.mp hxx)) h

/-- The ten vectors of the sequence are exactly the isotropic vectors of height three. -/
theorem mem_range_f_iff {x : M} (hx : x ∈ s.lattice) :
    x ∈ Set.range s.f ↔ B x x = 0 ∧ B x s.δ = 3 := by
  refine ⟨by rintro ⟨i, rfl⟩; simp, fun ⟨hxx, h⟩ ↦ ?_⟩
  have hs : ∑ i, B x (s.f i) * B x (s.f i) = 9 := by
    rw [s.apply_eq_mul_sub_sum hx, h] at hxx
    omega
  obtain ⟨i, hi⟩ : ∃ i, B x (s.f i) = 0 := by
    by_contra! hn
    have hle : ∑ _i : Fin 10, (1 : ℤ) ≤ ∑ i, B x (s.f i) * B x (s.f i) :=
      Finset.sum_le_sum fun i _ ↦ Int.add_one_le_of_lt (mul_self_pos.mpr (hn i))
    simp [hs] at hle
  have hi' : B (s.f i) x = 0 := by
    simpa [hi] using s.isSymm_restrict_lattice.eq (s.latticeF i) ⟨x, hx⟩
  refine ⟨i, sub_eq_zero.mp (s.eq_zero_of_apply_δ_eq_zero (sub_mem (s.f_mem_lattice i) hx)
    (by simp [h]) ?_)⟩
  simp [hi, hi', hxx]

end LinearMap.BilinForm.IsotropicTenSequence
