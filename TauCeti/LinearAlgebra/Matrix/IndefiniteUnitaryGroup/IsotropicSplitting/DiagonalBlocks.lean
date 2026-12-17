/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.IsotropicSplitting

/-!
# Diagonal blocks of an isotropic stabilizer

The frame and core actions entering the zero-term law of the mixed model compose separately.
In splitting coordinates the core is a subquotient: the image of a
core vector may have a frame component, but that component never contributes to the next core
coordinate. This gives a homomorphism without choosing a unipotent parameter or dividing by two.
-/

public section

open Matrix

namespace TauCeti.IsotropicSplitting

variable {R : Type*} [CommRing R] [StarRing R]
  {n n₀ p : Type*} [Fintype n] [Fintype n₀] [Fintype p]
  [DecidableEq n] [DecidableEq n₀] [DecidableEq p]
  {A : Matrix n n R} {A₀ : Matrix n₀ n₀ R} (D : IsotropicSplitting A A₀ p)

omit [DecidableEq n] in
/-- The frame coordinate recovers the matrix of an action preserving the frame. -/
theorem kCoord_mul_mul_k_of_mul_k {G : Matrix n n R} {a : Matrix p p R}
    (hk : G * D.k = D.k * a) : D.kCoord * G * D.k = a := by
  rw [Matrix.mul_assoc, hk, kCoord_mul_k_mul]

/-- The core of a parabolic element has no component along the opposite frame. -/
theorem mul_ι_of_mem_parabolic {g : unitaryGroupOf A} (hg : g ∈ D.parabolic) :
    ((g : GL n R) : Matrix n n R) * D.ι =
      D.k * (D.kCoord * ((g : GL n R) : Matrix n n R) * D.ι) +
      D.ι * (D.ιCoord * ((g : GL n R) : Matrix n n R) * D.ι) := by
  obtain ⟨a, ha⟩ := D.mem_parabolic_iff.mp hg
  have h := D.k_mul_kCoord_mul_add_ι_mul_ιCoord_mul_add_l_mul_lCoord_mul
    (((g : GL n R) : Matrix n n R) * D.ι)
  rw [← Matrix.mul_assoc D.lCoord, D.lCoord_mul_of_mul_k g a ha,
    Matrix.mul_assoc _ D.lCoord, lCoord_mul_ι, Matrix.mul_zero, Matrix.mul_zero, add_zero,
    ← Matrix.mul_assoc D.kCoord, ← Matrix.mul_assoc D.ιCoord] at h
  exact h.symm

/-- The two independent diagonal blocks of the parabolic, on the frame and on its orthogonal
quotient. The remaining diagonal block is determined by the frame action. -/
noncomputable def diagonalBlocks : D.parabolic →* Matrix p p R × Matrix n₀ n₀ R where
  toFun g := (D.kCoord * ((g.val : GL n R) : Matrix n n R) * D.k,
    D.ιCoord * ((g.val : GL n R) : Matrix n n R) * D.ι)
  map_one' := by simp
  map_mul' g h := by
    obtain ⟨a, ha⟩ := D.mem_parabolic_iff.mp g.property
    obtain ⟨b, hb⟩ := D.mem_parabolic_iff.mp h.property
    set G := ((g.val : GL n R) : Matrix n n R)
    set H := ((h.val : GL n R) : Matrix n n R)
    -- Reduce the product projections and the coercion of the subgroup product.
    apply Prod.ext
    · change D.kCoord * (G * H) * D.k =
        D.kCoord * G * D.k * (D.kCoord * H * D.k)
      rw [D.kCoord_mul_mul_k_of_mul_k ha, D.kCoord_mul_mul_k_of_mul_k hb]
      apply D.kCoord_mul_mul_k_of_mul_k
      rw [Matrix.mul_assoc, hb, ← Matrix.mul_assoc, ha, Matrix.mul_assoc]
    · change D.ιCoord * (G * H) * D.ι =
        D.ιCoord * G * D.ι * (D.ιCoord * H * D.ι)
      rw [Matrix.mul_assoc, Matrix.mul_assoc, D.mul_ι_of_mem_parabolic h.property,
        Matrix.mul_add, ← Matrix.mul_assoc G, ha]
      simp only [Matrix.mul_assoc, Matrix.mul_add, ιCoord_mul_k_mul, zero_add, H]

/-- Evaluate the block homomorphism in the splitting coordinates. -/
@[simp low] theorem diagonalBlocks_apply (g : D.parabolic) :
    D.diagonalBlocks g = (D.kCoord * ((g.val : GL n R) : Matrix n n R) * D.k,
      D.ιCoord * ((g.val : GL n R) : Matrix n n R) * D.ι) := by rfl

/-- Reading the diagonal blocks recovers both parameters of a Levi element. -/
@[simp] theorem diagonalBlocks_levi (x : GL p R × unitaryGroupOf A₀) :
    D.diagonalBlocks ⟨D.levi x, D.levi_mem_parabolic x⟩ =
      ((x.1 : Matrix p p R), ((x.2 : GL n₀ R) : Matrix n₀ n₀ R)) := by
  simp only [diagonalBlocks_apply, Matrix.mul_assoc,
    levi_mul_k, levi_mul_ι]
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, kCoord_mul_k, ιCoord_mul_ι,
    Matrix.one_mul, Matrix.one_mul]

/-- The fibre over the identity consists precisely of the unipotent elements. -/
theorem diagonalBlocks_eq_one_iff [Invertible (2 : R)] {j : Rˣ} (hj : star (j : R) = -j)
    (g : D.parabolic) :
    D.diagonalBlocks g = 1 ↔
      ∃ (c : Matrix n₀ p R) (b : Matrix p p R), g.val = D.unipotent hj c b := by
  rw [D.exists_eq_unipotent_iff hj, diagonalBlocks_apply, Prod.ext_iff]
  refine and_congr_left' ?_
  obtain ⟨a, ha⟩ := D.mem_parabolic_iff.mp g.property
  simp only [D.kCoord_mul_mul_k_of_mul_k ha, Prod.fst_one]
  constructor
  · intro h
    rw [ha, h, Matrix.mul_one]
  · intro h
    exact (D.kCoord_mul_mul_k_of_mul_k ha).symm.trans
      (by rw [Matrix.mul_assoc, h, kCoord_mul_k])

/-- Unipotent elements act trivially on both diagonal blocks. -/
@[simp] theorem diagonalBlocks_unipotent [Invertible (2 : R)] {j : Rˣ}
    (hj : star (j : R) = -j) (c : Matrix n₀ p R) (b : Matrix p p R) :
    D.diagonalBlocks ⟨D.unipotent hj c b, D.unipotent_mem_parabolic hj c b⟩ = 1 :=
  (D.diagonalBlocks_eq_one_iff hj _).2 ⟨c, b, rfl⟩

end TauCeti.IsotropicSplitting
