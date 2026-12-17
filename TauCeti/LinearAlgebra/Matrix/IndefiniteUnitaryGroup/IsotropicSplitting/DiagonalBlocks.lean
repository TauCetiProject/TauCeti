/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.IsotropicSplitting

/-!
# Diagonal blocks of an isotropic stabilizer

The frame and core actions entering the zero-term law of the mixed model (Weil representations
§5.6) compose separately. In splitting coordinates the core is a subquotient: the image of a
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
    apply Prod.ext
    · change D.kCoord * (G * H) * D.k =
        D.kCoord * G * D.k * (D.kCoord * H * D.k)
      rw [Matrix.mul_assoc, Matrix.mul_assoc, hb, ← Matrix.mul_assoc G,
        ← Matrix.mul_assoc D.kCoord, Matrix.mul_assoc D.kCoord H, hb,
        ← Matrix.mul_assoc D.kCoord D.k, kCoord_mul_k, Matrix.one_mul, ← Matrix.mul_assoc D.kCoord]
    · change D.ιCoord * (G * H) * D.ι =
        D.ιCoord * G * D.ι * (D.ιCoord * H * D.ι)
      rw [Matrix.mul_assoc, Matrix.mul_assoc,
        ← D.k_mul_kCoord_mul_add_ι_mul_ιCoord_mul_add_l_mul_lCoord_mul (H * D.ι),
        ← Matrix.mul_assoc D.lCoord, D.lCoord_mul_of_mul_k h.val b hb,
        Matrix.mul_assoc _ D.lCoord, lCoord_mul_ι, Matrix.mul_zero, Matrix.mul_zero, add_zero,
        Matrix.mul_add, ← Matrix.mul_assoc G,
        ha, Matrix.mul_add, ← Matrix.mul_assoc D.ιCoord (D.k * _), ← Matrix.mul_assoc D.ιCoord D.k,
        ιCoord_mul_k, Matrix.zero_mul, Matrix.zero_mul, zero_add]
      simp only [Matrix.mul_assoc]

/-- Reading the diagonal blocks recovers both parameters of a Levi element. -/
@[simp] theorem diagonalBlocks_levi (x : GL p R × unitaryGroupOf A₀) :
    D.diagonalBlocks ⟨D.levi x, D.levi_mem_parabolic x⟩ =
      ((x.1 : Matrix p p R), ((x.2 : GL n₀ R) : Matrix n₀ n₀ R)) := by
  simp only [diagonalBlocks, MonoidHom.coe_mk, OneHom.coe_mk, Matrix.mul_assoc,
    levi_mul_k, levi_mul_ι]
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, kCoord_mul_k, ιCoord_mul_ι,
    Matrix.one_mul, Matrix.one_mul]

/-- The fibre over the identity consists precisely of the unipotent elements. -/
theorem diagonalBlocks_eq_one_iff [Invertible (2 : R)] {j : Rˣ} (hj : star (j : R) = -j)
    (g : D.parabolic) :
    D.diagonalBlocks g = 1 ↔
      ∃ (c : Matrix n₀ p R) (b : Matrix p p R), g.val = D.unipotent hj c b := by
  rw [D.exists_eq_unipotent_iff hj, Prod.ext_iff]
  refine and_congr_left' ?_
  change D.kCoord * ((g.val : GL n R) : Matrix n n R) * D.k = 1 ↔
    ((g.val : GL n R) : Matrix n n R) * D.k = D.k
  obtain ⟨a, ha⟩ := D.mem_parabolic_iff.mp g.property
  rw [Matrix.mul_assoc]
  constructor
  · intro h
    rw [ha, ← Matrix.mul_assoc, kCoord_mul_k, Matrix.one_mul] at h
    rw [ha, h, Matrix.mul_one]
  · intro h
    rw [h, kCoord_mul_k]

end TauCeti.IsotropicSplitting
