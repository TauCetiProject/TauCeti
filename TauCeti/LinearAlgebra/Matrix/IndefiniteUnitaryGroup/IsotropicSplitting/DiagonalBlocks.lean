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

private noncomputable def blockPair (g : D.parabolic) : GL p R × unitaryGroupOf A₀ :=
    have hk := (D.mem_parabolic_iff.mp g.property).choose_spec
    (IsUnit.unit (a := D.kCoord * ((g.val : GL n R) : Matrix n n R) * D.k)
      (by rw [D.kCoord_mul_mul_k_of_mul_k hk]; exact Units.isUnit _),
      unitaryGroupOf.ofMatrix D.isUnit_core _ (D.core_mem_of_mul_k g.val hk))

private theorem val_blockPair_fst (g : D.parabolic) :
    ((D.blockPair g).1 : Matrix p p R) = D.kCoord * ((g.val : GL n R) : Matrix n n R) * D.k :=
  IsUnit.unit_spec _

private theorem val_blockPair_snd (g : D.parabolic) :
    (((D.blockPair g).2 : GL n₀ R) : Matrix n₀ n₀ R) =
      D.ιCoord * ((g.val : GL n R) : Matrix n n R) * D.ι :=
  unitaryGroupOf.val_ofMatrix _ _ _

/-- The two independent diagonal blocks of the parabolic, on the frame and on its orthogonal
quotient. The remaining diagonal block is determined by the frame action. -/
noncomputable def diagonalBlocks : D.parabolic →* GL p R × unitaryGroupOf A₀ :=
  MonoidHom.mk' D.blockPair fun g h ↦ by
    obtain ⟨a, ha⟩ := D.mem_parabolic_iff.mp g.property
    obtain ⟨b, hb⟩ := D.mem_parabolic_iff.mp h.property
    set G := ((g.val : GL n R) : Matrix n n R)
    set H := ((h.val : GL n R) : Matrix n n R)
    refine Prod.ext (Units.ext ?_) (unitaryGroupOf.ext ?_)
    · simp only [Prod.fst_mul, Units.val_mul, val_blockPair_fst, Subgroup.coe_mul]
      rw [D.kCoord_mul_mul_k_of_mul_k ha, D.kCoord_mul_mul_k_of_mul_k hb]
      apply D.kCoord_mul_mul_k_of_mul_k
      rw [Matrix.mul_assoc, hb, ← Matrix.mul_assoc, ha, Matrix.mul_assoc]
    · simp only [Prod.snd_mul, Subgroup.coe_mul, Units.val_mul, val_blockPair_snd]
      have hz (X : Matrix p n₀ R) : D.ιCoord * (G * (D.k * X)) = 0 := by
        rw [← Matrix.mul_assoc G, ha, Matrix.mul_assoc D.k, ιCoord_mul_k_mul]
      rw [Matrix.mul_assoc D.ιCoord, Matrix.mul_assoc G H, D.mul_ι_of_mul_k h.val hb]
      simp only [Matrix.mul_add, hz, zero_add, Matrix.mul_assoc, G]

private theorem diagonalBlocks_apply (g : D.parabolic) :
    D.diagonalBlocks g = D.blockPair g := by
  rw [diagonalBlocks, MonoidHom.mk'_apply]

@[simp] theorem val_diagonalBlocks_fst (g : D.parabolic) :
    ((D.diagonalBlocks g).1 : Matrix p p R) =
      D.kCoord * ((g.val : GL n R) : Matrix n n R) * D.k := by
  rw [diagonalBlocks_apply, val_blockPair_fst]

@[simp] theorem val_diagonalBlocks_snd (g : D.parabolic) :
    (((D.diagonalBlocks g).2 : GL n₀ R) : Matrix n₀ n₀ R) =
      D.ιCoord * ((g.val : GL n R) : Matrix n n R) * D.ι := by
  rw [diagonalBlocks_apply, val_blockPair_snd]

/-- Reading the diagonal blocks recovers both parameters of a Levi element. -/
@[simp] theorem diagonalBlocks_levi (x : GL p R × unitaryGroupOf A₀) :
    D.diagonalBlocks ⟨D.levi x, D.levi_mem_parabolic x⟩ = x := by
  refine Prod.ext (Units.ext ?_) (unitaryGroupOf.ext ?_) <;>
    simp only [val_diagonalBlocks_fst, val_diagonalBlocks_snd, Matrix.mul_assoc,
      levi_mul_k, levi_mul_ι, kCoord_mul_k_mul, ιCoord_mul_ι_mul]

/-- With two invertible and a skew unit `j`, the identity fibre consists precisely of the
elements `D.unipotent hj c b`. -/
theorem diagonalBlocks_eq_one_iff [Invertible (2 : R)] {j : Rˣ} (hj : star (j : R) = -j)
    (g : D.parabolic) :
    D.diagonalBlocks g = 1 ↔
      ∃ (c : Matrix n₀ p R) (b : Matrix p p R), g.val = D.unipotent hj c b := by
  have he : D.diagonalBlocks g = 1 ↔
      ((D.diagonalBlocks g).1 : Matrix p p R) = 1 ∧
      (((D.diagonalBlocks g).2 : GL n₀ R) : Matrix n₀ n₀ R) = 1 :=
    ⟨fun h ↦ by rw [h]; exact ⟨rfl, rfl⟩,
      fun h ↦ Prod.ext (Units.ext h.1) (unitaryGroupOf.ext h.2)⟩
  rw [he, D.exists_eq_unipotent_iff hj, val_diagonalBlocks_fst, val_diagonalBlocks_snd]
  refine and_congr_left' ?_
  obtain ⟨a, ha⟩ := D.mem_parabolic_iff.mp g.property
  simp only [D.kCoord_mul_mul_k_of_mul_k ha]
  constructor
  · intro h
    rw [ha, h, Matrix.mul_one]
  · intro h
    exact (D.kCoord_mul_mul_k_of_mul_k ha).symm.trans
      (by rw [Matrix.mul_assoc, h, kCoord_mul_k])

/-- The diagonal blocks of each parametrized element `D.unipotent hj c b` are the identity. -/
@[simp] theorem diagonalBlocks_unipotent [Invertible (2 : R)] {j : Rˣ}
    (hj : star (j : R) = -j) (c : Matrix n₀ p R) (b : Matrix p p R) :
    D.diagonalBlocks ⟨D.unipotent hj c b, D.unipotent_mem_parabolic hj c b⟩ = 1 :=
  (D.diagonalBlocks_eq_one_iff hj _).2 ⟨c, b, rfl⟩

/-- **The Levi elements meet the unipotent elements only in the identity**: if the Levi element
of `x` is a unipotent element `D.unipotent hj c b`, then `x = 1`. -/
theorem eq_one_of_levi_eq_unipotent [Invertible (2 : R)] {j : Rˣ} (hj : star (j : R) = -j)
    {x : GL p R × unitaryGroupOf A₀} {c : Matrix n₀ p R} {b : Matrix p p R}
    (h : D.levi x = D.unipotent hj c b) : x = 1 :=
  (D.diagonalBlocks_levi x).symm.trans
    ((congrArg D.diagonalBlocks (Subtype.ext h)).trans (D.diagonalBlocks_unipotent hj c b))

end TauCeti.IsotropicSplitting
