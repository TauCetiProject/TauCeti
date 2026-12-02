/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.Adeles.SaturatedLattice
import TauCeti.LinearAlgebra.Matrix.Range
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.FrameSaturation

/-!
# Primitive bases of saturated adelic lattices

If `B` is a basis matrix for the saturation defined by `H`, then an integral vector
in the column space of `H * B` has integral coordinates in `H * B`. Thus `H * B`
has an integral left inverse. This is the primitivity needed for complementary
Gram determinant comparisons over the integral adeles.
-/

public section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing Matrix
open scoped NumberField.AdeleRing

namespace NumberField.FiniteAdeleRing

/-- A basis matrix `B` for the saturation of `U` with respect to `H` has an integral left
inverse after applying `H`. -/
theorem exists_integral_leftInverse_mul_of_span_col_eq_saturatedLattice
    {E κ ι n : Type*} [Field E] [NumberField E] [Fintype κ] [Fintype ι] [Finite n]
    [DecidableEq n] {U : Submodule E (κ → E)} {H : Matrix ι κ 𝔸ᶠ[E]}
    {B : Matrix κ n 𝔸ᶠ[E]} (hB : ∃ L : Matrix n κ 𝔸ᶠ[E], L * B = 1)
    (hspan : Submodule.span (integralAdeles (𝓞 E) E) (Set.range B.col) = saturatedLattice U H) :
    ∃ L : Matrix n ι 𝔸ᶠ[E], (∀ i j, L i j ∈ integralAdeles (𝓞 E) E) ∧ L * (H * B) = 1 := by
  let : Fintype n := Fintype.ofFinite n
  obtain ⟨L, hL⟩ := hB
  have hcol j : B.col j ∈ saturatedLattice U H :=
    hspan ▸ Submodule.subset_span (Set.mem_range_self j)
  apply IsDedekindDomain.FiniteAdeleRing.exists_mul_eq_one_of_reflects_integrality (H * B)
  · intro i j
    simpa only [← col_mul_eq_mulVec_col, col_apply] using (mem_saturatedLattice.1 (hcol j)).2 i
  intro v hv
  let T : Submodule 𝔸ᶠ[E] (κ → 𝔸ᶠ[E]) := Submodule.span 𝔸ᶠ[E]
    ((fun (x : κ → E) i ↦ algebraMap E 𝔸ᶠ[E] (x i)) '' (U : Set (κ → E)))
  have hT (j : n) : B.col j ∈ T := (mem_saturatedLattice.1 (hcol j)).1
  have hBv : B *ᵥ v ∈ T := by
    rw [mulVec_eq_sum]
    exact T.sum_mem fun j _ ↦ by
      simpa only [op_smul_eq_smul, Matrix.col] using T.smul_mem (v j) (hT j)
  have hmem : B *ᵥ v ∈ saturatedLattice U H :=
    mem_saturatedLattice.2 ⟨hBv, fun i ↦ by simpa only [mulVec_mulVec] using hv i⟩
  rw [← hspan, ← Fintype.range_linearCombination] at hmem
  obtain ⟨c, hc⟩ := hmem
  rw [linearCombination_col_eq_mulVec] at hc
  have hvc := congrArg (L *ᵥ ·) hc
  rw [mulVec_mulVec, mulVec_mulVec, hL, one_mulVec, one_mulVec] at hvc
  exact fun j ↦ (congrFun hvc j) ▸ (c j).property

end NumberField.FiniteAdeleRing
