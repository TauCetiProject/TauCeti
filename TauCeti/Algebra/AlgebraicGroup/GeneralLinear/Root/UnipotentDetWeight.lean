/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Unipotent.DetWeight
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Adjoint.Classification

/-!
# The character `2ρ_P` for the parabolic subgroups of the general linear group

Let `ψ` be a cocharacter of the diagonal torus of `GL_n`, with dynamic parabolic subgroup `P`. The
weights of the torus on the Lie algebra of the unipotent radical of `P` are the characters
`e_i - e_j` with `⟨e_i - e_j, ψ⟩ > 0`, each with multiplicity one, so the character `2ρ_P` is the
sum of these `e_i - e_j`. For `GL₂` and the upper triangular Borel subgroup it is `e_0 - e_1`, with
value `a / d` at `diag(a, d)`, and for the lower triangular Borel subgroup it is `e_1 - e_0`.

## Main results

* `TauCeti.GeneralLinear.unipotentDetWeight_diagonalTorus`: the character `2ρ_P` for `GL_n`.
* `TauCeti.GeneralLinear.unipotentDetWeight_diagonalTorus_fin_two`: the case of a Borel subgroup of
  `GL₂`.

## References

* J. S. Milne, *Algebraic Groups* (2017), Chapter 21.
-/

public section

namespace TauCeti.GeneralLinear

universe u

variable {k : Type u} [Field k] {n : ℕ}

/-- **The character `2ρ_P` for `GL_n`** is the product of the characters `e_i - e_j`, written
multiplicatively, over the pairs `(i, j)` with `⟨e_i - e_j, ψ⟩ > 0`. -/
theorem unipotentDetWeight_diagonalTorus
    (ψ : Multiplicative (ULift.{u} (Fin n) →₀ ℤ) →* Multiplicative ℤ) :
    (diagonalTorusCoordinateMap (R := k) (N := n)).hom.unipotentDetWeight ψ =
      ∏ p : Fin n × Fin n with 0 < DiagonalizableGroup.pairing (matrixUnitWeight p.1 p.2) ψ,
        matrixUnitWeight p.1 p.2 := by
  classical
  let s : Finset (Fin n × Fin n) :=
    {p | 0 < DiagonalizableGroup.pairing (matrixUnitWeight.{u} p.1 p.2) ψ}
  have hs (p) (hp : p ∈ s) : p.1 ≠ p.2 := by
    intro h
    simp [s, h] at hp
  rw [BialgHom.unipotentDetWeight_eq_prod (s := s.image fun p ↦ matrixUnitWeight p.1 p.2),
    Finset.prod_image]
  · refine Finset.prod_congr rfl fun p hp ↦ ?_
    rw [finrank_adjointWeightSpace_matrixUnitWeight_eq_one (hs p hp), pow_one]
  · intro p _ q hq h
    exact Prod.ext_iff.mpr ((matrixUnitWeight_eq_matrixUnitWeight_iff (hs q hq) p.1 p.2).mp h)
  · intro χ hχ hpos
    obtain ⟨i, j, -, rfl⟩ := (mem_nontrivialAdjointWeights_diagonalTorus_iff χ).mp hχ
    exact Finset.mem_image.mpr ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos⟩, rfl⟩
  · intro χ hχ
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hχ
    exact (Finset.mem_filter.mp hp).2

/-- **The character `2ρ_B` for a Borel subgroup `B` of `GL₂`** containing the diagonal torus is
`e_i - e_j`, where `(i, j)` is the pair with `⟨e_i - e_j, ψ⟩ > 0`: it is `(0, 1)` for the upper
triangular matrices and `(1, 0)` for the lower triangular matrices. -/
theorem unipotentDetWeight_diagonalTorus_fin_two
    {ψ : Multiplicative (ULift.{u} (Fin 2) →₀ ℤ) →* Multiplicative ℤ} {i j : Fin 2}
    (h : 0 < DiagonalizableGroup.pairing (matrixUnitWeight i j) ψ) :
    (diagonalTorusCoordinateMap (R := k) (N := 2)).hom.unipotentDetWeight ψ =
      matrixUnitWeight i j := by
  have hij : i ≠ j := by
    rintro rfl
    simp at h
  rw [unipotentDetWeight_diagonalTorus]
  convert Finset.prod_singleton (fun p : Fin 2 × Fin 2 ↦ matrixUnitWeight.{u} p.1 p.2) (i, j)
  ext ⟨a, b⟩
  have hab : (a = i ∧ b = j) ∨ (a = j ∧ b = i) ∨ a = b := by lia
  rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | rfl
  · simpa using h
  · have hneg : DiagonalizableGroup.pairing (matrixUnitWeight a b) ψ =
        -DiagonalizableGroup.pairing (matrixUnitWeight b a) ψ := by
      rw [← matrixUnitWeight_inv b a, DiagonalizableGroup.pairing_inv_left]
    simpa [hneg, hij.symm] using h.le
  · simpa using fun h₁ h₂ ↦ hij (h₁.symm.trans h₂)

end TauCeti.GeneralLinear
