/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.IsotropicSplitting
public import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.QuasiReflection
import TauCeti.Algebra.Star.SelfAdjoint
import TauCeti.Data.Matrix.Mul

/-!
# Levi lifts of quasi-reflections as products of unipotent elements

Let `D` be an isotropic splitting of a hermitian matrix `A` over `A₀` along one hyperbolic plane
(`p = Unit`), over a commutative ring `R` with involution in which `2` is invertible, and `j` a
unit with `star j = -j`. The unipotent elements `n(c, b)` of `D` fix the isotropic line of `k`,
and those of the swapped splitting `D.swap` fix the line of `l`.

For a quasi-reflection `ρ` of `A₀` (`Matrix.unitaryGroupOf.quasiReflection`), a product of three
unipotent elements, of `D.swap`, of `D` and of `D.swap`, maps the line of `k` to itself and has
block `ρ` on the core; the Levi decomposition
(`TauCeti.IsotropicSplitting.exists_eq_unipotent_mul_levi`) then shows that `ρ` has a Levi lift
`m(t, ρ)`, for some `t ∈ GL_1(R)`, that is a product of four unipotent elements.

Over a field the involution is then not the identity, as `star j = -j ≠ j`, so quasi-reflections
generate the core group `U(A₀)` (`Matrix.unitaryGroupOf.eq_top_of_quasiReflection_mem`, Witt).
Hence every element of `U(A₀)` has a Levi lift in each subgroup of `U(A)` containing the unipotent
elements of `D` and of `D.swap`: the subgroup they generate meets the Levi subgroup in a subgroup
that projects onto `U(A₀)`.

## Main results

* `TauCeti.IsotropicSplitting.exists_levi_quasiReflection_eq_unipotent_mul`: every
  quasi-reflection `ρ` of `A₀` has a Levi lift `m(t, ρ)` that is a product of unipotent elements of
  `D`, `D.swap`, `D` and `D.swap`.
* `TauCeti.IsotropicSplitting.exists_levi_mem_of_unipotent_mem`: over a field, every element `γ`
  of `U(A₀)` has a Levi lift `m(t, γ)` in each subgroup containing the unipotent elements of `D`
  and of `D.swap`.

## Attribution

Adapted from `New.Exchange.exists_radical_prod_actsOnFrame_quasiReflection` and
`New.Exchange.exists_torus_mul_quasiReflection_fixes` in
`src/Lib/SiegelWeil/Formula/StrongApproximation.lean` of leanprover-community/riemann-hypothesis
(https://github.com/leanprover-community/riemann-hypothesis, commit `bc0e48a9c6`, Apache 2.0; it
descends from https://github.com/lsernau/grh-lean), where the three radical elements are adelic.
Here they are rational, with different parameters. `exists_levi_mem_of_unipotent_mem` is the
subgroup argument of `New.Exchange.exists_torus_mul_rational_fixes` in the same file: the core
elements with a Levi lift in a subgroup containing the radical elements form a subgroup, which
contains the quasi-reflections and so, by Witt's theorem, is the whole core group. There the
subgroup is that of the rational points whose cuts fix a function; here it is arbitrary.
-/

public section

noncomputable section

open Matrix

namespace TauCeti

namespace IsotropicSplitting

variable {n n₀ p : Type*} [Fintype n] [DecidableEq n] [Fintype n₀] [DecidableEq n₀] [Fintype p]
  [DecidableEq p]

section CommRing

variable {R : Type*} [CommRing R] [StarRing R] [Invertible (2 : R)] {j : Rˣ}
  (hj : star (j : R) = -j) {A : Matrix n n R} {A₀ : Matrix n₀ n₀ R}

/-- The frame `k` under the product `n'(c₁, j Z₁) n(0, -j Y) n'(c₃, j Z₃)` of unipotent elements
of `D.swap`, `D` and `D.swap` with prescribed corners; the middle factor is the shear by `Y`. -/
private theorem swap_unipotent_mul_unipotent_mul_swap_unipotent_mul_k
    (D : IsotropicSplitting A A₀ p) {c₁ c₃ : Matrix n₀ p R} {Z₁ Y Z₃ : Matrix p p R}
    (h₁ : Z₁ + Z₁ᴴ = c₁ᴴ * A₀ * c₁) (hY : Yᴴ = -Y) (h₃ : Z₃ + Z₃ᴴ = c₃ᴴ * A₀ * c₃) :
    (((D.swap.unipotent hj c₁ ((j : R) • Z₁) * D.unipotent hj 0 (-((j : R) • Y)) *
        D.swap.unipotent hj c₃ ((j : R) • Z₃) : unitaryGroupOf A) : GL n R) : Matrix n n R) * D.k =
      D.k * (1 - Y * Z₃) - D.ι * (c₁ * (1 - Y * Z₃) + c₃) -
        D.l * (Z₁ * (1 - Y * Z₃) + c₁ᴴ * A₀ * c₃ + Z₃) := by
  rw [← D.shear_eq_unipotent hj hY]
  have h1k := D.swap.unipotent_smul_mul_l hj h₁
  have h1ι := D.swap.unipotent_mul_ι hj c₁ ((j : R) • Z₁)
  have h1l := D.swap.unipotent_mul_k hj c₁ ((j : R) • Z₁)
  have h3k := D.swap.unipotent_smul_mul_l hj h₃
  simp only [swap_k, swap_l, swap_ι] at h1k h1ι h1l h3k
  simp only [Subgroup.coe_mul, Units.val_mul, Matrix.mul_assoc, h3k, Matrix.mul_sub,
    Matrix.mul_add, Matrix.sub_mul, Matrix.add_mul, Matrix.mul_one, shear_mul_k,
    Matrix.mul_mul_of_mul_eq (D.shear_mul_ι Y hY), Matrix.mul_mul_of_mul_eq (D.shear_mul_l Y hY),
    h1k, Matrix.mul_mul_of_mul_eq h1k, Matrix.mul_mul_of_mul_eq h1ι,
    Matrix.mul_mul_of_mul_eq h1l]
  abel

/-- The core block of the product `n'(c₁, b₁) n(0, -j Y) n'(c₃, b₃)` of unipotent elements of
`D.swap`, `D` and `D.swap` is `1 - c₁ Y c₃ᴴ A₀`; the middle factor is the shear by `Y`. -/
private theorem ιCoord_swap_unipotent_mul_unipotent_mul_swap_unipotent_mul_ι
    (D : IsotropicSplitting A A₀ p) (c₁ c₃ : Matrix n₀ p R) (b₁ b₃ : Matrix p p R)
    {Y : Matrix p p R} (hY : Yᴴ = -Y) :
    D.ιCoord * (((D.swap.unipotent hj c₁ b₁ * D.unipotent hj 0 (-((j : R) • Y)) *
        D.swap.unipotent hj c₃ b₃ : unitaryGroupOf A) : GL n R) : Matrix n n R) * D.ι =
      1 - c₁ * (Y * (c₃ᴴ * A₀)) := by
  rw [← D.shear_eq_unipotent hj hY]
  have h1k := D.swap.unipotent_mul_l hj c₁ b₁
  have h1ι := D.swap.unipotent_mul_ι hj c₁ b₁
  have h1l := D.swap.unipotent_mul_k hj c₁ b₁
  have h3ι := D.swap.unipotent_mul_ι hj c₃ b₃
  simp only [swap_k, swap_l, swap_ι] at h1k h1ι h1l h3ι
  simp only [Subgroup.coe_mul, Units.val_mul, Matrix.mul_assoc, h3ι, Matrix.mul_add,
    Matrix.mul_sub, Matrix.add_mul, Matrix.sub_mul, shear_mul_ι,
    Matrix.mul_mul_of_mul_eq (D.shear_mul_l Y hY), h1ι, Matrix.mul_mul_of_mul_eq h1k,
    Matrix.mul_mul_of_mul_eq h1l, ιCoord_mul_ι, ιCoord_mul_ι_mul, ιCoord_mul_l_mul,
    ιCoord_mul_k_mul]
  abel

omit [DecidableEq n₀] [Invertible (2 : R)] in
/-- For the column `vc` of a vector `v`, the `1 × 1` matrix `vcᴴ A₀ vc` is the scalar
`⟨v, v⟩ = star v ⬝ᵥ A₀ *ᵥ v`. -/
private theorem conjTranspose_replicateCol_mul_mul_replicateCol (v : n₀ → R) :
    (replicateCol Unit v)ᴴ * A₀ * replicateCol Unit v =
      (star v ⬝ᵥ A₀ *ᵥ v) • (1 : Matrix Unit Unit R) := by
  rw [Matrix.mul_assoc]
  ext
  simp [conjTranspose_replicateCol, ← replicateCol_mulVec, dotProduct]

omit [DecidableEq n₀] [Invertible (2 : R)] in
/-- For the column `vc` of a vector `v`, the rank-one matrix `vc (vcᴴ A₀)` is
`vecMulVec v (star v ᵥ* A₀)`. -/
private theorem replicateCol_mul_conjTranspose_replicateCol_mul (v : n₀ → R) :
    replicateCol Unit v * ((replicateCol Unit v)ᴴ * A₀) = vecMulVec v (star v ᵥ* A₀) := by
  rw [vecMulVec_eq Unit, replicateRow_vecMul, conjTranspose_replicateCol]

omit [Invertible (2 : R)] in
include hj in
/-- For a unit `σ`, `star (j (star σ)⁻¹) = -j σ⁻¹`. -/
private theorem star_val_mul_inv_star (σ : Rˣ) : star ((j : R) * ↑(star σ)⁻¹) = -j * ↑σ⁻¹ := by
  rw [star_mul', hj, ← Units.coe_star_inv, star_star, mul_comm]

/-- **Every quasi-reflection has a Levi lift that is a product of four unipotent elements.** For
a splitting `D` along one hyperbolic plane and a quasi-reflection `ρ` of `A₀`, there is
`t ∈ GL_1(R)` such that the Levi element `m(t, ρ)` is a product of a unipotent element of `D`, one
of `D.swap`, one of `D` and one of `D.swap`. -/
theorem exists_levi_quasiReflection_eq_unipotent_mul (D : IsotropicSplitting A A₀ Unit)
    (v : n₀ → R) (σ : Rˣ) (hσ : (σ : R) + star (σ : R) = star v ⬝ᵥ A₀ *ᵥ v) :
    ∃ (t : GL Unit R) (c c₁ c₃ : Matrix n₀ Unit R) (b b₁ b₂ b₃ : Matrix Unit Unit R),
      D.levi (t, unitaryGroupOf.quasiReflection D.isHermitian_core v σ hσ) =
        D.unipotent hj c b * D.swap.unipotent hj c₁ b₁ * D.unipotent hj 0 b₂ *
          D.swap.unipotent hj c₃ b₃ := by
  -- Plan: for `α = j (star σ)⁻¹` and the column `vc` of `v`, the product
  -- `g = n'(vc, j Z₁) n(0, -j Y) n'(-α vc, j Z₃)` sends `k` to `k α` and has core block `ρ`, so the
  -- Levi decomposition writes it as `n(c, b) m(t, ρ)`.
  have hN := conjTranspose_replicateCol_mul_mul_replicateCol (A₀ := A₀) v
  have hvv := replicateCol_mul_conjTranspose_replicateCol_mul (A₀ := A₀) v
  set vc := replicateCol Unit v
  set α : R := j * ↑(star σ)⁻¹
  have hα : star α = -j * ↑σ⁻¹ := star_val_mul_inv_star hj σ
  have hαS : α * star (σ : R) = j := by rw [mul_assoc, ← Units.coe_star, Units.inv_mul, mul_one]
  -- The inverse of the skew-adjoint unit `j` is skew-adjoint.
  have hj' : star (↑j⁻¹ : R) = -↑j⁻¹ :=
    skewAdjoint.mem_iff.mp (Units.inv_mem_skewAdjoint (skewAdjoint.mem_iff.mpr hj))
  -- The scalar corners and their conditions: `Z₁` and `Z₃` for the columns `vc` and `-α vc`,
  -- and the skew-hermitian shear `Y`.
  set Z₁ : Matrix Unit Unit R := ((σ : R) + j) • 1
  set Y : Matrix Unit Unit R := (↑j⁻¹ : R) • 1
  set Z₃ : Matrix Unit Unit R := ((j : R) - α * j) • 1
  have h₁ : Z₁ + Z₁ᴴ = vcᴴ * A₀ * vc := by
    simp only [hN, Z₁, conjTranspose_smul, conjTranspose_one, ← add_smul, ← hσ, star_add, hj]
    ring_nf
  have hY : Yᴴ = -Y := by simp only [Y, conjTranspose_smul, conjTranspose_one, hj', neg_smul]
  have h₃ : Z₃ + Z₃ᴴ = ((-α) • vc)ᴴ * A₀ * ((-α) • vc) := by
    simp only [Z₃, conjTranspose_smul, conjTranspose_one, ← add_smul, Matrix.smul_mul,
      Matrix.mul_smul, hN, smul_smul]
    congr 1
    rw [← hσ, star_sub, star_mul', star_neg, hα, hj]
    linear_combination ((j : R) * α) * σ.inv_mul + ((j : R) * ↑σ⁻¹) * hαS
  -- The frame `k`: `g k = k α`, as `1 - Y Z₃ = α` and the coefficient of `l` vanishes.
  have hYZ : 1 - Y * Z₃ = α • (1 : Matrix Unit Unit R) := by
    rw [show (1 : Matrix Unit Unit R) - Y * Z₃ = (1 - ↑j⁻¹ * ((j : R) - α * j)) • 1 by
      rw [sub_smul, one_smul]
      simp only [Y, Z₃, Matrix.smul_mul, Matrix.one_mul, smul_smul]]
    congr 1
    linear_combination (α - 1) * j.inv_mul
  have hZ : Z₁ * (α • (1 : Matrix Unit Unit R)) + vcᴴ * A₀ * ((-α) • vc) + Z₃ = 0 := by
    simp only [Z₁, Z₃, Matrix.mul_smul, Matrix.mul_one, hN, smul_smul, ← add_smul, ← hσ]
    convert zero_smul R (1 : Matrix Unit Unit R) using 2
    linear_combination (-1 : R) * hαS
  obtain ⟨c, b, x, hu, -, hx⟩ := D.exists_eq_unipotent_mul_levi hj _
    ((swap_unipotent_mul_unipotent_mul_swap_unipotent_mul_k hj D h₁ hY h₃).trans <| by
      rw [hYZ, hZ, Matrix.mul_smul vc, Matrix.mul_one, neg_smul, add_neg_cancel, Matrix.mul_zero,
        Matrix.mul_zero, sub_zero, sub_zero])
  -- The core block: `1 - vc Y (-α vc)ᴴ A₀ = 1 - σ⁻¹ vc vcᴴ A₀`, the matrix of `ρ`.
  have hx' : x = (x.1, unitaryGroupOf.quasiReflection D.isHermitian_core v σ hσ) := by
    refine Prod.ext rfl (unitaryGroupOf.ext (hx.trans ?_))
    rw [ιCoord_swap_unipotent_mul_unipotent_mul_swap_unipotent_mul_ι hj D _ _ _ _ hY,
      unitaryGroupOf.val_quasiReflection, ← hvv]
    congr 1
    simp only [Y, conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul,
      star_neg, hα]
    congr 1
    linear_combination (↑σ⁻¹ : R) * j.inv_mul
  -- Solve `g = n(c, b) m(t, ρ)` for `m(t, ρ)`.
  refine ⟨x.1, -c, vc, (-α) • vc, -b, (j : R) • Z₁, -((j : R) • Y), (j : R) • Z₃, ?_⟩
  rw [← hx', ← unipotent_inv, eq_inv_mul_of_mul_eq hu.symm]
  simp only [mul_assoc]

end CommRing

section Field

variable {K : Type*} [Field K] [StarRing K] [Invertible (2 : K)] {j : Kˣ}
  (hj : star (j : K) = -j) {A : Matrix n n K} {A₀ : Matrix n₀ n₀ K}

/-- **Levi lifts in the subgroup generated by the unipotent radicals.** Over a field, let `D` be a
splitting along one hyperbolic plane and `H` a subgroup of `U(A)` containing the unipotent elements
of `D` and of `D.swap`. Then every element `γ` of the core group `U(A₀)` has a Levi lift
`m(t, γ)` in `H`, for some `t ∈ GL_1(K)`. -/
theorem exists_levi_mem_of_unipotent_mem (D : IsotropicSplitting A A₀ Unit)
    {H : Subgroup (unitaryGroupOf A)} (hH : ∀ c b, D.unipotent hj c b ∈ H)
    (hH' : ∀ c b, D.swap.unipotent hj c b ∈ H) (γ : unitaryGroupOf A₀) :
    ∃ t : GL Unit K, D.levi (t, γ) ∈ H := by
  -- The involution is not the identity: `star j = -j ≠ j`, as `2` and `j` are invertible.
  have hK : ∃ z : K, star z ≠ z := ⟨j, fun h ↦ j.ne_zero <| by
    linear_combination (⅟2 : K) * (hj - h) -
      (j : K) * (invOf_two_add_invOf_two : (⅟2 : K) + ⅟2 = 1)⟩
  -- The core elements with a Levi lift in `H` form a subgroup containing the quasi-reflections.
  have hΓ : (H.comap D.levi).map (MonoidHom.snd ..) = ⊤ :=
    unitaryGroupOf.eq_top_of_quasiReflection_mem hK D.isHermitian_core D.isUnit_core
      fun v σ hσ ↦ by
        obtain ⟨t, c, c₁, c₃, b, b₁, b₂, b₃, h⟩ :=
          D.exists_levi_quasiReflection_eq_unipotent_mul hj v σ hσ
        refine Subgroup.mem_map.2 ⟨(t, _), Subgroup.mem_comap.2 ?_, rfl⟩
        rw [h]
        exact mul_mem (mul_mem (mul_mem (hH c b) (hH' c₁ b₁)) (hH 0 b₂)) (hH' c₃ b₃)
  obtain ⟨⟨t, γ'⟩, ht, rfl⟩ := Subgroup.mem_map.1 (hΓ ▸ Subgroup.mem_top γ)
  exact ⟨t, Subgroup.mem_comap.1 ht⟩

end Field

end IsotropicSplitting

end TauCeti
