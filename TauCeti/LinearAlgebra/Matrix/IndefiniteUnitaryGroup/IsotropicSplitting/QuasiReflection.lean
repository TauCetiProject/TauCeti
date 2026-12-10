/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.IsotropicSplitting
public import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.QuasiReflection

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

Over a field whose involution is not the identity, quasi-reflections generate the core group
`U(A₀)` (`Matrix.unitaryGroupOf.eq_top_of_quasiReflection_mem`, Witt). So every element of `U(A₀)`
has a Levi lift in each subgroup of `U(A)` containing the unipotent elements of `D` and of
`D.swap`: the subgroup they generate meets the Levi subgroup in a subgroup that projects onto
`U(A₀)`.

## Main results

* `TauCeti.IsotropicSplitting.exists_levi_quasiReflection_eq_unipotent_mul`: every
  quasi-reflection `ρ` of `A₀` has a Levi lift `m(t, ρ)` that is a product of unipotent elements of
  `D`, `D.swap`, `D` and `D.swap`.
* `TauCeti.IsotropicSplitting.exists_levi_mem_of_unipotent_mem`: over a field with a nontrivial
  involution, every element `γ` of `U(A₀)` has a Levi lift `m(t, γ)` in each subgroup containing
  the unipotent elements of `D` and of `D.swap`.

## Attribution

Adapted from `New.Exchange.exists_radical_prod_actsOnFrame_quasiReflection` and
`New.Exchange.exists_torus_mul_quasiReflection_fixes` in
`src/Lib/SiegelWeil/Formula/StrongApproximation.lean` of leanprover-community/riemann-hypothesis
(https://github.com/leanprover-community/riemann-hypothesis, commit `bc0e48a9c6`, Apache 2.0; it
descends from https://github.com/lsernau/grh-lean), where the three radical elements are adelic.
Here they are rational, with different parameters.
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

omit [StarRing R] [Invertible (2 : R)] in
/-- A frame identity `M F = E` in right-associated form `M (F X) = E X`. -/
private theorem mul_mul_of_mul_eq {l m o q : Type*} [Fintype m] [Fintype o] {M : Matrix l m R}
    {F : Matrix m o R} {E : Matrix l o R} (h : M * F = E) (X : Matrix o q R) :
    M * (F * X) = E * X := by
  rw [← Matrix.mul_assoc, h]

/-- The frame `k` under the product `n'(c₁, j Z₁) n(0, j Y) n'(c₃, j Z₃)` of unipotent elements
of `D.swap`, `D` and `D.swap` with prescribed corners. -/
private theorem swap_unipotent_mul_unipotent_mul_swap_unipotent_mul_k
    (D : IsotropicSplitting A A₀ p) {c₁ c₃ : Matrix n₀ p R} {Z₁ Y Z₃ : Matrix p p R}
    (h₁ : Z₁ + Z₁ᴴ = c₁ᴴ * A₀ * c₁) (h₂ : Y + Yᴴ = 0) (h₃ : Z₃ + Z₃ᴴ = c₃ᴴ * A₀ * c₃) :
    (((D.swap.unipotent hj c₁ ((j : R) • Z₁) * D.unipotent hj 0 ((j : R) • Y) *
        D.swap.unipotent hj c₃ ((j : R) • Z₃) : unitaryGroupOf A) : GL n R) : Matrix n n R) * D.k =
      D.k * (1 + Y * Z₃) - D.ι * (c₁ * (1 + Y * Z₃) + c₃) -
        D.l * (Z₁ * (1 + Y * Z₃) + c₁ᴴ * A₀ * c₃ + Z₃) := by
  have h1k := D.swap.unipotent_smul_mul_l hj h₁
  have h1ι := D.swap.unipotent_mul_ι hj c₁ ((j : R) • Z₁)
  have h1l := D.swap.unipotent_mul_k hj c₁ ((j : R) • Z₁)
  have h2l := D.unipotent_smul_mul_l hj (c := 0) (Z := Y) (by simpa using h₂)
  have h2ι := D.unipotent_mul_ι hj 0 ((j : R) • Y)
  have h2k := D.unipotent_mul_k hj 0 ((j : R) • Y)
  have h3k := D.swap.unipotent_smul_mul_l hj h₃
  simp only [swap_k, swap_l, swap_ι, conjTranspose_zero, Matrix.zero_mul, Matrix.mul_zero,
    add_zero, sub_zero] at h1k h1ι h1l h2l h2ι h3k
  simp only [Subgroup.coe_mul, Units.val_mul, Matrix.mul_assoc, h3k, Matrix.mul_sub,
    Matrix.mul_add, Matrix.sub_mul, Matrix.add_mul, Matrix.mul_one, h2k, mul_mul_of_mul_eq h2ι,
    mul_mul_of_mul_eq h2l, h1k, mul_mul_of_mul_eq h1k, mul_mul_of_mul_eq h1ι,
    mul_mul_of_mul_eq h1l]
  abel

/-- The core block of the product `n'(c₁, j Z₁) n(0, j Y) n'(c₃, j Z₃)` of unipotent elements of
`D.swap`, `D` and `D.swap` is `1 + c₁ Y c₃ᴴ A₀`. -/
private theorem ιCoord_swap_unipotent_mul_unipotent_mul_swap_unipotent_mul_ι
    (D : IsotropicSplitting A A₀ p) (c₁ c₃ : Matrix n₀ p R) (b₁ b₃ : Matrix p p R)
    {Y : Matrix p p R} (h₂ : Y + Yᴴ = 0) :
    D.ιCoord * (((D.swap.unipotent hj c₁ b₁ * D.unipotent hj 0 ((j : R) • Y) *
        D.swap.unipotent hj c₃ b₃ : unitaryGroupOf A) : GL n R) : Matrix n n R) * D.ι =
      1 + c₁ * (Y * (c₃ᴴ * A₀)) := by
  have h1k := D.swap.unipotent_mul_l hj c₁ b₁
  have h1ι := D.swap.unipotent_mul_ι hj c₁ b₁
  have h1l := D.swap.unipotent_mul_k hj c₁ b₁
  have h2l := D.unipotent_smul_mul_l hj (c := 0) (Z := Y) (by simpa using h₂)
  have h2ι := D.unipotent_mul_ι hj 0 ((j : R) • Y)
  have h3ι := D.swap.unipotent_mul_ι hj c₃ b₃
  simp only [swap_k, swap_l, swap_ι, conjTranspose_zero, Matrix.zero_mul, Matrix.mul_zero,
    add_zero, sub_zero] at h1k h1ι h1l h2l h2ι h3ι
  simp only [Subgroup.coe_mul, Units.val_mul, Matrix.mul_assoc, h3ι, Matrix.mul_add,
    Matrix.mul_sub, Matrix.sub_mul, h2ι, mul_mul_of_mul_eq h2l, h1ι, mul_mul_of_mul_eq h1k,
    mul_mul_of_mul_eq h1l, ιCoord_mul_ι, ιCoord_mul_ι_mul, ιCoord_mul_l_mul, ιCoord_mul_k_mul]
  abel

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
  set N := star v ⬝ᵥ A₀ *ᵥ v
  set vc := replicateCol Unit v
  have hN : vcᴴ * A₀ * vc = N • 1 := by
    rw [Matrix.mul_assoc]
    ext
    simp [vc, N, conjTranspose_replicateCol, ← replicateCol_mulVec, dotProduct]
  have hvv : vc * (vcᴴ * A₀) = vecMulVec v (star v ᵥ* A₀) := by
    rw [vecMulVec_eq Unit, replicateRow_vecMul, conjTranspose_replicateCol]
  -- The torus part `α = j (star σ)⁻¹` and the scalar corners `Z₁`, `Y`, `Z₃`.
  set α : R := j * ↑(star σ)⁻¹
  have hσσ : (↑(star σ)⁻¹ : R) * star (σ : R) = 1 := by rw [← Units.coe_star]; exact Units.inv_mul _
  have hα : star α = -j * ↑σ⁻¹ := by rw [star_mul', hj, ← Units.coe_star_inv, star_star, mul_comm]
  have hj' : star (↑j⁻¹ : R) = -↑j⁻¹ := by
    rw [← Units.coe_star_inv, show star j = -j from Units.ext (by rw [Units.coe_star, hj,
      Units.val_neg]), inv_neg, Units.val_neg]
  set Z₁ : Matrix Unit Unit R := ((σ : R) + j) • 1
  set Y : Matrix Unit Unit R := (-↑j⁻¹ : R) • 1
  set Z₃ : Matrix Unit Unit R := ((j : R) - α * j) • 1
  have hαS : α * star (σ : R) = j := by rw [mul_assoc, hσσ, mul_one]
  have h₁ : Z₁ + Z₁ᴴ = vcᴴ * A₀ * vc := by
    simp only [hN, Z₁, conjTranspose_smul, conjTranspose_one, ← add_smul, ← hσ, star_add, hj]
    ring_nf
  have h₂ : Y + Yᴴ = 0 := by ext; simp [Y, hj']
  have h₃ : Z₃ + Z₃ᴴ = ((-α) • vc)ᴴ * A₀ * ((-α) • vc) := by
    simp only [Z₃, conjTranspose_smul, conjTranspose_one, ← add_smul, Matrix.smul_mul,
      Matrix.mul_smul, hN, smul_smul]
    congr 1
    rw [← hσ, star_sub, star_mul', star_neg, hα, hj]
    linear_combination ((j : R) * α) * σ.inv_mul + ((j : R) * ↑σ⁻¹) * hαS
  have hYZ : 1 + Y * Z₃ = α • (1 : Matrix Unit Unit R) := by
    ext; simp [Y, Z₃]; linear_combination (α - 1) * j.inv_mul
  have hZ : Z₁ * (α • (1 : Matrix Unit Unit R)) + vcᴴ * A₀ * ((-α) • vc) + Z₃ = 0 := by
    simp only [Z₁, Z₃, Matrix.mul_smul, Matrix.mul_one, hN, smul_smul, ← add_smul, ← hσ]
    convert zero_smul R (1 : Matrix Unit Unit R) using 2
    linear_combination (-1 : R) * hαS
  obtain ⟨c, b, x, hu, -, hx⟩ := D.exists_eq_unipotent_mul_levi hj _
    ((swap_unipotent_mul_unipotent_mul_swap_unipotent_mul_k hj D h₁ h₂ h₃).trans <| by
      rw [hYZ, hZ, Matrix.mul_smul vc, Matrix.mul_one, neg_smul, add_neg_cancel, Matrix.mul_zero,
        Matrix.mul_zero, sub_zero, sub_zero])
  have hx' : x = (x.1, unitaryGroupOf.quasiReflection D.isHermitian_core v σ hσ) := by
    refine Prod.ext rfl (unitaryGroupOf.ext (hx.trans ?_))
    rw [ιCoord_swap_unipotent_mul_unipotent_mul_swap_unipotent_mul_ι hj D _ _ _ _ h₂,
      unitaryGroupOf.val_quasiReflection, ← hvv, sub_eq_add_neg, ← neg_smul]
    simp only [Y, conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul,
      star_neg, hα]
    congr 2
    linear_combination (-↑σ⁻¹ : R) * j.inv_mul
  refine ⟨x.1, -c, vc, (-α) • vc, -b, (j : R) • Z₁, (j : R) • Y, (j : R) • Z₃, ?_⟩
  rw [← hx', ← unipotent_inv, eq_inv_mul_of_mul_eq hu.symm]
  simp only [mul_assoc]

end CommRing

section Field

variable {K : Type*} [Field K] [StarRing K] [Invertible (2 : K)] {j : Kˣ}
  (hj : star (j : K) = -j) {A : Matrix n n K} {A₀ : Matrix n₀ n₀ K}

/-- **Levi lifts in the subgroup generated by the unipotent radicals.** Over a field whose
involution is not the identity, let `D` be a splitting along one hyperbolic plane and `H` a
subgroup of `U(A)` containing the unipotent elements of `D` and of `D.swap`. Then every element `γ`
of the core group `U(A₀)` has a Levi lift `m(t, γ)` in `H`, for some `t ∈ GL_1(K)`. -/
theorem exists_levi_mem_of_unipotent_mem (hK : ∃ z : K, star z ≠ z)
    (D : IsotropicSplitting A A₀ Unit) {H : Subgroup (unitaryGroupOf A)}
    (hH : ∀ c b, D.unipotent hj c b ∈ H) (hH' : ∀ c b, D.swap.unipotent hj c b ∈ H)
    (γ : unitaryGroupOf A₀) : ∃ t : GL Unit K, D.levi (t, γ) ∈ H := by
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
