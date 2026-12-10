/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.IsotropicSplitting
public import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.QuasiReflection

/-!
# Levi elements of quasi-reflections as products of unipotent elements

Let `D` be an isotropic splitting of a hermitian matrix `A` over `A₀` along one hyperbolic plane
(`p = Unit`), over a field `K` with involution in which `2` is invertible, and `j` a unit with
`star j = -j`. The unipotent elements `n(c, b)` of `D` fix the isotropic line of `k`, and those of
the swapped splitting `D.swap` fix the line of `l`.

For a quasi-reflection `ρ` of `A₀` (`Matrix.unitaryGroupOf.quasiReflection`), a product of three
unipotent elements, of `D.swap`, of `D` and of `D.swap`, maps the line of `k` to itself and has
block `ρ` on the core; the Levi decomposition
(`TauCeti.IsotropicSplitting.exists_eq_unipotent_mul_levi`) then writes a Levi element
`m(t, ρ)` as a product of four unipotent elements. Together with Witt's theorem
(`Matrix.unitaryGroupOf.eq_top_of_quasiReflection_mem`) this shows that the unipotent elements of
`D` and of `D.swap` and the torus reach the whole Levi factor `U(A₀)`.

## Main results

* `TauCeti.IsotropicSplitting.unipotent_smul_mul_l`: with second parameter `j • Z` for a `Z`
  with `Z + Zᴴ = cᴴ A₀ c`, the unipotent element `n(c, j Z)` sends `l` to `l - ι c - k Z`.
* `TauCeti.IsotropicSplitting.exists_levi_quasiReflection_eq`: the Levi element of a
  quasi-reflection, for a suitable torus part, is a product of unipotent elements of `D` and of
  `D.swap`.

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

variable {K : Type*} [Field K] [StarRing K] [Invertible (2 : K)] {j : Kˣ}
  (hj : star (j : K) = -j)
  {n n₀ p : Type*} [Fintype n] [DecidableEq n] [Fintype n₀] [DecidableEq n₀] [Fintype p]
  [DecidableEq p] {A : Matrix n n K} {A₀ : Matrix n₀ n₀ K}

/-- **Unipotent elements with a prescribed corner.** If `Z + Zᴴ = cᴴ A₀ c`, the unipotent element
`n(c, j • Z)` sends the frame `l` to `l - ι c - k Z`. -/
theorem unipotent_smul_mul_l (D : IsotropicSplitting A A₀ p) {c : Matrix n₀ p K}
    {Z : Matrix p p K} (hZ : Z + Zᴴ = cᴴ * A₀ * c) :
    ((D.unipotent hj c ((j : K) • Z) : GL n K) : Matrix n n K) * D.l = D.l - D.ι * c - D.k * Z := by
  have h : (↑j⁻¹ : K) • ((j : K) • Z + -((j : K) • Zᴴ)) = Z - Zᴴ := by
    rw [smul_add, smul_neg, smul_smul, smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one,
      one_smul, one_smul, sub_eq_add_neg]
  rw [unipotent_mul_l, conjTranspose_smul, hj, ← hZ, neg_smul, h,
    show Z - Zᴴ + (Z + Zᴴ) = (2 : K) • Z by module, smul_smul, invOf_mul_self, one_smul]

/-- **The Levi element of a quasi-reflection is a product of unipotent elements.** For a splitting
`D` along one hyperbolic plane and a quasi-reflection `ρ` of `A₀`, there is `t ∈ GL_1(K)` such
that the Levi element `m(t, ρ)` is a product of a unipotent element of `D`, one of `D.swap`, one of
`D` and one of `D.swap`. -/
theorem exists_levi_quasiReflection_eq (D : IsotropicSplitting A A₀ Unit) (v : n₀ → K) (σ : Kˣ)
    (hσ : (σ : K) + star (σ : K) = star v ⬝ᵥ A₀ *ᵥ v) :
    ∃ (t : GL Unit K) (c c₁ c₃ : Matrix n₀ Unit K) (b b₁ b₂ b₃ : Matrix Unit Unit K),
      D.levi (t, unitaryGroupOf.quasiReflection D.isHermitian_core v σ hσ) =
        D.unipotent hj c b * D.swap.unipotent hj c₁ b₁ * D.unipotent hj 0 b₂ *
          D.swap.unipotent hj c₃ b₃ := by
  set N := star v ⬝ᵥ A₀ *ᵥ v
  set vc := replicateCol Unit v
  have hN : vcᴴ * (A₀ * vc) = N • 1 := by
    ext
    simp [vc, N, conjTranspose_replicateCol, ← replicateCol_mulVec, dotProduct]
  have hvv : vc * (vcᴴ * A₀) = vecMulVec v (star v ᵥ* A₀) := by
    rw [vecMulVec_eq Unit, replicateRow_vecMul, conjTranspose_replicateCol]
  have hN' (M : Matrix n Unit K) : M * vcᴴ * A₀ * vc = N • M := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, hN, Matrix.mul_smul, Matrix.mul_one]
  have hσ₀ : star (σ : K) ≠ 0 := star_ne_zero.2 σ.ne_zero
  have hj₀ : (j : K) ≠ 0 := j.ne_zero
  -- The torus part `α` and the corners of the three factors.
  set α : K := j * (star (σ : K))⁻¹
  have hstar_α : star α = -j * (σ : K)⁻¹ := by simp [α, hj, mul_comm]
  set Z₁ : K := σ + j
  set Y : K := -(j : K)⁻¹
  set Z₃ : K := α * (star (σ : K) - j)
  have h₁ : Z₁ • (1 : Matrix Unit Unit K) + (Z₁ • 1)ᴴ = vcᴴ * A₀ * vc := by
    rw [Matrix.mul_assoc, hN]
    ext
    simp [Z₁, N, ← hσ, hj]
    ring
  have h₂ : Y • (1 : Matrix Unit Unit K) + (Y • 1)ᴴ =
      (0 : Matrix n₀ Unit K)ᴴ * A₀ * (0 : Matrix n₀ Unit K) := by
    ext
    simp [Y, hj]
  have h₃ : Z₃ • (1 : Matrix Unit Unit K) + (Z₃ • 1)ᴴ = (-α • vc)ᴴ * A₀ * (-α • vc) := by
    simp only [conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc, hN,
      smul_smul, conjTranspose_one, ← add_smul]
    congr 1
    simp only [star_neg, hstar_α, Z₃, α, star_mul', star_sub, star_star, hj, ← hσ]
    field_simp
    ring
  -- The three unipotent elements and their action on the frames.
  let N₁ := D.swap.unipotent hj vc ((j : K) • (Z₁ • (1 : Matrix Unit Unit K)))
  let N₂ := D.unipotent hj 0 ((j : K) • (Y • (1 : Matrix Unit Unit K)))
  let N₃ := D.swap.unipotent hj (-α • vc) ((j : K) • (Z₃ • (1 : Matrix Unit Unit K)))
  have h1k : ((N₁ : GL n K) : Matrix n n K) * D.k =
      D.k - D.ι * vc - D.l * (Z₁ • (1 : Matrix Unit Unit K)) := by
    simpa only [swap_l, swap_ι, swap_k] using D.swap.unipotent_smul_mul_l hj h₁
  have h1ι : ((N₁ : GL n K) : Matrix n n K) * D.ι = D.ι + D.l * (vcᴴ * A₀) := by
    simpa only [swap_ι, swap_k] using D.swap.unipotent_mul_ι hj vc _
  have h1l : ((N₁ : GL n K) : Matrix n n K) * D.l = D.l := by
    simpa only [swap_k] using D.swap.unipotent_mul_k hj vc _
  have h2k : ((N₂ : GL n K) : Matrix n n K) * D.k = D.k := D.unipotent_mul_k hj _ _
  have h2ι : ((N₂ : GL n K) : Matrix n n K) * D.ι = D.ι := by
    simpa only [conjTranspose_zero, Matrix.zero_mul, Matrix.mul_zero, add_zero] using
      D.unipotent_mul_ι hj 0 _
  have h2l : ((N₂ : GL n K) : Matrix n n K) * D.l =
      D.l - D.k * (Y • (1 : Matrix Unit Unit K)) := by
    simpa only [Matrix.mul_zero, sub_zero] using D.unipotent_smul_mul_l hj h₂
  have h3k : ((N₃ : GL n K) : Matrix n n K) * D.k =
      D.k - D.ι * (-α • vc) - D.l * (Z₃ • (1 : Matrix Unit Unit K)) := by
    simpa only [swap_l, swap_ι, swap_k] using D.swap.unipotent_smul_mul_l hj h₃
  have h3ι : ((N₃ : GL n K) : Matrix n n K) * D.ι = D.ι + D.l * ((-α • vc)ᴴ * A₀) := by
    simpa only [swap_ι, swap_k] using D.swap.unipotent_mul_ι hj (-α • vc) _
  -- In left-associated products, each factor acts on the frame to its right.
  have h2k' := fun M : Matrix n n K ↦ (Matrix.mul_assoc M _ D.k).trans (congrArg (M * ·) h2k)
  have h2ι' := fun M : Matrix n n K ↦ (Matrix.mul_assoc M _ D.ι).trans (congrArg (M * ·) h2ι)
  have h2l' := fun M : Matrix n n K ↦ (Matrix.mul_assoc M _ D.l).trans (congrArg (M * ·) h2l)
  have h3k' := fun M : Matrix n n K ↦ (Matrix.mul_assoc M _ D.k).trans (congrArg (M * ·) h3k)
  have h3ι' := fun M : Matrix n n K ↦ (Matrix.mul_assoc M _ D.ι).trans (congrArg (M * ·) h3ι)
  let u := N₁ * N₂ * N₃
  have hk : ((u : GL n K) : Matrix n n K) * D.k = D.k * (α • (1 : Matrix Unit Unit K)) := by
    simp only [u, Subgroup.coe_mul, Units.val_mul, h3k', Matrix.mul_sub, Matrix.sub_mul,
      Matrix.add_mul, ← Matrix.mul_assoc, h2k', h2ι', h2l', h1k, h1ι, h1l]
    simp only [Matrix.mul_smul, Matrix.mul_one, hN', smul_smul]
    match_scalars <;> simp only [α, Y, Z₁, Z₃, ← hσ] <;> field_simp <;> ring
  have hι : D.ιCoord * ((u : GL n K) : Matrix n n K) * D.ι =
      ((unitaryGroupOf.quasiReflection D.isHermitian_core v σ hσ : GL n₀ K) : Matrix n₀ n₀ K) := by
    rw [Matrix.mul_assoc]
    conv_lhs => arg 2; simp only [u, Subgroup.coe_mul, Units.val_mul, ← Matrix.mul_assoc, h3ι',
      Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, h2ι', h2l', h1ι, h1l, h1k]
    simp only [Matrix.mul_add, Matrix.mul_sub, ← Matrix.mul_assoc, ιCoord_mul_ι, ιCoord_mul_l,
      ιCoord_mul_k, Matrix.zero_mul, sub_zero, zero_sub, add_zero, Matrix.one_mul, neg_neg]
    rw [unitaryGroupOf.val_quasiReflection, ← hvv]
    simp only [conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul,
      Matrix.mul_assoc, star_neg, hstar_α, Y]
    rw [sub_eq_add_neg, ← neg_smul]
    congr 2
    field_simp
  obtain ⟨c, b, x, hu, -, hx⟩ := D.exists_eq_unipotent_mul_levi hj u hk
  have hx' : x = (x.1, unitaryGroupOf.quasiReflection D.isHermitian_core v σ hσ) :=
    Prod.ext rfl (unitaryGroupOf.ext (hx.trans hι))
  refine ⟨x.1, -c, vc, -α • vc, -b, (j : K) • (Z₁ • 1), (j : K) • (Y • 1), (j : K) • (Z₃ • 1), ?_⟩
  rw [← hx', ← unipotent_inv, eq_inv_mul_of_mul_eq hu.symm]
  simp only [u, N₁, N₂, N₃, mul_assoc]

end IsotropicSplitting

end TauCeti
