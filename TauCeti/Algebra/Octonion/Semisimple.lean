/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Charpoly.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Semisimple
public import Mathlib.LinearAlgebra.Matrix.IsDiag
public import TauCeti.Algebra.Octonion.Idempotent
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import TauCeti.LinearAlgebra.Eigenspace.Diagonalizable
import TauCeti.LinearAlgebra.Eigenspace.Transport
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.GraphAutomorphism
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.GraphAutomorphism

/-!
# Semisimple automorphisms of `𝕆` are determined by their characteristic polynomial

Let `K` be an algebraically closed field in which `2 ≠ 0`, and let
`𝕆 = TauCeti.Octonion K` be the split octonions, whose automorphism group
`Aut(𝕆) = TauCeti.automorphismGroup K (Octonion K)` is the group `G₂(K)`. Its seven-dimensional
representation `v` is the action on the imaginary octonions (`TauCeti.Octonion.restrictImaginary`).
This file proves that two semisimple elements of `Aut(𝕆)` are conjugate exactly when they have the
same characteristic polynomial on the imaginary octonions. This is the case `Γ = ℤ` of Griess's
conjugacy theorem for `G₂`, proved here directly.

The proof first moves a semisimple automorphism `g` into the diagonal torus
`diag(a, b, c)`, `a b c = 1`, of the long-root `SL₃`
(`TauCeti.Octonion.specialLinearAut`).

* A diagonalizable automorphism fixes an imaginary octonion of nonzero norm
  (`TauCeti.Octonion.exists_mem_imaginary_norm_ne_zero_map_eq_self`). The eigenspaces of `g` for
  `μ` and `ν` are orthogonal for the norm form unless `μ ν = 1`, and the form is nondegenerate, so
  each eigenvector `y` for `μ` pairs nontrivially with an eigenvector for `μ⁻¹`. If every fixed
  imaginary octonion were isotropic, the fixed octonions would be the scalars. An eigenvector `y`
  for `μ` with `μ² ≠ 1` is isotropic, and its product with the conjugate of a partner `w` for
  `μ⁻¹` is fixed, hence a scalar `c`; then `c • conj y = conj y * (y * conj w) = norm y • conj w`
  vanishes, while `trace (y * conj w)` is the nonzero pairing of `y` and `w`. So all eigenvalues
  are `±1`, and the product of two eigenvectors for `-1` is a scalar. This puts the `-1`
  eigenspace inside a line, and `𝕆` inside a plane, a contradiction.
* The stabilizer of that octonion is a conjugate of the long-root `SL₃`
  (`TauCeti.Octonion.exists_stabilizer_eq_map_range_specialLinearAut_of_norm_ne_zero`), so `g` is
  conjugate to the image of some `B ∈ SL₃(K)`. The upper vector entry of the octonion carries the
  action of `B`, so `B` is diagonalizable, and it is conjugate in `SL₃(K)` to a diagonal matrix
  (`Matrix.exists_mul_eq_mul_diagonal_of_iSup_eigenspace_eq_top`). This is
  `TauCeti.Octonion.exists_isConj_specialLinearAut_isDiag`.

On the imaginary octonions `diag(a, b, c)` has the eigenvalues `1, a, b, c, a⁻¹, b⁻¹, c⁻¹`
(`TauCeti.Octonion.charpoly_restrictImaginary_specialLinearAut_of_isDiag`). This multiset
determines `(a, b, c)` up to the Weyl group of `G₂`, the permutations of `(a, b, c)` and the
inversion `(a, b, c) ↦ (a⁻¹, b⁻¹, c⁻¹)`, and these are realised by conjugation: the
permutations by signed permutation matrices in `SL₃(K)`, and the inversion composed with the
reversal by the pinned involution `TauCeti.Octonion.graphAut`.

## Main results

* `TauCeti.Octonion.exists_mem_imaginary_norm_ne_zero_map_eq_self`: over a field in which
  `2 ≠ 0`, a diagonalizable automorphism of `𝕆` fixes an imaginary octonion of nonzero norm.
* `TauCeti.Octonion.exists_isConj_specialLinearAut_isDiag`: a semisimple automorphism is
  conjugate to a diagonal element of the long-root `SL₃`.
* `TauCeti.Octonion.charpoly_eq_X_sub_one_mul_charpoly_restrictImaginary`: the characteristic
  polynomial of an automorphism on `𝕆` is `X - 1` times its characteristic polynomial on the
  imaginary octonions.
* `TauCeti.Octonion.charpoly_restrictImaginary_specialLinearAut_of_isDiag`: the characteristic
  polynomial of `diag(a, b, c)` on the imaginary octonions.
* `TauCeti.Octonion.isConj_iff_charpoly_restrictImaginary_eq`: two semisimple automorphisms of
  `𝕆` are conjugate exactly when their characteristic polynomials on the imaginary octonions are
  equal.

## References

* R. L. Griess, Jr., *Basic conjugacy theorems for G₂*, Invent. Math. 121 (1995), 257–277,
  Theorem 1, of which this is the case of cyclic groups.
* T. A. Springer and F. D. Veldkamp, *Octonions, Jordan Algebras and Exceptional Groups*,
  Springer (2000), Chapter 2, for the automorphism group of an octonion algebra.
-/

public section

namespace TauCeti

namespace Octonion

open Matrix Module Polynomial

variable {K : Type*} [Field K]

/-! ### Fixed vectors of diagonalizable automorphisms -/

section FixedVector

variable {g : automorphismGroup K (Octonion K)}

/-- An automorphism of `𝕆` has no eigenvalue `0`. -/
private theorem ne_zero_of_mem_eigenspace {μ : K} {x : Octonion K}
    (hx : x ∈ Module.End.eigenspace (g : Octonion K ≃ₗ[K] Octonion K).toLinearMap μ)
    (hx0 : x ≠ 0) : μ ≠ 0 := by
  rintro rfl
  rw [Module.End.mem_eigenspace_iff, LinearEquiv.coe_toLinearMap, zero_smul] at hx
  exact hx0 ((g : Octonion K ≃ₗ[K] Octonion K).map_eq_zero_iff.1 hx)

/-- Eigenvectors of an automorphism for eigenvalues `μ` and `ν` with `μ ν ≠ 1` are orthogonal for
the polar form of the norm. -/
private theorem polar_eq_zero_of_mem_eigenspace {μ ν : K} {x y : Octonion K}
    (hx : x ∈ Module.End.eigenspace (g : Octonion K ≃ₗ[K] Octonion K).toLinearMap μ)
    (hy : y ∈ Module.End.eigenspace (g : Octonion K ≃ₗ[K] Octonion K).toLinearMap ν)
    (h : μ * ν ≠ 1) : QuadraticMap.polar (normQuadraticForm K) x y = 0 := by
  rw [Module.End.mem_eigenspace_iff, LinearEquiv.coe_toLinearMap] at hx hy
  have key := polar_map_of_mem_automorphismGroup g.property x y
  rw [hx, hy, QuadraticMap.polar_smul_left, QuadraticMap.polar_smul_right, smul_eq_mul,
    smul_eq_mul, ← mul_assoc] at key
  by_contra h0
  exact h ((mul_eq_right₀ h0).1 key)

variable [Invertible (2 : K)]

/-- For a diagonalizable automorphism, a nonzero eigenvector for `μ` pairs nontrivially with some
eigenvector for `μ⁻¹`, by nondegeneracy of the norm form. -/
private theorem exists_polar_ne_zero_of_mem_eigenspace
    (hg : ⨆ μ, Module.End.eigenspace (g : Octonion K ≃ₗ[K] Octonion K).toLinearMap μ = ⊤)
    {μ : K} {x : Octonion K}
    (hx : x ∈ Module.End.eigenspace (g : Octonion K ≃ₗ[K] Octonion K).toLinearMap μ)
    (hx0 : x ≠ 0) :
    ∃ y ∈ Module.End.eigenspace (g : Octonion K ≃ₗ[K] Octonion K).toLinearMap μ⁻¹,
      QuadraticMap.polar (normQuadraticForm K) x y ≠ 0 := by
  by_contra! h
  -- `x` is orthogonal to every eigenspace, hence to all of `𝕆`.
  have hle : ⨆ ν, Module.End.eigenspace (g : Octonion K ≃ₗ[K] Octonion K).toLinearMap ν ≤
      LinearMap.ker (QuadraticMap.polarBilin (normQuadraticForm K) x) := by
    refine iSup_le fun ν y hy => ?_
    rw [LinearMap.mem_ker, QuadraticMap.polarBilin_apply_apply]
    by_cases hν : ν = μ⁻¹
    · subst hν
      exact h y hy
    · exact polar_eq_zero_of_mem_eigenspace hx hy fun h1 => hν (eq_inv_of_mul_eq_one_right h1)
  rw [hg] at hle
  refine hx0 (nondegenerate_associated_normQuadraticForm.1 x fun y => ?_)
  have hy := hle (Submodule.mem_top (x := y))
  rw [LinearMap.mem_ker, QuadraticMap.polarBilin_apply_apply] at hy
  rw [associated_normQuadraticForm_apply, trace_mul_conj, hy, mul_zero]

/-- The imaginary part `x - ½ trace x • 1` of an octonion is imaginary: it is the second
component of the splitting `TauCeti.Octonion.linearEquivProdImaginary`. -/
private theorem sub_smul_one_mem_imaginary' (x : Octonion K) :
    x - (⅟2 * trace x) • (1 : Octonion K) ∈ imaginary K :=
  coe_linearEquivProdImaginary_apply_snd x ▸ (linearEquivProdImaginary x).2.property

/-- An automorphism fixing `x` fixes its imaginary part. -/
private theorem map_sub_smul_one_eq_self {x : Octonion K}
    (hx : (g : Octonion K ≃ₗ[K] Octonion K) x = x) :
    (g : Octonion K ≃ₗ[K] Octonion K) (x - (⅟2 * trace x) • 1) = x - (⅟2 * trace x) • 1 := by
  rw [_root_.map_sub, _root_.map_smul, map_one_of_mem_automorphismGroup g.property, hx]

/-- If a diagonalizable automorphism fixes only isotropic imaginary octonions, then it fixes only
the scalars: its fixed imaginary octonions form a totally isotropic subspace that pairs
nondegenerately with itself. -/
private theorem eq_smul_one_of_map_eq_self
    (hg : ⨆ μ, Module.End.eigenspace (g : Octonion K ≃ₗ[K] Octonion K).toLinearMap μ = ⊤)
    (hiso : ∀ x ∈ imaginary K, (g : Octonion K ≃ₗ[K] Octonion K) x = x → norm x = 0)
    {x : Octonion K} (hx : (g : Octonion K ≃ₗ[K] Octonion K) x = x) :
    x = (⅟2 * trace x) • 1 := by
  rw [← sub_eq_zero]
  by_contra hu
  have hu1 : x - (⅟2 * trace x) • 1 ∈
      Module.End.eigenspace (g : Octonion K ≃ₗ[K] Octonion K).toLinearMap 1 := by
    rw [Module.End.mem_eigenspace_iff, LinearEquiv.coe_toLinearMap, one_smul]
    exact map_sub_smul_one_eq_self hx
  obtain ⟨y, hy, hxy⟩ := exists_polar_ne_zero_of_mem_eigenspace hg hu1 hu
  rw [inv_one, Module.End.mem_eigenspace_iff, LinearEquiv.coe_toLinearMap, one_smul] at hy
  apply hxy
  -- The pairing with `y` is the pairing with its imaginary part, since `polar u 1 = trace u = 0`.
  have h1 : QuadraticMap.polar (normQuadraticForm K) (x - (⅟2 * trace x) • 1) 1 = 0 := by
    rw [← trace_mul_conj, conj_one, mul_one]
    exact mem_imaginary.1 (sub_smul_one_mem_imaginary' x)
  rw [← sub_add_cancel y ((⅟2 * trace y) • 1), QuadraticMap.polar_add_right,
    QuadraticMap.polar_smul_right, h1, smul_zero, add_zero]
  -- Both imaginary parts and their sum are fixed, hence isotropic.
  have hsum := hiso _ (add_mem (sub_smul_one_mem_imaginary' x) (sub_smul_one_mem_imaginary' y))
    (by rw [_root_.map_add, map_sub_smul_one_eq_self hx, map_sub_smul_one_eq_self hy])
  simp only [QuadraticMap.polar, normQuadraticForm_apply]
  rw [hsum, hiso _ (sub_smul_one_mem_imaginary' x) (map_sub_smul_one_eq_self hx),
    hiso _ (sub_smul_one_mem_imaginary' y) (map_sub_smul_one_eq_self hy), sub_zero, sub_zero]

/-- If a diagonalizable automorphism fixes only isotropic imaginary octonions, then all of its
eigenvalues square to one. -/
private theorem mul_self_eq_one_of_mem_eigenspace
    (hg : ⨆ μ, Module.End.eigenspace (g : Octonion K ≃ₗ[K] Octonion K).toLinearMap μ = ⊤)
    (hiso : ∀ x ∈ imaginary K, (g : Octonion K ≃ₗ[K] Octonion K) x = x → norm x = 0)
    {μ : K} {y : Octonion K}
    (hy : y ∈ Module.End.eigenspace (g : Octonion K ≃ₗ[K] Octonion K).toLinearMap μ)
    (hy0 : y ≠ 0) : μ * μ = 1 := by
  by_contra hμ
  have hμ0 := ne_zero_of_mem_eigenspace hy hy0
  have hgy : (g : Octonion K ≃ₗ[K] Octonion K) y = μ • y := by
    rwa [Module.End.mem_eigenspace_iff, LinearEquiv.coe_toLinearMap] at hy
  -- `y` is isotropic, since `g` multiplies its norm by `μ ^ 2 ≠ 1`.
  have hny : norm y = 0 := by
    have h := norm_map_of_mem_automorphismGroup g.property y
    rw [hgy, norm_smul, sq] at h
    by_contra hn
    exact hμ ((mul_eq_right₀ hn).1 h)
  obtain ⟨w, hw, hyw⟩ := exists_polar_ne_zero_of_mem_eigenspace hg hy hy0
  have hgw : (g : Octonion K ≃ₗ[K] Octonion K) w = μ⁻¹ • w := by
    rwa [Module.End.mem_eigenspace_iff, LinearEquiv.coe_toLinearMap] at hw
  -- `y * conj w` is fixed, hence a scalar `c`, and `c • conj y = norm y • conj w = 0`.
  have hfix : (g : Octonion K ≃ₗ[K] Octonion K) (y * conj w) = y * conj w := by
    rw [map_mul_of_mem_automorphismGroup g.property, map_conj_of_mem_automorphismGroup g.property,
      hgy, hgw, _root_.map_smul, smul_mul_assoc, mul_smul_comm, smul_smul,
      mul_inv_cancel₀ hμ0, one_smul]
  have h := conj_mul_mul y (conj w)
  rw [hny, zero_smul, eq_smul_one_of_map_eq_self hg hiso hfix, mul_smul_comm, mul_one] at h
  rcases smul_eq_zero.1 h with h | h
  · apply hyw
    rw [← trace_mul_conj, ← mul_invOf_cancel_left' (2 : K) (trace (y * conj w)), h, mul_zero]
  · exact hy0 (by simpa using congrArg conj h)

/-- If a diagonalizable automorphism fixes only isotropic imaginary octonions, then its
eigenspace for `-1` lies in a line. -/
private theorem exists_eigenspace_neg_one_le_span_singleton
    (hg : ⨆ μ, Module.End.eigenspace (g : Octonion K ≃ₗ[K] Octonion K).toLinearMap μ = ⊤)
    (hiso : ∀ x ∈ imaginary K, (g : Octonion K ≃ₗ[K] Octonion K) x = x → norm x = 0) :
    ∃ z : Octonion K,
      Module.End.eigenspace (g : Octonion K ≃ₗ[K] Octonion K).toLinearMap (-1) ≤ K ∙ z := by
  by_cases h : ∃ x ∈ Module.End.eigenspace (g : Octonion K ≃ₗ[K] Octonion K).toLinearMap (-1),
    norm x ≠ 0
  · -- The product of a nonisotropic `x` with any `y` in the eigenspace is fixed, hence a scalar,
    -- and then `norm x • y` is a multiple of `conj x`.
    obtain ⟨x, hx, hnx⟩ := h
    refine ⟨conj x, fun y hy => ?_⟩
    rw [Module.End.mem_eigenspace_iff, LinearEquiv.coe_toLinearMap, neg_one_smul] at hx hy
    have hfix : (g : Octonion K ≃ₗ[K] Octonion K) (x * y) = x * y := by
      rw [map_mul_of_mem_automorphismGroup g.property, hx, hy, neg_mul_neg]
    have h := conj_mul_mul x y
    rw [eq_smul_one_of_map_eq_self hg hiso hfix, mul_smul_comm, mul_one] at h
    rw [Submodule.mem_span_singleton]
    exact ⟨(norm x)⁻¹ * (⅟2 * trace (x * y)), by
      rw [mul_smul, h, smul_smul, inv_mul_cancel₀ hnx, one_smul]⟩
  · -- Otherwise the eigenspace is totally isotropic and pairs with itself, so it is zero.
    push Not at h
    refine ⟨0, fun x hx => ?_⟩
    rw [Submodule.span_singleton_eq_bot.2 rfl, Submodule.mem_bot]
    by_contra hx0
    obtain ⟨y, hy, hxy⟩ := exists_polar_ne_zero_of_mem_eigenspace hg hx hx0
    rw [inv_neg, inv_one] at hy
    apply hxy
    simp only [QuadraticMap.polar, normQuadraticForm_apply]
    rw [h _ (add_mem hx hy), h x hx, h y hy, sub_zero, sub_zero]

end FixedVector

/-- **A diagonalizable automorphism of `𝕆` fixes an imaginary octonion of nonzero norm**, over a
field in which `2 ≠ 0`. Over an algebraically closed field the stabilizer of such an octonion is a
conjugate of the long-root `SL₃`
(`TauCeti.Octonion.exists_stabilizer_eq_map_range_specialLinearAut_of_norm_ne_zero`). -/
theorem exists_mem_imaginary_norm_ne_zero_map_eq_self [NeZero (2 : K)]
    {g : automorphismGroup K (Octonion K)}
    (hg : ⨆ μ, Module.End.eigenspace (g : Octonion K ≃ₗ[K] Octonion K).toLinearMap μ = ⊤) :
    ∃ x ∈ imaginary K, norm x ≠ 0 ∧ (g : Octonion K ≃ₗ[K] Octonion K) x = x := by
  let : Invertible (2 : K) := invertibleOfNonzero two_ne_zero
  by_contra! hcon
  have hiso : ∀ x ∈ imaginary K, (g : Octonion K ≃ₗ[K] Octonion K) x = x → norm x = 0 :=
    fun x hx hgx => not_ne_iff.1 fun hn => hcon x hx hn hgx
  obtain ⟨z, hz⟩ := exists_eigenspace_neg_one_le_span_singleton hg hiso
  -- The eigenvalues are `±1`, the fixed octonions are the scalars and the eigenspace for `-1` lies
  -- in `K ∙ z`, so `𝕆` lies in the span of `1` and `z`.
  have hle : (⊤ : Submodule K (Octonion K)) ≤ Submodule.span K (Set.range ![1, z]) := by
    rw [← hg]
    refine iSup_le fun μ y hy => ?_
    by_cases hy0 : y = 0
    · rw [hy0]
      exact zero_mem _
    rcases mul_self_eq_one_iff.1 (mul_self_eq_one_of_mem_eigenspace hg hiso hy hy0) with rfl | rfl
    · rw [Module.End.mem_eigenspace_iff, LinearEquiv.coe_toLinearMap, one_smul] at hy
      rw [eq_smul_one_of_map_eq_self hg hiso hy]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)
    · obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 (hz hy)
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)
  have h8 := Submodule.finrank_mono hle
  rw [finrank_top, finrank_eq_eight] at h8
  have h2 := finrank_range_le_card (R := K) ![1, z]
  rw [Set.finrank, Fintype.card_fin] at h2
  omega

/-! ### Conjugation into the diagonal torus of the long-root `SL₃` -/

/-- **A semisimple automorphism of `𝕆` is conjugate into the diagonal torus of the long-root
`SL₃`**, over an algebraically closed field in which `2 ≠ 0`. -/
theorem exists_isConj_specialLinearAut_isDiag [IsAlgClosed K] [NeZero (2 : K)]
    {g : automorphismGroup K (Octonion K)}
    (hg : Module.End.IsSemisimple (g : Octonion K ≃ₗ[K] Octonion K).toLinearMap) :
    ∃ A : SpecialLinearGroup (Fin 3) K, (A : Matrix (Fin 3) (Fin 3) K).IsDiag ∧
      IsConj g (specialLinearAut A) := by
  have htop := hg.iSup_eigenspace_eq_top
  -- `g` fixes a nonisotropic imaginary octonion, so it is `h * specialLinearAut B * h⁻¹`.
  obtain ⟨x, hx, hnx, hgx⟩ := exists_mem_imaginary_norm_ne_zero_map_eq_self htop
  obtain ⟨h, hh⟩ := exists_stabilizer_eq_map_range_specialLinearAut_of_norm_ne_zero hx hnx
  have hgs : g ∈ MulAction.stabilizer (automorphismGroup K (Octonion K)) x := by
    rw [MulAction.mem_stabilizer_iff, Subgroup.smul_def, LinearEquiv.smul_def]
    exact hgx
  rw [hh, Subgroup.mem_map] at hgs
  obtain ⟨_, ⟨B, rfl⟩, hB⟩ := hgs
  rw [MulEquiv.coe_toMonoidHom, MulAut.conj_apply] at hB
  -- `B` is diagonalizable: `x ↦ (h⁻¹ x).v` carries the eigenspaces of `g` onto those of `B`.
  let π : Octonion K →ₗ[K] Fin 3 → K :=
    vₗ K ∘ₗ ((h⁻¹ : automorphismGroup K (Octonion K)) : Octonion K ≃ₗ[K] Octonion K).toLinearMap
  have hπ : Function.Surjective π := fun v => ⟨(h : Octonion K ≃ₗ[K] Octonion K) ⟨0, 0, v, 0⟩, by
    simp [π]⟩
  have hint (y : Octonion K) : π ((g : Octonion K ≃ₗ[K] Octonion K).toLinearMap y) =
      (B : Matrix (Fin 3) (Fin 3) K).mulVecLin (π y) := by
    rw [← hB]
    simp [π, Subgroup.coe_mul, mul_apply_eq_comp]
  have hBtop : ⨆ μ, Module.End.eigenspace (B : Matrix (Fin 3) (Fin 3) K).mulVecLin μ = ⊤ := by
    have hmap (μ : K) := map_eigenspace_eq_of_intertwine hπ hint (c := id) Function.injective_id
      htop μ
    simp only [id] at hmap
    simp_rw [← hmap, ← Submodule.map_iSup, htop, Submodule.map_top, LinearMap.range_eq_top.2 hπ]
  obtain ⟨P, d, hPd⟩ := Matrix.exists_mul_eq_mul_diagonal_of_iSup_eigenspace_eq_top hBtop
  have hdet : (diagonal d).det = 1 := by
    have := congrArg det hPd
    rw [det_mul, det_mul, B.prop, P.prop, one_mul, one_mul] at this
    exact this.symm
  refine ⟨⟨diagonal d, hdet⟩, isDiag_diagonal d, ?_⟩
  -- `diagonal d` is conjugate to `B` in `SL₃(K)`, and `specialLinearAut B` to `g`.
  have hBP : B * P = P * ⟨diagonal d, hdet⟩ := Subtype.ext hPd
  exact ((specialLinearAut.map_isConj
    (isConj_iff.2 ⟨P, (eq_mul_inv_of_mul_eq hBP).symm⟩)).trans (isConj_iff.2 ⟨h, hB⟩)).symm

/-! ### Characteristic polynomials on the imaginary octonions -/

/-- **The characteristic polynomial of an automorphism of `𝕆` is `X - 1` times its characteristic
polynomial on the imaginary octonions**, over a field in which `2 ≠ 0`, where
`𝕆 = K · 1 ⊕ imaginary K`. -/
theorem charpoly_eq_X_sub_one_mul_charpoly_restrictImaginary [NeZero (2 : K)]
    (g : automorphismGroup K (Octonion K)) :
    (g : Octonion K ≃ₗ[K] Octonion K).toLinearMap.charpoly =
      (X - 1) * (restrictImaginary g : imaginary K ≃ₗ[K] imaginary K).toLinearMap.charpoly := by
  let : Invertible (2 : K) := invertibleOfNonzero two_ne_zero
  have h : linearEquivProdImaginary.conj (g : Octonion K ≃ₗ[K] Octonion K).toLinearMap =
      LinearMap.id.prodMap (restrictImaginary g : imaginary K ≃ₗ[K] imaginary K).toLinearMap := by
    refine LinearMap.ext fun p => ?_
    obtain ⟨x, rfl⟩ := linearEquivProdImaginary.surjective p
    rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply]
    refine Prod.ext ?_ (Subtype.ext ?_)
    · simp [trace_map_of_mem_automorphismGroup g.property]
    · simp [trace_map_of_mem_automorphismGroup g.property,
        map_one_of_mem_automorphismGroup g.property]
  rw [← LinearEquiv.charpoly_conj linearEquivProdImaginary
      ((g : Octonion K ≃ₗ[K] Octonion K) : Module.End K (Octonion K)), h,
    LinearMap.charpoly_prodMap,
    ← Module.End.one_eq_id, LinearMap.charpoly_one, finrank_self, pow_one]

/-- For a diagonal `A` of determinant one, the adjugate transpose is the diagonal matrix of the
inverses of the diagonal entries. -/
private theorem adjugate_transpose_eq_diagonal_inv {A : SpecialLinearGroup (Fin 3) K}
    (hA : (A : Matrix (Fin 3) (Fin 3) K).IsDiag) :
    (A : Matrix (Fin 3) (Fin 3) K).adjugateᵀ = diagonal fun i => (A i i)⁻¹ := by
  have hprod : ∏ i, (A : Matrix (Fin 3) (Fin 3) K) i i = 1 := by
    rw [← det_diagonal]
    exact (congrArg det hA.diagonal_diag).trans A.prop
  conv_lhs => rw [← hA.diagonal_diag]
  rw [adjugate_diagonal, diagonal_transpose]
  exact congrArg diagonal (funext fun i => eq_inv_of_mul_eq_one_left
    ((Finset.prod_erase_mul _ _ (Finset.mem_univ i)).trans hprod))

/-- **The characteristic polynomial of `diag(a, b, c)` on the imaginary octonions** is
`(X - 1) (X - a) (X - b) (X - c) (X - a⁻¹) (X - b⁻¹) (X - c⁻¹)`, for a diagonal element of the
long-root `SL₃` over a field in which `2 ≠ 0`. -/
theorem charpoly_restrictImaginary_specialLinearAut_of_isDiag [NeZero (2 : K)]
    {A : SpecialLinearGroup (Fin 3) K} (hA : (A : Matrix (Fin 3) (Fin 3) K).IsDiag) :
    (restrictImaginary (specialLinearAut A) : imaginary K ≃ₗ[K] imaginary K).toLinearMap.charpoly =
      (X - 1) * (∏ i, (X - C (A i i))) * ∏ i, (X - C (A i i)⁻¹) := by
  have hX : (X - 1 : K[X]) ≠ 0 := by simpa using X_sub_C_ne_zero (1 : K)
  have hc₁ : (A : Matrix (Fin 3) (Fin 3) K).charpoly = ∏ i, (X - C (A i i)) := by
    conv_lhs => rw [← hA.diagonal_diag]
    exact charpoly_diagonal _
  have hc₂ : (A : Matrix (Fin 3) (Fin 3) K).adjugateᵀ.charpoly = ∏ i, (X - C (A i i)⁻¹) := by
    rw [adjugate_transpose_eq_diagonal_inv hA, charpoly_diagonal]
  -- In the coordinates `(a, b, v, w)` the action is `id × id × A × (Aᵀ)⁻¹`.
  have h : (linearEquivProd K K).conj
      ((specialLinearAut A : Octonion K ≃ₗ[K] Octonion K) : Module.End K (Octonion K)) =
      LinearMap.id.prodMap (LinearMap.id.prodMap
        ((A : Matrix (Fin 3) (Fin 3) K).mulVecLin.prodMap
          (A : Matrix (Fin 3) (Fin 3) K).adjugateᵀ.mulVecLin)) := by
    refine LinearMap.ext fun p => ?_
    rw [LinearEquiv.conj_apply_apply]
    simp only [LinearEquiv.coe_toLinearMap, linearEquivProd_symm_apply, linearEquivProd_apply,
      specialLinearAut_apply_a,
      specialLinearAut_apply_b, specialLinearAut_apply_v, specialLinearAut_apply_w,
      LinearMap.prodMap_apply, LinearMap.id_apply, mulVecLin_apply]
  refine mul_left_cancel₀ hX ?_
  rw [← charpoly_eq_X_sub_one_mul_charpoly_restrictImaginary,
    ← LinearEquiv.charpoly_conj (linearEquivProd K K)
      ((specialLinearAut A : Octonion K ≃ₗ[K] Octonion K) : Module.End K (Octonion K)), h]
  simp only [LinearMap.charpoly_prodMap, ← Module.End.one_eq_id, LinearMap.charpoly_one,
    finrank_self, pow_one, charpoly_mulVecLin, hc₁, hc₂]
  ring

/-- **Conjugate automorphisms of `𝕆` have the same characteristic polynomial on the imaginary
octonions.** -/
theorem charpoly_restrictImaginary_eq_of_isConj {g g' : automorphismGroup K (Octonion K)}
    (h : IsConj g g') :
    (restrictImaginary g : imaginary K ≃ₗ[K] imaginary K).toLinearMap.charpoly =
      (restrictImaginary g' : imaginary K ≃ₗ[K] imaginary K).toLinearMap.charpoly := by
  obtain ⟨c, rfl⟩ := isConj_iff.1 h
  have hc : ((restrictImaginary (c * g * c⁻¹) : imaginary K ≃ₗ[K] imaginary K) :
      Module.End K (imaginary K)) = (restrictImaginary c).conj (restrictImaginary g) := by
    refine LinearMap.ext fun y => ?_
    simp only [LinearEquiv.conj_apply_apply, map_mul, map_inv, LinearEquiv.coe_toLinearMap,
      mul_apply_eq_comp, LinearEquiv.coe_inv]
  rw [hc, LinearEquiv.charpoly_conj]

/-! ### The Weyl group on the diagonal torus -/

/-- The diagonal element `diag(a, b, (a b)⁻¹)` of `SL₃(K)`. -/
private def torusSL (a b : Kˣ) : SpecialLinearGroup (Fin 3) K :=
  ⟨diagonal ![(a : K), b, ↑(a * b)⁻¹], by
    rw [det_diagonal, Fin.prod_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    rw [← Units.val_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one]⟩

private theorem coe_torusSL (a b : Kˣ) :
    (torusSL a b : Matrix (Fin 3) (Fin 3) K) = diagonal ![(a : K), b, ↑(a * b)⁻¹] :=
  (rfl)

/-- The diagonal element `diag(a, b, (a b)⁻¹)` of the long-root `SL₃` in `Aut(𝕆)`. -/
private abbrev torusAut (a b : Kˣ) : automorphismGroup K (Octonion K) :=
  specialLinearAut (torusSL a b)

/-- The eigenvalues of `torusAut a b` on the imaginary octonions other than `1`. -/
private def torusRoots (a b : Kˣ) : Multiset Kˣ :=
  a ::ₘ a⁻¹ ::ₘ b ::ₘ b⁻¹ ::ₘ (a * b)⁻¹ ::ₘ {a * b}

variable [NeZero (2 : K)]

private theorem charpoly_torusAut (a b : Kˣ) :
    (restrictImaginary (torusAut a b) : imaginary K ≃ₗ[K] imaginary K).toLinearMap.charpoly =
      ((1 ::ₘ (torusRoots a b).map Units.val).map fun x => X - C x).prod := by
  rw [charpoly_restrictImaginary_specialLinearAut_of_isDiag (by
    rw [coe_torusSL]; exact isDiag_diagonal _)]
  simp only [coe_torusSL, diagonal_apply_eq, Fin.prod_univ_three, torusRoots, Multiset.map_cons,
    Multiset.map_singleton, Multiset.prod_cons, Multiset.prod_singleton, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
    Units.val_inv_eq_inv_val, Units.val_mul, map_one, inv_inv]
  simp only [mul_comm, mul_left_comm, mul_assoc]

/-- Automorphisms `torusAut a b` with the same characteristic polynomial on the imaginary
octonions have the same eigenvalues. -/
private theorem torusRoots_eq_of_charpoly_eq {a b a' b' : Kˣ}
    (h : (restrictImaginary (torusAut a b) : imaginary K ≃ₗ[K] imaginary K).toLinearMap.charpoly =
      (restrictImaginary (torusAut a' b') : imaginary K ≃ₗ[K] imaginary K).toLinearMap.charpoly) :
    torusRoots a b = torusRoots a' b' := by
  have h' := congrArg Polynomial.roots h
  rw [charpoly_torusAut, charpoly_torusAut, roots_multiset_prod_X_sub_C,
    roots_multiset_prod_X_sub_C, Multiset.cons_inj_right] at h'
  exact Multiset.map_injective Units.val_injective h'

private theorem torusRoots_eq_of_isConj {a b a' b' : Kˣ}
    (h : IsConj (torusAut a b) (torusAut a' b')) :
    torusRoots a b = torusRoots a' b' :=
  torusRoots_eq_of_charpoly_eq (charpoly_restrictImaginary_eq_of_isConj h)

omit [NeZero (2 : K)] in
/-- Conjugating by `P ∈ SL₃(K)` with `P * diag = diag' * P`. -/
private theorem isConj_torusAut_of_mul_eq {a b a' b' : Kˣ} (P : SpecialLinearGroup (Fin 3) K)
    (h : (P : Matrix (Fin 3) (Fin 3) K) * torusSL a b = torusSL a' b' * P) :
    IsConj (torusAut a b) (torusAut a' b') :=
  MonoidHom.map_isConj specialLinearAut (isConj_iff.2 ⟨P, mul_inv_eq_of_eq_mul (Subtype.ext h)⟩)

omit [NeZero (2 : K)] in
/-- The Weyl group element exchanging the first two diagonal entries. -/
private theorem isConj_torusAut_swap (a b : Kˣ) : IsConj (torusAut a b) (torusAut b a) := by
  refine isConj_torusAut_of_mul_eq ⟨!![0, 1, 0; -1, 0, 0; 0, 0, 1], by simp [det_fin_three]⟩ ?_
  rw [coe_torusSL, coe_torusSL, mul_comm b a]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

omit [NeZero (2 : K)] in
/-- The Weyl group element exchanging the last two diagonal entries. -/
private theorem isConj_torusAut_swap' (a b : Kˣ) :
    IsConj (torusAut a b) (torusAut a (a * b)⁻¹) := by
  refine isConj_torusAut_of_mul_eq ⟨!![1, 0, 0; 0, 0, 1; 0, -1, 0], by simp [det_fin_three]⟩ ?_
  have e : (a * (a * b)⁻¹)⁻¹ = b := by
    rw [_root_.mul_inv_rev, inv_inv, mul_comm a b, mul_inv_cancel_right]
  rw [coe_torusSL, coe_torusSL, e]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

omit [NeZero (2 : K)] in
/-- The pinned involution `graphAut` sends `diag(a, b, c)` to `diag(c⁻¹, b⁻¹, a⁻¹)`. -/
private theorem isConj_torusAut_graph (a b : Kˣ) :
    IsConj (torusAut a b) (torusAut (a * b) b⁻¹) := by
  refine isConj_iff.2 ⟨graphAut, ?_⟩
  rw [torusAut, torusAut, graphAut_inv, graphAut_mul_specialLinearAut_mul_graphAut]
  refine congrArg specialLinearAut (Subtype.ext ?_)
  have hA : (torusSL a b : Matrix (Fin 3) (Fin 3) K).IsDiag := by
    rw [coe_torusSL]; exact isDiag_diagonal _
  have e : (a * b * b⁻¹)⁻¹ = a⁻¹ := by group
  rw [SpecialLinearGroup.coe_typeAGraphAutomorphism, adjugate_transpose_eq_diagonal_inv hA,
    coe_typeAGraphConjugator_two, coe_torusSL, coe_torusSL, e]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three, vecMul, dotProduct, mul_comm]

omit [NeZero (2 : K)] in
/-- The Weyl group element `-1`, inverting the diagonal entries: the graph involution composed
with the reversal of the diagonal entries. -/
private theorem isConj_torusAut_inv (a b : Kˣ) : IsConj (torusAut a b) (torusAut a⁻¹ b⁻¹) := by
  have e : (b⁻¹ * (a * b))⁻¹ = a⁻¹ := by rw [mul_comm a b, inv_mul_cancel_left]
  have h := (isConj_torusAut_graph a b).trans ((isConj_torusAut_swap _ _).trans
    (isConj_torusAut_swap' _ _))
  rw [e] at h
  exact h.trans (isConj_torusAut_swap _ _)

omit [NeZero (2 : K)] in
/-- The case `b' = b⁻¹` of `isConj_torusAut_of_fst_eq`. -/
private theorem isConj_torusAut_inv_right {a b : Kˣ} (h : torusRoots a b = torusRoots a b⁻¹) :
    IsConj (torusAut a b) (torusAut a b⁻¹) := by
  -- Cancelling `a, a⁻¹, b, b⁻¹` leaves `{(a b)⁻¹, a b} = {(a b⁻¹)⁻¹, a b⁻¹}`.
  simp only [torusRoots, inv_inv, Multiset.cons_inj_right] at h
  rw [Multiset.cons_swap b⁻¹ b, Multiset.cons_inj_right, Multiset.cons_inj_right] at h
  have hmem : a * b⁻¹ ∈ ((a * b)⁻¹ ::ₘ {a * b} : Multiset Kˣ) := by
    rw [h]
    simp
  rcases Multiset.mem_cons.1 hmem with hab | hab
  · -- `a b⁻¹ = (a b)⁻¹` forces `a = a⁻¹`.
    have ha : a = a⁻¹ := calc
      a = a * b⁻¹ * b := by group
      _ = (a * b)⁻¹ * b := by rw [hab]
      _ = a⁻¹ := by rw [mul_inv, inv_mul_cancel_right]
    have := isConj_torusAut_inv a b
    rwa [← ha] at this
  · -- `a b⁻¹ = a b` forces `b⁻¹ = b`.
    rw [Multiset.mem_singleton] at hab
    exact (congrArg (fun t => IsConj (torusAut a b) (torusAut a t)) (mul_left_cancel hab)).mpr
      (IsConj.refl _)

/-- Automorphisms `torusAut a b` and `torusAut a b'` with the same eigenvalues are conjugate. -/
private theorem isConj_torusAut_of_fst_eq {a b b' : Kˣ} (h : torusRoots a b = torusRoots a b') :
    IsConj (torusAut a b) (torusAut a b') := by
  have hb' : b' ∈ b ::ₘ b⁻¹ ::ₘ (a * b)⁻¹ ::ₘ ({a * b} : Multiset Kˣ) := by
    have h' := h
    simp only [torusRoots, Multiset.cons_inj_right] at h'
    rw [h']
    simp
  simp only [Multiset.mem_cons, Multiset.mem_singleton] at hb'
  rcases hb' with hb' | hb' | hb' | hb' <;> subst b'
  · exact IsConj.refl _
  · exact isConj_torusAut_inv_right h
  · exact isConj_torusAut_swap' a b
  · -- Reduce to the case `b' = b⁻¹` for the conjugate `torusAut a (a b)⁻¹`.
    have hc := isConj_torusAut_swap' a b
    refine hc.trans ?_
    have h' : torusRoots a (a * b)⁻¹ = torusRoots a (a * b)⁻¹⁻¹ := by
      rw [inv_inv, ← torusRoots_eq_of_isConj hc, h]
    have := isConj_torusAut_inv_right h'
    rwa [inv_inv] at this

/-- Automorphisms `torusAut a b` and `torusAut a' b'` with the same eigenvalues are conjugate. -/
private theorem isConj_torusAut_of_torusRoots_eq {a b a' b' : Kˣ}
    (h : torusRoots a b = torusRoots a' b') : IsConj (torusAut a b) (torusAut a' b') := by
  -- Move a diagonal entry equal to `a'` to the first position by a Weyl group element.
  have key (a₀ b₀ : Kˣ) (h₀ : IsConj (torusAut a b) (torusAut a₀ b₀)) (ha₀ : a₀ = a') :
      IsConj (torusAut a b) (torusAut a' b') := by
    subst ha₀
    exact h₀.trans (isConj_torusAut_of_fst_eq ((torusRoots_eq_of_isConj h₀).symm.trans h))
  have ha' : a' ∈ torusRoots a b := by
    rw [h]
    simp [torusRoots]
  simp only [torusRoots, Multiset.mem_cons, Multiset.mem_singleton] at ha'
  rcases ha' with ha' | ha' | ha' | ha' | ha' | ha' <;> subst a'
  · exact key a b (IsConj.refl _) rfl
  · exact key _ _ (isConj_torusAut_inv a b) rfl
  · exact key _ _ (isConj_torusAut_swap a b) rfl
  · exact key _ _ ((isConj_torusAut_inv a b).trans (isConj_torusAut_swap _ _)) rfl
  · exact key _ _ ((isConj_torusAut_swap' a b).trans (isConj_torusAut_swap _ _)) rfl
  · exact key _ _ (isConj_torusAut_graph a b) rfl

omit [NeZero (2 : K)] in
/-- A diagonal element of `SL₃(K)` is `diag(a, b, (a b)⁻¹)` for units `a` and `b`. -/
private theorem exists_eq_torusSL {A : SpecialLinearGroup (Fin 3) K}
    (hA : (A : Matrix (Fin 3) (Fin 3) K).IsDiag) : ∃ a b : Kˣ, A = torusSL a b := by
  have hprod : A 0 0 * A 1 1 * A 2 2 = 1 := by
    simpa only [det_diagonal, Fin.prod_univ_three, diag_apply] using
      (congrArg det hA.diagonal_diag).trans A.prop
  have h0 : A 0 0 ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul_eq_one hprod)
  have h1 : A 1 1 ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul_eq_one hprod)
  refine ⟨Units.mk0 _ h0, Units.mk0 _ h1, Subtype.ext ?_⟩
  rw [coe_torusSL]
  conv_lhs => rw [← hA.diagonal_diag]
  refine congrArg diagonal (funext fun i => ?_)
  fin_cases i
  · rfl
  · rfl
  · simpa using eq_inv_of_mul_eq_one_right hprod

/-- **Two semisimple automorphisms of `𝕆` are conjugate exactly when they have the same
characteristic polynomial on the imaginary octonions**, over an algebraically closed field in which
`2 ≠ 0`. Read over `ℂ`, where `Aut(𝕆)` is the group `G₂(ℂ)` and the imaginary octonions carry its
seven-dimensional representation, two semisimple elements of `G₂(ℂ)` are conjugate exactly when
they have the same characteristic polynomial in that representation. -/
theorem isConj_iff_charpoly_restrictImaginary_eq [IsAlgClosed K]
    {g g' : automorphismGroup K (Octonion K)}
    (hg : Module.End.IsSemisimple (g : Octonion K ≃ₗ[K] Octonion K).toLinearMap)
    (hg' : Module.End.IsSemisimple (g' : Octonion K ≃ₗ[K] Octonion K).toLinearMap) :
    IsConj g g' ↔
      (restrictImaginary g : imaginary K ≃ₗ[K] imaginary K).toLinearMap.charpoly =
        (restrictImaginary g' : imaginary K ≃ₗ[K] imaginary K).toLinearMap.charpoly := by
  refine ⟨charpoly_restrictImaginary_eq_of_isConj, fun h => ?_⟩
  obtain ⟨A, hA, hgA⟩ := exists_isConj_specialLinearAut_isDiag hg
  obtain ⟨A', hA', hgA'⟩ := exists_isConj_specialLinearAut_isDiag hg'
  obtain ⟨a, b, rfl⟩ := exists_eq_torusSL hA
  obtain ⟨a', b', rfl⟩ := exists_eq_torusSL hA'
  refine hgA.trans ((isConj_torusAut_of_torusRoots_eq (torusRoots_eq_of_charpoly_eq ?_)).trans
    hgA'.symm)
  rw [← charpoly_restrictImaginary_eq_of_isConj hgA, h,
    charpoly_restrictImaginary_eq_of_isConj hgA']

end Octonion

end TauCeti
