/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Trigonometric.MatrixFinTwo.Basic
public import TauCeti.Geometry.Lie.RealReductive.MaximalAbelian
public import TauCeti.Geometry.Lie.RealReductive.SpecialLinear
import TauCeti.Analysis.Matrix.Exponential.Rotation

/-!
# Maximal abelian subspaces of `𝔭` for `SL(n, ℝ)`

The Lie algebra of `SL(n, ℝ)` is read in matrices through `TauCeti.Lie.realSpecialLinearLieEquiv`.
For the Cartan involution `θ g = (gᵀ)⁻¹`, `𝔭` is the space of symmetric trace-zero matrices and
`𝔞`, the space of trace-zero diagonal matrices, is maximal abelian in `𝔭`.

* `𝔭 = ⋃ Ad k 𝔞` is the spectral theorem, with the change of basis in the identity component of
  `SO(n)`: `exists_isDiag_conj`.
* In `SL(2, ℝ)`, let `S = !![0, 1; 1, 0]` and `H = !![1, 0; 0, -1]`. The function
  `θ ↦ tr (Ad (rotation θ) S * H) = 2 sin 2θ`, whose maximum the proof of `𝔭 = ⋃ Ad k 𝔞` uses, is
  maximal at `θ = π / 4`, where `Ad (rotation θ) S = H`. This rotation carries the maximal abelian
  subspace `ℝ S` onto `𝔞 = ℝ H`.
* In `SL(2, ℝ)`, for the root vector `X = !![0, 1; 0, 0]`, the element `exp (c (X + dθ X))` is
  `rotation c`. For `c = -π / 2` it normalizes `𝔞` and acts on it by `-1`, the reflection in the
  root. For `c = -π / 4` it carries `H` to `S`, so not every `c` gives an element normalizing `𝔞`.
-/

public section

noncomputable section

open LieAlgebra.SpecialLinear Matrix Matrix.SpecialLinearGroup TauCeti.Lie
open scoped ContDiff Manifold Matrix.Norms.Operator Real

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] ContMDiffMul.boundarylessManifold

namespace TauCeti.Examples.MaximalAbelian

/-- The Lie algebra of `SL(n, ℝ)`, for its native Lie group structure, in matrices. -/
abbrev toSl (n : ℕ) := realSpecialLinearLieEquiv 𝓘(ℝ, Model (Fin n) ℝ) (Fin n)

/-- The trace-zero diagonal matrices, in the Lie algebra of `SL(r + 1, ℝ)`. -/
abbrev diagonalSubspace (r : ℕ) :=
  (specialLinearDiagonal r ℝ).comap (toSl (r + 1)).toLinearEquiv.toLinearMap

/-- The Cartan involution `g ↦ (gᵀ)⁻¹` of `SL(n, ℝ)`. -/
abbrev cartan (n : ℕ) := CartanInvolution.specialLinear 𝓘(ℝ, Model (Fin n) ℝ) n

/-- In matrices, `Ad g` is conjugation by `g`. -/
private theorem coe_toSl_Ad {n : ℕ} (g : SpecialLinearGroup (Fin n) ℝ) (X) :
    (toSl n (Ad (I := 𝓘(ℝ, Model (Fin n) ℝ)) g X) : Matrix (Fin n) (Fin n) ℝ) =
      g * (toSl n X : Matrix (Fin n) (Fin n) ℝ) * (g⁻¹ : SpecialLinearGroup (Fin n) ℝ) := by
  rw [toSl, realSpecialLinearLieEquiv_eq_realLieAlgebraLieEquiv, coe_realLieAlgebraLieEquiv_Ad]

/-- An element of the Lie algebra of `SL(n, ℝ)` is determined by its matrix. -/
private theorem ext_toSl {n : ℕ}
    {Y Z : LeftInvariantDerivation 𝓘(ℝ, Model (Fin n) ℝ) (SpecialLinearGroup (Fin n) ℝ)}
    (h : (toSl n Y : Matrix (Fin n) (Fin n) ℝ) = toSl n Z) : Y = Z :=
  (toSl n).injective (Subtype.ext h)

/-- **The spectral theorem from `𝔭 = ⋃ Ad k 𝔞`**: a symmetric trace-zero matrix is conjugate to a
diagonal one by an element of the identity component of `SO(n)`. -/
theorem exists_isDiag_conj {r : ℕ} (A : sl (Fin (r + 1)) ℝ)
    (hA : (A : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ).IsSymm) :
    ∃ k ∈ (cartan (r + 1)).fixedSubgroup.ambientConnectedComponentOfOne,
      (k * (A : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ) *
        (k⁻¹ : SpecialLinearGroup (Fin (r + 1)) ℝ)).IsDiag := by
  obtain ⟨k, hk, h⟩ := CartanInvolution.exists_Ad_mem
    (CartanInvolution.isMaximalAbelianInP_comap_specialLinearDiagonal 𝓘(ℝ, Model (Fin (r + 1)) ℝ) r)
    (Y := (toSl (r + 1)).symm A)
    ((CartanInvolution.mem_cartanP_differential_specialLinear_iff _).2 (by simpa using hA))
  refine ⟨k, hk, ?_⟩
  have h' := (mem_specialLinearDiagonal_iff r ℝ _).1 (Submodule.mem_comap.1 h)
  simpa [coe_toSl_Ad] using h'

/-! ### `SL(2, ℝ)` -/

/-- The matrix `!![1, 0; 0, -1]` in the Lie algebra of `SL(2, ℝ)`. -/
def H : LeftInvariantDerivation 𝓘(ℝ, Model (Fin 2) ℝ) (SpecialLinearGroup (Fin 2) ℝ) :=
  (toSl 2).symm ⟨!![1, 0; 0, -1], by simp [sl]⟩

/-- The matrix `!![0, 1; 1, 0]` in the Lie algebra of `SL(2, ℝ)`. -/
def S : LeftInvariantDerivation 𝓘(ℝ, Model (Fin 2) ℝ) (SpecialLinearGroup (Fin 2) ℝ) :=
  (toSl 2).symm ⟨!![0, 1; 1, 0], by simp [sl]⟩

/-- The root vector `!![0, 1; 0, 0]` in the Lie algebra of `SL(2, ℝ)`. -/
def X : LeftInvariantDerivation 𝓘(ℝ, Model (Fin 2) ℝ) (SpecialLinearGroup (Fin 2) ℝ) :=
  (toSl 2).symm ⟨!![0, 1; 0, 0], by simp [sl]⟩

private theorem coe_toSl_H : (toSl 2 H : Matrix (Fin 2) (Fin 2) ℝ) = !![1, 0; 0, -1] := by
  rw [H, LieEquiv.apply_symm_apply]

private theorem coe_toSl_S : (toSl 2 S : Matrix (Fin 2) (Fin 2) ℝ) = !![0, 1; 1, 0] := by
  rw [S, LieEquiv.apply_symm_apply]

private theorem coe_toSl_X : (toSl 2 X : Matrix (Fin 2) (Fin 2) ℝ) = !![0, 1; 0, 0] := by
  rw [X, LieEquiv.apply_symm_apply]

/-- `𝔞 = ℝ H`. -/
theorem diagonalSubspace_eq_span : diagonalSubspace 1 = Submodule.span ℝ {H} := by
  ext Y
  rw [Submodule.mem_span_singleton, Submodule.mem_comap, mem_specialLinearDiagonal_iff]
  constructor
  · intro h
    refine ⟨(toSl 2 Y : Matrix (Fin 2) (Fin 2) ℝ) 0 0, ext_toSl ?_⟩
    rw [map_smul, SetLike.val_smul, coe_toSl_H]
    ext i j
    fin_cases i <;> fin_cases j
    · simp
    · simpa using (h zero_ne_one).symm
    · simpa using (h one_ne_zero).symm
    · simp
  · rintro ⟨c, rfl⟩ i j hij
    change (toSl 2 (c • H) : Matrix (Fin 2) (Fin 2) ℝ) i j = 0
    rw [map_smul, SetLike.val_smul, coe_toSl_H]
    fin_cases i <;> fin_cases j <;> simp at hij ⊢

/-- `X` is a root vector: `⁅H, X⁆ = 2 X`. -/
theorem lie_H_X : ⁅H, X⁆ = (2 : ℝ) • X := by
  refine ext_toSl ?_
  rw [LieEquiv.map_lie, LieSubalgebra.coe_bracket, map_smul, SetLike.val_smul, coe_toSl_H,
    coe_toSl_X, LieRing.of_associative_ring_bracket]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num

/-- `Ad (rotation θ) S = sin 2θ H + cos 2θ S`. -/
theorem Ad_rotation_S (θ : ℝ) :
    Ad (I := 𝓘(ℝ, Model (Fin 2) ℝ)) (rotation θ) S =
      Real.sin (2 * θ) • H + Real.cos (2 * θ) • S := by
  refine ext_toSl ?_
  rw [coe_toSl_Ad, map_add, map_smul, map_smul, AddMemClass.coe_add, SetLike.val_smul,
    SetLike.val_smul, coe_toSl_H, coe_toSl_S, rotation_inv, coe_rotation, coe_rotation,
    Real.sin_two_mul, Real.cos_two_mul']
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- `Ad (rotation θ) H = cos 2θ H - sin 2θ S`. -/
theorem Ad_rotation_H (θ : ℝ) :
    Ad (I := 𝓘(ℝ, Model (Fin 2) ℝ)) (rotation θ) H =
      Real.cos (2 * θ) • H - Real.sin (2 * θ) • S := by
  refine ext_toSl ?_
  rw [coe_toSl_Ad, map_sub, map_smul, map_smul, AddSubgroupClass.coe_sub, SetLike.val_smul,
    SetLike.val_smul, coe_toSl_H, coe_toSl_S, rotation_inv, coe_rotation, coe_rotation,
    Real.sin_two_mul, Real.cos_two_mul']
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- The function `θ ↦ tr (Ad (rotation θ) S * H)` is `2 sin 2θ`, with maximum at `θ = π / 4`. -/
theorem trace_Ad_rotation_S_mul_H (θ : ℝ) :
    ((toSl 2 (Ad (I := 𝓘(ℝ, Model (Fin 2) ℝ)) (rotation θ) S) : Matrix (Fin 2) (Fin 2) ℝ) *
      (toSl 2 H : Matrix (Fin 2) (Fin 2) ℝ)).trace = 2 * Real.sin (2 * θ) := by
  rw [Ad_rotation_S, map_add, map_smul, map_smul, AddMemClass.coe_add, SetLike.val_smul,
    SetLike.val_smul, coe_toSl_H, coe_toSl_S]
  simp [trace_fin_two]
  ring

/-- **The maximizer**: `Ad (rotation (π / 4)) S = H`. -/
theorem Ad_rotation_pi_div_four_S :
    Ad (I := 𝓘(ℝ, Model (Fin 2) ℝ)) (rotation (π / 4)) S = H := by
  rw [Ad_rotation_S, show 2 * (π / 4) = π / 2 by ring, Real.sin_pi_div_two, Real.cos_pi_div_two,
    one_smul, zero_smul, add_zero]

/-- **Conjugacy of `ℝ S` and `𝔞`**: `Ad (rotation (π / 4))` carries `ℝ S` onto `𝔞`. -/
theorem map_Ad_rotation_span_S :
    (Submodule.span ℝ {S}).map
      (Ad (I := 𝓘(ℝ, Model (Fin 2) ℝ)) (rotation (π / 4))).toLinearEquiv.toLinearMap =
        diagonalSubspace 1 := by
  rw [Submodule.map_span, Set.image_singleton, diagonalSubspace_eq_span]
  exact congrArg (fun Y ↦ Submodule.span ℝ {Y}) Ad_rotation_pi_div_four_S

/-- **`exp (c (X + dθ X))` is `rotation c`.** -/
theorem lieExp_smul_X_add (c : ℝ) :
    lieExp (c • (X + (cartan 2).differential X)) = rotation c := by
  refine Subtype.ext ?_
  rw [← exp_realSpecialLinearLieEquiv, map_smul, map_add, SetLike.val_smul, AddMemClass.coe_add,
    CartanInvolution.coe_realSpecialLinearLieEquiv_differential, coe_toSl_X,
    ← exp_smul_eq_coe_rotation]
  congr 2
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- The rotations lie in the identity component of `K = SO(2)`. -/
theorem rotation_mem_ambientConnectedComponentOfOne (c : ℝ) :
    rotation c ∈ (cartan 2).fixedSubgroup.ambientConnectedComponentOfOne := by
  rw [← lieExp_smul_X_add]
  exact (cartan 2).lieExp_mem_ambientConnectedComponentOfOne (SMulMemClass.smul_mem c
    (LieEquiv.add_apply_mem_fixedSubalgebra (cartan 2).involutive_differential X))

/-- **The reflection representative**: for `c = -π / 2`, `exp (c (X + dθ X))` acts on `𝔞` by
`-1`. -/
theorem Ad_lieExp_apply_of_mem {Y} (hY : Y ∈ diagonalSubspace 1) :
    Ad (I := 𝓘(ℝ, Model (Fin 2) ℝ)) (lieExp ((-(π / 2)) • (X + (cartan 2).differential X))) Y =
      -Y := by
  rw [diagonalSubspace_eq_span] at hY
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hY
  rw [lieExp_smul_X_add, map_smul, Ad_rotation_H, show 2 * -(π / 2) = -π by ring, Real.cos_neg,
    Real.sin_neg, Real.cos_pi, Real.sin_pi]
  module

/-- For `c = -π / 4`, `exp (c (X + dθ X))` carries `H` to `S`, so it does not normalize `𝔞`. -/
theorem lieExp_notMem_adjointNormalizer :
    lieExp ((-(π / 4)) • (X + (cartan 2).differential X)) ∉
      adjointNormalizer (I := 𝓘(ℝ, Model (Fin 2) ℝ)) (diagonalSubspace 1) := by
  intro h
  have hH : H ∈ diagonalSubspace 1 := by
    rw [diagonalSubspace_eq_span]
    exact Submodule.mem_span_singleton_self H
  have hS := mem_adjointNormalizer_iff_forall_mem.1 h H hH
  rw [lieExp_smul_X_add, Ad_rotation_H, show 2 * -(π / 4) = -(π / 2) by ring, Real.cos_neg,
    Real.sin_neg, Real.cos_pi_div_two, Real.sin_pi_div_two, zero_smul, neg_one_smul, sub_neg_eq_add,
    zero_add, Submodule.mem_comap, mem_specialLinearDiagonal_iff] at hS
  have h01 : (toSl 2 S : Matrix (Fin 2) (Fin 2) ℝ) 0 1 = 0 := hS zero_ne_one
  rw [coe_toSl_S] at h01
  simp at h01

end TauCeti.Examples.MaximalAbelian
