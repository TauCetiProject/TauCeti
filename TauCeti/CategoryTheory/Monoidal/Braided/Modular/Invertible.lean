/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
public import TauCeti.CategoryTheory.Monoidal.Braided.Modular.Character
public import TauCeti.FieldTheory.ConjugateMatrix

/-!
# Invertibility of the S-matrix and the characters of the fusion algebra

Let `C` be a braided pivotal finite semisimple category over an algebraically closed field `k`,
with simple tensor unit and finitely many simple classes, and let `K = k ⊗[ℤ] SplitK0 C` be its
fusion algebra. Each simple class `j` gives a unital `k`-algebra character
`χ_j = TauCeti.SplitK0.sAlgHom k C j : K →ₐ[k] k`, with `χ_j [Sᵢ] = S_ij / d_j`.

Rescaling the values `χ_j [Sᵢ]` by the nonzero dimensions `d_j` recovers the S-matrix. Distinct
characters are linearly independent (Dedekind), and two characters `χ_j`, `χ_j'` agree exactly when
the rows `S_j` and `S_j'` are proportional with factor `d_j / d_j'`. Therefore the S-matrix is
invertible if and only if the characters `χ_j` are pairwise distinct
(`TauCeti.SplitK0.sAlgHom_injective_iff_isUnit`).

The fusion algebra has dimension the number of simple classes, which bounds the number of its
`k`-algebra characters (`card_algHom_le_finrank`). So when the S-matrix is invertible, the `χ_j`
are *all* the characters of `K`: every `k`-algebra homomorphism `K →ₐ[k] k` is `χ_j` for exactly
one simple class `j`. The same holds for the ring characters `SplitK0 C →+* k` of the Grothendieck
ring and the S-matrix characters `TauCeti.SplitK0.sChar k C j`. This is the character theory
behind the modular identities of Etingof–Gelaki–Nikshych–Ostrik, §8.14, such as the square
identity `S² = dim(C) E` and the Verlinde formula.

## Main declarations

* `TauCeti.SplitK0.sAlgHom_injective_iff_isUnit`: the S-matrix is invertible if and only if the
  characters `χ_j` are pairwise distinct;
* `TauCeti.SplitK0.sAlgHom_bijective_iff_isUnit`: the S-matrix is invertible if and only if
  `j ↦ χ_j` is a bijection onto the `k`-algebra characters of the fusion algebra;
* `TauCeti.SplitK0.existsUnique_sAlgHom_eq`: for an invertible S-matrix, every `k`-algebra
  character of the fusion algebra is `χ_j` for a unique simple class `j`;
* `TauCeti.SplitK0.sAlgHomEquiv`: the resulting bijection between simple classes and characters;
* `TauCeti.SplitK0.sChar_injective_iff_isUnit`, `TauCeti.SplitK0.sChar_bijective_iff_isUnit`,
  `TauCeti.SplitK0.existsUnique_sChar_eq`, `TauCeti.SplitK0.sCharEquiv`: the same statements for
  the ring characters of `SplitK0 C`.

## References

* [P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor categories*][egno15], §§8.13–8.14,
  especially (8.49) and Proposition 8.13.11
-/

public section

open CategoryTheory MonoidalCategory
open scoped TensorProduct

universe w w' v u

namespace TauCeti

namespace SplitK0

variable (k : Type w') [Field k] [IsAlgClosed k]
variable (C : Type u) [Category.{v} C] [Abelian C] [MonoidalCategory C] [MonoidalPreadditive C]
  [BraidedCategory C] [RigidCategory C] [PivotalCategory C] [Linear k C] [MonoidalLinear k C]
  [IsFiniteSemisimpleCategory C] [Simple (𝟙_ C)] [FiniteDimensional k (𝟙_ C ⟶ 𝟙_ C)]
  [∀ j : SimpleClasses C, FiniteDimensional k (j.repr ⟶ j.repr)] [EssentiallySmall.{w} C]
  [Fintype (SimpleClasses C)] [DecidableEq (SimpleClasses C)]

/-- **Invertibility of the S-matrix via characters**: the S-matrix is invertible if and only if
the characters `χ_j : k ⊗[ℤ] SplitK0 C →ₐ[k] k` of the simple classes are pairwise distinct. -/
theorem sAlgHom_injective_iff_isUnit :
    Function.Injective (fun j : SimpleClasses C ↦ sAlgHom.{w} k C j) ↔ IsUnit (sMatrix k C) := by
  let d : SimpleClasses C → kˣ := fun j ↦ Units.mk0 (simpleDim k C j) (simpleDim_ne_zero j)
  refine ⟨fun h ↦ ?_, fun hS j j' hjj' ↦ ?_⟩
  · -- By Dedekind's lemma, the values `χ_j [Sᵢ] = S_ij / d_j` of the distinct characters,
    -- rescaled by `d_j`, form an invertible matrix, which is the transposed S-matrix.
    have hdet := ((simpleBasis C).baseChange k).isUnit_det_units_mul_apply h d
    have hmat : (Matrix.of fun j i ↦ (d j : k) * sAlgHom.{w} k C j
        ((simpleBasis C).baseChange k i)) = (sMatrix k C).transpose := by
      ext j i
      rw [Matrix.of_apply, Units.val_mk0, sAlgHom_baseChange_simpleBasis,
        mul_div_cancel₀ _ (simpleDim_ne_zero j), Matrix.transpose_apply]
    rwa [hmat, Matrix.det_transpose, ← Matrix.isUnit_iff_isUnit_det] at hdet
  · -- Equal characters `χ_j = χ_j'` make the rows `d_j⁻¹ • S_j` and `d_j'⁻¹ • S_j'` equal.
    refine (Matrix.linearIndependent_rows_of_isUnit hS).eq_of_smul_apply_eq_smul_apply
      (simpleDim k C j)⁻¹ (simpleDim k C j')⁻¹ j j' (inv_ne_zero (simpleDim_ne_zero j))
      (funext fun i ↦ ?_)
    have hi := DFunLike.congr_fun hjj' ((simpleBasis C).baseChange k i)
    simp only [sAlgHom_baseChange_simpleBasis] at hi
    simpa [Matrix.row_apply, sMatrix_comm j i, sMatrix_comm j' i, inv_mul_eq_div] using hi

/-- **Exhaustive character comparison**: the S-matrix is invertible if and only if every
`k`-algebra character of the fusion algebra `k ⊗[ℤ] SplitK0 C` is `χ_j` for exactly one simple
class `j`. -/
theorem sAlgHom_bijective_iff_isUnit :
    Function.Bijective (fun j : SimpleClasses C ↦ sAlgHom.{w} k C j) ↔ IsUnit (sMatrix k C) := by
  refine ⟨fun h ↦ (sAlgHom_injective_iff_isUnit.{w} k C).mp h.injective, fun h ↦ ?_⟩
  -- The fusion algebra has at most as many characters as its dimension, the number of classes.
  have : Module.Finite k (k ⊗[ℤ] SplitK0.{w} C) := .of_basis ((simpleBasis C).baseChange k)
  refine ((sAlgHom_injective_iff_isUnit.{w} k C).mpr h).bijective_of_nat_card_le
    ((card_algHom_le_finrank k _ k).trans_eq ?_)
  rw [Module.finrank_eq_card_basis ((simpleBasis C).baseChange k), Nat.card_eq_fintype_card]

/-- The S-matrix is invertible if and only if the S-matrix characters `SplitK0 C →+* k` of the
simple classes are pairwise distinct. -/
theorem sChar_injective_iff_isUnit :
    Function.Injective (fun j : SimpleClasses C ↦ sChar.{w} k C j) ↔ IsUnit (sMatrix k C) := by
  rw [← sAlgHom_injective_iff_isUnit.{w}]
  -- A character of `SplitK0 C` and its `k`-linear extension determine each other.
  refine forall₂_congr fun j j' ↦ imp_congr_left ⟨fun h ↦ Algebra.TensorProduct.ext_ring
    (AlgHom.ext fun x ↦ ?_), fun h ↦ RingHom.ext fun x ↦ ?_⟩
  · simp only at h
    simp [h]
  · simp only at h
    simpa using DFunLike.congr_fun h (1 ⊗ₜ[ℤ] x)

/-- **Exhaustive character comparison for the Grothendieck ring**: the S-matrix is invertible if
and only if every ring homomorphism `SplitK0 C →+* k` is the S-matrix character of exactly one
simple class. -/
theorem sChar_bijective_iff_isUnit :
    Function.Bijective (fun j : SimpleClasses C ↦ sChar.{w} k C j) ↔ IsUnit (sMatrix k C) := by
  refine ⟨fun h ↦ (sChar_injective_iff_isUnit.{w} k C).mp h.injective, fun h ↦
    ⟨(sChar_injective_iff_isUnit.{w} k C).mpr h, fun ψ ↦ ?_⟩⟩
  -- Extend `ψ` to the fusion algebra, and match the extension with some `χ_j`.
  obtain ⟨j, hj⟩ := ((sAlgHom_bijective_iff_isUnit.{w} k C).mpr h).surjective
    (AlgHom.liftEquiv ℤ k _ k ψ.toIntAlgHom)
  refine ⟨j, RingHom.ext fun x ↦ ?_⟩
  simpa using DFunLike.congr_fun hj (1 ⊗ₜ[ℤ] x)

variable {k C}

/-- If the S-matrix is invertible, every `k`-algebra character of the fusion algebra
`k ⊗[ℤ] SplitK0 C` is the S-matrix character `χ_j` of a unique simple class `j`. -/
theorem existsUnique_sAlgHom_eq (hS : IsUnit (sMatrix k C))
    (φ : (k ⊗[ℤ] SplitK0.{w} C) →ₐ[k] k) : ∃! j : SimpleClasses C, sAlgHom.{w} k C j = φ :=
  ((sAlgHom_bijective_iff_isUnit.{w} k C).mpr hS).existsUnique φ

/-- If the S-matrix is invertible, every ring homomorphism `SplitK0 C →+* k` is the S-matrix
character of a unique simple class. -/
theorem existsUnique_sChar_eq (hS : IsUnit (sMatrix k C)) (ψ : SplitK0.{w} C →+* k) :
    ∃! j : SimpleClasses C, sChar.{w} k C j = ψ :=
  ((sChar_bijective_iff_isUnit.{w} k C).mpr hS).existsUnique ψ

/-- For an invertible S-matrix, the bijection `j ↦ χ_j` between the simple classes and the
`k`-algebra characters of the fusion algebra `k ⊗[ℤ] SplitK0 C`. -/
noncomputable def sAlgHomEquiv (hS : IsUnit (sMatrix k C)) :
    SimpleClasses C ≃ ((k ⊗[ℤ] SplitK0.{w} C) →ₐ[k] k) :=
  .ofBijective _ ((sAlgHom_bijective_iff_isUnit.{w} k C).mpr hS)

/-- The bijection `TauCeti.SplitK0.sAlgHomEquiv` sends a simple class `j` to `χ_j`. -/
@[simp]
theorem sAlgHomEquiv_apply (hS : IsUnit (sMatrix k C)) (j : SimpleClasses C) :
    sAlgHomEquiv.{w} hS j = sAlgHom.{w} k C j :=
  Equiv.ofBijective_apply _ _ j

/-- The inverse of the bijection `TauCeti.SplitK0.sAlgHomEquiv` sends a character `φ` to the
simple class `j` with `χ_j = φ`. -/
@[simp]
theorem sAlgHom_sAlgHomEquiv_symm_apply (hS : IsUnit (sMatrix k C))
    (φ : (k ⊗[ℤ] SplitK0.{w} C) →ₐ[k] k) : sAlgHom.{w} k C ((sAlgHomEquiv.{w} hS).symm φ) = φ :=
  (sAlgHomEquiv_apply hS _).symm.trans ((sAlgHomEquiv hS).apply_symm_apply φ)

/-- The inverse of the bijection `TauCeti.SplitK0.sAlgHomEquiv` sends `χ_j` back to `j`. -/
@[simp]
theorem sAlgHomEquiv_symm_sAlgHom (hS : IsUnit (sMatrix k C)) (j : SimpleClasses C) :
    (sAlgHomEquiv.{w} hS).symm (sAlgHom.{w} k C j) = j := by
  rw [← sAlgHomEquiv_apply hS, Equiv.symm_apply_apply]

/-- For an invertible S-matrix, the bijection `j ↦ sChar k C j` between the simple classes and
the ring homomorphisms `SplitK0 C →+* k`. -/
noncomputable def sCharEquiv (hS : IsUnit (sMatrix k C)) :
    SimpleClasses C ≃ (SplitK0.{w} C →+* k) :=
  .ofBijective _ ((sChar_bijective_iff_isUnit.{w} k C).mpr hS)

/-- The bijection `TauCeti.SplitK0.sCharEquiv` sends a simple class `j` to `sChar k C j`. -/
@[simp]
theorem sCharEquiv_apply (hS : IsUnit (sMatrix k C)) (j : SimpleClasses C) :
    sCharEquiv.{w} hS j = sChar.{w} k C j :=
  Equiv.ofBijective_apply _ _ j

/-- The inverse of the bijection `TauCeti.SplitK0.sCharEquiv` sends a ring homomorphism `ψ` to
the simple class `j` with `sChar k C j = ψ`. -/
@[simp]
theorem sChar_sCharEquiv_symm_apply (hS : IsUnit (sMatrix k C)) (ψ : SplitK0.{w} C →+* k) :
    sChar.{w} k C ((sCharEquiv.{w} hS).symm ψ) = ψ :=
  (sCharEquiv_apply hS _).symm.trans ((sCharEquiv hS).apply_symm_apply ψ)

/-- The inverse of the bijection `TauCeti.SplitK0.sCharEquiv` sends `sChar k C j` back to `j`. -/
@[simp]
theorem sCharEquiv_symm_sChar (hS : IsUnit (sMatrix k C)) (j : SimpleClasses C) :
    (sCharEquiv.{w} hS).symm (sChar.{w} k C j) = j := by
  rw [← sCharEquiv_apply hS, Equiv.symm_apply_apply]

end SplitK0

end TauCeti
