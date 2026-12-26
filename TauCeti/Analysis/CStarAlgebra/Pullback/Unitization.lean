/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Pullback.Basic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Unitization
import TauCeti.LinearAlgebra.Matrix.ConjTranspose
import TauCeti.LinearAlgebra.Matrix.StarProjection.Basic

/-!
# Matrices over the unitization of a pullback of C⋆-algebras

Let `D = A ×_C B` be the pullback of `φ : A → C` and `ψ : B → C`. Its unitization is the pullback of
the unitizations: a matrix over `D⁺` is the same thing as a pair of matrices over `A⁺` and `B⁺` with
the same image over `C⁺`. These are the matrices which represent classes in the `K`-theory of `D`.

## Main results

* `TauCeti.CStarPullback.matrix_unitization_ext`: a matrix over `D⁺` is determined by its images
  over `A⁺` and `B⁺`.
* `TauCeti.CStarPullback.exists_matrix_unitization_map_eq`: matrices over `A⁺` and `B⁺` with the
  same image over `C⁺` come from a matrix over `D⁺`.
* `TauCeti.CStarPullback.exists_units_matrix_unitization_map_eq`,
  `TauCeti.CStarPullback.exists_isStarProjection_matrix_unitization_map_eq`: if the two matrices are
  invertible, or star projections, then so is the matrix over `D⁺`.
* `TauCeti.CStarPullback.isStarProjection_matrix_unitization_iff`: a matrix over `D⁺` is a star
  projection exactly when its images over `A⁺` and `B⁺` are.
* `TauCeti.CStarPullback.map_starMap_inl_eq`: recognizes the image over `D⁺` of a matrix over `J⁺`,
  for an ideal `J` of `A` contained in the kernel of `φ`.
-/

public section

open Unitization (starMap)

namespace TauCeti.CStarPullback

variable {A B C : Type*} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
  [NonUnitalCStarAlgebra C] {φ : A →⋆ₙₐ[ℂ] C} {ψ : B →⋆ₙₐ[ℂ] C} {l m : Type*}

/-- The images over `A⁺` and `B⁺` of a matrix over the unitization of the pullback of `φ : A → C`
and `ψ : B → C` have the same image over `C⁺`. -/
theorem matrix_map_starMap_fstHom_map_starMap (M : Matrix l m (Unitization ℂ (CStarPullback φ ψ))) :
    (M.map (starMap (fstHom φ ψ))).map (starMap φ) =
      (M.map (starMap (sndHom φ ψ))).map (starMap ψ) := by
  rw [Matrix.map_map, Matrix.map_map,
    Unitization.starMap_comp_starMap_of_comp_eq (comp_fstHom_eq φ ψ)]

/-- Matrices over the unitization of the pullback `A ×_C B` are equal when their images over `A⁺`
and over `B⁺` are equal. -/
theorem matrix_unitization_ext {M N : Matrix l m (Unitization ℂ (CStarPullback φ ψ))}
    (h₁ : M.map (starMap (fstHom φ ψ)) = N.map (starMap (fstHom φ ψ)))
    (h₂ : M.map (starMap (sndHom φ ψ)) = N.map (starMap (sndHom φ ψ))) : M = N := by
  refine Matrix.ext fun i j ↦ Unitization.ext ?_ (CStarPullback.ext ?_ ?_)
  · simpa using congrArg (·.fst) (congr_fun₂ h₁ i j)
  · simpa using congrArg (·.snd) (congr_fun₂ h₁ i j)
  · simpa using congrArg (·.snd) (congr_fun₂ h₂ i j)

/-- **Gluing matrices.** Matrices over `A⁺` and `B⁺` with the same image over `C⁺` are the images of
a matrix over the unitization of the pullback `A ×_C B`, which is unique by
`TauCeti.CStarPullback.matrix_unitization_ext`. -/
theorem exists_matrix_unitization_map_eq {M : Matrix l m (Unitization ℂ A)}
    {N : Matrix l m (Unitization ℂ B)} (h : M.map (starMap φ) = N.map (starMap ψ)) :
    ∃ P : Matrix l m (Unitization ℂ (CStarPullback φ ψ)),
      P.map (starMap (fstHom φ ψ)) = M ∧ P.map (starMap (sndHom φ ψ)) = N := by
  have hfst (i j) : (M i j).fst = (N i j).fst := by
    simpa using congrArg (·.fst) (congr_fun₂ h i j)
  have hsnd (i j) : φ (M i j).snd = ψ (N i j).snd := by
    simpa using congrArg (·.snd) (congr_fun₂ h i j)
  refine ⟨.of fun i j ↦ .inl (M i j).fst + (mk φ ψ _ _ (hsnd i j) : Unitization ℂ _),
    Matrix.ext fun i j ↦ ?_, Matrix.ext fun i j ↦ ?_⟩
  · ext <;> simp
  · ext <;> simp [hfst]

/-- **Gluing invertible matrices.** Invertible matrices over `A⁺` and `B⁺` with the same image over
`C⁺` are the images of an invertible matrix over the unitization of the pullback `A ×_C B`. -/
theorem exists_units_matrix_unitization_map_eq [Fintype m] [DecidableEq m]
    {u : GL m (Unitization ℂ A)} {v : GL m (Unitization ℂ B)}
    (h : (u : Matrix m m (Unitization ℂ A)).map (starMap φ) =
      (v : Matrix m m (Unitization ℂ B)).map (starMap ψ)) :
    ∃ w : GL m (Unitization ℂ (CStarPullback φ ψ)),
      (w : Matrix m m (Unitization ℂ (CStarPullback φ ψ))).map (starMap (fstHom φ ψ)) = u ∧
        (w : Matrix m m (Unitization ℂ (CStarPullback φ ψ))).map (starMap (sndHom φ ψ)) = v := by
  have h' : Units.map ((starMap φ : Unitization ℂ A →+* Unitization ℂ C).mapMatrix
        (m := m)).toMonoidHom u =
      Units.map ((starMap ψ : Unitization ℂ B →+* Unitization ℂ C).mapMatrix
        (m := m)).toMonoidHom v := Units.ext (by simpa using h)
  obtain ⟨P, hP₁, hP₂⟩ := exists_matrix_unitization_map_eq h
  obtain ⟨Q, hQ₁, hQ₂⟩ := exists_matrix_unitization_map_eq
    (M := (u⁻¹).val) (N := (v⁻¹).val) (φ := φ) (ψ := ψ)
    (by simpa [← map_inv] using congrArg (fun w ↦ (w⁻¹).val) h')
  refine ⟨⟨P, Q, matrix_unitization_ext ?_ ?_, matrix_unitization_ext ?_ ?_⟩, hP₁, hP₂⟩
  all_goals simp only [Matrix.map_mul, hP₁, hP₂, hQ₁, hQ₂, Units.mul_inv, Units.inv_mul,
    Matrix.map_one _ (map_zero _) (map_one _)]

/-- A matrix over the unitization of the pullback `A ×_C B` is a star projection exactly when its
images over `A⁺` and over `B⁺` are star projections. -/
theorem isStarProjection_matrix_unitization_iff [Fintype m]
    {P : Matrix m m (Unitization ℂ (CStarPullback φ ψ))} :
    IsStarProjection P ↔ IsStarProjection (P.map (starMap (fstHom φ ψ))) ∧
      IsStarProjection (P.map (starMap (sndHom φ ψ))) := by
  refine ⟨fun h ↦ ⟨h.matrix_map _, h.matrix_map _⟩, fun ⟨h₁, h₂⟩ ↦
    ⟨matrix_unitization_ext ?_ ?_, matrix_unitization_ext ?_ ?_⟩⟩
  · rw [Matrix.map_mul, h₁.isIdempotentElem.eq]
  · rw [Matrix.map_mul, h₂.isIdempotentElem.eq]
  · rw [Matrix.star_map, h₁.isSelfAdjoint.star_eq]
  · rw [Matrix.star_map, h₂.isSelfAdjoint.star_eq]

/-- **Gluing projections.** Star projections over `A⁺` and `B⁺` with the same image over `C⁺` are
the images of a star projection over the unitization of the pullback `A ×_C B`. -/
theorem exists_isStarProjection_matrix_unitization_map_eq [Fintype m]
    {p : Matrix m m (Unitization ℂ A)} {q : Matrix m m (Unitization ℂ B)}
    (hp : IsStarProjection p) (hq : IsStarProjection q)
    (h : p.map (starMap φ) = q.map (starMap ψ)) :
    ∃ P : Matrix m m (Unitization ℂ (CStarPullback φ ψ)), IsStarProjection P ∧
      P.map (starMap (fstHom φ ψ)) = p ∧ P.map (starMap (sndHom φ ψ)) = q := by
  obtain ⟨P, rfl, rfl⟩ := exists_matrix_unitization_map_eq h
  exact ⟨P, isStarProjection_matrix_unitization_iff.2 ⟨hp, hq⟩, rfl, rfl⟩

/-- Let `ι : J → A` be a star homomorphism with `φ ∘ ι = 0`. If a matrix `P` over the unitization of
the pullback `A ×_C B` has the same image over `A⁺` as a matrix `E` over `J⁺`, and its image over
`B⁺` is a scalar matrix, then `P` is the image of `E` under `j ↦ (ι j, 0)`. -/
theorem map_starMap_inl_eq {J : Type*} [NonUnitalSemiring J] [StarRing J] [Module ℂ J]
    [IsScalarTower ℂ J J] [SMulCommClass ℂ J J] {ι : J →⋆ₙₐ[ℂ] A} (h : φ.comp ι = 0)
    {E : Matrix l m (Unitization ℂ J)} {P : Matrix l m (Unitization ℂ (CStarPullback φ ψ))}
    {N : Matrix l m ℂ} (h₁ : P.map (starMap (fstHom φ ψ)) = E.map (starMap ι))
    (h₂ : P.map (starMap (sndHom φ ψ)) = N.map (algebraMap ℂ (Unitization ℂ B))) :
    E.map (starMap (inl ψ ι h)) = P := by
  -- The scalar parts of `E`, of `P` and of `N` agree.
  have hE (i j) : (E i j).fst = N i j := by
    have h₁' := congrArg (·.fst) (congr_fun₂ h₁ i j)
    have h₂' := congrArg (·.fst) (congr_fun₂ h₂ i j)
    simp only [Matrix.map_apply, Unitization.fst_starMap, Unitization.algebraMap_eq_inl,
      Unitization.fst_inl] at h₁' h₂'
    rw [← h₁', h₂']
  refine matrix_unitization_ext ?_ ?_
  · rw [h₁, Matrix.map_map, ← StarAlgHom.coe_comp, ← Unitization.starMap_comp, fstHom_comp_inl]
  · rw [h₂, Matrix.map_map, ← StarAlgHom.coe_comp, ← Unitization.starMap_comp, sndHom_comp_inl]
    ext i j <;> simp [hE]

end TauCeti.CStarPullback
