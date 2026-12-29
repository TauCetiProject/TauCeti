/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Bialgebra.Equiv
public import TauCeti.Algebra.Group.Invertible
public import TauCeti.Data.Matrix.Mul
public import TauCeti.LinearAlgebra.Matrix.Congruence
public import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Basic
public import TauCeti.QuantumGroups.FreeOrthogonal.Star
import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.FromMatrix
import TauCeti.LinearAlgebra.Matrix.ConjTranspose

/-!
# Rescaling and congruence of the parameter of a free orthogonal quantum group

The free orthogonal quantum group `O_F^+` is unchanged by two operations on its parameter `F`, and
this file compares the presentations `FreeOrthogonalAlgebra F` accordingly.

* **Rescaling.** For `c ≠ 0` the relation `u (c F) = (c F) ū` is equivalent to `u F = F ū`, so
  `FreeOrthogonalAlgebra (c • F)` and `FreeOrthogonalAlgebra F` are isomorphic bialgebras, through
  the map that is the identity on the generators.
* **Congruence.** For an invertible matrix `V`, if `(v, w)` satisfies the relations for `F`, then
  `(V v V⁻¹, (V⁻¹)ᵀ w Vᵀ)` satisfies them for the congruent parameter `V F Vᵀ`. This gives a
  bialgebra isomorphism from `FreeOrthogonalAlgebra (V * F * Vᵀ)` to `FreeOrthogonalAlgebra F`
  taking the fundamental matrix to `V u V⁻¹`: the fundamental representation of `O_(V F Vᵀ)^+`
  is that of `O_F^+` read in the basis changed by `V`.

For Banica's parameters, invertible `F` with `F * F.map star` scalar, both operations preserve
the star structure, provided that in the second the matrix `V` is unitary: then `(V⁻¹)ᵀ` is the
entrywise conjugate of `V`, so `(V⁻¹)ᵀ ū Vᵀ` is the entrywise adjoint of `V u V⁻¹`. Rescaling and
unitary congruence keep `F * F.map star` scalar (`Matrix.smul_mul_map_star_mem_range_scalar` in
`TauCeti.LinearAlgebra.Matrix.ConjTranspose` and
`Matrix.mul_mul_transpose_mul_map_star_mem_range_scalar` in
`TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Basic`), so they stay among Banica's parameters. These
facts, and the invertibility of `c • F` and `V * F * Vᵀ`, are instances, so the star structures on
the rescaled and congruent presentations are found automatically from those on `F`, given
`Invertible c`, and `Invertible V` with `Fact (V ∈ unitary (Matrix n n ℂ))`. For a general
invertible `V` the congruent parameter need not be one of Banica's, although the bialgebra
comparison still holds.

## Main definitions

* `TauCeti.FreeOrthogonalAlgebra.smulBialgEquiv`: for `c ≠ 0`, the bialgebra isomorphism
  `FreeOrthogonalAlgebra (c • F) ≃ FreeOrthogonalAlgebra F`, the identity on generators.
* `TauCeti.FreeOrthogonalAlgebra.congruenceBialgEquiv`: for invertible `V`, the bialgebra
  isomorphism `FreeOrthogonalAlgebra (V * F * Vᵀ) ≃ FreeOrthogonalAlgebra F` taking `u` to
  `V u V⁻¹`.
* `Matrix.fact_smul_mul_map_star_mem_range_scalar`,
  `Matrix.fact_mul_mul_transpose_mul_map_star_mem_range_scalar`: the instances recording that
  rescaling and unitary congruence keep Banica's condition that `F * F.map star` is scalar.
* `TauCeti.FreeOrthogonalAlgebra.smulStarAlgEquiv`,
  `TauCeti.FreeOrthogonalAlgebra.congruenceStarAlgEquiv`: the same maps as star algebra
  isomorphisms, for Banica's parameters and, in the second case, unitary `V`.

## Main results

* `TauCeti.FreeOrthogonalAlgebra.isGeneratorPair_smul_iff`: the relations for `c • F` and for `F`
  agree when `c ≠ 0`.
* `TauCeti.FreeOrthogonalAlgebra.IsGeneratorPair.congruence`: the relations transform under
  congruence of the parameter.
* `TauCeti.FreeOrthogonalAlgebra.map_smulBialgEquiv_fundamentalMatrix`,
  `TauCeti.FreeOrthogonalAlgebra.map_smulBialgEquiv_conjFundamentalMatrix`: rescaling takes the
  matrices `u` and `ū` to `u` and `ū`.
* `TauCeti.FreeOrthogonalAlgebra.map_congruenceBialgEquiv_fundamentalMatrix`,
  `TauCeti.FreeOrthogonalAlgebra.map_congruenceBialgEquiv_conjFundamentalMatrix`: the induced
  transformations `u ↦ V u V⁻¹` and `ū ↦ (V⁻¹)ᵀ ū Vᵀ` of the fundamental matrix and its conjugate.

## References

* T. Banica, *Théorie des représentations du groupe quantique compact libre O(n)*,
  C. R. Acad. Sci. Paris Sér. I Math. 322 (1996), 241–244.
* S. Wang, *Structure and isomorphism classification of compact quantum groups `A_u(Q)` and
  `B_u(Q)`*, J. Operator Theory 48 (2002), 573–583, where the free orthogonal quantum groups are
  compared under rescaling and unitary congruence of the parameter.
-/

public section

open Matrix
open scoped TensorProduct

namespace TauCeti.FreeOrthogonalAlgebra

variable {n : Type*} [Fintype n] [DecidableEq n] {F : Matrix n n ℂ}

/-! ### The relations under rescaling and congruence -/

section IsGeneratorPair

variable {A : Type*} [Semiring A] [Algebra ℂ A]

/-- For `c ≠ 0`, a pair satisfies the defining relations for `c • F` exactly when it satisfies
them for `F`: only the relation `v F = F w` involves `F`, and it is linear in `F`. -/
theorem isGeneratorPair_smul_iff {c : ℂ} (hc : c ≠ 0) {v w : Matrix n n A} :
    IsGeneratorPair (c • F) v w ↔ IsGeneratorPair F v w := by
  have hmap : (c • F).map (algebraMap ℂ A) = c • F.map (algebraMap ℂ A) :=
    Matrix.map_smul (algebraMap ℂ A) c (map_smul (Algebra.linearMap ℂ A) c) F
  have key : v * (c • F).map (algebraMap ℂ A) = (c • F).map (algebraMap ℂ A) * w ↔
      v * F.map (algebraMap ℂ A) = F.map (algebraMap ℂ A) * w := by
    rw [hmap, Matrix.mul_smul, Matrix.smul_mul]
    exact (MulAction.injective₀ hc).eq_iff
  exact ⟨fun h ↦ ⟨h.mul_transpose, h.transpose_mul, key.1 h.mul_map_algebraMap⟩,
    fun h ↦ ⟨h.mul_transpose, h.transpose_mul, key.2 h.mul_map_algebraMap⟩⟩

/-- Congruence of the parameter: if `(v, w)` satisfies the defining relations for `F` and `W` is a
left inverse of the square matrix `V`, then `(V v W, Wᵀ w Vᵀ)` satisfies them for `V F Vᵀ`. -/
theorem IsGeneratorPair.congruence {v w : Matrix n n A} (h : IsGeneratorPair F v w)
    {V W : Matrix n n ℂ} (hWV : W * V = 1) :
    IsGeneratorPair (V * F * Vᵀ) (V.map (algebraMap ℂ A) * v * W.map (algebraMap ℂ A))
      (Wᵀ.map (algebraMap ℂ A) * w * Vᵀ.map (algebraMap ℂ A)) := by
  have hVW : V * W = 1 := mul_eq_one_comm.1 hWV
  have hWV' : W.map (algebraMap ℂ A) * V.map (algebraMap ℂ A) = 1 :=
    map_mul_map_eq_one _ _ hWV
  have hVW' : V.map (algebraMap ℂ A) * W.map (algebraMap ℂ A) = 1 :=
    map_mul_map_eq_one _ _ hVW
  have hVWt : Vᵀ.map (algebraMap ℂ A) * Wᵀ.map (algebraMap ℂ A) = 1 :=
    transpose_map_mul_transpose_map_eq_one_of_mul_eq_one _ hWV
  have htr : (Wᵀ.map (algebraMap ℂ A) * w * Vᵀ.map (algebraMap ℂ A))ᵀ =
      V.map (algebraMap ℂ A) * wᵀ * W.map (algebraMap ℂ A) := by
    rw [transpose_mul_of_commute (N := Vᵀ.map (algebraMap ℂ A))
        fun _ _ _ ↦ Algebra.commute_algebraMap_right _ _,
      transpose_mul_of_commute (M := Wᵀ.map (algebraMap ℂ A))
        fun _ _ _ ↦ Algebra.commute_algebraMap_left _ _,
      transpose_map, transpose_map, transpose_transpose, transpose_transpose, Matrix.mul_assoc]
  refine ⟨?_, ?_, ?_⟩
  · rw [htr]
    exact mul_mul_mul_mul_mul_eq_one hVW' hWV' h.mul_transpose
  · rw [htr]
    exact mul_mul_mul_mul_mul_eq_one hVW' hWV' h.transpose_mul
  · rw [Matrix.map_mul, Matrix.map_mul]
    calc V.map (algebraMap ℂ A) * v * W.map (algebraMap ℂ A) *
          (V.map (algebraMap ℂ A) * F.map (algebraMap ℂ A) * Vᵀ.map (algebraMap ℂ A))
        = V.map (algebraMap ℂ A) * (v * F.map (algebraMap ℂ A)) * Vᵀ.map (algebraMap ℂ A) := by
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc (W.map _), hWV', Matrix.one_mul]
      _ = V.map (algebraMap ℂ A) * (F.map (algebraMap ℂ A) * w) * Vᵀ.map (algebraMap ℂ A) := by
          rw [h.mul_map_algebraMap]
      _ = V.map (algebraMap ℂ A) * F.map (algebraMap ℂ A) * Vᵀ.map (algebraMap ℂ A) *
          (Wᵀ.map (algebraMap ℂ A) * w * Vᵀ.map (algebraMap ℂ A)) := by
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc (Vᵀ.map _), hVWt, Matrix.one_mul]

end IsGeneratorPair

/-! ### Equivalences determined by the matrices of generators -/

section MatrixEquiv

variable (G : Matrix n n ℂ)

/-- An algebra equivalence between the presented algebras that intertwines the counits and
comultiplications on the matrices of generators is a bialgebra equivalence. -/
private noncomputable def bialgEquivOfMap {H : Matrix n n ℂ}
    (e : FreeOrthogonalAlgebra G ≃ₐ[ℂ] FreeOrthogonalAlgebra H)
    (hcounit : ((fundamentalMatrix G).map e).map
        (Bialgebra.counitAlgHom ℂ (FreeOrthogonalAlgebra H)) = 1)
    (hcounit' : ((conjFundamentalMatrix G).map e).map
        (Bialgebra.counitAlgHom ℂ (FreeOrthogonalAlgebra H)) = 1)
    (hcomul : ((fundamentalMatrix G).map e).map
        (Bialgebra.comulAlgHom ℂ (FreeOrthogonalAlgebra H)) =
      ((fundamentalMatrix G).map e).map (Algebra.TensorProduct.includeLeft (S := ℂ)) *
        ((fundamentalMatrix G).map e).map Algebra.TensorProduct.includeRight)
    (hcomul' : ((conjFundamentalMatrix G).map e).map
        (Bialgebra.comulAlgHom ℂ (FreeOrthogonalAlgebra H)) =
      ((conjFundamentalMatrix G).map e).map (Algebra.TensorProduct.includeLeft (S := ℂ)) *
        ((conjFundamentalMatrix G).map e).map Algebra.TensorProduct.includeRight) :
    FreeOrthogonalAlgebra G ≃ₐc[ℂ] FreeOrthogonalAlgebra H :=
  .ofAlgEquiv e
    (hom_ext_map
      (by
        rw [AlgHom.coe_comp, ← Matrix.map_map, map_counitAlgHom_fundamentalMatrix,
          AlgEquiv.coe_toAlgHom, hcounit])
      (by
        rw [AlgHom.coe_comp, ← Matrix.map_map, map_counitAlgHom_conjFundamentalMatrix,
          AlgEquiv.coe_toAlgHom, hcounit']))
    (hom_ext_map
      (by
        rw [map_tensorMap_comp_comulAlgHom _ (map_comulAlgHom_fundamentalMatrix G), AlgHom.coe_comp,
          ← Matrix.map_map, AlgEquiv.coe_toAlgHom, hcomul])
      (by
        rw [map_tensorMap_comp_comulAlgHom _ (map_comulAlgHom_conjFundamentalMatrix G),
          AlgHom.coe_comp, ← Matrix.map_map, AlgEquiv.coe_toAlgHom, hcomul']))

/-- The algebra equivalence between two presented algebras given by mutually inverse pairs: a pair
for `H` in `FreeOrthogonalAlgebra G` and a pair for `G` in `FreeOrthogonalAlgebra H`, each of
which the map induced by the other sends to the matrices of generators. -/
private noncomputable def liftAlgEquiv {H : Matrix n n ℂ}
    {v w : Matrix n n (FreeOrthogonalAlgebra H)}
    (h : IsGeneratorPair G v w) {v' w' : Matrix n n (FreeOrthogonalAlgebra G)}
    (h' : IsGeneratorPair H v' w') (hv : v'.map (lift h) = fundamentalMatrix H)
    (hw : w'.map (lift h) = conjFundamentalMatrix H) (hv' : v.map (lift h') = fundamentalMatrix G)
    (hw' : w.map (lift h') = conjFundamentalMatrix G) :
    FreeOrthogonalAlgebra G ≃ₐ[ℂ] FreeOrthogonalAlgebra H :=
  .ofAlgHom (lift h) (lift h')
    (hom_ext_map
      (by rw [AlgHom.coe_comp, ← Matrix.map_map, map_lift_fundamentalMatrix, hv, AlgHom.coe_id,
        Matrix.map_id])
      (by rw [AlgHom.coe_comp, ← Matrix.map_map, map_lift_conjFundamentalMatrix, hw,
        AlgHom.coe_id, Matrix.map_id]))
    (hom_ext_map
      (by rw [AlgHom.coe_comp, ← Matrix.map_map, map_lift_fundamentalMatrix, hv', AlgHom.coe_id,
        Matrix.map_id])
      (by rw [AlgHom.coe_comp, ← Matrix.map_map, map_lift_conjFundamentalMatrix, hw',
        AlgHom.coe_id, Matrix.map_id]))

private theorem coe_liftAlgEquiv {H : Matrix n n ℂ} {v w : Matrix n n (FreeOrthogonalAlgebra H)}
    (h : IsGeneratorPair G v w) {v' w' : Matrix n n (FreeOrthogonalAlgebra G)}
    (h' : IsGeneratorPair H v' w') (hv hw hv' hw') :
    ⇑(liftAlgEquiv G h h' hv hw hv' hw') = lift h := (rfl)

end MatrixEquiv

/-! ### Rescaling the parameter -/

section Smul

variable (F) {c : ℂ} (hc : c ≠ 0)

/-- For `c ≠ 0`, the bialgebras presented by the relations for `c • F` and for `F` are isomorphic,
through the identity on the generators `u_ij` and `ū_ij`. -/
noncomputable def smulBialgEquiv :
    FreeOrthogonalAlgebra (c • F) ≃ₐc[ℂ] FreeOrthogonalAlgebra F :=
  have h := (isGeneratorPair_smul_iff hc).2 (isGeneratorPair F)
  bialgEquivOfMap (c • F)
    (liftAlgEquiv (c • F) h ((isGeneratorPair_smul_iff hc).1 (isGeneratorPair (c • F)))
      (map_lift_fundamentalMatrix _) (map_lift_conjFundamentalMatrix _)
      (map_lift_fundamentalMatrix _) (map_lift_conjFundamentalMatrix _))
    (by rw [coe_liftAlgEquiv, map_lift_fundamentalMatrix, map_counitAlgHom_fundamentalMatrix])
    (by rw [coe_liftAlgEquiv, map_lift_conjFundamentalMatrix,
      map_counitAlgHom_conjFundamentalMatrix])
    (by rw [coe_liftAlgEquiv, map_lift_fundamentalMatrix, map_comulAlgHom_fundamentalMatrix])
    (by rw [coe_liftAlgEquiv, map_lift_conjFundamentalMatrix,
      map_comulAlgHom_conjFundamentalMatrix])

/-- The rescaling isomorphism is the identity on the fundamental matrix. -/
@[simp]
theorem smulBialgEquiv_fundamentalMatrix_apply (i j : n) :
    smulBialgEquiv F hc (fundamentalMatrix (c • F) i j) = fundamentalMatrix F i j :=
  lift_fundamentalMatrix_apply _ i j

/-- The rescaling isomorphism is the identity on the conjugate fundamental matrix. -/
@[simp]
theorem smulBialgEquiv_conjFundamentalMatrix_apply (i j : n) :
    smulBialgEquiv F hc (conjFundamentalMatrix (c • F) i j) = conjFundamentalMatrix F i j :=
  lift_conjFundamentalMatrix_apply _ i j

/-- The inverse of the rescaling isomorphism is the identity on the fundamental matrix. -/
@[simp]
theorem smulBialgEquiv_symm_fundamentalMatrix_apply (i j : n) :
    (smulBialgEquiv F hc).symm (fundamentalMatrix F i j) = fundamentalMatrix (c • F) i j :=
  lift_fundamentalMatrix_apply _ i j

/-- The inverse of the rescaling isomorphism is the identity on the conjugate fundamental
matrix. -/
@[simp]
theorem smulBialgEquiv_symm_conjFundamentalMatrix_apply (i j : n) :
    (smulBialgEquiv F hc).symm (conjFundamentalMatrix F i j) = conjFundamentalMatrix (c • F) i j :=
  lift_conjFundamentalMatrix_apply _ i j

/-- The rescaling isomorphism takes the fundamental matrix of `O_(c F)^+` to that of `O_F^+`. -/
theorem map_smulBialgEquiv_fundamentalMatrix :
    (fundamentalMatrix (c • F)).map (smulBialgEquiv F hc) = fundamentalMatrix F :=
  map_lift_fundamentalMatrix _

/-- The rescaling isomorphism takes the conjugate fundamental matrix of `O_(c F)^+` to that of
`O_F^+`. -/
theorem map_smulBialgEquiv_conjFundamentalMatrix :
    (conjFundamentalMatrix (c • F)).map (smulBialgEquiv F hc) = conjFundamentalMatrix F :=
  map_lift_conjFundamentalMatrix _

end Smul

/-! ### Congruence of the parameter -/

section Congruence

variable (F) (V : Matrix n n ℂ) [Invertible V]

private theorem isGeneratorPair_congruence : IsGeneratorPair (V * F * Vᵀ)
    (V.map (algebraMap ℂ (FreeOrthogonalAlgebra F)) * fundamentalMatrix F *
      (⅟V).map (algebraMap ℂ (FreeOrthogonalAlgebra F)))
    ((⅟V)ᵀ.map (algebraMap ℂ (FreeOrthogonalAlgebra F)) * conjFundamentalMatrix F *
      Vᵀ.map (algebraMap ℂ (FreeOrthogonalAlgebra F))) :=
  (isGeneratorPair F).congruence (invOf_mul_self V)

private theorem isGeneratorPair_congruence_symm : IsGeneratorPair F
    ((⅟V).map (algebraMap ℂ (FreeOrthogonalAlgebra (V * F * Vᵀ))) *
      fundamentalMatrix (V * F * Vᵀ) * V.map (algebraMap ℂ (FreeOrthogonalAlgebra (V * F * Vᵀ))))
    (Vᵀ.map (algebraMap ℂ (FreeOrthogonalAlgebra (V * F * Vᵀ))) *
      conjFundamentalMatrix (V * F * Vᵀ) *
        (⅟V)ᵀ.map (algebraMap ℂ (FreeOrthogonalAlgebra (V * F * Vᵀ)))) := by
  have h := (isGeneratorPair (V * F * Vᵀ)).congruence (mul_invOf_self V)
  rwa [mul_mul_mul_transpose_mul_transpose_of_mul_eq_one (invOf_mul_self V)] at h

/-- Congruence of the parameter by an invertible matrix `V`: the bialgebras presented by the
relations for `V F Vᵀ` and for `F` are isomorphic, through the map taking the fundamental matrix
`u` of the first to `V u V⁻¹` and its conjugate `ū` to `(V⁻¹)ᵀ ū Vᵀ`. -/
noncomputable def congruenceBialgEquiv :
    FreeOrthogonalAlgebra (V * F * Vᵀ) ≃ₐc[ℂ] FreeOrthogonalAlgebra F :=
  bialgEquivOfMap (V * F * Vᵀ)
    (liftAlgEquiv (V * F * Vᵀ) (isGeneratorPair_congruence F V)
      (isGeneratorPair_congruence_symm F V)
      (by rw [map_map_algebraMap_mul_mul_map_algebraMap, map_lift_fundamentalMatrix,
        mul_mul_mul_mul_of_mul_eq_one (map_mul_map_eq_one _ _ (invOf_mul_self V))])
      (by rw [map_map_algebraMap_mul_mul_map_algebraMap, map_lift_conjFundamentalMatrix,
        mul_mul_mul_mul_of_mul_eq_one (map_mul_map_eq_one Vᵀ (A := (⅟V)ᵀ) _ (mul_invOf_self Vᵀ))])
      (by rw [map_map_algebraMap_mul_mul_map_algebraMap, map_lift_fundamentalMatrix,
        mul_mul_mul_mul_of_mul_eq_one (map_mul_map_eq_one _ _ (mul_invOf_self V))])
      (by rw [map_map_algebraMap_mul_mul_map_algebraMap, map_lift_conjFundamentalMatrix,
        mul_mul_mul_mul_of_mul_eq_one
          (map_mul_map_eq_one (⅟V)ᵀ (A := Vᵀ) _ (invOf_mul_self Vᵀ))]))
    (by
      rw [coe_liftAlgEquiv, map_lift_fundamentalMatrix]
      exact map_map_algebraMap_mul_mul_map_algebraMap_eq_one _
        (map_counitAlgHom_fundamentalMatrix F) (mul_invOf_self V))
    (by
      rw [coe_liftAlgEquiv, map_lift_conjFundamentalMatrix]
      exact map_map_algebraMap_mul_mul_map_algebraMap_eq_one _
        (map_counitAlgHom_conjFundamentalMatrix F) (invOf_mul_self Vᵀ))
    (by
      rw [coe_liftAlgEquiv, map_lift_fundamentalMatrix]
      exact map_map_algebraMap_mul_mul_map_algebraMap_eq_mul _ _ _
        (map_comulAlgHom_fundamentalMatrix F) (invOf_mul_self V))
    (by
      rw [coe_liftAlgEquiv, map_lift_conjFundamentalMatrix]
      exact map_map_algebraMap_mul_mul_map_algebraMap_eq_mul _ _ _
        (map_comulAlgHom_conjFundamentalMatrix F) (mul_invOf_self Vᵀ))

/-- The congruence isomorphism takes the fundamental matrix to `V u V⁻¹`. -/
@[simp]
theorem congruenceBialgEquiv_fundamentalMatrix_apply (i j : n) :
    congruenceBialgEquiv F V (fundamentalMatrix (V * F * Vᵀ) i j) =
      (V.map (algebraMap ℂ (FreeOrthogonalAlgebra F)) * fundamentalMatrix F *
        (⅟V).map (algebraMap ℂ (FreeOrthogonalAlgebra F))) i j :=
  lift_fundamentalMatrix_apply _ i j

/-- The congruence isomorphism takes the conjugate fundamental matrix to `(V⁻¹)ᵀ ū Vᵀ`. -/
@[simp]
theorem congruenceBialgEquiv_conjFundamentalMatrix_apply (i j : n) :
    congruenceBialgEquiv F V (conjFundamentalMatrix (V * F * Vᵀ) i j) =
      ((⅟V)ᵀ.map (algebraMap ℂ (FreeOrthogonalAlgebra F)) * conjFundamentalMatrix F *
        Vᵀ.map (algebraMap ℂ (FreeOrthogonalAlgebra F))) i j :=
  lift_conjFundamentalMatrix_apply _ i j

/-- The inverse of the congruence isomorphism takes the fundamental matrix to `V⁻¹ u V`. -/
@[simp]
theorem congruenceBialgEquiv_symm_fundamentalMatrix_apply (i j : n) :
    (congruenceBialgEquiv F V).symm (fundamentalMatrix F i j) =
      ((⅟V).map (algebraMap ℂ (FreeOrthogonalAlgebra (V * F * Vᵀ))) *
        fundamentalMatrix (V * F * Vᵀ) *
          V.map (algebraMap ℂ (FreeOrthogonalAlgebra (V * F * Vᵀ)))) i j :=
  lift_fundamentalMatrix_apply _ i j

/-- The inverse of the congruence isomorphism takes the conjugate fundamental matrix to
`Vᵀ ū (V⁻¹)ᵀ`. -/
@[simp]
theorem congruenceBialgEquiv_symm_conjFundamentalMatrix_apply (i j : n) :
    (congruenceBialgEquiv F V).symm (conjFundamentalMatrix F i j) =
      (Vᵀ.map (algebraMap ℂ (FreeOrthogonalAlgebra (V * F * Vᵀ))) *
        conjFundamentalMatrix (V * F * Vᵀ) *
          (⅟V)ᵀ.map (algebraMap ℂ (FreeOrthogonalAlgebra (V * F * Vᵀ)))) i j :=
  lift_conjFundamentalMatrix_apply _ i j

/-- The fundamental matrix of `O_(V F Vᵀ)^+` corresponds to that of `O_F^+` read in the basis
changed by `V`: the congruence isomorphism takes it to `V u V⁻¹`. -/
theorem map_congruenceBialgEquiv_fundamentalMatrix :
    (fundamentalMatrix (V * F * Vᵀ)).map (congruenceBialgEquiv F V) =
      V.map (algebraMap ℂ (FreeOrthogonalAlgebra F)) * fundamentalMatrix F *
        (⅟V).map (algebraMap ℂ (FreeOrthogonalAlgebra F)) :=
  map_lift_fundamentalMatrix _

/-- The congruence isomorphism takes the conjugate fundamental matrix `ū` of `O_(V F Vᵀ)^+` to
`(V⁻¹)ᵀ ū Vᵀ`. -/
theorem map_congruenceBialgEquiv_conjFundamentalMatrix :
    (conjFundamentalMatrix (V * F * Vᵀ)).map (congruenceBialgEquiv F V) =
      (⅟V)ᵀ.map (algebraMap ℂ (FreeOrthogonalAlgebra F)) * conjFundamentalMatrix F *
        Vᵀ.map (algebraMap ℂ (FreeOrthogonalAlgebra F)) :=
  map_lift_conjFundamentalMatrix _

end Congruence

end TauCeti.FreeOrthogonalAlgebra

/-! ### The star structure -/

namespace Matrix

/-- Rescaling keeps `F * F.map star` scalar, as an instance on the corresponding `Fact`. -/
instance fact_smul_mul_map_star_mem_range_scalar {R n : Type*} [CommSemiring R] [StarRing R]
    [Fintype n] [DecidableEq n] {F : Matrix n n R}
    [hF : Fact (F * F.map star ∈ Set.range (scalar n))] (c : R) :
    Fact ((c • F) * (c • F).map star ∈ Set.range (scalar n)) :=
  ⟨smul_mul_map_star_mem_range_scalar hF.out c⟩

/-- Congruence by a unitary matrix keeps `F * F.map star` scalar, as an instance on the
corresponding `Fact` for `Fact (V ∈ unitary (Matrix n n R))`. -/
instance fact_mul_mul_transpose_mul_map_star_mem_range_scalar {R n : Type*} [CommSemiring R]
    [StarRing R] [Fintype n] [DecidableEq n] {F V : Matrix n n R}
    [hV : Fact (V ∈ unitary (Matrix n n R))] [hF : Fact (F * F.map star ∈ Set.range (scalar n))] :
    Fact ((V * F * Vᵀ) * (V * F * Vᵀ).map star ∈ Set.range (scalar n)) :=
  ⟨mul_mul_transpose_mul_map_star_mem_range_scalar hV.out hF.out⟩

end Matrix

namespace TauCeti.FreeOrthogonalAlgebra

variable {n : Type*} [Fintype n] [DecidableEq n] (F : Matrix n n ℂ) [Invertible F]
  [Fact (F * F.map star ∈ Set.range (scalar n))]

section Smul

variable (c : ℂ) [Invertible c]

/-- For Banica's parameters and invertible `c`, the rescaling isomorphism
`FreeOrthogonalAlgebra (c • F) ≃ FreeOrthogonalAlgebra F` respects the star structures. The star
structure on `FreeOrthogonalAlgebra (c • F)` comes from the instances `TauCeti.invertibleSMul` and
`Matrix.fact_smul_mul_map_star_mem_range_scalar`; from `hc : c ≠ 0`, provide `Invertible c` by
`invertibleOfNonzero hc`. -/
noncomputable def smulStarAlgEquiv :
    FreeOrthogonalAlgebra (c • F) ≃⋆ₐ[ℂ] FreeOrthogonalAlgebra F :=
  .ofAlgEquiv (smulBialgEquiv F (Invertible.ne_zero c)).toAlgEquiv fun x ↦ by
    induction x using FreeOrthogonalAlgebra.induction with
    | algebraMap r => simp [← algebraMap_star_comm]
    | fundamentalMatrix i j => simp
    | conjFundamentalMatrix i j => simp
    | add x y hx hy => simp only [star_add, map_add, hx, hy]
    | mul x y hx hy => simp only [star_mul, map_mul, hx, hy]

/-- The rescaling star algebra isomorphism is the rescaling bialgebra isomorphism. -/
@[simp]
theorem coe_smulStarAlgEquiv :
    ⇑(smulStarAlgEquiv F c) = smulBialgEquiv F (Invertible.ne_zero c) := (rfl)

/-- The inverse of the rescaling star algebra isomorphism is the inverse of the rescaling
bialgebra isomorphism. -/
@[simp]
theorem coe_smulStarAlgEquiv_symm :
    ⇑(smulStarAlgEquiv F c).symm = (smulBialgEquiv F (Invertible.ne_zero c)).symm := (rfl)

end Smul

section Congruence

variable (V : Matrix n n ℂ) [Invertible V] [hV : Fact (V ∈ unitary (Matrix n n ℂ))]

/-- For Banica's parameters and a unitary matrix `V`, the congruence isomorphism
`FreeOrthogonalAlgebra (V * F * Vᵀ) ≃ FreeOrthogonalAlgebra F`, taking `u` to `V u V*`, respects
the star structures. The star structure on `FreeOrthogonalAlgebra (V * F * Vᵀ)` comes from the
instances `Matrix.invertibleMulMulTranspose` and
`Matrix.fact_mul_mul_transpose_mul_map_star_mem_range_scalar`. -/
noncomputable def congruenceStarAlgEquiv :
    FreeOrthogonalAlgebra (V * F * Vᵀ) ≃⋆ₐ[ℂ] FreeOrthogonalAlgebra F :=
  .ofAlgEquiv (congruenceBialgEquiv F V).toAlgEquiv fun x ↦ by
    induction x using FreeOrthogonalAlgebra.induction with
    | algebraMap r => simp [← algebraMap_star_comm]
    | fundamentalMatrix i j =>
      simp only [BialgEquiv.coe_toAlgEquiv, star_fundamentalMatrix_apply,
        congruenceBialgEquiv_conjFundamentalMatrix_apply,
        congruenceBialgEquiv_fundamentalMatrix_apply,
        star_map_algebraMap_mul_mul_map_algebraMap_apply, map_star_fundamentalMatrix,
        transpose_invOf_eq_map_star_of_mem_unitary hV.out,
        map_star_invOf_eq_transpose_of_mem_unitary hV.out]
    | conjFundamentalMatrix i j =>
      have hss (M : Matrix n n ℂ) : (M.map star).map star = M :=
        Matrix.map_involutive star_involutive M
      simp only [BialgEquiv.coe_toAlgEquiv, star_conjFundamentalMatrix_apply,
        congruenceBialgEquiv_conjFundamentalMatrix_apply,
        congruenceBialgEquiv_fundamentalMatrix_apply,
        transpose_invOf_eq_map_star_of_mem_unitary hV.out,
        ← map_star_invOf_eq_transpose_of_mem_unitary hV.out]
      rw [star_map_algebraMap_mul_mul_map_algebraMap_apply, map_star_conjFundamentalMatrix, hss,
        hss]
    | add x y hx hy => simp only [star_add, map_add, hx, hy]
    | mul x y hx hy => simp only [star_mul, map_mul, hx, hy]

/-- The congruence star algebra isomorphism is the congruence bialgebra isomorphism. -/
@[simp]
theorem coe_congruenceStarAlgEquiv :
    ⇑(congruenceStarAlgEquiv F V) = congruenceBialgEquiv F V := (rfl)

/-- The inverse of the congruence star algebra isomorphism is the inverse of the congruence
bialgebra isomorphism. -/
@[simp]
theorem coe_congruenceStarAlgEquiv_symm :
    ⇑(congruenceStarAlgEquiv F V).symm = (congruenceBialgEquiv F V).symm := (rfl)

end Congruence

end TauCeti.FreeOrthogonalAlgebra
