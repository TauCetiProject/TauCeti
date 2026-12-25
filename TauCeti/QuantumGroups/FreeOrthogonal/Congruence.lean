/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Bialgebra.Equiv
public import TauCeti.QuantumGroups.FreeOrthogonal.Star
import TauCeti.Data.Matrix.Mul
import TauCeti.LinearAlgebra.Matrix.Congruence
import TauCeti.LinearAlgebra.Matrix.TensorProduct
import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Basic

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
unitary congruence keep `F * F.map star` scalar (`Matrix.smul_mul_map_star_mem_range_scalar`,
`Matrix.mul_mul_transpose_mul_map_star_mem_range_scalar`), so they stay among Banica's
parameters. For a general invertible `V` the congruent parameter need not be one of Banica's,
although the bialgebra comparison still holds.

## Main definitions

* `TauCeti.FreeOrthogonalAlgebra.smulBialgEquiv`: for `c ≠ 0`, the bialgebra isomorphism
  `FreeOrthogonalAlgebra (c • F) ≃ FreeOrthogonalAlgebra F`, the identity on generators.
* `TauCeti.FreeOrthogonalAlgebra.congruenceBialgEquiv`: for invertible `V`, the bialgebra
  isomorphism `FreeOrthogonalAlgebra (V * F * Vᵀ) ≃ FreeOrthogonalAlgebra F` taking `u` to
  `V u V⁻¹`.
* `TauCeti.FreeOrthogonalAlgebra.smulStarAlgEquiv`,
  `TauCeti.FreeOrthogonalAlgebra.congruenceStarAlgEquiv`: the same maps as star algebra
  isomorphisms, for Banica's parameters and, in the second case, unitary `V`.

## Main results

* `TauCeti.FreeOrthogonalAlgebra.isGeneratorPair_smul_iff`: the relations for `c • F` and for `F`
  agree when `c ≠ 0`.
* `TauCeti.FreeOrthogonalAlgebra.IsGeneratorPair.congruence`: the relations transform under
  congruence of the parameter.
* `TauCeti.FreeOrthogonalAlgebra.map_congruenceBialgEquiv_fundamentalMatrix`: the induced
  transformation `u ↦ V u V⁻¹` of the fundamental matrix.
* `Matrix.smul_mul_map_star_mem_range_scalar`,
  `Matrix.mul_mul_transpose_mul_map_star_mem_range_scalar`: rescaling and unitary congruence
  keep `F * F.map star` scalar.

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

/-! ### The coalgebra structure in matrix form -/

section MatrixCoproduct

variable (G : Matrix n n ℂ)

private theorem map_comulAlgHom_fundamentalMatrix :
    (fundamentalMatrix G).map (Bialgebra.comulAlgHom ℂ (FreeOrthogonalAlgebra G)) =
      (fundamentalMatrix G).map (Algebra.TensorProduct.includeLeft (S := ℂ)) *
        (fundamentalMatrix G).map Algebra.TensorProduct.includeRight := by
  ext i j
  rw [map_apply, Bialgebra.comulAlgHom_apply, comul_fundamentalMatrix,
    map_includeLeft_mul_map_includeRight_apply]

private theorem map_comulAlgHom_conjFundamentalMatrix :
    (conjFundamentalMatrix G).map (Bialgebra.comulAlgHom ℂ (FreeOrthogonalAlgebra G)) =
      (conjFundamentalMatrix G).map (Algebra.TensorProduct.includeLeft (S := ℂ)) *
        (conjFundamentalMatrix G).map Algebra.TensorProduct.includeRight := by
  ext i j
  rw [map_apply, Bialgebra.comulAlgHom_apply, comul_conjFundamentalMatrix,
    map_includeLeft_mul_map_includeRight_apply]

private theorem map_counitAlgHom_fundamentalMatrix :
    (fundamentalMatrix G).map (Bialgebra.counitAlgHom ℂ (FreeOrthogonalAlgebra G)) = 1 := by
  ext i j
  rw [map_apply, Bialgebra.counitAlgHom_apply, counit_fundamentalMatrix]

private theorem map_counitAlgHom_conjFundamentalMatrix :
    (conjFundamentalMatrix G).map (Bialgebra.counitAlgHom ℂ (FreeOrthogonalAlgebra G)) = 1 := by
  ext i j
  rw [map_apply, Bialgebra.counitAlgHom_apply, counit_conjFundamentalMatrix]

/-- Two algebra maps out of `FreeOrthogonalAlgebra G` agreeing on the matrices `u` and `ū` are
equal. -/
private theorem hom_ext_map {A : Type*} [Semiring A] [Algebra ℂ A]
    {f g : FreeOrthogonalAlgebra G →ₐ[ℂ] A}
    (h : (fundamentalMatrix G).map f = (fundamentalMatrix G).map g)
    (h' : (conjFundamentalMatrix G).map f = (conjFundamentalMatrix G).map g) : f = g :=
  hom_ext (fun i j ↦ congrFun (congrFun h i) j) fun i j ↦ congrFun (congrFun h' i) j

omit [DecidableEq n] in
/-- If the coproduct of a matrix `x` is the matrix one, then following it by `f ⊗ f` gives the
matrix coproduct of the image `x.map f`. -/
private theorem map_map_comp_comulAlgHom {A B : Type*} [Semiring A] [Bialgebra ℂ A] [Semiring B]
    [Algebra ℂ B] (f : A →ₐ[ℂ] B) {x : Matrix n n A}
    (hx : x.map (Bialgebra.comulAlgHom ℂ A) =
      x.map (Algebra.TensorProduct.includeLeft (S := ℂ)) *
        x.map Algebra.TensorProduct.includeRight) :
    x.map ((Algebra.TensorProduct.map f f).comp (Bialgebra.comulAlgHom ℂ A)) =
      (x.map f).map (Algebra.TensorProduct.includeLeft (S := ℂ)) *
        (x.map f).map Algebra.TensorProduct.includeRight := by
  ext i j
  simpa [Matrix.mul_apply] using
    congrArg (Algebra.TensorProduct.map f f) (congrFun (congrFun hx i) j)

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
    (hom_ext_map G
      (by
        rw [AlgHom.coe_comp, ← Matrix.map_map, map_counitAlgHom_fundamentalMatrix,
          AlgEquiv.coe_toAlgHom, hcounit])
      (by
        rw [AlgHom.coe_comp, ← Matrix.map_map, map_counitAlgHom_conjFundamentalMatrix,
          AlgEquiv.coe_toAlgHom, hcounit']))
    (hom_ext_map G
      (by
        rw [map_map_comp_comulAlgHom _ (map_comulAlgHom_fundamentalMatrix G), AlgHom.coe_comp,
          ← Matrix.map_map, AlgEquiv.coe_toAlgHom, hcomul])
      (by
        rw [map_map_comp_comulAlgHom _ (map_comulAlgHom_conjFundamentalMatrix G), AlgHom.coe_comp,
          ← Matrix.map_map, AlgEquiv.coe_toAlgHom, hcomul']))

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
    (hom_ext_map H
      (by rw [AlgHom.coe_comp, ← Matrix.map_map, map_lift_fundamentalMatrix, hv, AlgHom.coe_id,
        Matrix.map_id])
      (by rw [AlgHom.coe_comp, ← Matrix.map_map, map_lift_conjFundamentalMatrix, hw,
        AlgHom.coe_id, Matrix.map_id]))
    (hom_ext_map G
      (by rw [AlgHom.coe_comp, ← Matrix.map_map, map_lift_fundamentalMatrix, hv', AlgHom.coe_id,
        Matrix.map_id])
      (by rw [AlgHom.coe_comp, ← Matrix.map_map, map_lift_conjFundamentalMatrix, hw',
        AlgHom.coe_id, Matrix.map_id]))

private theorem coe_liftAlgEquiv {H : Matrix n n ℂ} {v w : Matrix n n (FreeOrthogonalAlgebra H)}
    (h : IsGeneratorPair G v w) {v' w' : Matrix n n (FreeOrthogonalAlgebra G)}
    (h' : IsGeneratorPair H v' w') (hv hw hv' hw') :
    ⇑(liftAlgEquiv G h h' hv hw hv' hw') = lift h := (rfl)

end MatrixCoproduct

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

private theorem transpose_invOf_mul_transpose : (⅟V)ᵀ * Vᵀ = 1 := by
  rw [← transpose_mul, mul_invOf_self, transpose_one]

private theorem transpose_mul_transpose_invOf : Vᵀ * (⅟V)ᵀ = 1 := by
  rw [← transpose_mul, invOf_mul_self, transpose_one]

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
        mul_mul_mul_mul_of_mul_eq_one (map_mul_map_eq_one _ _ (transpose_mul_transpose_invOf V))])
      (by rw [map_map_algebraMap_mul_mul_map_algebraMap, map_lift_fundamentalMatrix,
        mul_mul_mul_mul_of_mul_eq_one (map_mul_map_eq_one _ _ (mul_invOf_self V))])
      (by rw [map_map_algebraMap_mul_mul_map_algebraMap, map_lift_conjFundamentalMatrix,
        mul_mul_mul_mul_of_mul_eq_one
          (map_mul_map_eq_one _ _ (transpose_invOf_mul_transpose V))]))
    (by
      rw [coe_liftAlgEquiv, map_lift_fundamentalMatrix]
      exact map_map_algebraMap_mul_mul_map_algebraMap_eq_one _
        (map_counitAlgHom_fundamentalMatrix F) (mul_invOf_self V))
    (by
      rw [coe_liftAlgEquiv, map_lift_conjFundamentalMatrix]
      exact map_map_algebraMap_mul_mul_map_algebraMap_eq_one _
        (map_counitAlgHom_conjFundamentalMatrix F) (transpose_invOf_mul_transpose V))
    (by
      rw [coe_liftAlgEquiv, map_lift_fundamentalMatrix]
      exact map_map_algebraMap_mul_mul_map_algebraMap_eq_mul _ _ _
        (map_comulAlgHom_fundamentalMatrix F) (invOf_mul_self V))
    (by
      rw [coe_liftAlgEquiv, map_lift_conjFundamentalMatrix]
      exact map_map_algebraMap_mul_mul_map_algebraMap_eq_mul _ _ _
        (map_comulAlgHom_conjFundamentalMatrix F) (transpose_mul_transpose_invOf V))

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

end Congruence

end TauCeti.FreeOrthogonalAlgebra

/-! ### Banica's parameters under rescaling and unitary congruence -/

namespace Matrix

variable {n R : Type*} [Fintype n] [DecidableEq n] [CommSemiring R] [StarRing R] {F : Matrix n n R}

/-- Rescaling keeps `F * F.map star` scalar: `(c • F) * (c • F).map star` is
`(c * star c) • (F * F.map star)`. -/
theorem smul_mul_map_star_mem_range_scalar (hF : F * F.map star ∈ Set.range (scalar n)) (c : R) :
    (c • F) * (c • F).map star ∈ Set.range (scalar n) := by
  obtain ⟨d, hd⟩ := hF
  refine ⟨c * star c * d, ?_⟩
  have hmap : (c • F).map star = star c • F.map star := by
    ext i j
    simp
  rw [hmap, Matrix.smul_mul, Matrix.mul_smul, ← hd, smul_smul]
  ext i j
  simp [scalar_apply, diagonal_apply, mul_assoc]

/-- Congruence by a unitary matrix keeps `F * F.map star` scalar: for `G = V * F * Vᵀ`,
`G * G.map star = V * (F * F.map star) * Vᴴ`. -/
theorem mul_mul_transpose_mul_map_star_mem_range_scalar {V : Matrix n n R}
    (hV : V ∈ unitary (Matrix n n R)) (hF : F * F.map star ∈ Set.range (scalar n)) :
    (V * F * Vᵀ) * (V * F * Vᵀ).map star ∈ Set.range (scalar n) := by
  obtain ⟨d, hd⟩ := hF
  refine ⟨d, Eq.symm ?_⟩
  have hVt : Vᵀ * V.map star = 1 := by
    rw [← conjTranspose_transpose, ← transpose_mul, ← star_eq_conjTranspose,
      Unitary.star_mul_self_of_mem hV, transpose_one]
  have hmap : (V * F * Vᵀ).map star = V.map star * F.map star * Vᴴ := by
    ext i j
    simp [Matrix.mul_apply]
  calc V * F * Vᵀ * (V * F * Vᵀ).map star = V * (F * F.map star) * Vᴴ := by
        rw [hmap]
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc Vᵀ, hVt, Matrix.one_mul]
    _ = scalar n d := by
        rw [← hd, ← scalar_commute d (fun _ ↦ Commute.all _ _) V, Matrix.mul_assoc,
          ← star_eq_conjTranspose, Unitary.mul_star_self_of_mem hV, Matrix.mul_one]

end Matrix

/-! ### The star structure -/

namespace TauCeti.FreeOrthogonalAlgebra

variable {n : Type*} [Fintype n] [DecidableEq n] (F : Matrix n n ℂ) [Invertible F]
  [Fact (F * F.map star ∈ Set.range (scalar n))]

section Smul

variable {c : ℂ} (hc : c ≠ 0) [Invertible (c • F)]
  [Fact ((c • F) * (c • F).map star ∈ Set.range (scalar n))]

/-- For Banica's parameters and `c ≠ 0`, the rescaling isomorphism
`FreeOrthogonalAlgebra (c • F) ≃ FreeOrthogonalAlgebra F` respects the star structures. The
hypothesis on `c • F` follows from that on `F` by
`Matrix.smul_mul_map_star_mem_range_scalar`. -/
noncomputable def smulStarAlgEquiv :
    FreeOrthogonalAlgebra (c • F) ≃⋆ₐ[ℂ] FreeOrthogonalAlgebra F :=
  .ofAlgEquiv (smulBialgEquiv F hc).toAlgEquiv fun x ↦ by
    induction x using FreeOrthogonalAlgebra.induction with
    | algebraMap r => simp [← algebraMap_star_comm]
    | fundamentalMatrix i j => simp
    | conjFundamentalMatrix i j => simp
    | add x y hx hy => simp only [star_add, map_add, hx, hy]
    | mul x y hx hy => simp only [star_mul, map_mul, hx, hy]

/-- The rescaling star algebra isomorphism is the rescaling bialgebra isomorphism. -/
@[simp]
theorem coe_smulStarAlgEquiv : ⇑(smulStarAlgEquiv F hc) = smulBialgEquiv F hc := (rfl)

/-- The inverse of the rescaling star algebra isomorphism is the inverse of the rescaling
bialgebra isomorphism. -/
@[simp]
theorem coe_smulStarAlgEquiv_symm :
    ⇑(smulStarAlgEquiv F hc).symm = (smulBialgEquiv F hc).symm := (rfl)

end Smul

section Congruence

variable (V : Matrix n n ℂ) [Invertible V] [Invertible (V * F * Vᵀ)]
  [Fact ((V * F * Vᵀ) * (V * F * Vᵀ).map star ∈ Set.range (scalar n))]

/-- For Banica's parameters and a unitary matrix `V`, the congruence isomorphism
`FreeOrthogonalAlgebra (V * F * Vᵀ) ≃ FreeOrthogonalAlgebra F`, taking `u` to `V u V*`, respects
the star structures. The hypothesis on `V * F * Vᵀ` follows from that on `F` by
`Matrix.mul_mul_transpose_mul_map_star_mem_range_scalar`. -/
noncomputable def congruenceStarAlgEquiv (hV : V ∈ unitary (Matrix n n ℂ)) :
    FreeOrthogonalAlgebra (V * F * Vᵀ) ≃⋆ₐ[ℂ] FreeOrthogonalAlgebra F :=
  .ofAlgEquiv (congruenceBialgEquiv F V).toAlgEquiv fun x ↦ by
    induction x using FreeOrthogonalAlgebra.induction with
    | algebraMap r => simp [← algebraMap_star_comm]
    | fundamentalMatrix i j =>
      simp only [BialgEquiv.coe_toAlgEquiv, star_fundamentalMatrix_apply,
        congruenceBialgEquiv_conjFundamentalMatrix_apply,
        congruenceBialgEquiv_fundamentalMatrix_apply,
        star_map_algebraMap_mul_mul_map_algebraMap_apply, map_star_fundamentalMatrix,
        transpose_invOf_of_mem_unitary hV, map_star_invOf_of_mem_unitary hV]
    | conjFundamentalMatrix i j =>
      have hss (M : Matrix n n ℂ) : (M.map star).map star = M := by
        ext
        simp
      simp only [BialgEquiv.coe_toAlgEquiv, star_conjFundamentalMatrix_apply,
        congruenceBialgEquiv_conjFundamentalMatrix_apply,
        congruenceBialgEquiv_fundamentalMatrix_apply,
        transpose_invOf_of_mem_unitary hV, ← map_star_invOf_of_mem_unitary hV]
      rw [star_map_algebraMap_mul_mul_map_algebraMap_apply, map_star_conjFundamentalMatrix, hss,
        hss]
    | add x y hx hy => simp only [star_add, map_add, hx, hy]
    | mul x y hx hy => simp only [star_mul, map_mul, hx, hy]

/-- The congruence star algebra isomorphism is the congruence bialgebra isomorphism. -/
@[simp]
theorem coe_congruenceStarAlgEquiv (hV : V ∈ unitary (Matrix n n ℂ)) :
    ⇑(congruenceStarAlgEquiv F V hV) = congruenceBialgEquiv F V := (rfl)

/-- The inverse of the congruence star algebra isomorphism is the inverse of the congruence
bialgebra isomorphism. -/
@[simp]
theorem coe_congruenceStarAlgEquiv_symm (hV : V ∈ unitary (Matrix n n ℂ)) :
    ⇑(congruenceStarAlgEquiv F V hV).symm = (congruenceBialgEquiv F V).symm := (rfl)

end Congruence

end TauCeti.FreeOrthogonalAlgebra
