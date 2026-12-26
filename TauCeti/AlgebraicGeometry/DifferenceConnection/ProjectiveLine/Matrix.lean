/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.FrobeniusModuleCat.Matrix.ElementaryGauge
public import TauCeti.AlgebraicGeometry.DifferenceConnection.Matrix
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Scaling.FunctionField
import TauCeti.LinearAlgebra.Matrix.Diagonal
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map

/-!
# Matrices of rational modifications on the projective line

In generic bases, a rational horizontal map with matrix `H` satisfies
`H(qz) A(z) = B(z) H(z)`. For a change of bundle this identifies the matrix of the modified
connection with the gauge transform. In a frame where only one coordinate changes by a power
of `z - a`, the result is `TauCeti.RatFunc.elementaryGaugeTransform`.

The system matrix represents the inverse linearization, in the convention of
`TauCeti.FrobeniusModuleCat.systemMatrix`.

## References

* A. Knizel, *Moduli spaces of q-connections and gap probabilities*,
  [Definition 1.7 and Remark 1.8](https://arxiv.org/abs/1506.06718v2).
-/

public noncomputable section

open CategoryTheory Module Matrix AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry.RationalDifferenceConnection

open projectiveLine FiniteLocallyFreeSheaf

universe u

variable {K : Type u} [Field K] {q : Kˣ}
  {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  (A : RationalDifferenceConnection (qShift K q))

/-- The system matrix over `K(z)` of a rational connection for `z ↦ qz` in a generic basis. -/
def qSystemMatrix (b : Basis ι (projectiveLine K).functionField
    ((genericFiber (projectiveLine K)).obj A.bundle).obj) : GL ι (RatFunc K) :=
  GeneralLinearGroup.map (functionFieldEquiv K).toRingHom
    (A.toFrobeniusModule.obj.systemMatrix b)

@[simp] theorem coe_qSystemMatrix (b : Basis ι (projectiveLine K).functionField
    ((genericFiber (projectiveLine K)).obj A.bundle).obj) :
    (A.qSystemMatrix b).val =
      (A.toFrobeniusModule.obj.systemMatrix b).val.map (functionFieldEquiv K) := (rfl)

/-- The rectangular matrix of a rational horizontal map intertwines the system matrices,
with the matrix on the left evaluated at `qz`. -/
theorem WithRationalHom.fiberMap_toMatrix_map_mul_qSystemMatrix
    {E F : WithRationalHom (qShift K q)} (f : E ⟶ F)
    (b : Basis ι (projectiveLine K).functionField
      ((genericFiber (projectiveLine K)).obj E.bundle).obj)
    (c : Basis κ (projectiveLine K).functionField
      ((genericFiber (projectiveLine K)).obj F.bundle).obj) :
    let H := (LinearMap.toMatrix b c (fiberMap f).hom.hom).map (functionFieldEquiv K)
    H.map (RatFunc.rescale q) * (E.qSystemMatrix b).val = (F.qSystemMatrix c).val * H := by
  have h := fiberMap_toMatrix_map_mul_systemMatrix f b c
  have comm : (functionFieldEquiv K) ∘ (qShift K q).hom.functionFieldMap.hom =
      RatFunc.rescale q ∘ (functionFieldEquiv K) :=
    funext (functionFieldEquiv_qShift_functionFieldMap K q)
  simpa only [Matrix.map_mul, Matrix.map_map, comm, coe_qSystemMatrix] using
    congrArg (fun M ↦ M.map (functionFieldEquiv K)) h

variable {F : FiniteLocallyFreeSheaf (projectiveLine K)}
  (g : (genericFiber (projectiveLine K)).obj A.bundle ≅ (genericFiber (projectiveLine K)).obj F)

/-- If the generic map of a modification has matrix `G` in the given bases, the new system
matrix is `G(qz) A(z) G(z)⁻¹`. -/
theorem qSystemMatrix_modify
    (b : Basis ι (projectiveLine K).functionField
      ((genericFiber (projectiveLine K)).obj A.bundle).obj)
    (c : Basis ι (projectiveLine K).functionField ((genericFiber (projectiveLine K)).obj F).obj)
    (G : GL ι (RatFunc K))
    (hG : (LinearMap.toMatrix b c g.hom.hom.hom).map (functionFieldEquiv K) = G.val) :
    (A.modify g).qSystemMatrix c =
      GeneralLinearGroup.map (RatFunc.rescale q).toRingHom G * A.qSystemMatrix b * G⁻¹ := by
  let M := GeneralLinearGroup.map (functionFieldEquiv K).symm.toRingHom G
  have hM : LinearMap.toMatrix b c g.hom.hom.hom = M.val := by
    ext i j
    simp only [M, GeneralLinearGroup.map_apply]
    apply (functionFieldEquiv K).injective
    exact (congrArg (fun N ↦ N i j) hG).trans
      ((functionFieldEquiv K).apply_symm_apply (G.val i j)).symm
  have hmap : GeneralLinearGroup.map (functionFieldEquiv K).toRingHom M = G := by
    apply Units.ext
    ext i j
    simp only [M, GeneralLinearGroup.map_apply]
    exact (functionFieldEquiv K).apply_symm_apply (G.val i j)
  have hshift : GeneralLinearGroup.map (functionFieldEquiv K).toRingHom
      (GeneralLinearGroup.map (qShift K q).hom.functionFieldMap.hom M) =
        GeneralLinearGroup.map (RatFunc.rescale q).toRingHom G := by
    rw [← hmap]
    apply Units.ext
    ext i j
    simp only [GeneralLinearGroup.map_apply]
    exact functionFieldEquiv_qShift_functionFieldMap K q _
  unfold qSystemMatrix
  rw [systemMatrix_modify A g b c M hM, map_mul, map_mul, map_inv, hshift, hmap]

/-- In a frame where the generic map multiplies the `j`-th basis vector by `(z - a)^s`
and preserves the other basis vectors, the modified system is the elementary gauge transform.
The exponents `1` and `-1` give the enlargement and shrinkage formulas respectively. -/
theorem qSystemMatrix_modify_eq_elementaryGaugeTransform {n : ℕ}
    (b : Basis (Fin n) (projectiveLine K).functionField
      ((genericFiber (projectiveLine K)).obj A.bundle).obj)
    (c : Basis (Fin n) (projectiveLine K).functionField
      ((genericFiber (projectiveLine K)).obj F).obj)
    (a : K) (j : Fin n) (s : ℤ)
    (h : ∀ i, g.hom.hom (b i) =
      (if i = j then (coordinateFunction K -
        algebraMap K (projectiveLine K).functionField a) ^ s else 1) • c i) :
    (A.modify g).qSystemMatrix c =
      RatFunc.elementaryGaugeTransform j q a s (A.qSystemMatrix b) := by
  rw [RatFunc.elementaryGaugeTransform_eq_gauge_matrix, MatrixDifferenceSystem.gauge_matrix,
    ← GeneralLinearGroup.map_eq_unitsMap]
  apply qSystemMatrix_modify
  let d (i : Fin n) := if i = j then
    (coordinateFunction K - algebraMap K (projectiveLine K).functionField a) ^ s else 1
  rw [(b.toMatrix_eq_diagonal_iff c g.hom.hom.hom d).mpr h, Matrix.diagonal_map (map_zero _),
    GeneralLinearGroup.coe_diagonal_apply]
  congr 1
  funext i
  by_cases hi : i = j
  · subst i
    simp [d, -Scheme.algebraMap_functionField_eq_baseRingToFunctionField,
      RatFunc.coe_polyUnit, _root_.RatFunc.algebraMap_X, _root_.RatFunc.algebraMap_C]
  · simp [d, hi]

end TauCeti.AlgebraicGeometry.RationalDifferenceConnection
