/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.LinearAlgebra.Matrix.BilinearForm
public import TauCeti.Algebra.AlgebraicGroup.ConstantForm.DetKernel.Basic
public import TauCeti.Algebra.AlgebraicGroup.Reductive.Basic
import Mathlib.FieldTheory.IsSepClosed
import TauCeti.Algebra.AlgebraicGroup.Reductive.BaseChange
import TauCeti.Algebra.AlgebraicGroup.SpecialOrthogonal.Reductive
import TauCeti.LinearAlgebra.BilinearForm.Basic
import TauCeti.LinearAlgebra.Matrix.Determinant.Basic
import TauCeti.LinearAlgebra.Matrix.Symmetric.Congruence

/-!
# Reductivity of the special orthogonal group of a symmetric form

Over a field of characteristic different from two the determinant-one group of a nonsingular
symmetric matrix is reductive, including in ranks zero, one and two. In particular its
coordinate Hopf algebra is smooth and geometrically connected.

As in `TauCeti.AntidiagonalSpecialOrthogonal`, we use the standard special orthogonal
group over the algebraic closure and descend reductivity. Here the comparison works for
every nonsingular symmetric matrix, without any splitness assumption on the original form.
-/

public section

open CategoryTheory Matrix

namespace TauCeti.ConstantForm

universe u v

/-- Let `K` be a field in which every element is a square. If the extended form over `K` is
nonsingular, symmetric and either zero or nonalternating, the coordinate Hopf algebra of its
determinant-one group becomes isomorphic to that of standard SO over `K`. -/
theorem nonempty_detKernelCoordinateHopfAlgebraBaseChangeIsoSpecialOrthogonal
    {k : Type u} [CommRing k] {n : ℕ} {C : Matrix (Fin n) (Fin n) k}
    (K : Type max u v) [Field K] [Algebra k K] (hs : (C.map (algebraMap k K)).IsSymm)
    (hdet : (C.map (algebraMap k K)).det ≠ 0) (hsq : ∀ x : K, IsSquare x)
    (hAlt : (C.map (algebraMap k K)).toBilin'.IsAlt → (C.map (algebraMap k K)).toBilin' = 0) :
    Nonempty (CommHopfAlgCat.baseChange (K := K) (detKernelCoordinateHopfAlgebra k n C) ≅
      SpecialOrthogonal.coordinateHopfAlgebra K n) := by
  obtain ⟨P, hP⟩ := hs.exists_mul_mul_transpose_eq_one hdet hsq hAlt
  exact ⟨detKernelCoordinateHopfAlgebraBaseChangeIso (K := K) (C := C) rfl ≪≫
    detKernelCoordinateHopfAlgebraCongr P hP ≪≫ eqToIso (detKernelCoordinateHopfAlgebra_one K n)⟩

/-- The determinant-one group of any nonsingular symmetric matrix over a field of
characteristic different from two is reductive. -/
theorem reductiveCommHopfAlgProperty_finiteTypeDetKernelCoordinateHopfAlgebra
    {k : Type u} [Field k] {n : ℕ} {C : Matrix (Fin n) (Fin n) k}
    [NeZero (2 : k)] (hC : C.IsSymm) (hdet : C.det ≠ 0) :
    reductiveCommHopfAlgProperty k (finiteTypeDetKernelCoordinateHopfAlgebra k n C) := by
  let K := AlgebraicClosure k
  let _ : NeZero (2 : K) := NeZero.of_faithfulSMul k K 2
  have hs := hC.map (algebraMap k K)
  obtain ⟨e⟩ := nonempty_detKernelCoordinateHopfAlgebraBaseChangeIsoSpecialOrthogonal
    K hs (RingHom.det_map_ne_zero_of_isUnit_det (algebraMap k K) hdet.isUnit)
    (fun x ↦ IsSepClosed.isSquare x)
    (BilinForm.eq_zero_of_isSymm_of_isAlt (mul_right_injective₀ (NeZero.ne (2 : K)))
      (isSymm_toBilin'_iff_isSymm.mpr hs))
  let i := FiniteTypeCommHopfAlgCat.baseChangeIsoOfObjIso
    (finiteTypeDetKernelCoordinateHopfAlgebra_obj k n C)
    (SpecialOrthogonal.finiteTypeCoordinateHopfAlgebra_obj K n) e
  exact reductiveCommHopfAlgProperty.of_baseChange (K := K) <|
    (reductiveCommHopfAlgProperty K).prop_of_iso i.symm
      (SpecialOrthogonal.reductiveCommHopfAlgProperty_finiteTypeCoordinateHopfAlgebra K n)

end TauCeti.ConstantForm
