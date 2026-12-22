/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.FieldTheory.IsSepClosed
public import TauCeti.Algebra.AlgebraicGroup.ConstantForm.DetKernel.Basic
public import TauCeti.Algebra.AlgebraicGroup.Reductive.Basic
import TauCeti.Algebra.AlgebraicGroup.Reductive.BaseChange
import TauCeti.Algebra.AlgebraicGroup.SpecialOrthogonal.Reductive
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

variable {k : Type u} [Field k] {n : ℕ} {C : Matrix (Fin n) (Fin n) k}

/-- After extension to a separably closed field of characteristic different
from two, the determinant-one group of a nonsingular symmetric form has the standard
special orthogonal coordinate Hopf algebra up to isomorphism. -/
theorem nonempty_detKernelCoordinateHopfAlgebraBaseChangeIsoSpecialOrthogonal
    (hC : C.IsSymm) (hdet : C.det ≠ 0) (K : Type max u v) [Field K] [Algebra k K]
    [IsSepClosed K] [NeZero (2 : K)] :
    Nonempty (CommHopfAlgCat.baseChange (K := K) (detKernelCoordinateHopfAlgebra k n C) ≅
      SpecialOrthogonal.coordinateHopfAlgebra K n) := by
  have hd : (C.map (algebraMap k K)).det ≠ 0 := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact (map_ne_zero (algebraMap k K)).2 hdet
  obtain ⟨P, hP⟩ := (hC.map (algebraMap k K)).exists_mul_mul_transpose_eq_one hd
    (fun x ↦ IsSepClosed.isSquare x)
  exact ⟨detKernelCoordinateHopfAlgebraBaseChangeIso (K := K) (C := C) rfl ≪≫
    detKernelCoordinateHopfAlgebraCongr P hP ≪≫ eqToIso (detKernelCoordinateHopfAlgebra_one K n)⟩

/-- The determinant-one group of any nonsingular symmetric matrix over a field of
characteristic different from two is reductive. -/
theorem reductiveCommHopfAlgProperty_finiteTypeDetKernelCoordinateHopfAlgebra
    [NeZero (2 : k)] (hC : C.IsSymm) (hdet : C.det ≠ 0) :
    reductiveCommHopfAlgProperty k (finiteTypeDetKernelCoordinateHopfAlgebra k n C) := by
  let K := AlgebraicClosure k
  let _ : NeZero (2 : K) := ⟨by
    simpa only [map_ofNat] using (map_ne_zero (algebraMap k K)).2 (NeZero.ne (2 : k))⟩
  obtain ⟨e⟩ := nonempty_detKernelCoordinateHopfAlgebraBaseChangeIsoSpecialOrthogonal hC hdet K
  let i := FiniteTypeCommHopfAlgCat.baseChangeIsoOfObjIso
    (finiteTypeDetKernelCoordinateHopfAlgebra_obj k n C)
    (SpecialOrthogonal.finiteTypeCoordinateHopfAlgebra_obj K n) e
  exact reductiveCommHopfAlgProperty.of_baseChange (K := K) <|
    (reductiveCommHopfAlgProperty K).prop_of_iso i.symm
      (SpecialOrthogonal.reductiveCommHopfAlgProperty_finiteTypeCoordinateHopfAlgebra K n)

end TauCeti.ConstantForm
