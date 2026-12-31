/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.BilinearForm.BaseChange
public import TauCeti.Algebra.Module.LocalizedModule.Saturation

/-!
# Orthogonal complements under localization

For an injective localization, right orthogonals commute with extension of scalars.
The perpendicular of a contraction is the contraction of the perpendicular.
-/

public section

open TensorProduct

namespace LinearMap.BilinForm

variable {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]

variable (S : Type*) [CommSemiring S] [Algebra R S] [FaithfulSMul R S]
  (p : Submonoid R) [IsLocalization p S]

include p in
/-- Right orthogonals commute with injective localization, even for infinite modules
and degenerate bilinear forms. -/
theorem orthogonal_baseChange_of_isLocalization (B : LinearMap.BilinForm R M)
    (L : Submodule R M) :
    (B.baseChange S).orthogonal (L.baseChange S) = (B.orthogonal L).baseChange S := by
  rw [← comap_mk_orthogonal_baseChange S B L, Submodule.baseChange_comap_mk p]

include p in
/-- Taking the perpendicular of the contraction of a localized submodule is the
same as contracting its perpendicular. -/
theorem orthogonal_comap_mk (B : LinearMap.BilinForm R M) (V : Submodule S (S ⊗[R] M)) :
    B.orthogonal ((V.restrictScalars R).comap (TensorProduct.mk R S M 1)) =
      (((B.baseChange S).orthogonal V).restrictScalars R).comap (TensorProduct.mk R S M 1) := by
  rw [← comap_mk_orthogonal_baseChange S B, Submodule.baseChange_comap_mk p]

end LinearMap.BilinForm
