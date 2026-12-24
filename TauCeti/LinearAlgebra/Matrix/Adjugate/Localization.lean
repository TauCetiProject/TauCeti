/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import TauCeti.Algebra.Module.LocalizedModule.Coprime

/-!
# Localizing a matrix cokernel by reducing modulo a determinant factor

If the determinant divides the product of a denominator and a scalar coprime to every
denominator, reduction modulo the scalar realizes localization on the cokernel.
For a polynomial matrix the scalar can be a power of the local parameter.
-/

public section

open scoped Pointwise

namespace Matrix

variable {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι] (A : Matrix ι ι R)

/-- A determinant bound suffices to realize localization of the cokernel by a quotient.
No regularity of the determinant is required. -/
theorem isLocalizedModule_mkQ_smul_top_of_det_dvd (S : Submonoid R) {s t : R}
    (hs : s ∈ S) (hc : ∀ p ∈ S, IsCoprime p t) (hd : A.det ∣ s * t) :
    IsLocalizedModule S (t •
      (⊤ : Submodule R ((ι → R) ⧸ LinearMap.range A.mulVecLin))).mkQ := by
  apply (IsLocalizedModule.mkQ_smul_top_iff_of_isCoprime S hc).mpr
  intro x
  obtain ⟨v, rfl⟩ := (LinearMap.range A.mulVecLin).mkQ_surjective x
  obtain ⟨b, hb⟩ := hd
  refine ⟨s, hs, ?_⟩
  rw [hb, mul_smul, ← map_smul, ← map_smul, ← LinearMap.mem_ker, Submodule.ker_mkQ]
  exact ⟨A.cramer (b • v), A.mulVec_cramer _⟩

end Matrix
