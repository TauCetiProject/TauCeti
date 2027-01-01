/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Extension.Ext.Basic
public import TauCeti.Analysis.CStarAlgebra.Toeplitz.Basic
import TauCeti.Analysis.CStarAlgebra.Extension.Ext.KTheory
import TauCeti.Analysis.CStarAlgebra.Toeplitz.KTheory

/-!
# The class of the Toeplitz extension in the Ext monoid

Let `H` be a Hilbert space with a Hilbert basis indexed by `ℕ`. The index map of the Toeplitz
extension `0 → K(H) → 𝒯 → C(S¹, ℂ) → 0` sends the class of the coordinate function to minus the
class of a rank-one projection, which generates `K₀(K(H)) ≃ ℤ`. So the class of the Toeplitz
extension in `CStarExt C(S¹, ℂ) K(H)` is not zero. In particular the extension does not split, even
after adding a split extension.

## Main statements

* `TauCeti.toeplitzAlgebra.cstarExt_ofExtension_ne_zero`: the class of the Toeplitz extension is
  not zero.

## References

* B. Blackadar, *K-Theory for Operator Algebras*, second edition, Cambridge University Press
  (1998), Chapters 8 and 15.
-/

public section

open scoped MultiplierAlgebra

namespace TauCeti.toeplitzAlgebra

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **The class of the Toeplitz extension** `0 → K(H) → 𝒯 → C(S¹, ℂ) → 0` in the Ext monoid is not
zero. The instance argument can be obtained from
`TauCeti.hasCompletePair_multiplier_compactOperatorIdeal`, since `H` is infinite-dimensional by
`HilbertBasis.infinite_iff_not_finiteDimensional`, applied to `b`. -/
theorem cstarExt_ofExtension_ne_zero [HasCompletePair 𝓜(ℂ, compactOperatorIdeal ℂ H)]
    (b : HilbertBasis ℕ ℂ H) :
    CStarExt.ofExtension (compactInclusion b) (symbol b).toNonUnitalStarAlgHom
      (compactInclusion_injective b) (toNonUnitalStarAlgHom_symbol_surjective b)
      (exact_compactInclusion_symbol b) ≠ 0 := by
  refine CStarExt.ofExtension_ne_zero _ _ _ fun h ↦ ?_
  rw [← indexMap_def] at h
  -- The index map is injective, but `K₁(C(S¹, ℂ)) ≃ ℤ` is not trivial.
  have hx : circleKOneEquiv.symm 1 = 0 := (indexMap_bijective b).injective (by simp [h])
  simp at hx

end TauCeti.toeplitzAlgebra
