/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Polynomial.Path
public import TauCeti.LinearAlgebra.ExteriorPower.Plucker
import TauCeti.LinearAlgebra.Matrix.Polynomial.Basic

/-!
# Plücker coordinates along a polynomial path

If each column has degree at most `d`, a minor on `k` columns has degree at most `k * d`.
-/

public section

open Polynomial Set.powersetCard

namespace TauCeti.Polynomial

variable {ι : Type*} [LinearOrder ι] {k d : ℕ}

/-- Taking Plücker coordinates multiplies the degree bound by the number of columns. -/
theorem isPolynomialPath_plucker {v : ℝ → Fin k → ι → ℝ}
    (hv : ∀ j, IsPolynomialPath d (fun t ↦ v t j)) :
    IsPolynomialPath (k * d) (fun t ↦ plucker (v t)) := by
  refine ⟨fun r ↦ ?_⟩
  choose p hd he using fun (i j : Fin k) ↦ (hv i).exists_polynomial (ofFinEmbEquiv.symm r j)
  let M := Matrix.of p
  refine ⟨M.det, ?_, fun t ↦ ?_⟩
  · simpa using Matrix.natDegree_det_le_of_natDegree_le M (fun _ ↦ d) hd
  rw [← coe_evalRingHom, RingHom.map_det, plucker_apply]
  congr 1
  ext i j
  simpa [M] using he i j t

end TauCeti.Polynomial
