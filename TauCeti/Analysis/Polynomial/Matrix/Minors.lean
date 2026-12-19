/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Polynomial.Path
public import TauCeti.LinearAlgebra.Matrix.FrameMinors
import TauCeti.LinearAlgebra.Matrix.Polynomial.Basic

/-!
# Maximal minors along a polynomial path

If each column has degree at most `d`, a minor on `k` columns has degree at most `k * d`.
-/

public section

open Polynomial

namespace TauCeti.Polynomial

variable {ι : Type*} {k d : ℕ}

/-- Taking minors multiplies the degree bound by the number of columns. -/
theorem isPolynomialPath_minors {v : ℝ → Fin k → ι → ℝ}
    (hv : ∀ j, IsPolynomialPath d (fun t ↦ v t j)) :
    IsPolynomialPath (k * d) (fun t ↦ minors (v t)) := by
  refine ⟨fun r ↦ ?_⟩
  choose p hd he using fun (i j : Fin k) ↦ (hv j).exists_polynomial (r i)
  let M := Matrix.of p
  refine ⟨M.det, ?_, fun t ↦ ?_⟩
  · simpa using Matrix.natDegree_det_le_of_natDegree_le M (fun _ ↦ d) hd
  rw [← coe_evalRingHom, RingHom.map_det, minors_apply]
  congr 1
  ext i j
  exact he i j t

end TauCeti.Polynomial
