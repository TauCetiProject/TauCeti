/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Basic.Real.Basic
public import TauCeti.RingTheory.Polynomial.Laguerre.Basic
import TauCeti.Analysis.OrthogonalPolynomials.Laguerre
import TauCeti.Analysis.OrthogonalPolynomials.Zeros

/-!
# Zeros of the generalized Laguerre polynomials

The zeros of `Lₙ^{(α)}` for `α > -1` give distinct, positive Gauss–Laguerre nodes.
The Laguerre measure is concentrated on the positive half-line, so the general
separation theorem puts a positive point to the left of each root.

See DLMF §§18.2(vi), 18.16(iv).
-/

public section

open MeasureTheory TauCeti.OrthogonalPolynomials

namespace Polynomial

/-- For `α > -1`, the generalized Laguerre polynomial `Lₙ^{(α)}` has `n` simple real roots,
all strictly positive. -/
theorem roots_laguerre {α : ℝ} (hα : -1 < α) (n : ℕ) :
    (laguerre α n).roots.Nodup ∧ (laguerre α n).roots.card = n ∧
      ∀ x ∈ (laguerre α n).roots, x ∈ Set.Ioi (0 : ℝ) := by
  have hμ := isOrthogonalityMeasure_laguerreMeasure hα
  obtain ⟨c, hc, heq⟩ := (isOrthogonal_iff hμ _).mp (isOrthogonal_laguerre hα) n
  rw [heq, roots_C_mul _ hc]
  refine ⟨hμ.nodup_roots_monic n, hμ.card_roots_monic n, fun x hx ↦ ?_⟩
  have hpos : ∀ᵐ t ∂laguerreMeasure α, t ∈ Set.Ioi (0 : ℝ) := by
    rw [laguerreMeasure_def]
    exact (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioi)
  obtain ⟨t, ht, htx⟩ := (hμ.exists_lt_and_exists_gt_of_mem_roots_monic hpos hx).1
  exact lt_trans ht htx

end Polynomial
