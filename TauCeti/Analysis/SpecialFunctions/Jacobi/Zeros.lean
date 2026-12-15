/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Roots
public import TauCeti.RingTheory.Polynomial.Jacobi.Basic
import TauCeti.Analysis.OrthogonalPolynomials.Jacobi
import TauCeti.Analysis.OrthogonalPolynomials.Zeros

/-!
# Zeros of the Jacobi polynomials

The zeros of `Pₙ^{(α,β)}` for `α, β > -1` give distinct quadrature nodes strictly between
the endpoints of the Jacobi interval. The general location theorem for monic orthogonal
polynomials applies because the Jacobi weight is concentrated on `(-1, 1)`.

See DLMF §§18.2(vi), 18.16(ii).
-/

public section

open TauCeti.OrthogonalPolynomials

namespace Polynomial

/-- For `α, β > -1`, the Jacobi polynomial `Pₙ^{(α,β)}` has `n` simple real roots,
all in `(-1, 1)`. -/
theorem roots_jacobi {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (n : ℕ) :
    (jacobi α β n).roots.Nodup ∧ (jacobi α β n).roots.card = n ∧
      ∀ x ∈ (jacobi α β n).roots, x ∈ Set.Ioo (-1 : ℝ) 1 := by
  have hμ := isOrthogonalityMeasure_jacobiMeasure hα hβ
  obtain ⟨c, hc, heq⟩ := (isOrthogonal_iff hμ _).mp (isOrthogonal_jacobi hα hβ) n
  rw [heq, roots_C_mul _ hc]
  refine ⟨hμ.nodup_roots_monic n, hμ.card_roots_monic n, fun x hx ↦ ?_⟩
  obtain ⟨i, rfl⟩ := hμ.mem_roots_monic_iff.mp hx
  exact hμ.zeros_mem_Ioo ((ae_mem_Ioo_jacobiMeasure α β).mono fun _ hx ↦
    Set.Ioo_subset_Icc_self hx) n i

end Polynomial
