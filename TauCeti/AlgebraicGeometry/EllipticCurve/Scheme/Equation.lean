/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.EllipticCurve.Projective.Basic
public import Mathlib.AlgebraicGeometry.Scheme

/-!
# Weierstrass equations over sections of the structure sheaf

A projective Weierstrass equation over the ring `Γ(X, U)` of sections of the structure sheaf of a
scheme is an equality of two sections, so it may be checked locally on `U`.

## Main results

* `WeierstrassCurve.Projective.equation_of_forall_exists_map_equation`: a projective
  Weierstrass equation over `Γ(X, U)` holds if it holds locally on `U`.
-/

public section

open AlgebraicGeometry CategoryTheory

universe u

namespace WeierstrassCurve.Projective

variable {X : Scheme.{u}}

/-- **The Weierstrass equation is local.** A projective Weierstrass equation over the sections
`Γ(X, U)` holds at a point `P` if every point of `U` has an open neighbourhood `V ≤ U` on which
the restricted equation holds at the restriction of `P`. -/
theorem equation_of_forall_exists_map_equation {U : X.Opens}
    (W : WeierstrassCurve.Projective Γ(X, U)) (P : Fin 3 → Γ(X, U))
    (h : ∀ p ∈ U, ∃ (V : X.Opens) (j : V ⟶ U), p ∈ V ∧
      (W.map (X.presheaf.map j.op).hom).Equation ((X.presheaf.map j.op).hom ∘ P)) :
    W.Equation P := by
  rw [Equation]
  refine X.IsSheaf.section_ext fun p hp ↦ ?_
  obtain ⟨V, j, hpV, hv⟩ := h p hp
  -- Evaluating the polynomial of `W` at `P` commutes with restriction to `V`.
  rw [Equation, map_polynomial, MvPolynomial.eval_map, ← MvPolynomial.eval₂_comp] at hv
  exact ⟨V, j.le, hpV, hv.trans (map_zero _).symm⟩

end WeierstrassCurve.Projective
