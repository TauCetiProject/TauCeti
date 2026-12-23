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
  -- Sections of the structure sheaf are determined by their germs.
  apply TopCat.Presheaf.section_ext
    (⟨X.presheaf, X.sheaf.property⟩ : TopCat.Sheaf CommRingCat X) U
  intro p hp
  obtain ⟨V, j, hpV, hv⟩ := h p hp
  -- Evaluating the polynomial of `W` at `P` commutes with restriction to `V`.
  rw [Equation, map_polynomial, MvPolynomial.eval_map, ← MvPolynomial.eval₂_comp] at hv
  exact (X.presheaf.germ_res_apply j p hpV _).symm.trans
    ((congrArg (X.presheaf.germ V p hpV) (hv.trans (map_zero _).symm)).trans
      (X.presheaf.germ_res_apply j p hpV (0 : Γ(X, U))))

end WeierstrassCurve.Projective
