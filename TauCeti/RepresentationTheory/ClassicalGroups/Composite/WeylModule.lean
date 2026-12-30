/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.ClassicalGroups.Composite.Basic
public import TauCeti.RepresentationTheory.ClassicalGroups.WeylModule.Character

/-!
# The torus character of a Schur functor applied to a representation

Let `ρ` be a representation of `GL n k`, over a field `k` of characteristic zero, on a space with a
basis of weight vectors, of weights `a₁, …, a_N`. The composite of the Weyl module of shape `μ` of
`GL N k` with the matrix form of `ρ` is the Schur functor of `μ` applied to `ρ`, and its character
at `diag(t)` is the Schur polynomial `s_μ(t ^ a₁, …, t ^ a_N)`.

## Main results

* `Representation.character_weylRepOfShape_comp_matrixHom_diagonal`: the torus character of the
  composite of a Weyl module.
* `Representation.character_weylFDRepOfShape_comp_matrixHom_diagonal`: the same for the bundled Weyl
  module, which covers `TauCeti.schurFunctor`.

## References

* R. P. Stanley, *Enumerative Combinatorics, Volume 2*, Cambridge University Press (1999),
  Appendix 2 to Chapter 7, pp. 446–448, in particular (A2.159).
-/

public section

open Matrix MvPolynomial TauCeti
open scoped MatrixGroups

namespace Representation

variable {k W : Type*} [Field k] [CharZero k] [AddCommGroup W] [Module k W] {n N : ℕ}
  {ρ : Representation k (GL (Fin n) k) W} {b : Module.Basis (Fin N) k W} {a : Fin N → Fin n → ℤ}

/-- **The torus character of a Schur functor applied to a representation**: if `b` consists of
weight vectors of `ρ`, of weights `a j`, then the character at `diag(t)` of the composite of the
Weyl module of shape `μ` with the matrix form of `ρ` is the Schur polynomial of `μ` at the
monomials `t ^ a j`. -/
theorem character_weylRepOfShape_comp_matrixHom_diagonal (hb : ∀ j, b j ∈ weightSpace ρ (a j))
    (μ : YoungDiagram) (t : Fin n → kˣ) :
    character (V := ↥(weylModuleOfShape k N μ).toSubmodule)
        ((weylRepOfShape k N μ).comp (ρ.matrixHom b)) (GeneralLinearGroup.diagonal t) =
      eval (fun j ↦ ((∏ i, t i ^ a j i : kˣ) : k)) (diagramSchurPoly N k μ) := by
  rw [character_comp_matrixHom_diagonal hb,
    char_weylRepOfShape_diagonal_eq_eval_diagramSchurPoly]

/-- **The torus character of a bundled Schur functor applied to a representation**: the character at
`diag(t)` of the composite of `TauCeti.weylFDRepOfShape k N μ` with the matrix form of `ρ` is the
Schur polynomial of `μ` at the monomials `t ^ a j`. The case `k = ℂ` is `TauCeti.schurFunctor N μ`,
by definition. -/
theorem character_weylFDRepOfShape_comp_matrixHom_diagonal (hb : ∀ j, b j ∈ weightSpace ρ (a j))
    (μ : YoungDiagram) (t : Fin n → kˣ) :
    character ((weylFDRepOfShape k N μ).ρ.comp (ρ.matrixHom b)) (GeneralLinearGroup.diagonal t) =
      eval (fun j ↦ ((∏ i, t i ^ a j i : kˣ) : k)) (diagramSchurPoly N k μ) :=
  character_weylRepOfShape_comp_matrixHom_diagonal hb μ t

end Representation
