/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.SchurMatrix
import Mathlib.RingTheory.Localization.FractionRing
import TauCeti.LinearAlgebra.Matrix.Charpoly.Diagonal
import TauCeti.LinearAlgebra.Matrix.Charpoly.Separable
import TauCeti.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Weyl's character formula at matrices with distinct eigenvalues

Let `R` be an integral domain and `μ` a Young diagram. The character of the Schur matrices,
`A ↦ trace (schurMatrix μ A)`, is a class function whose value at `diagonal x` is the Schur
polynomial of `μ` at `x` (`TauCeti.DualWeylModule.trace_schurMatrix_diagonal`). A matrix `A` over
`R` whose characteristic polynomial has `N` distinct roots `x_a` in `R` is conjugate to
`diagonal x` over the fraction field, so its character is the Schur polynomial at `x`, and Weyl's
character formula holds at `A`. The same holds for the representation of weight `(μ, e)`,
`g ↦ det g ^ e • schurMatrix μ g` of `GL_N(R)`, whose eigenvalues are units of `R`; the twist
multiplies the character by `det g ^ e = ∏ a, x_a ^ e`, which shifts the exponents of the second
alternant by `e`.

## Main results

* `TauCeti.DualWeylModule.trace_schurMatrix_eq_eval_of_isRoot_charpoly`: if the `x_a` are distinct
  roots of the characteristic polynomial of `A`, the character at `A` is the Schur polynomial of
  `μ` at `x`.
* `TauCeti.DualWeylModule.trace_schurMatrix_mul_det_of_isRoot_charpoly`: Weyl's character formula
  at `A`: for `μ` with at most `N` rows and every `x_a` a root of the characteristic polynomial of
  `A`, the character at `A` times the alternant `det (x_a ^ (N - 1 - b))` is the alternant
  `det (x_a ^ (μ.rowLen b + N - 1 - b))`. Distinctness is not needed, since both alternants
  vanish when two `x_a` coincide.
* `TauCeti.DualWeylModule.trace_schurRep_mul_det_of_isRoot_charpoly`: Weyl's character formula for
  the representation of weight `(μ, e)` at `g ∈ GL_N(R)`, for `μ` with at most `N` rows and units
  `x_a` that are roots of the characteristic polynomial of `g`, with the integer exponents
  `e + μ.rowLen b + N - 1 - b` in the second alternant.

## Provenance

The passage from diagonal matrices to matrices with distinct eigenvalues by conjugation, and the
twist by a power of the determinant, follow `New.Variety.trace_weylRep` and
`New.Variety.det_zpow_add` in `src/Lib/DiscreteSeries/Character/WeylCharacterFormula.lean` of
grh-lean (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic PBC), where
they are stated for products of general linear groups over a field.
-/

public section

namespace TauCeti

open MvPolynomial Matrix

namespace DualWeylModule

variable {R : Type*} [CommRing R] [IsDomain R] {N : ℕ} (μ : YoungDiagram)

/-- Over the fraction field, a matrix whose characteristic polynomial has distinct roots `x a` in
`R` is conjugate to `diagonal x`. -/
private theorem exists_map_mul_eq_mul_diagonal {A : Matrix (Fin N) (Fin N) R} {x : Fin N → R}
    (hx : Function.Injective x) (hA : ∀ a, A.charpoly.IsRoot (x a)) :
    ∃ P : GL (Fin N) (FractionRing R), A.map (algebraMap R (FractionRing R)) * P =
      P * diagonal (algebraMap R (FractionRing R) ∘ x) :=
  (A.map _).exists_mul_eq_mul_diagonal_of_isRoot_charpoly
    ((IsFractionRing.injective R _).comp hx) fun a => by
      rw [charpoly_map]
      exact (hA a).map _

/-- **The character at a matrix with distinct eigenvalues.** If the `x a` are distinct roots of
the characteristic polynomial of `A`, the trace of the Schur matrix of `A` is the Schur polynomial
of `μ` evaluated at `x`. -/
theorem trace_schurMatrix_eq_eval_of_isRoot_charpoly {A : Matrix (Fin N) (Fin N) R}
    {x : Fin N → R} (hx : Function.Injective x) (hA : ∀ a, A.charpoly.IsRoot (x a)) :
    trace (schurMatrix μ A) = eval x (diagramSchurPoly N R μ) := by
  obtain ⟨P, hP⟩ := exists_map_mul_eq_mul_diagonal hx hA
  have h := trace_schurMatrix_eq_eval_of_mul_eq_mul_diagonal μ hP
  rw [schurMatrix_map, ← AddMonoidHom.map_trace, ← map_diagramSchurPoly (algebraMap R _),
    eval_map, ← eval₂_comp] at h
  exact IsFractionRing.injective R (FractionRing R) h

/-- **Weyl's character formula at the eigenvalues of a matrix.** If every `x a` is a root of the
characteristic polynomial of `A` and `μ` has at most `N` rows, the trace of the Schur matrix of `A`
times the alternant `det (x a ^ (N - 1 - b))` is the alternant
`det (x a ^ (μ.rowLen b + N - 1 - b))`. When the `x a` are distinct this is the character formula
at a matrix with distinct eigenvalues; otherwise both alternants vanish. -/
theorem trace_schurMatrix_mul_det_of_isRoot_charpoly (hμ : μ.colLen 0 ≤ N)
    {A : Matrix (Fin N) (Fin N) R} {x : Fin N → R} (hA : ∀ a, A.charpoly.IsRoot (x a)) :
    trace (schurMatrix μ A) * det (of fun a b : Fin N => x a ^ (N - 1 - (b : ℕ))) =
      det (of fun a b : Fin N => x a ^ (μ.rowLen b + (N - 1 - b))) := by
  by_cases hx : Function.Injective x
  · rw [trace_schurMatrix_eq_eval_of_isRoot_charpoly μ hx hA, ← trace_schurMatrix_diagonal,
      trace_schurMatrix_diagonal_mul_det μ hμ]
  · rw [det_of_comp_eq_zero_of_not_injective (fun y (b : Fin N) => y ^ (N - 1 - (b : ℕ))) hx,
      det_of_comp_eq_zero_of_not_injective (fun y (b : Fin N) => y ^ (μ.rowLen b + (N - 1 - b))) hx,
      mul_zero]

/-- **Weyl's character formula for the representation of weight `(μ, e)`.** Let the units `x a`
be roots of the characteristic polynomial of `g ∈ GL_N(R)`, and let `μ` have at most `N` rows. The
trace of `det g ^ e • schurMatrix μ g` times the alternant `det (x a ^ (N - 1 - b))` is the
alternant `det (x a ^ (e + μ.rowLen b + N - 1 - b))` with integer exponents. When the `x a` are
distinct this is the character formula at an element with distinct eigenvalues; otherwise both
alternants vanish. -/
theorem trace_schurRep_mul_det_of_isRoot_charpoly [DecidableEq (BoundedSSYT N μ)]
    (hμ : μ.colLen 0 ≤ N) (e : ℤ) {g : GL (Fin N) R} {x : Fin N → Rˣ}
    (hg : ∀ a, (g : Matrix (Fin N) (Fin N) R).charpoly.IsRoot (x a)) :
    trace (schurRep μ e g : Matrix (BoundedSSYT N μ) (BoundedSSYT N μ) R) *
        det (of fun a b : Fin N => (x a : R) ^ (N - 1 - (b : ℕ))) =
      det (of fun a b : Fin N =>
        ((x a ^ (e + ((μ.rowLen b + (N - 1 - b) : ℕ) : ℤ)) : Rˣ) : R)) := by
  by_cases hx : Function.Injective x
  swap
  · rw [det_of_comp_eq_zero_of_not_injective
        (fun (y : Rˣ) (b : Fin N) => (y : R) ^ (N - 1 - (b : ℕ))) hx,
      det_of_comp_eq_zero_of_not_injective
        (fun (y : Rˣ) (b : Fin N) => ((y ^ (e + ((μ.rowLen b + (N - 1 - b) : ℕ) : ℤ)) : Rˣ) : R))
        hx, mul_zero]
  -- `det g` is the product of the eigenvalues, as it is over the fraction field
  have hdet : GeneralLinearGroup.det g = ∏ a, x a := by
    obtain ⟨P, hP⟩ := exists_map_mul_eq_mul_diagonal (Units.val_injective.comp hx) hg
    ext
    apply IsFractionRing.injective R (FractionRing R)
    rw [GeneralLinearGroup.val_det_apply, RingHom.map_det, Units.coe_prod, map_prod]
    exact det_eq_prod_of_mul_eq_mul_diagonal hP
  -- the twist `det g ^ e` is the factor `x a ^ e` of row `a` of the second alternant
  calc trace (schurRep μ e g : Matrix (BoundedSSYT N μ) (BoundedSSYT N μ) R) *
        det (of fun a b : Fin N => (x a : R) ^ (N - 1 - (b : ℕ)))
      = (∏ a, ((x a ^ e : Rˣ) : R)) *
          det (of fun a b : Fin N => (x a : R) ^ (μ.rowLen b + (N - 1 - b))) := by
        rw [coe_schurRep_apply, trace_smul, smul_eq_mul, mul_assoc,
          trace_schurMatrix_mul_det_of_isRoot_charpoly μ hμ hg, hdet, ← Finset.prod_zpow,
          Units.coe_prod]
    _ = _ := by
        rw [← det_mul_column]
        congr 1
        ext a b
        simp only [of_apply]
        rw [_root_.zpow_add, zpow_natCast, Units.val_mul, Units.val_pow_eq_pow_val]

end DualWeylModule

end TauCeti
