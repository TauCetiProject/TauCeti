/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.WeylCharacter.Basic

/-!
# Weyl's character formula for a product of general linear groups

Let `R` be an integral domain, `ι` a finite index type, and for each `v : ι` let `μ v` be a
Young diagram, `e v` an integer and `g v ∈ GL_{N v}(R)`. There is no Schur module of the product
group `∏ v, GL_{N v}(R)` in the library, so the character of the external tensor product of the
representations of weights `(μ v, e v)` is recorded factorwise: `prodSchurChar` is the product
over `v` of the factor traces. For the tensor product representation this product is the trace,
since the trace of a tensor product is the product of the traces.

## Main results

* `TauCeti.DualWeylModule.prodSchurChar_mul_prod_det_of_isRoot_charpoly`: Weyl's character
  formula for the product: if for every `v` the units `x v a` are roots of the characteristic
  polynomial of `g v` and `μ v` has at most `N v` rows, then the product character times the
  product of the alternants `det (x_{v,a} ^ (N v - 1 - b))` is the product of the alternants
  `det (x_{v,a} ^ (e v + μ v.rowLen b + N v - 1 - b))`. Reading the column index as
  `j = N v - 1 - b` this is the formula with `det (x_{v,a} ^ j)` on the left and exponent
  `e v + (μ v).rowLen (N v - 1 - j) + j` on the right. It is the per-factor formula
  `TauCeti.DualWeylModule.trace_schurRep_mul_det_of_isRoot_charpoly` multiplied over `v`.

## Provenance

The product form of the character formula follows `New.Variety.trace_weylRep` and its
diagonalisation input `New.Variety.det_zpow_add` in
`src/Lib/DiscreteSeries/Character/WeylCharacterFormula.lean` of grh-lean
(https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic PBC), where it is
stated for products of general linear groups over a field.
-/

public section

namespace TauCeti

open Matrix

namespace DualWeylModule

variable {R : Type*} [CommRing R] [IsDomain R] {ι : Type*} [Fintype ι]

/-- **The character of a product of determinant-twisted Schur representations**, defined
factorwise: the product over `v` of the traces of the representations of weights `(μ v, e v)`
at `g v`. For the external tensor product representation of `∏ v, GL_{N v}(R)` this product
is the trace, since the trace of a tensor product is the product of the traces. -/
noncomputable def prodSchurChar (N : ι → ℕ) (μ : ι → YoungDiagram) (e : ι → ℤ)
    [∀ v, DecidableEq (BoundedSSYT (N v) (μ v))]
    (g : ∀ v, GL (Fin (N v)) R) : R :=
  ∏ v, trace (schurRep (μ v) (e v) (g v) :
    Matrix (BoundedSSYT (N v) (μ v)) (BoundedSSYT (N v) (μ v)) R)

omit [IsDomain R] in
/-- **The product character is the product of the factor traces** (defining equation). -/
theorem prodSchurChar_def (N : ι → ℕ) (μ : ι → YoungDiagram) (e : ι → ℤ)
    [∀ v, DecidableEq (BoundedSSYT (N v) (μ v))]
    (g : ∀ v, GL (Fin (N v)) R) :
    prodSchurChar N μ e g =
      ∏ v, trace (schurRep (μ v) (e v) (g v) :
        Matrix (BoundedSSYT (N v) (μ v)) (BoundedSSYT (N v) (μ v)) R) := by
  rw [prodSchurChar]

/-- **Weyl's character formula for a product of general linear groups.** Let the units
`x v a` be roots of the characteristic polynomial of `g v ∈ GL_{N v}(R)` for every `v`, and let
each `μ v` have at most `N v` rows. The product character times the product of the alternants
`det (x_{v,a} ^ (N v - 1 - b))` is the product of the alternants
`det (x_{v,a} ^ (e v + μ v.rowLen b + N v - 1 - b))` with integer exponents. When the `x v a`
are distinct in `a` this is the character formula at elements with distinct eigenvalues;
otherwise both alternants at that factor vanish. -/
theorem prodSchurChar_mul_prod_det_of_isRoot_charpoly (N : ι → ℕ)
    (μ : ι → YoungDiagram) (e : ι → ℤ)
    [∀ v, DecidableEq (BoundedSSYT (N v) (μ v))]
    (hμ : ∀ v, (μ v).colLen 0 ≤ N v) (g : ∀ v, GL (Fin (N v)) R)
    (x : ∀ v, Fin (N v) → Rˣ)
    (hg : ∀ v a, ((g v : Matrix (Fin (N v)) (Fin (N v)) R).charpoly.IsRoot (x v a))) :
    prodSchurChar N μ e g *
        ∏ v, det (of fun a b : Fin (N v) => (x v a : R) ^ (N v - 1 - (b : ℕ))) =
      ∏ v, det (of fun a b : Fin (N v) =>
        ((x v a ^ (e v + (((μ v).rowLen b + (N v - 1 - b) : ℕ) : ℤ)) : Rˣ) : R)) := by
  rw [prodSchurChar, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun v _ =>
    trace_schurRep_mul_det_of_isRoot_charpoly (μ v) (hμ v) (e v) (hg v)

end DualWeylModule

end TauCeti
