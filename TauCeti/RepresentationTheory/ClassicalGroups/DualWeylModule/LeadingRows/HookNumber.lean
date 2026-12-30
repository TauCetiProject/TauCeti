/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Gram.JetInverse
public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.LeadingRows.Poly

/-!
# Hook numbers of leading-row fillings

Over a commutative ring, the hook number of the diagram left after deleting leading rows
clears the denominator of a lifted bideterminant in Gram coordinates. Over the integers this
gives an integral Weyl vector, with a denominator depending only on the remaining diagram.

## Main results

In the namespace `TauCeti.DualWeylModule`:

* `exists_gramPoly_eq_hookNumber_smul_bideterminant_leadingWedge`: the hook-number multiple
  of the lifted bideterminant is a Gram polynomial.
* `exists_prodGramPoly_eq_prod_hookNumber_smul_prod_bideterminant_leadingWedge`: for a
  finite family, the product of the hook numbers times the product of the lifted bideterminants
  is a multi-place Gram polynomial.

## References

The construction is due to `New.exists_toPoly_eq_hookNumber_smul_leadingWedge` in
[`grh-lean`](https://github.com/lsernau/grh-lean), revision `72fead1`,
`src/Lib/GLn/SchurModule/LeadingRows.lean`. The polynomial lifting and Gram inversion are
formalized in `LeadingRows.Poly` and `Gram.JetInverse`.
-/

public section

namespace TauCeti.DualWeylModule

open MvPolynomial ColumnStrictFilling

/-- Over a commutative ring, the bideterminant of a lifted leading-row filling, multiplied
by the hook number of the truncated diagram, is the Gram polynomial of a Weyl vector. -/
theorem exists_gramPoly_eq_hookNumber_smul_bideterminant_leadingWedge {R : Type*} [CommRing R]
    {q M n : ℕ} {μ : YoungDiagram} (hμ : μ.colLen 0 ≤ q + n)
    (T₀ : ColumnStrictFilling M (μ.dropRows q)) :
    ∃ η : BoundedSSYT (q + M) μ → R,
      gramPoly R (q + M) μ hμ η =
        hookNumber R (μ.dropRows q) (T₀.colLen_le 0) (YoungDiagram.colLen_dropRows_le hμ) •
          bideterminant R μ hμ (leadingWedge q T₀).filling := by
  classical
  exact exists_gramPoly_eq_smul_bideterminant_leadingWedge
    (gramMatrix_mul_jetPairingMatrix (T₀.colLen_le 0)
      (YoungDiagram.colLen_dropRows_le hμ)) hμ T₀

/-- For a finite family of leading-row fillings over a commutative ring, the product of the
lifted bideterminants multiplied by the product of the truncated diagrams' hook numbers is a
multi-place Gram polynomial. -/
theorem exists_prodGramPoly_eq_prod_hookNumber_smul_prod_bideterminant_leadingWedge
    {R : Type*} [CommRing R] {Φ : Type*} [Fintype Φ] [DecidableEq Φ]
    {q M n : Φ → ℕ} {μ : Φ → YoungDiagram} (hμ : ∀ τ, (μ τ).colLen 0 ≤ q τ + n τ)
    (T₀ : ∀ τ, ColumnStrictFilling (M τ) ((μ τ).dropRows (q τ))) :
    ∃ η : (∀ τ, BoundedSSYT (q τ + M τ) (μ τ)) → R,
      prodGramPoly R (fun τ ↦ q τ + M τ) μ hμ η =
        (∏ τ, hookNumber R ((μ τ).dropRows (q τ)) ((T₀ τ).colLen_le 0)
          (YoungDiagram.colLen_dropRows_le (hμ τ))) •
        ∏ τ, rename (Sigma.mk τ)
          (bideterminant R (μ τ) (hμ τ) (leadingWedge (q τ) (T₀ τ)).filling) := by
  classical
  exact exists_prodGramPoly_eq_smul_prod_bideterminant_leadingWedge
    (fun τ ↦ gramMatrix_mul_jetPairingMatrix ((T₀ τ).colLen_le 0)
      (YoungDiagram.colLen_dropRows_le (hμ τ))) hμ T₀

end TauCeti.DualWeylModule
