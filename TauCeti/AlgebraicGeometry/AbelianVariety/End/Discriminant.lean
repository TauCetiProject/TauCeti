/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AbelianVariety.End.Matrix
public import TauCeti.RingTheory.Discriminant.Regular
import TauCeti.RingTheory.Discriminant.Equiv
import TauCeti.RingTheory.Discriminant.Matrix

/-!
# Endomorphism discriminants of powers of abelian varieties

If `End A` has rank `m` and regular discriminant `d`, then `End (A²)` has regular discriminant
`(-1) ^ m * 2 ^ (4 * m) * d ^ 4`. The corresponding formula for an arbitrary finite power
allows one to pass from discriminant bounds for a fourth power in Zarhin's trick to bounds
for the original product with the dual.

We use the integral ring isomorphism `AbelianVariety.endPiRingEquivMatrix`. No assumption on
the simple factors of `A` is needed.

## References

* D. Masser and G. Wüstholz, *Factorization estimates for abelian varieties*, Lemma 5.1.
-/

public section

open CategoryTheory Limits Module Algebra

namespace TauCeti.AlgebraicGeometry.AbelianVariety

/-- The signed discriminant of the integral endomorphism ring of a finite power in terms
of the discriminant of the endomorphism ring of its factor. Both use the trace of the full
left regular representation. -/
theorem regularDiscr_end_pi {K : Type*} [Field K] (A : AbelianVariety K)
    (n : Type*) [Fintype n] {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] (b : Basis ι ℤ (End A)) (c : Basis κ ℤ (End (∏ᶜ fun _ : n ↦ A))) :
    regularDiscr ℤ c =
      (-1) ^ ((Fintype.card n).choose 2 * Fintype.card ι) *
        (Fintype.card n : ℤ) ^ (Fintype.card n ^ 2 * Fintype.card ι) *
        regularDiscr ℤ b ^ (Fintype.card n ^ 2) := by
  classical
  have := Module.Free.of_basis b
  have hb : ⇑(b.matrix n n) = fun x : n × n × ι => Matrix.single x.1 x.2.1 (b x.2.2) :=
    funext fun x => Basis.matrix_apply b x.1 x.2.1 x.2.2
  rw [(endPiRingEquivMatrix A n).regularDiscr_eq c (b.matrix n n), hb]
  exact regularDiscr_matrix b

end TauCeti.AlgebraicGeometry.AbelianVariety
