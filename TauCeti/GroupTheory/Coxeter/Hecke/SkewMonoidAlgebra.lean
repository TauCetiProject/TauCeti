/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.SkewMonoidAlgebra.Basic
public import TauCeti.GroupTheory.Coxeter.Hecke.DiagramAutomorphism

/-!
# Products in a diagram extension of an Iwahori–Hecke algebra

Let a monoid `Ω` act on the nodes of a Coxeter matrix `M` by permutations preserving its
entries. The induced diagram automorphisms act on the Hecke algebra `H` over a commutative
semiring with relation `T i * T i = c • T i + 1`.

In the skew monoid algebra, `single σ (Tw c cs w)` represents the product `T_w σ`, with the
monoid element on the right. Multiplication on the left by `τ` sends this to `T_{τ(w)} (τ σ)`.
For a length-zero group acting on an affine Coxeter diagram this is the algebraic part of
the length-zero relation in the Iwahori–Matsumoto presentation.

To use the skew algebra over the coefficient semiring, install the two local instances
`letI := diagramMulSemiringAction c ρ h` and `letI := smulCommClass_diagramMulSemiringAction c ρ h`.

## Main results

* `CoxeterMatrix.HeckeAlgebra.single_one_mul_single_Tw` gives the mixed product.
* `CoxeterMatrix.HeckeAlgebra.single_one_mul_single_one_Tw` gives the product with `T_w`.

## References

* N. Iwahori and H. Matsumoto, *On some Bruhat decomposition and the structure of the
  Hecke rings of p-adic Chevalley groups*, Publ. Math. IHÉS 25 (1965), §3.
-/

public section

open SkewMonoidAlgebra

namespace CoxeterMatrix.HeckeAlgebra

variable {B Ω R : Type*} {M : CoxeterMatrix B} [Monoid Ω] [CommSemiring R]
  (c : R) (ρ : Ω →* Equiv.Perm B) (h : ∀ τ i j, M (ρ τ i) (ρ τ j) = M i j)

variable {W : Type*} [Group W] (cs : CoxeterSystem M W)

/-- Multiplication by a monoid element on the left acts on the Coxeter group index
and multiplies the monoid index on the left. -/
theorem single_one_mul_single_Tw (τ σ : Ω) (w : W) :
    letI := diagramMulSemiringAction c ρ h
    single τ (1 : M.HeckeAlgebra c) * single σ (Tw c cs w) =
      single (τ * σ) (Tw c cs (cs.diagramAut (ρ τ) (h τ) w)) := by
  let := diagramMulSemiringAction c ρ h
  simp

/-- The length-zero product with the copy of `T_w` at monoid index one. -/
theorem single_one_mul_single_one_Tw (τ : Ω) (w : W) :
    letI := diagramMulSemiringAction c ρ h
    single τ (1 : M.HeckeAlgebra c) * single (1 : Ω) (Tw c cs w) =
      single τ (Tw c cs (cs.diagramAut (ρ τ) (h τ) w)) := by
  simpa only [mul_one] using single_one_mul_single_Tw c ρ h cs τ 1 w

end CoxeterMatrix.HeckeAlgebra
