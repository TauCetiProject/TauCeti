/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DG.Twisted.Complex

/-!
# Chains of one index in the twisted complex over the ground ring

Let `c` be a twisting cocycle over the ground ring `R`, with its trivial grading and zero
differential, on a finite set `P` of generators graded by `ind`. Its twisted complex
`R ⊗ ⟨P⟩` with coefficients in `R` has in degree `n` the functions `v : P → R` vanishing away from
the generators of index `-n`. So a function `v` vanishing away from the generators of index `k` is
a chain of degree `-k` (`TauCeti.TwistingCocycle.twistedCochainComplexChain`). The generator `x`
(`TauCeti.TwistingCocycle.twistedCochainComplexGenerator`) is the chain of index `ind x` given by
`Pi.single x 1` (`TauCeti.TwistingCocycle.twistedCochainComplexChain_single`).

The twisted differential of such a chain is the product `y ↦ Σ_x v x * c.m x y` of the row `v`
with the matrix of `c`, so `v` is a cocycle exactly when this product vanishes
(`TauCeti.TwistingCocycle.twistedCochainComplex_d_twistedCochainComplexChain_eq_zero_iff`). For the
augmented Barraud–Cornea cocycle of a Morse function this reads Morse cycles of index `k` as
cocycles of degree `-k`.

## Main definitions

* `TauCeti.TwistingCocycle.twistedCochainComplexChain`: the chain of degree `-k` of the twisted
  complex `R ⊗ ⟨P⟩` given by a function vanishing away from the generators of index `k`.

## Main results

* `TauCeti.TwistingCocycle.twistedCochainComplexXEquiv_twistedCochainComplexChain`: its vector is
  the function itself.
* `TauCeti.TwistingCocycle.twistedCochainComplex_d_twistedCochainComplexChain_eq_zero_iff`: it is a
  cocycle exactly when the product of the function with the matrix of `c` vanishes.
-/

public section

namespace TauCeti

namespace TwistingCocycle

universe u

variable {R : Type u} [CommRing R] {P : Type u} [Fintype P] {ind : P → ℤ}
  (c : TwistingCocycle (trivialGrading R R) (0 : R →ₗ[R] R) P ind)

/-- The **chain of index `k`** of the twisted complex `R ⊗ ⟨P⟩` of a twisting cocycle over the
ground ring, with coefficients in the ground ring, given by a function `v : P → R` vanishing away
from the generators of index `k`: a chain of degree `-k`. -/
noncomputable def twistedCochainComplexChain (k : ℤ) (v : P → R) (hv : ∀ x, ind x ≠ k → v x = 0) :
    (c.twistedCochainComplex (0 : R →ₗ[R] R) (isDGAlgebra_trivialGrading R).isDGRightModule).X
      (-k) :=
  (twistedCochainComplexXEquiv c.mem_graded c.twisting _ (-k)).symm
    ⟨v, mem_twistedTotalGrading_iff.mpr fun x ↦ (mem_trivialGrading_iff R R).mpr <| by
      by_cases hx : ind x = k
      · exact Or.inl (by omega)
      · exact Or.inr (hv x hx)⟩

/-- The vector of the chain of index `k` given by `v` is `v`. -/
@[simp]
theorem twistedCochainComplexXEquiv_twistedCochainComplexChain (k : ℤ) (v : P → R)
    (hv : ∀ x, ind x ≠ k → v x = 0) :
    (twistedCochainComplexXEquiv c.mem_graded c.twisting
        (isDGAlgebra_trivialGrading R).isDGRightModule (-k)
        (c.twistedCochainComplexChain k v hv) : P → R) = v := by
  rw [twistedCochainComplexChain, LinearEquiv.apply_symm_apply]

/-- The generator `x` is the chain of index `ind x` given by `Pi.single x 1`. -/
theorem twistedCochainComplexChain_single [DecidableEq P] (x : P) :
    c.twistedCochainComplexChain (ind x) (Pi.single x 1)
        (fun y hy ↦ Pi.single_eq_of_ne (fun h ↦ hy (congrArg ind h)) 1) =
      c.twistedCochainComplexGenerator x := by
  apply (twistedCochainComplexXEquiv c.mem_graded c.twisting _ (-ind x)).injective
  ext1
  rw [twistedCochainComplexXEquiv_twistedCochainComplexChain,
    twistedCochainComplexXEquiv_twistedCochainComplexGenerator]

/-- **A chain of one index is a cocycle exactly when its product with the matrix vanishes.** The
chain of index `k` given by `v` is a cocycle of the twisted complex `R ⊗ ⟨P⟩` exactly when
`Σ_x v x * c.m x y = 0` for every generator `y`. -/
theorem twistedCochainComplex_d_twistedCochainComplexChain_eq_zero_iff {k n : ℤ} (hn : -k + 1 = n)
    (v : P → R) (hv : ∀ x, ind x ≠ k → v x = 0) :
    ((c.twistedCochainComplex (0 : R →ₗ[R] R)
        (isDGAlgebra_trivialGrading R).isDGRightModule).d (-k) n).hom
        (c.twistedCochainComplexChain k v hv) = 0 ↔
      ∀ y, ∑ x, v x * c.m x y = 0 := by
  rw [twistedCochainComplex_d_eq_zero_iff _ _ _ hn,
    twistedCochainComplexXEquiv_twistedCochainComplexChain, funext_iff]
  simp

end TwistingCocycle

end TauCeti
