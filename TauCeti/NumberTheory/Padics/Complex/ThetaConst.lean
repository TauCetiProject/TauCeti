/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Padics.Complex
public import TauCeti.RingTheory.Perfectoid.Chart.Constants

/-!
# Values of Fontaine's map on chart constants in `ℂ_p`

Let `A` be a `p`-adically complete ring whose tilt is a domain, and `j : A →+* ℂ_p` a ring
homomorphism compatible with the `p`-adic constants: `j ∘ θ` sends the image of `a ∈ ℤ_p` in
`W(A♭)` to `a`. Then `j` sends each value of Fontaine's map `θ` on the Witt vectors
`W(𝔽_[A, p, f])` of a finite field of constants of `A♭` into the algebraic closure
`PadicAlgCl p ⊆ ℂ_p` (`TauCeti.Perfectoid.Chart.exists_algebraMap_eq_thetaConst`): this is
`TauCeti.Perfectoid.Chart.exists_thetaConst_lift` for the inclusion `PadicAlgCl p → ℂ_p`.

## Main results

* `TauCeti.Perfectoid.Chart.exists_algebraMap_eq_thetaConst`: the values `j (θ b)`,
  `b ∈ W(𝔽_[A, p, f])`, lie in `PadicAlgCl p`.
-/

public section

namespace TauCeti.Perfectoid.Chart

variable {p : ℕ} [Fact p.Prime] {A : Type*} [CommRing A] [Fact ¬IsUnit (p : A)]
  [IsAdicComplete (Ideal.span {(p : A)}) A] [IsDomain (PreTilt A p)]

/-- Let `j : A →+* ℂ_p` send `θ` of the image of each `a ∈ ℤ_p` in `W(A♭)` to `a`. For `f ≠ 0`,
`j` sends the values of `θ` on `W(𝔽_[A, p, f])` into `PadicAlgCl p`. -/
theorem exists_algebraMap_eq_thetaConst {f : ℕ} (hf : f ≠ 0) (j : A →+* ℂ_[p])
    (hj0 : ∀ x : ℤ_[p], j (WittVector.fontaineTheta A p
      (TauCeti.WittVector.padicIntHom p (PreTilt A p) x)) =
        algebraMap ℚ_[p] ℂ_[p] (algebraMap ℤ_[p] ℚ_[p] x))
    (b : WittVector p (frobeniusFixedSubring (PreTilt A p) p f)) :
    ∃ y : PadicAlgCl p, algebraMap (PadicAlgCl p) ℂ_[p] y = j (thetaConst p A f b) :=
  exists_thetaConst_lift hf (algebraMap (PadicAlgCl p) ℂ_[p]) j
    (algebraMap ℤ_[p] (PadicAlgCl p)) (by
      ext x
      simp only [RingHom.comp_apply, thetaConst_apply, TauCeti.WittVector.map_padicIntHom, hj0]
      rw [IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p] (PadicAlgCl p),
        ← IsScalarTower.algebraMap_apply ℚ_[p] (PadicAlgCl p) ℂ_[p]]) b

end TauCeti.Perfectoid.Chart
