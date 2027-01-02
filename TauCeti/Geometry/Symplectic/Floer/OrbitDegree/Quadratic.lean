/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Complex.ImInner.QuadraticHamiltonian
public import TauCeti.Geometry.Symplectic.Floer.OrbitDegree

/-!
# The Floer degree of the origin for quadratic Hamiltonians

Let `G` be a complex inner product space of finite dimension `n`, with the symplectic form
`ω = Im ⟪·, ·⟫` (`TauCeti.imInnerSymplecticForm`). If `a` is not a multiple of `π`, the only
one-periodic orbit of the quadratic Hamiltonian `a ‖z‖²` is the constant orbit at the origin
(`TauCeti.periodicOrbitsIn_mul_norm_sq`). Its degree in the Floer complex is `-n (2 ⌊a / π⌋ + 1)`
(`TauCeti.floerDegree_mul_norm_sq`). In particular the origin has degree `n` for `-π < a < 0`,
where it is a maximum, and degree `-n` for `0 < a < π`, where it is a minimum.

## References

* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Section 2.4 (the Conley–Zehnder index) and Section 3.2 (the grading of the
  Floer complex).
-/

public section

open Function Module TauCeti.SymplecticForm

namespace TauCeti

variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [FiniteDimensional ℂ G]
  {a : ℝ} {B : Set G}

attribute [local instance] InnerProductSpace.complexToReal

/-- **The degree of the generator.** At a slope `a ∉ π ℤ` the one-periodic orbit of `a ‖z‖²` has
Floer degree `-n (2 ⌊a / π⌋ + 1)`, for `n` the complex dimension. -/
theorem floerDegree_mul_norm_sq (ha : ∀ k : ℤ, a ≠ k * Real.pi)
    (hH : ContDiff ℝ 2 (uncurry fun (_ : ℝ) (y : G) ↦ a * ‖y‖ ^ 2))
    (x : (imInnerSymplecticForm G).periodicOrbitsIn (fun _ y ↦ a * ‖y‖ ^ 2) B) :
    floerDegree hH x = -(finrank ℂ G * (2 * ⌊a / Real.pi⌋ + 1)) := by
  rw [floerDegree_def, orbitConleyZehnderIndex_mul_norm_sq_of_periodic ha hH
    (periodicOrbitsIn.hasDerivAt x) (periodicOrbitsIn.periodic x), Int.floor_eq_iff]
  push_cast
  constructor <;> linarith

end TauCeti
