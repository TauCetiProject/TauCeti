/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Complex.ImInner.ConstantOrbit
public import TauCeti.Geometry.Symplectic.Floer.OrbitDegree

/-!
# The Floer degree of a constant orbit at a critical point

Let `F` be a complex inner product space of finite dimension `n`, with the symplectic form
`ω = Im ⟪·, ·⟫`, and let `p` be a nondegenerate critical point of an autonomous `C²` Hamiltonian
`H` with `‖dX_H(p)‖ < 2π`. The constant loop at `p` is a one-periodic orbit of `H`, and its degree
in the Floer complex is `ind_p(H) - n`
(`TauCeti.SymplecticForm.floerDegree_eq_morseIndex_sub_finrank`). This is the Conley–Zehnder index
of the constant orbit, computed in
`TauCeti.SymplecticForm.orbitConleyZehnderIndex_const_eq_morseIndex_sub_finrank`.

## References

* D. Salamon and E. Zehnder, *Morse theory for periodic solutions of Hamiltonian systems and the
  Maslov index*, Comm. Pure Appl. Math. **45** (1992), 1303–1360.
-/

public section

open Function

namespace TauCeti.SymplecticForm

attribute [local instance] InnerProductSpace.complexToReal

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  {ω : SymplecticForm F} {H : F → ℝ} {K : Set F}

/-- **The degree of a constant orbit.** Let `p` be a nondegenerate critical point of the autonomous
`C²` Hamiltonian `H` with `‖dX_H(p)‖ < 2π`, for the symplectic form `ω = Im ⟪·, ·⟫`. The degree of
the constant orbit at `p` in the Floer complex is `ind_p(H) - n`, where `n` is the complex dimension
of `F`. -/
theorem floerDegree_eq_morseIndex_sub_finrank (hω : ∀ v w, ω v w = (inner ℂ v w).im)
    (hH : ContDiff ℝ 2 (uncurry fun (_ : ℝ) ↦ H)) {p : F} (hp : IsNondegenerateCriticalPoint H p)
    (h2π : ‖fderiv ℝ (ω.hamiltonianVectorField H) p‖ < 2 * Real.pi)
    {x : ω.periodicOrbitsIn (fun _ ↦ H) K} (hx : x.val = fun _ ↦ p) :
    floerDegree hH x = (morseIndex H p : ℤ) - Module.finrank ℂ F := by
  rw [floerDegree_def, ω.orbitConleyZehnderIndex_congr hH (periodicOrbitsIn.continuous x) hH
    continuous_const (fun _ ↦ rfl) hx, orbitConleyZehnderIndex_const_eq_morseIndex_sub_finrank hω hH
    hp.hessianQuadraticForm_nondegenerate h2π]
  exact_mod_cast Int.floor_intCast ((morseIndex H p : ℤ) - Module.finrank ℂ F)

end TauCeti.SymplecticForm
