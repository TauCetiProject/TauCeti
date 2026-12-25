/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Notation
public import TauCeti.Analysis.Normed.Lp.DiscreteSchrodinger
public import TauCeti.Dynamics.Cocycle.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Schrödinger cocycles and discrete Schrödinger operators

The discrete Schrödinger operator with potential `V : ℤ → R` acts on sequences `u : ℤ → R` by
`(H u)_n = u_{n+1} + u_{n-1} + V_n u_n`. When the potential `V_n = v (T^n x)` is read off along the
orbit of a point `x` under an invertible map `T`, the equation `H u = E u` is a recurrence for the
pairs `(u_n, u_{n-1})`, whose matrix at the point `y` of the orbit is
`A_E(y) = !![E - v y, -1; 1, 0]`. The products of these transfer matrices along the orbit are the
Schrödinger cocycle.

## Main definitions

* `TauCeti.schrodingerGenerator v E`: the transfer matrix `A_E`, the generator of the Schrödinger
  cocycle `TauCeti.cocycle (schrodingerGenerator v E) T`.
* `lp.orbitPotential v T x`: the bounded potential `n ↦ v (T^n x)` along the orbit of `x`.

## Main results

* `TauCeti.det_schrodingerGenerator`: the transfer matrices have determinant `1`.
* `TauCeti.discreteSchrodinger_eq_smul_iff`: `H u = E u` if and only if
  `(u_{n+1}, u_n) = A_E(n) (u_n, u_{n-1})` for all `n : ℤ`.
* `TauCeti.cocycle_schrodingerGenerator_mulVec`: the cocycle carries the initial values
  `(u_0, u_{-1})` of a solution of `H u = E u` to `(u_n, u_{n-1})`.

## References

* A. Avila, *Global theory of one-frequency Schrödinger operators I: stratified analyticity of the
  Lyapunov exponent and the boundary of nonuniform hyperbolicity*, arXiv:0905.3902, (2)–(3), p. 2.
-/

public section

noncomputable section

open Matrix

open scoped lp ENNReal

namespace TauCeti

/-! ### Transfer matrices and the recurrence -/

section Recurrence

variable {Ω R : Type*}

/-- The generator `A_E(x) = !![E - v x, -1; 1, 0]` of the Schrödinger cocycle with potential `v` and
energy `E`. -/
def schrodingerGenerator [Ring R] (v : Ω → R) (E : R) (x : Ω) : Matrix (Fin 2) (Fin 2) R :=
  !![E - v x, -1; 1, 0]

/-- The entries of the generator of the Schrödinger cocycle. -/
theorem schrodingerGenerator_def [Ring R] (v : Ω → R) (E : R) (x : Ω) :
    schrodingerGenerator v E x = !![E - v x, -1; 1, 0] :=
  (rfl)

/-- The generator of the Schrödinger cocycle acts on a pair by
`(a, b) ↦ ((E - v x) a - b, a)`. -/
@[simp]
theorem schrodingerGenerator_mulVec [Ring R] (v : Ω → R) (E : R) (x : Ω) (a b : R) :
    schrodingerGenerator v E x *ᵥ ![a, b] = ![(E - v x) * a - b, a] := by
  simp [schrodingerGenerator_def, sub_eq_add_neg]

/-- The generator of the Schrödinger cocycle has determinant `1`. -/
@[simp]
theorem det_schrodingerGenerator [CommRing R] (v : Ω → R) (E : R) (x : Ω) :
    (schrodingerGenerator v E x).det = 1 := by
  simp [schrodingerGenerator_def]

variable [Ring R] {v : Ω → R} {T : Equiv.Perm Ω} {x : Ω} {E : R} {u : ℤ → R}

/-- **Transfer recurrence.** For any potential `V : ℤ → R`, a sequence `u` satisfies
`H u = E u` if and only if `(u_{n+1}, u_n) = A_E(n) (u_n, u_{n-1})` for all `n : ℤ`. -/
theorem discreteSchrodinger_eq_smul_iff {V : ℤ → R} :
    discreteSchrodinger V u = E • u ↔
      ∀ n : ℤ, ![u (n + 1), u n] = schrodingerGenerator V E n *ᵥ ![u n, u (n - 1)] := by
  simp only [funext_iff, discreteSchrodinger_apply, Pi.smul_apply, smul_eq_mul,
    schrodingerGenerator_mulVec, Fin.forall_fin_two, cons_val_zero, cons_val_one, and_true]
  refine forall_congr' fun n ↦ ?_
  rw [sub_mul, sub_sub, eq_sub_iff_add_eq, add_assoc, add_comm (u (n - 1))]

/-- If `H u = E u` for the potential `V_n = v (T^n x)`, then the Schrödinger cocycle carries the
initial values `(u_0, u_{-1})` to `(u_n, u_{n-1})`, for `n : ℕ`. -/
theorem cocycle_schrodingerGenerator_mulVec
    (hu : discreteSchrodinger (fun n ↦ v ((T ^ n) x)) u = E • u) (n : ℕ) :
    cocycle (schrodingerGenerator v E) T n x *ᵥ ![u 0, u (-1)] = ![u n, u (n - 1)] := by
  induction n with
  | zero => simp
  | succ n ih =>
    have step : ![u (↑n + 1), u n] =
        schrodingerGenerator v E ((T ^ (n : ℤ)) x) *ᵥ ![u n, u (n - 1)] :=
      discreteSchrodinger_eq_smul_iff.1 hu n
    rw [cocycle_succ, ← mulVec_mulVec, ih, Equiv.Perm.iterate_eq_pow, ← zpow_natCast,
      ← step]
    simp

end Recurrence

end TauCeti

/-! ### Potentials along an orbit -/

section Orbit

namespace lp

variable {Ω E : Type*} [NormedAddCommGroup E]

/-- The bounded potential `n ↦ v (T^n x)` obtained from a bounded function `v` on `Ω` along the
two-sided orbit of `x` under the permutation `T`. -/
def orbitPotential (v : ℓ^∞(Ω, E)) (T : Equiv.Perm Ω) (x : Ω) : ℓ^∞(ℤ, E) :=
  ⟨fun n ↦ v ((T ^ n) x), memℓp_infty_iff.2 ⟨‖v‖, by
    rintro _ ⟨n, rfl⟩
    exact lp.norm_apply_le_norm ENNReal.top_ne_zero v _⟩⟩

/-- The underlying function of the bounded potential along an orbit. -/
@[simp]
theorem coeFn_orbitPotential (v : ℓ^∞(Ω, E)) (T : Equiv.Perm Ω) (x : Ω) :
    ⇑(orbitPotential v T x) = fun n ↦ v ((T ^ n) x) :=
  (rfl)

/-- The values of the potential along an orbit. -/
@[simp]
theorem orbitPotential_apply (v : ℓ^∞(Ω, E)) (T : Equiv.Perm Ω) (x : Ω) (n : ℤ) :
    orbitPotential v T x n = v ((T ^ n) x) :=
  (rfl)

/-- The potential along an orbit is bounded by the supremum norm of `v`. -/
theorem norm_orbitPotential_le (v : ℓ^∞(Ω, E)) (T : Equiv.Perm Ω) (x : Ω) :
    ‖orbitPotential v T x‖ ≤ ‖v‖ :=
  lp.norm_le_of_forall_le (norm_nonneg v) fun _ ↦
    lp.norm_apply_le_norm ENNReal.top_ne_zero v _

end lp

namespace TauCeti

variable {Ω : Type*}

/-- For a bounded real potential `v` on `Ω`, the spectra on `ℓ²(ℤ, ℂ)` of the discrete Schrödinger
operators along all orbits of `T` lie in the one interval `[-2 - ‖v‖, 2 + ‖v‖]`. -/
theorem iUnion_spectrum_discreteSchrodingerCLM_orbitPotential_subset {v : ℓ^∞(Ω, ℂ)}
    (hv : ∀ x, star (v x) = v x) (T : Equiv.Perm Ω) :
    ⋃ x, spectrum ℂ (discreteSchrodingerCLM 2 (v.orbitPotential T x)) ⊆
      Complex.ofReal '' Set.Icc (-2 - ‖v‖) (2 + ‖v‖) := by
  refine Set.iUnion_subset fun x ↦
    (spectrum_discreteSchrodingerCLM_subset fun n ↦ ?_).trans (Set.image_mono ?_)
  · rw [lp.orbitPotential_apply, hv]
  · have := v.norm_orbitPotential_le T x
    exact Set.Icc_subset_Icc (by linarith) (by linarith)

end TauCeti

end Orbit
