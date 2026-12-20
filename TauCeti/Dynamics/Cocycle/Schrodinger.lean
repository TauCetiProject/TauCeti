/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.LinearAlgebra.Matrix.Notation
public import TauCeti.Analysis.Normed.Lp.Diagonal.Basic
public import TauCeti.Analysis.Normed.Lp.Reindex
public import TauCeti.Dynamics.Cocycle.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import TauCeti.Analysis.CStarAlgebra.SelfAdjointSpectrumInterval
import TauCeti.Analysis.Normed.Lp.Diagonal.Positive

/-!
# Schrödinger cocycles and discrete Schrödinger operators

The discrete Schrödinger operator with potential `V : ℤ → R` acts on sequences `u : ℤ → R` by
`(H u)_n = u_{n+1} + u_{n-1} + V_n u_n`. When the potential `V_n = v (T^n x)` is read off along the
orbit of a point `x` under an invertible map `T`, the equation `H u = E u` is a recurrence for the
pairs `(u_n, u_{n-1})`, whose matrix at the point `y` of the orbit is
`A_E(y) = !![E - v y, -1; 1, 0]`. The products of these transfer matrices along the orbit are the
Schrödinger cocycle.

For a bounded potential, `H` is a bounded operator on `ℓ^p(ℤ, 𝕜)`, `1 ≤ p ≤ ∞`, of norm at most
`2 + ‖V‖`. On `ℓ²(ℤ, 𝕜)` it is self-adjoint exactly when the potential is real, and then its
spectrum over `ℂ` lies in the real interval `[-2 - ‖V‖, 2 + ‖V‖]`.

## Main definitions

* `TauCeti.schrodingerGenerator v E`: the transfer matrix `A_E`, the generator of the Schrödinger
  cocycle `TauCeti.cocycle (schrodingerGenerator v E) T`.
* `TauCeti.discreteSchrodinger V`: the discrete Schrödinger operator on all sequences.
* `TauCeti.discreteSchrodingerCLM p V`: the discrete Schrödinger operator with a bounded potential,
  as a bounded operator on `ℓ^p(ℤ, 𝕜)`.
* `TauCeti.orbitPotential v T x`: the bounded potential `n ↦ v (T^n x)` along the orbit of `x`.

## Main results

* `TauCeti.det_schrodingerGenerator`: the transfer matrices have determinant `1`.
* `TauCeti.discreteSchrodinger_eq_smul_iff`: `H u = E u` if and only if
  `(u_{n+1}, u_n) = A_E(T^n x) (u_n, u_{n-1})` for all `n : ℤ`.
* `TauCeti.cocycle_schrodingerGenerator_mulVec`: the cocycle carries the initial values
  `(u_0, u_{-1})` of a solution of `H u = E u` to `(u_n, u_{n-1})`.
* `TauCeti.norm_discreteSchrodingerCLM_le`: the bound `‖H‖ ≤ 2 + ‖V‖`.
* `TauCeti.isSelfAdjoint_discreteSchrodingerCLM_iff`: `H` is self-adjoint on `ℓ²(ℤ, 𝕜)` if and only
  if the potential is real.
* `TauCeti.spectrum_discreteSchrodingerCLM_subset`: the spectrum for a real potential lies in
  `[-2 - ‖V‖, 2 + ‖V‖]`.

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

/-- The **discrete Schrödinger operator** with potential `V` on all sequences:
`(H u)_n = u_{n+1} + u_{n-1} + V_n u_n`. -/
def discreteSchrodinger [Add R] [Mul R] (V u : ℤ → R) (n : ℤ) : R :=
  u (n + 1) + u (n - 1) + V n * u n

/-- The values of the discrete Schrödinger operator. -/
@[simp]
theorem discreteSchrodinger_apply [Add R] [Mul R] (V u : ℤ → R) (n : ℤ) :
    discreteSchrodinger V u n = u (n + 1) + u (n - 1) + V n * u n :=
  (rfl)

variable [Ring R] {v : Ω → R} {T : Equiv.Perm Ω} {x : Ω} {E : R} {u : ℤ → R}

/-- **Transfer recurrence.** For the potential `V_n = v (T^n x)`, a sequence `u` satisfies
`H u = E u` if and only if `(u_{n+1}, u_n) = A_E(T^n x) (u_n, u_{n-1})` for all `n : ℤ`. -/
theorem discreteSchrodinger_eq_smul_iff :
    discreteSchrodinger (fun n ↦ v ((T ^ n) x)) u = E • u ↔
      ∀ n : ℤ, ![u (n + 1), u n] = schrodingerGenerator v E ((T ^ n) x) *ᵥ ![u n, u (n - 1)] := by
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
    rw [cocycle_succ, ← mulVec_mulVec, ih, Equiv.Perm.iterate_eq_pow, ← zpow_natCast,
      ← discreteSchrodinger_eq_smul_iff.1 hu n]
    simp

end Recurrence

/-! ### The operator on `ℓ^p` -/

section Operator

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)]

variable (p) in
/-- The **discrete Schrödinger operator** with bounded potential `V` as a bounded operator on
`ℓ^p(ℤ, 𝕜)`, `1 ≤ p ≤ ∞`: the sum of the two shifts and of the multiplication by `V`. -/
def discreteSchrodingerCLM (V : ℓ^∞(ℤ, 𝕜)) : ℓ^p(ℤ, 𝕜) →L[𝕜] ℓ^p(ℤ, 𝕜) :=
  let S : ℓ^p(ℤ, 𝕜) ≃ₗᵢ[𝕜] ℓ^p(ℤ, 𝕜) :=
    LinearIsometryEquiv.lpCongrLeft p 𝕜 𝕜 (Equiv.addRight (1 : ℤ))
  (S : ℓ^p(ℤ, 𝕜) →L[𝕜] ℓ^p(ℤ, 𝕜)) + (S.symm : ℓ^p(ℤ, 𝕜) →L[𝕜] ℓ^p(ℤ, 𝕜)) + lp.diagonalCLM V

/-- The discrete Schrödinger operator with bounded potential is the sum of the shift
`S : (S u)_n = u_{n-1}`, its inverse, and the multiplication by the potential. -/
theorem discreteSchrodingerCLM_def (V : ℓ^∞(ℤ, 𝕜)) :
    discreteSchrodingerCLM p V =
      (LinearIsometryEquiv.lpCongrLeft p 𝕜 𝕜 (Equiv.addRight (1 : ℤ)) :
        ℓ^p(ℤ, 𝕜) →L[𝕜] ℓ^p(ℤ, 𝕜)) +
      ((LinearIsometryEquiv.lpCongrLeft p 𝕜 𝕜 (Equiv.addRight (1 : ℤ))).symm :
        ℓ^p(ℤ, 𝕜) →L[𝕜] ℓ^p(ℤ, 𝕜)) + lp.diagonalCLM V :=
  (rfl)

/-- On `ℓ^p(ℤ, 𝕜)`, the bounded operator `discreteSchrodingerCLM p V` acts on sequences as
`discreteSchrodinger V`. -/
@[simp]
theorem coe_discreteSchrodingerCLM_apply (V : ℓ^∞(ℤ, 𝕜)) (u : ℓ^p(ℤ, 𝕜)) :
    ⇑(discreteSchrodingerCLM p V u) = discreteSchrodinger V u := by
  ext n
  simp [discreteSchrodingerCLM_def, sub_eq_add_neg, add_comm (u (n + -1))]

/-- The discrete Schrödinger operator with bounded potential `V` has norm at most `2 + ‖V‖` on
`ℓ^p(ℤ, 𝕜)`. -/
theorem norm_discreteSchrodingerCLM_le (V : ℓ^∞(ℤ, 𝕜)) :
    ‖discreteSchrodingerCLM p V‖ ≤ 2 + ‖V‖ := by
  rw [discreteSchrodingerCLM_def, ← one_add_one_eq_two, ← lp.norm_diagonalCLM (p := p) V]
  let S : ℓ^p(ℤ, 𝕜) ≃ₗᵢ[𝕜] ℓ^p(ℤ, 𝕜) :=
    LinearIsometryEquiv.lpCongrLeft p 𝕜 𝕜 (Equiv.addRight (1 : ℤ))
  refine norm_add₃_le.trans ?_
  gcongr
  · exact S.toLinearIsometry.norm_toContinuousLinearMap_le
  · exact S.symm.toLinearIsometry.norm_toContinuousLinearMap_le

end Operator

/-! ### Self-adjointness and spectrum on `ℓ²` -/

/-- The discrete Schrödinger operator with bounded potential is self-adjoint on `ℓ²(ℤ, 𝕜)` if and
only if the potential is real, that is, fixed by conjugation. -/
@[simp]
theorem isSelfAdjoint_discreteSchrodingerCLM_iff {𝕜 : Type*} [RCLike 𝕜] (V : ℓ^∞(ℤ, 𝕜)) :
    IsSelfAdjoint (discreteSchrodingerCLM 2 V) ↔ ∀ n, star (V n) = V n := by
  have hS := IsSelfAdjoint.add_star_self
    (LinearIsometryEquiv.lpCongrLeft 2 𝕜 𝕜 (Equiv.addRight (1 : ℤ)) :
      ℓ^2(ℤ, 𝕜) →L[𝕜] ℓ^2(ℤ, 𝕜))
  rw [LinearIsometryEquiv.star_eq_symm] at hS
  rw [← lp.isSelfAdjoint_diagonalCLM_iff, discreteSchrodingerCLM_def]
  exact ⟨fun h ↦ by simpa using h.sub hS, hS.add⟩

/-- The spectrum of the discrete Schrödinger operator on `ℓ²(ℤ, ℂ)` with real bounded potential `V`
lies in the real interval `[-2 - ‖V‖, 2 + ‖V‖]`. -/
theorem spectrum_discreteSchrodingerCLM_subset {V : ℓ^∞(ℤ, ℂ)} (hV : ∀ n, star (V n) = V n) :
    spectrum ℂ (discreteSchrodingerCLM 2 V) ⊆
      Complex.ofReal '' Set.Icc (-2 - ‖V‖) (2 + ‖V‖) := by
  have hsa := (isSelfAdjoint_discreteSchrodingerCLM_iff V).2 hV
  rw [← neg_add']
  exact hsa.spectrum_subset_ofReal_image_Icc (norm_discreteSchrodingerCLM_le V)

/-! ### Potentials along an orbit -/

section Orbit

variable {Ω E : Type*} [NormedAddCommGroup E]

/-- The bounded potential `n ↦ v (T^n x)` obtained from a bounded function `v` on `Ω` along the
two-sided orbit of `x` under the permutation `T`. -/
def orbitPotential (v : ℓ^∞(Ω, E)) (T : Equiv.Perm Ω) (x : Ω) : ℓ^∞(ℤ, E) :=
  ⟨fun n ↦ v ((T ^ n) x), memℓp_infty_iff.2 ⟨‖v‖, by
    rintro _ ⟨n, rfl⟩
    exact lp.norm_apply_le_norm ENNReal.top_ne_zero v _⟩⟩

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

/-- For a bounded real potential `v` on `Ω`, the spectra on `ℓ²(ℤ, ℂ)` of the discrete Schrödinger
operators along all orbits of `T` lie in the one interval `[-2 - ‖v‖, 2 + ‖v‖]`. -/
theorem iUnion_spectrum_discreteSchrodingerCLM_orbitPotential_subset {v : ℓ^∞(Ω, ℂ)}
    (hv : ∀ x, star (v x) = v x) (T : Equiv.Perm Ω) :
    ⋃ x, spectrum ℂ (discreteSchrodingerCLM 2 (orbitPotential v T x)) ⊆
      Complex.ofReal '' Set.Icc (-2 - ‖v‖) (2 + ‖v‖) := by
  refine Set.iUnion_subset fun x ↦
    (spectrum_discreteSchrodingerCLM_subset fun n ↦ ?_).trans (Set.image_mono ?_)
  · rw [orbitPotential_apply, hv]
  · have := norm_orbitPotential_le v T x
    exact Set.Icc_subset_Icc (by linarith) (by linarith)

end Orbit

end TauCeti
