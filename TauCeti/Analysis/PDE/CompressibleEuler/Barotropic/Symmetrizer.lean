/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.CompressibleEuler.Barotropic.Basic
public import TauCeti.Analysis.PDE.CompressibleEuler.Symmetrizer
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.Algebra.Module.Equiv.Pi

/-!
# The barotropic Euler equations as a symmetric hyperbolic system

For a barotropic pressure law `p(ρ)` with sound speed `c`, the Euler system for the state
`U = (ρ, v)` has the normal form `∂ₜU + Σᵢ Mⁱ(U) ∂ᵢU = 0`, where `Mⁱ(U)` has `vⁱ` on the diagonal,
`ρ` in position `(ρ, vⁱ)` and `c² / ρ` in position `(vⁱ, ρ)`. The matrix

    A⁰ = diag (c² / ρ², 1, …, 1)

is a symmetrizer: it is positive definite, and `A⁰ Mⁱ = vⁱ A⁰ + (c² / ρ) (e₀ eᵢᵀ + eᵢ e₀ᵀ)` is
symmetric. This gives a quasilinear symmetric hyperbolic system of size `n + 1`, whose classical
solutions are those of the barotropic Euler system.

States `(ρ, v)` are identified with vectors of `ℝⁿ⁺¹` by the linear equivalence
`barotropicStateEquiv`, which lists the density and then the components of the velocity.

The symmetrizer of the full Euler system for the law `P(ρ, s) = p(ρ)` restricts to `ρ A⁰` on the
variations of density and velocity. The solutions of the full symmetric hyperbolic system with
constant entropy are the solutions of the barotropic one.

## Main declarations

* `TauCeti.CompressibleEuler.barotropicStateEquiv`: the identification `ℝ × ℝⁿ ≃ ℝⁿ⁺¹`.
* `TauCeti.CompressibleEuler.BarotropicEquationOfState.materialCoefficient`: the matrices `Mⁱ(U)`.
* `TauCeti.CompressibleEuler.BarotropicEquationOfState.symmetrizer`: the matrix `A⁰(U)`.
* `TauCeti.CompressibleEuler.BarotropicEquationOfState.quasilinearSystem`: the symmetric
  hyperbolic system.
* `TauCeti.CompressibleEuler.BarotropicEquationOfState.isClassicalSolution_quasilinearSystem_iff`:
  its classical solutions are the classical solutions of the barotropic Euler system.
* `TauCeti.CompressibleEuler.BarotropicEquationOfState.symmetrizer_toEquationOfState_submatrix`:
  the comparison with the symmetrizer of the full system.

## References

* A. Majda, *Compressible Fluid Flow and Systems of Conservation Laws in Several Space
  Variables*, Springer (1984), Chapter 2, §2.1.
* C. M. Dafermos, *Hyperbolic Conservation Laws in Continuum Physics*, Springer (2016),
  Chapter V, §5.1.
-/

public section

open Set Matrix
open scoped ContDiff Matrix.Norms.Elementwise RealInnerProductSpace

namespace TauCeti.CompressibleEuler

variable {n : ℕ}

/-! ### Barotropic states as vectors -/

/-- The identification of a barotropic state `(ρ, v)` with the vector `(ρ, v₁, …, vₙ)` of
`ℝⁿ⁺¹`. -/
noncomputable def barotropicStateEquiv (n : ℕ) :
    (ℝ × EuclideanSpace ℝ (Fin n)) ≃L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
  (((ContinuousLinearEquiv.refl ℝ ℝ).prodCongr (EuclideanSpace.equiv (Fin n) ℝ)).trans
    (Fin.consEquivL ℝ fun _ ↦ ℝ)).trans (EuclideanSpace.equiv (Fin (n + 1)) ℝ).symm

/-- The components of the vector of a barotropic state are its density and those of its
velocity. -/
theorem barotropicStateEquiv_ofLp (U : ℝ × EuclideanSpace ℝ (Fin n)) :
    (barotropicStateEquiv n U).ofLp = Fin.cons U.1 U.2.ofLp := (rfl)

/-- The first component of the vector of a barotropic state is its density. -/
@[simp]
theorem barotropicStateEquiv_apply_zero (U : ℝ × EuclideanSpace ℝ (Fin n)) :
    barotropicStateEquiv n U 0 = U.1 := by
  simp [barotropicStateEquiv_ofLp]

/-- The later components of the vector of a barotropic state are those of its velocity. -/
@[simp]
theorem barotropicStateEquiv_apply_succ (U : ℝ × EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    barotropicStateEquiv n U i.succ = U.2 i := by
  simp [barotropicStateEquiv_ofLp]

/-- The density of the barotropic state of a vector is its first component. -/
@[simp]
theorem barotropicStateEquiv_symm_apply_fst (u : EuclideanSpace ℝ (Fin (n + 1))) :
    ((barotropicStateEquiv n).symm u).1 = u 0 := by
  obtain ⟨U, rfl⟩ := (barotropicStateEquiv n).surjective u
  simp

/-- The velocity of the barotropic state of a vector consists of its later components. -/
@[simp]
theorem barotropicStateEquiv_symm_apply_snd (u : EuclideanSpace ℝ (Fin (n + 1))) (i : Fin n) :
    ((barotropicStateEquiv n).symm u).2 i = u i.succ := by
  obtain ⟨U, rfl⟩ := (barotropicStateEquiv n).surjective u
  simp

/-- The dot product of the vectors of two barotropic states. -/
theorem barotropicStateEquiv_dotProduct (U V : ℝ × EuclideanSpace ℝ (Fin n)) :
    (barotropicStateEquiv n U).ofLp ⬝ᵥ (barotropicStateEquiv n V).ofLp =
      U.1 * V.1 + ⟪U.2, V.2⟫ := by
  simp [dotProduct, Fin.sum_univ_succ, PiLp.inner_apply, mul_comm]

/-- Two matrices agree when they agree on the vectors of all barotropic states. -/
theorem matrix_ext_barotropicStateEquiv {A B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (h : ∀ Y, A *ᵥ (barotropicStateEquiv n Y).ofLp = B *ᵥ (barotropicStateEquiv n Y).ofLp) :
    A = B := by
  refine Matrix.mulVec_injective (funext fun x ↦ ?_)
  simpa using h ((barotropicStateEquiv n).symm (WithLp.toLp 2 x))

namespace BarotropicEquationOfState

variable (e : BarotropicEquationOfState)

/-! ### The matrices of the normal form and the symmetrizer -/

/-- The coefficient matrix `Mⁱ(U)` of `∂ᵢU` in the normal form `∂ₜU + Σᵢ Mⁱ(U) ∂ᵢU = 0` of the
barotropic Euler system: `vⁱ` on the diagonal, `ρ` in position `(ρ, vⁱ)`, `c² / ρ` in position
`(vⁱ, ρ)`, and zero elsewhere. -/
noncomputable def materialCoefficient (i : Fin n) (U : ℝ × EuclideanSpace ℝ (Fin n)) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  U.2 i • 1 + U.1 • single 0 i.succ 1 + (e.soundSpeed U.1 ^ 2 / U.1) • single i.succ 0 1

/-- The coefficient matrix `Mⁱ(U)` as a sum of matrix units. -/
theorem materialCoefficient_def (i : Fin n) (U : ℝ × EuclideanSpace ℝ (Fin n)) :
    e.materialCoefficient i U = U.2 i • 1 + U.1 • single 0 i.succ 1 +
      (e.soundSpeed U.1 ^ 2 / U.1) • single i.succ 0 1 := (rfl)

/-- The symmetrizer `diag (c² / ρ², 1, …, 1)` of the barotropic Euler system. -/
noncomputable def symmetrizer (U : ℝ × EuclideanSpace ℝ (Fin n)) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  diagonal (Fin.cons (e.soundSpeed U.1 ^ 2 / U.1 ^ 2) 1)

/-- The symmetrizer is the diagonal matrix with entries `c² / ρ², 1, …, 1`. -/
theorem symmetrizer_def (U : ℝ × EuclideanSpace ℝ (Fin n)) :
    e.symmetrizer U = diagonal (Fin.cons (e.soundSpeed U.1 ^ 2 / U.1 ^ 2) 1) := (rfl)

/-- The determinant of the symmetrizer is `c² / ρ²`. -/
@[simp]
theorem det_symmetrizer (U : ℝ × EuclideanSpace ℝ (Fin n)) :
    (e.symmetrizer U).det = e.soundSpeed U.1 ^ 2 / U.1 ^ 2 := by
  simp [symmetrizer, Fin.prod_univ_succ]

/-- The matrix `Mⁱ(U)` maps the variation `(r, y)` to `(vⁱ r + ρ yⁱ, vⁱ y + (c² r / ρ) eᵢ)`. -/
theorem materialCoefficient_mulVec (i : Fin n) (U Y : ℝ × EuclideanSpace ℝ (Fin n)) :
    e.materialCoefficient i U *ᵥ (barotropicStateEquiv n Y).ofLp =
      (barotropicStateEquiv n (U.2 i * Y.1 + U.1 * Y.2 i,
        U.2 i • Y.2 + (e.soundSpeed U.1 ^ 2 * Y.1 / U.1) • EuclideanSpace.single i 1)).ofLp := by
  funext j
  cases j using Fin.cases with
  | zero =>
    simp [materialCoefficient, add_mulVec, smul_mulVec, single_mulVec,
      (Fin.succ_ne_zero i).symm]
  | succ j =>
    simp [materialCoefficient, add_mulVec, smul_mulVec, single_mulVec, Function.update_apply,
      div_mul_eq_mul_div]

/-- The symmetrizer maps the variation `(r, y)` to `(c² r / ρ², y)`. -/
theorem symmetrizer_mulVec (U Y : ℝ × EuclideanSpace ℝ (Fin n)) :
    e.symmetrizer U *ᵥ (barotropicStateEquiv n Y).ofLp =
      (barotropicStateEquiv n (e.soundSpeed U.1 ^ 2 / U.1 ^ 2 * Y.1, Y.2)).ofLp := by
  funext j
  cases j using Fin.cases <;> simp [symmetrizer, mulVec_diagonal]

/-- The bilinear form of the symmetrizer is `(c² / ρ²) r r' + ⟪y, y'⟫`. -/
theorem dotProduct_symmetrizer_mulVec (U Y Z : ℝ × EuclideanSpace ℝ (Fin n)) :
    (barotropicStateEquiv n Y).ofLp ⬝ᵥ e.symmetrizer U *ᵥ (barotropicStateEquiv n Z).ofLp =
      e.soundSpeed U.1 ^ 2 / U.1 ^ 2 * (Y.1 * Z.1) + ⟪Y.2, Z.2⟫ := by
  rw [symmetrizer_mulVec, barotropicStateEquiv_dotProduct]
  ring

/-- A linear combination `Σᵢ kᵢ Mⁱ(U)` maps the variation `(r, y)` to
`(⟪k, v⟫ r + ρ ⟪k, y⟫, ⟪k, v⟫ y + (c² r / ρ) k)`. -/
theorem sum_smul_materialCoefficient_mulVec (k : EuclideanSpace ℝ (Fin n))
    (U Y : ℝ × EuclideanSpace ℝ (Fin n)) :
    (∑ i, k i • e.materialCoefficient i U) *ᵥ (barotropicStateEquiv n Y).ofLp =
      (barotropicStateEquiv n (⟪k, U.2⟫ * Y.1 + U.1 * ⟪k, Y.2⟫,
        ⟪k, U.2⟫ • Y.2 + (e.soundSpeed U.1 ^ 2 * Y.1 / U.1) • k)).ofLp := by
  have hk (x : EuclideanSpace ℝ (Fin n)) : ⟪k, x⟫ = ∑ i, k i * x i := by
    simp [PiLp.inner_apply, mul_comm]
  simp only [Matrix.sum_mulVec, smul_mulVec, materialCoefficient_mulVec]
  funext j
  cases j using Fin.cases with
  | zero =>
    simp [hk, mul_add, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum, mul_assoc,
      mul_left_comm]
  | succ j =>
    simp [hk, mul_add, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc, mul_comm]

/-- The product of the symmetrizer with the matrix `Mⁱ(U)` is
`vⁱ A⁰ + (c² / ρ) (e₀ eᵢᵀ + eᵢ e₀ᵀ)`. -/
theorem symmetrizer_mul_materialCoefficient (i : Fin n) (U : ℝ × EuclideanSpace ℝ (Fin n)) :
    e.symmetrizer U * e.materialCoefficient i U = U.2 i • e.symmetrizer U +
      (e.soundSpeed U.1 ^ 2 / U.1) • (single 0 i.succ 1 + single i.succ 0 1) := by
  refine matrix_ext_barotropicStateEquiv fun Y ↦ ?_
  rw [← mulVec_mulVec, materialCoefficient_mulVec, symmetrizer_mulVec]
  have h : e.soundSpeed U.1 ^ 2 / U.1 ^ 2 * U.1 = e.soundSpeed U.1 ^ 2 / U.1 := by
    rcases eq_or_ne U.1 0 with hρ | hρ
    · simp [hρ]
    · field_simp
  funext j
  cases j using Fin.cases with
  | zero =>
    simp [add_mulVec, smul_mulVec, symmetrizer_mulVec, single_mulVec, (Fin.succ_ne_zero i).symm,
      ← h]
    ring
  | succ j =>
    simp [add_mulVec, smul_mulVec, symmetrizer_mulVec, single_mulVec, Function.update_apply,
      div_mul_eq_mul_div]

/-- Every product `A⁰(U) Mⁱ(U)` is symmetric, also at inadmissible states. -/
theorem isHermitian_symmetrizer_mul_materialCoefficient (i : Fin n)
    (U : ℝ × EuclideanSpace ℝ (Fin n)) :
    (e.symmetrizer U * e.materialCoefficient i U).IsHermitian := by
  rw [symmetrizer_mul_materialCoefficient]
  have h : (single 0 i.succ 1 + single i.succ 0 1 :
      Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ).IsHermitian := by
    simp [IsHermitian, add_comm]
  exact ((isHermitian_diagonal _).smul (IsSelfAdjoint.all _)).add (h.smul (IsSelfAdjoint.all _))

variable {e}

/-- At an admissible state the symmetrizer is positive definite. -/
theorem posDef_symmetrizer {U : ℝ × EuclideanSpace ℝ (Fin n)} (hU : U.1 ∈ e.domain) :
    (e.symmetrizer U).PosDef := by
  have hρ : 0 < U.1 := e.domain_subset hU
  have hc := e.soundSpeed_pos hU
  refine posDef_diagonal_iff.2 (Fin.cases ?_ fun _ ↦ ?_)
  · simpa using by positivity
  · simp

/-! ### Comparison with the full system -/

/-- The vector of the full state `(ρ, v, 0)` is that of `(ρ, v)` followed by `0`. -/
private theorem stateEquiv_mk_zero_ofLp (Y : ℝ × EuclideanSpace ℝ (Fin n)) :
    (stateEquiv n (Y.1, Y.2, 0)).ofLp =
      Fin.snoc (α := fun _ ↦ ℝ) (barotropicStateEquiv n Y).ofLp 0 := by
  funext j
  cases j using Fin.lastCases with
  | last => simp
  | cast j =>
    cases j using Fin.cases with
    | zero => simp
    | succ j =>
      rw [Fin.snoc_castSucc, ← Fin.succ_castSucc]
      simp

/-- The symmetrizer of the full Euler system for the law `P(ρ, s) = p(ρ)`, restricted to the
variations of density and velocity, is `ρ` times the symmetrizer of the barotropic system. -/
theorem symmetrizer_toEquationOfState_submatrix (U : ℝ × EuclideanSpace ℝ (Fin n))
    (hU : U.1 ∈ e.domain) (s : ℝ) :
    (e.toEquationOfState.symmetrizer (U.1, U.2, s)).submatrix Fin.castSucc Fin.castSucc =
      U.1 • e.symmetrizer U := by
  have hρ : U.1 ≠ 0 := (e.domain_subset hU).ne'
  refine matrix_ext_barotropicStateEquiv fun Y ↦ funext fun j ↦ ?_
  -- Compare the images of the variation `Y` and of the variation `(Y, 0)` of the full system.
  have h := congrFun (e.toEquationOfState.symmetrizer_mulVec (U.1, U.2, s) (Y.1, Y.2, 0))
    j.castSucc
  rw [stateEquiv_mk_zero_ofLp, mulVec, dotProduct, Fin.sum_univ_castSucc] at h
  simp only [Fin.snoc_castSucc, Fin.snoc_last, mul_zero, add_zero] at h
  refine h.trans ?_
  rw [smul_mulVec, symmetrizer_mulVec]
  cases j using Fin.cases with
  | zero =>
    simp [EquationOfState.pressureVariation_def, ← e.soundSpeed_sq hU]
    field_simp
  | succ j => simp

/-! ### The symmetric hyperbolic system -/

variable (e) in
/-- The vectors of the barotropic states with admissible density. -/
def stateDomain (n : ℕ) : Set (EuclideanSpace ℝ (Fin (n + 1))) :=
  {u | u 0 ∈ e.domain}

/-- A vector is admissible when its first component is an admissible density. -/
@[simp]
theorem mem_stateDomain {u : EuclideanSpace ℝ (Fin (n + 1))} :
    u ∈ e.stateDomain n ↔ u 0 ∈ e.domain := Iff.rfl

variable (e) in
/-- The admissible barotropic states form an open set. -/
theorem isOpen_stateDomain (n : ℕ) : IsOpen (e.stateDomain n) :=
  e.isOpen_domain.preimage (by fun_prop)

/-- On the admissible states the density and the sound speed are smooth, and the density does not
vanish. -/
private theorem contDiffOn_density_soundSpeed :
    ContDiffOn ℝ ∞ (fun u ↦ ((barotropicStateEquiv n).symm u).1) (e.stateDomain n) ∧
      ContDiffOn ℝ ∞ (fun u ↦ e.soundSpeed ((barotropicStateEquiv n).symm u).1)
        (e.stateDomain n) ∧
      ∀ u ∈ e.stateDomain n, ((barotropicStateEquiv n).symm u).1 ≠ 0 := by
  have hρ : ContDiff ℝ ∞ fun u : EuclideanSpace ℝ (Fin (n + 1)) ↦
      ((barotropicStateEquiv n).symm u).1 := by fun_prop
  exact ⟨hρ.contDiffOn, e.contDiffOn_soundSpeed.comp hρ.contDiffOn fun u hu ↦ by simpa using hu,
    fun u hu ↦ by simpa using (e.domain_subset hu).ne'⟩

/-- The symmetrizer is smooth on the admissible states. -/
private theorem contDiffOn_symmetrizer :
    ContDiffOn ℝ ∞ (fun u ↦ e.symmetrizer ((barotropicStateEquiv n).symm u))
      (e.stateDomain n) := by
  obtain ⟨hρ, hc, hρ₀⟩ := contDiffOn_density_soundSpeed (e := e) (n := n)
  refine contDiffOn_pi.2 fun j ↦ contDiffOn_pi.2 fun k ↦ ?_
  simp only [symmetrizer, diagonal_apply]
  split_ifs
  · cases j using Fin.cases with
    | zero => exact (hc.pow 2).div (hρ.pow 2) fun u hu ↦ pow_ne_zero 2 (hρ₀ u hu)
    | succ j => exact contDiffOn_const
  · exact contDiffOn_const

/-- The matrices of the normal form are smooth on the admissible states. -/
private theorem contDiffOn_materialCoefficient (i : Fin n) :
    ContDiffOn ℝ ∞ (fun u ↦ e.materialCoefficient i ((barotropicStateEquiv n).symm u))
      (e.stateDomain n) := by
  obtain ⟨hρ, hc, hρ₀⟩ := contDiffOn_density_soundSpeed (e := e) (n := n)
  have hv : ContDiffOn ℝ ∞ (fun u ↦ ((barotropicStateEquiv n).symm u).2 i) (e.stateDomain n) :=
    (contDiff_euclidean.1
      (contDiff_snd.comp (barotropicStateEquiv n).symm.contDiff) i).contDiffOn
  exact ((hv.smul contDiffOn_const).add (hρ.smul contDiffOn_const)).add
    (((hc.pow 2).div hρ hρ₀).smul contDiffOn_const)

variable (e) in
/-- **The barotropic Euler equations as a quasilinear symmetric hyperbolic system.** The states are
the vectors `(ρ, v)` with `ρ` admissible, the time coefficient is `A⁰ = diag (c² / ρ², 1, …, 1)`,
the spatial coefficients are `A⁰ Mⁱ = vⁱ A⁰ + (c² / ρ) (e₀ eᵢᵀ + eᵢ e₀ᵀ)`, and the source is
zero. -/
noncomputable def quasilinearSystem (n : ℕ) : QuasilinearSystem n (n + 1) :=
  .ofSymmetrizer (e.stateDomain n) (e.isOpen_stateDomain n)
    (fun u ↦ e.symmetrizer ((barotropicStateEquiv n).symm u))
    (fun i u ↦ e.materialCoefficient i ((barotropicStateEquiv n).symm u)) (fun _ ↦ 0)
    contDiffOn_symmetrizer contDiffOn_materialCoefficient contDiffOn_const
    (fun _ hu ↦ posDef_symmetrizer (by simpa using hu))
    fun i _ _ ↦ e.isHermitian_symmetrizer_mul_materialCoefficient i _

/-- The admissible states of the symmetric hyperbolic barotropic system. -/
@[simp]
theorem quasilinearSystem_domain : (e.quasilinearSystem n).domain = e.stateDomain n :=
  QuasilinearSystem.ofSymmetrizer_domain ..

/-- The time coefficient of the symmetric hyperbolic barotropic system is
`diag (c² / ρ², 1, …, 1)`. -/
theorem quasilinearSystem_timeCoefficient {U : ℝ × EuclideanSpace ℝ (Fin n)}
    (hU : U.1 ∈ e.domain) :
    (e.quasilinearSystem n).timeCoefficient (barotropicStateEquiv n U) = e.symmetrizer U := by
  simp [quasilinearSystem, hU]

/-- The spatial coefficients of the symmetric hyperbolic barotropic system are
`vⁱ A⁰ + (c² / ρ) (e₀ eᵢᵀ + eᵢ e₀ᵀ)`. -/
theorem quasilinearSystem_spaceCoefficient (i : Fin n) {U : ℝ × EuclideanSpace ℝ (Fin n)}
    (hU : U.1 ∈ e.domain) :
    (e.quasilinearSystem n).spaceCoefficient i (barotropicStateEquiv n U) =
      U.2 i • e.symmetrizer U +
        (e.soundSpeed U.1 ^ 2 / U.1) • (single 0 i.succ 1 + single i.succ 0 1) := by
  simp [quasilinearSystem, hU, symmetrizer_mul_materialCoefficient]

/-- The symmetric hyperbolic barotropic system has no source. -/
@[simp]
theorem quasilinearSystem_source : (e.quasilinearSystem n).source = 0 := by
  ext u
  simp [quasilinearSystem]

/-- The symbol of the symmetric hyperbolic barotropic system is `A⁰(U) (ζ₀ + Σᵢ ζᵢ Mⁱ(U))`. -/
theorem quasilinearSystem_symbol {U : ℝ × EuclideanSpace ℝ (Fin n)} (hU : U.1 ∈ e.domain)
    (ζ : (ℝ × EuclideanSpace ℝ (Fin n)) →L[ℝ] ℝ) :
    (e.quasilinearSystem n).symbol (barotropicStateEquiv n U) ζ =
      e.symmetrizer U *
        (ζ (1, 0) • 1 + ∑ i, ζ (0, EuclideanSpace.single i 1) • e.materialCoefficient i U) := by
  have hu : barotropicStateEquiv n U ∈ e.stateDomain n := by simpa using hU
  simp [quasilinearSystem, QuasilinearSystem.ofSymmetrizer_symbol (hu := hu)]

/-- At an admissible state `U`, the normal form of the barotropic system for a time derivative `a`
and spatial derivatives `bᵢ` vanishes exactly when that of the full system for the law
`P(ρ, s) = p(ρ)` does, for the same derivatives and zero derivatives of the entropy. -/
private theorem normalForm_eq_zero_iff {U : ℝ × EuclideanSpace ℝ (Fin n)} (hU : U.1 ∈ e.domain)
    (s : ℝ) (a : ℝ × EuclideanSpace ℝ (Fin n)) (b : Fin n → ℝ × EuclideanSpace ℝ (Fin n)) :
    (barotropicStateEquiv n a).ofLp +
        ∑ i, e.materialCoefficient i U *ᵥ (barotropicStateEquiv n (b i)).ofLp = 0 ↔
      (stateEquiv n (a.1, a.2, 0)).ofLp + ∑ i, e.toEquationOfState.materialCoefficient i
        (U.1, U.2, s) *ᵥ (stateEquiv n ((b i).1, (b i).2, 0)).ofLp = 0 := by
  simp only [materialCoefficient_mulVec, EquationOfState.materialCoefficient_mulVec,
    ← WithLp.ofLp_sum, ← WithLp.ofLp_add, ← map_sum, ← map_add, WithLp.ofLp_eq_zero,
    EmbeddingLike.map_eq_zero_iff]
  simp [Prod.ext_iff, Prod.fst_sum, Prod.snd_sum, EquationOfState.pressureVariation_def,
    e.soundSpeed_sq hU]

/-- The classical solutions of the full symmetric hyperbolic system are the fields solving its
normal form. -/
private theorem isClassicalSolution_toEquationOfState_iff
    {D : Set (ℝ × EuclideanSpace ℝ (Fin n))}
    {V : ℝ × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 2))} :
    (e.toEquationOfState.quasilinearSystem n).IsClassicalSolution D V ↔
      UniqueDiffOn ℝ D ∧ ContDiffOn ℝ 1 V D ∧ MapsTo V D (e.toEquationOfState.stateDomain n) ∧
        ∀ z ∈ D, (fderivWithin ℝ V D z (1, 0)).ofLp + ∑ i,
          e.toEquationOfState.materialCoefficient i ((stateEquiv n).symm (V z)) *ᵥ
            (fderivWithin ℝ V D z (0, EuclideanSpace.single i 1)).ofLp = 0 := by
  rw [← EquationOfState.quasilinearSystem_domain]
  refine QuasilinearSystem.isClassicalSolution_iff_of_factor _
    (M := fun i u ↦ e.toEquationOfState.materialCoefficient i ((stateEquiv n).symm u))
    (f := fun _ ↦ 0) (fun i u hu ↦ ?_) fun u _ ↦ by simp
  obtain ⟨W, rfl⟩ := (stateEquiv n).surjective u
  have hW : (W.1, W.2.2) ∈ e.toEquationOfState.domain := by simpa using hu
  rw [EquationOfState.quasilinearSystem_spaceCoefficient i hW,
    EquationOfState.quasilinearSystem_timeCoefficient hW, ContinuousLinearEquiv.symm_apply_apply]

/-- The classical solutions of the symmetric hyperbolic barotropic system are the classical
solutions of the barotropic Euler equations. -/
theorem isClassicalSolution_quasilinearSystem_iff {D : Set (ℝ × EuclideanSpace ℝ (Fin n))}
    {U : ℝ × EuclideanSpace ℝ (Fin n) → ℝ × EuclideanSpace ℝ (Fin n)} :
    (e.quasilinearSystem n).IsClassicalSolution D (fun q ↦ barotropicStateEquiv n (U q)) ↔
      e.IsSolution D U := by
  -- Both sides are compared with the full system for the field `(ρ, v, 0)`.
  rw [← isSolution_toEquationOfState_iff 0,
    ← EquationOfState.isClassicalSolution_quasilinearSystem_iff,
    isClassicalSolution_toEquationOfState_iff, quasilinearSystem,
    QuasilinearSystem.ofSymmetrizer_isClassicalSolution_iff]
  have hC : ContDiffOn ℝ 1 (fun q ↦ barotropicStateEquiv n (U q)) D ↔ ContDiffOn ℝ 1 U D :=
    (barotropicStateEquiv n).comp_contDiffOn_iff
  have hC' : ContDiffOn ℝ 1 (fun q ↦ stateEquiv n ((U q).1, (U q).2, 0)) D ↔
      ContDiffOn ℝ 1 U D :=
    (stateEquiv n).comp_contDiffOn_iff.trans ⟨fun h ↦ h.fst.prodMk h.snd.fst,
      fun h ↦ h.fst.prodMk (h.snd.prodMk contDiffOn_const)⟩
  have hM : MapsTo (fun q ↦ barotropicStateEquiv n (U q)) D (e.stateDomain n) ↔
      MapsTo (fun q ↦ stateEquiv n ((U q).1, (U q).2, 0)) D
        (e.toEquationOfState.stateDomain n) := by
    simp [MapsTo]
  rw [hC, hC', hM]
  refine and_congr_right fun hD ↦ and_congr_right fun hU ↦ and_congr_right fun hmem ↦
    forall₂_congr fun q hq ↦ ?_
  -- At each point of `D` the two normal forms vanish together.
  have h (y) : fderivWithin ℝ (fun q ↦ barotropicStateEquiv n (U q)) D q y =
      barotropicStateEquiv n (fderivWithin ℝ U D q y) :=
    congr($((barotropicStateEquiv n).comp_fderivWithin (f := U) (hD q hq)) y)
  have h' (y) : fderivWithin ℝ (fun q ↦ stateEquiv n ((U q).1, (U q).2, 0)) D q y =
      stateEquiv n ((fderivWithin ℝ U D q y).1, (fderivWithin ℝ U D q y).2, 0) := by
    rw [← fderivWithin_constEntropy_apply (hD q hq) (hU.differentiableOn one_ne_zero q hq)]
    exact congr($((stateEquiv n).comp_fderivWithin (f := fun q ↦ ((U q).1, (U q).2, (0 : ℝ)))
      (hD q hq)) y)
  simp only [ContinuousLinearEquiv.symm_apply_apply, WithLp.ofLp_zero, h, h']
  exact normalForm_eq_zero_iff (by simpa using hmem hq) 0 _ _

end BarotropicEquationOfState

end TauCeti.CompressibleEuler
