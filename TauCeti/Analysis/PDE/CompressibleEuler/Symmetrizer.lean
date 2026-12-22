/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.CompressibleEuler.Solution
public import TauCeti.Analysis.PDE.SymmetricHyperbolic.Symmetrizer
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Calculus.FDeriv.Prod

/-!
# The compressible Euler equations as a symmetric hyperbolic system

For an equation of state with pressure `P(ρ, s)`, the compressible Euler system for the state
`U = (ρ, v, s)` has the normal form `∂ₜU + Σᵢ Mⁱ(U) ∂ᵢU = 0`, where `Mⁱ(U)` has `vⁱ` on the
diagonal, `ρ` in position `(ρ, vⁱ)`, `∂_ρP / ρ` in position `(vⁱ, ρ)` and `∂_sP / ρ` in position
`(vⁱ, s)`. The matrix

    S = [[∂_ρP / ρ, 0, ∂_sP / ρ], [0, ρ Iₙ, 0], [∂_sP / ρ, 0, 1 + (∂_sP)² / (ρ ∂_ρP)]]

is a symmetrizer: it is positive definite because `ρ > 0` and `∂_ρP > 0`, and every `S Mⁱ` is
symmetric. Multiplying by `S` gives a quasilinear symmetric hyperbolic system of size `n + 2`, whose
classical solutions are those of the Euler system.

States `(ρ, v, s)` are identified with vectors of `ℝⁿ⁺²` by the linear equivalence `stateEquiv`,
which lists the density, the components of the velocity, and the entropy.

## Main declarations

* `TauCeti.CompressibleEuler.stateEquiv`: the identification `ℝ × ℝⁿ × ℝ ≃ ℝⁿ⁺²`.
* `TauCeti.CompressibleEuler.EquationOfState.materialCoefficient`: the matrices `Mⁱ(U)`.
* `TauCeti.CompressibleEuler.EquationOfState.symmetrizer`: the matrix `S(U)`.
* `TauCeti.CompressibleEuler.EquationOfState.quasilinearSystem`: the symmetric hyperbolic system.
* `TauCeti.CompressibleEuler.EquationOfState.isClassicalSolution_quasilinearSystem_iff`: its
  classical solutions are the classical solutions of the compressible Euler system.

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

/-! ### States as vectors -/

/-- The index `0` is that of the density, the last index that of the entropy, and the indices in
between are those of the velocity components. -/
private def stateIndexEquiv (n : ℕ) : Fin (n + 2) ≃ Option (Option (Fin n)) :=
  (finSuccEquiv (n + 1)).trans (Equiv.optionCongr finSuccEquivLast)

/-- The components of a state `(ρ, v, s)`: `none` is the density, `some none` the entropy and
`some (some i)` the `i`-th component of the velocity. -/
private def stateComponent (U : ℝ × EuclideanSpace ℝ (Fin n) × ℝ) : Option (Option (Fin n)) → ℝ
  | none => U.1
  | some none => U.2.2
  | some (some i) => U.2.1 i

/-- The identification of a state `(ρ, v, s)` with the vector `(ρ, v₁, …, vₙ, s)` of `ℝⁿ⁺²`. -/
noncomputable def stateEquiv (n : ℕ) :
    (ℝ × EuclideanSpace ℝ (Fin n) × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin (n + 2)) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun U := WithLp.toLp 2 fun j ↦ stateComponent U (stateIndexEquiv n j)
      invFun x := (x ((stateIndexEquiv n).symm none),
        WithLp.toLp 2 fun i ↦ x ((stateIndexEquiv n).symm (some (some i))),
        x ((stateIndexEquiv n).symm (some none)))
      map_add' U V := by
        ext j
        simp only [PiLp.add_apply]
        rcases stateIndexEquiv n j with _ | _ | i <;> simp [stateComponent]
      map_smul' c U := by
        ext j
        simp only [PiLp.smul_apply, RingHom.id_apply]
        rcases stateIndexEquiv n j with _ | _ | i <;> simp [stateComponent]
      left_inv U := by simp [stateComponent]
      right_inv x := by
        ext j
        obtain ⟨j, rfl⟩ := (stateIndexEquiv n).symm.surjective j
        rcases j with _ | _ | i <;> simp [stateComponent] }

/-- The components of the vector of a state. -/
private theorem stateEquiv_ofLp (U : ℝ × EuclideanSpace ℝ (Fin n) × ℝ) :
    (stateEquiv n U).ofLp = stateComponent U ∘ stateIndexEquiv n := (rfl)

/-- The first component of the vector of a state is its density. -/
@[simp]
theorem stateEquiv_apply_zero (U : ℝ × EuclideanSpace ℝ (Fin n) × ℝ) : stateEquiv n U 0 = U.1 := by
  simp [stateEquiv_ofLp, stateIndexEquiv, stateComponent]

/-- The middle components of the vector of a state are those of its velocity. -/
@[simp]
theorem stateEquiv_apply_succ_castSucc (U : ℝ × EuclideanSpace ℝ (Fin n) × ℝ) (i : Fin n) :
    stateEquiv n U i.castSucc.succ = U.2.1 i := by
  simp [stateEquiv_ofLp, stateIndexEquiv, stateComponent]

/-- The last component of the vector of a state is its entropy. -/
@[simp]
theorem stateEquiv_apply_last (U : ℝ × EuclideanSpace ℝ (Fin n) × ℝ) :
    stateEquiv n U (Fin.last (n + 1)) = U.2.2 := by
  simp [stateEquiv_ofLp, stateIndexEquiv, stateComponent]

/-- The density of the state of a vector is its first component. -/
@[simp]
theorem stateEquiv_symm_apply_fst (u : EuclideanSpace ℝ (Fin (n + 2))) :
    ((stateEquiv n).symm u).1 = u 0 := by
  obtain ⟨U, rfl⟩ := (stateEquiv n).surjective u
  simp

/-- The velocity of the state of a vector consists of its middle components. -/
@[simp]
theorem stateEquiv_symm_apply_snd_fst (u : EuclideanSpace ℝ (Fin (n + 2))) (i : Fin n) :
    ((stateEquiv n).symm u).2.1 i = u i.castSucc.succ := by
  obtain ⟨U, rfl⟩ := (stateEquiv n).surjective u
  simp

/-- The entropy of the state of a vector is its last component. -/
@[simp]
theorem stateEquiv_symm_apply_snd_snd (u : EuclideanSpace ℝ (Fin (n + 2))) :
    ((stateEquiv n).symm u).2.2 = u (Fin.last (n + 1)) := by
  obtain ⟨U, rfl⟩ := (stateEquiv n).surjective u
  simp

/-- A combination `a Y + Z` of the vectors of two states is the vector of the combined state. -/
theorem smul_stateEquiv_ofLp_add (a : ℝ) (Y Z : ℝ × EuclideanSpace ℝ (Fin n) × ℝ) :
    a • (stateEquiv n Y).ofLp + (stateEquiv n Z).ofLp = (stateEquiv n (a • Y + Z)).ofLp := by
  simp

/-- A combination `a Y - Z` of the vectors of two states is the vector of the combined state. -/
theorem smul_stateEquiv_ofLp_sub (a : ℝ) (Y Z : ℝ × EuclideanSpace ℝ (Fin n) × ℝ) :
    a • (stateEquiv n Y).ofLp - (stateEquiv n Z).ofLp = (stateEquiv n (a • Y - Z)).ofLp := by
  simp

/-- A sum of vectors of states is the vector of the summed state. -/
private theorem stateEquiv_ofLp_add_sum {ι : Type*} [Fintype ι]
    (Y : ℝ × EuclideanSpace ℝ (Fin n) × ℝ) (Z : ι → ℝ × EuclideanSpace ℝ (Fin n) × ℝ) :
    (stateEquiv n Y).ofLp + ∑ i, (stateEquiv n (Z i)).ofLp =
      (stateEquiv n (Y + ∑ i, Z i)).ofLp := by
  simp

/-- The dot product of the vectors of two states. -/
theorem stateEquiv_dotProduct (U V : ℝ × EuclideanSpace ℝ (Fin n) × ℝ) :
    (stateEquiv n U).ofLp ⬝ᵥ (stateEquiv n V).ofLp =
      U.1 * V.1 + ⟪U.2.1, V.2.1⟫ + U.2.2 * V.2.2 := by
  rw [stateEquiv_ofLp, stateEquiv_ofLp, comp_equiv_dotProduct_comp_equiv]
  simp only [dotProduct, Fintype.sum_option, stateComponent, PiLp.inner_apply, RCLike.inner_apply,
    conj_trivial, mul_comm]
  ring

/-- Two matrices agree when they agree on the vectors of all states. -/
theorem matrix_ext_stateEquiv {A B : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ}
    (h : ∀ Y, A *ᵥ (stateEquiv n Y).ofLp = B *ᵥ (stateEquiv n Y).ofLp) : A = B := by
  refine Matrix.mulVec_injective (funext fun x ↦ ?_)
  simpa using h ((stateEquiv n).symm (WithLp.toLp 2 x))

namespace EquationOfState

variable (e : EquationOfState)

/-! ### The matrices of the normal form and the symmetrizer -/

/-- The coefficient matrix `Mⁱ(U)` of `∂ᵢU` in the normal form `∂ₜU + Σᵢ Mⁱ(U) ∂ᵢU = 0` of the
compressible Euler system: `vⁱ` on the diagonal, `ρ` in position `(ρ, vⁱ)`, `∂_ρP / ρ` in position
`(vⁱ, ρ)`, `∂_sP / ρ` in position `(vⁱ, s)`, and zero elsewhere. -/
noncomputable def materialCoefficient (i : Fin n) (U : ℝ × EuclideanSpace ℝ (Fin n) × ℝ) :
    Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ :=
  Matrix.submatrix (Matrix.of fun
      | none, none => U.2.1 i
      | some none, some none => U.2.1 i
      | some (some j), some (some k) => if j = k then U.2.1 i else 0
      | none, some (some k) => if k = i then U.1 else 0
      | some (some j), none => if j = i then e.densityDerivative (U.1, U.2.2) / U.1 else 0
      | some (some j), some none => if j = i then e.entropyDerivative (U.1, U.2.2) / U.1 else 0
      | none, some none => 0
      | some none, none => 0
      | some none, some (some _) => 0)
    (stateIndexEquiv n) (stateIndexEquiv n)

/-- The symmetrizer
`[[∂_ρP / ρ, 0, ∂_sP / ρ], [0, ρ Iₙ, 0], [∂_sP / ρ, 0, 1 + (∂_sP)² / (ρ ∂_ρP)]]` of the
compressible Euler system. -/
noncomputable def symmetrizer (U : ℝ × EuclideanSpace ℝ (Fin n) × ℝ) :
    Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ :=
  Matrix.submatrix (Matrix.of fun
      | none, none => e.densityDerivative (U.1, U.2.2) / U.1
      | none, some none => e.entropyDerivative (U.1, U.2.2) / U.1
      | some none, none => e.entropyDerivative (U.1, U.2.2) / U.1
      | some none, some none =>
        1 + e.entropyDerivative (U.1, U.2.2) ^ 2 / (U.1 * e.densityDerivative (U.1, U.2.2))
      | some (some j), some (some k) => if j = k then U.1 else 0
      | none, some (some _) => 0
      | some (some _), none => 0
      | some none, some (some _) => 0
      | some (some _), some none => 0)
    (stateIndexEquiv n) (stateIndexEquiv n)

/-- The matrix `Mⁱ(U)` maps the variation `(r, y, σ)` to
`(vⁱ r + ρ yⁱ, vⁱ y + ρ⁻¹ (∂_ρP r + ∂_sP σ) eᵢ, vⁱ σ)`. -/
theorem materialCoefficient_mulVec (i : Fin n) (U Y : ℝ × EuclideanSpace ℝ (Fin n) × ℝ) :
    e.materialCoefficient i U *ᵥ (stateEquiv n Y).ofLp =
      (stateEquiv n (U.2.1 i * Y.1 + U.1 * Y.2.1 i,
        U.2.1 i • Y.2.1 + (e.pressureVariation U Y / U.1) • EuclideanSpace.single i 1,
        U.2.1 i * Y.2.2)).ofLp := by
  rw [materialCoefficient, submatrix_mulVec_equiv, stateEquiv_ofLp, stateEquiv_ofLp,
    Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id]
  congr 1
  funext j
  rcases j with _ | _ | j
  · simp [mulVec, dotProduct, Fintype.sum_option, stateComponent]
  · simp [mulVec, dotProduct, Fintype.sum_option, stateComponent]
  · by_cases hj : j = i
    · simp [mulVec, dotProduct, Fintype.sum_option, stateComponent, pressureVariation_def, hj]
      ring
    · simp [mulVec, dotProduct, Fintype.sum_option, stateComponent, hj]

/-- The symmetrizer maps the variation `(r, y, σ)` to
`(ρ⁻¹ (∂_ρP r + ∂_sP σ), ρ y, ρ⁻¹ ∂_sP r + (1 + (∂_sP)² / (ρ ∂_ρP)) σ)`. -/
theorem symmetrizer_mulVec (U Y : ℝ × EuclideanSpace ℝ (Fin n) × ℝ) :
    e.symmetrizer U *ᵥ (stateEquiv n Y).ofLp =
      (stateEquiv n (e.pressureVariation U Y / U.1, U.1 • Y.2.1,
        e.entropyDerivative (U.1, U.2.2) / U.1 * Y.1 +
          (1 + e.entropyDerivative (U.1, U.2.2) ^ 2 / (U.1 * e.densityDerivative (U.1, U.2.2))) *
            Y.2.2)).ofLp := by
  rw [symmetrizer, submatrix_mulVec_equiv, stateEquiv_ofLp, stateEquiv_ofLp,
    Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id]
  congr 1
  funext j
  rcases j with _ | _ | j
  · simp [mulVec, dotProduct, Fintype.sum_option, stateComponent, pressureVariation_def]
    ring
  · simp [mulVec, dotProduct, Fintype.sum_option, stateComponent]
  · simp [mulVec, dotProduct, Fintype.sum_option, stateComponent]

/-- A linear combination `Σᵢ kᵢ Mⁱ(U)` maps the variation `(r, y, σ)` to
`(⟪v, k⟫ r + ρ ⟪k, y⟫, ⟪v, k⟫ y + ρ⁻¹ (∂_ρP r + ∂_sP σ) k, ⟪v, k⟫ σ)`. -/
theorem sum_smul_materialCoefficient_mulVec (k : EuclideanSpace ℝ (Fin n))
    (U Y : ℝ × EuclideanSpace ℝ (Fin n) × ℝ) :
    (∑ i, k i • e.materialCoefficient i U) *ᵥ (stateEquiv n Y).ofLp =
      (stateEquiv n (⟪k, U.2.1⟫ * Y.1 + U.1 * ⟪k, Y.2.1⟫,
        ⟪k, U.2.1⟫ • Y.2.1 + (e.pressureVariation U Y / U.1) • k, ⟪k, U.2.1⟫ * Y.2.2)).ofLp := by
  have hk (x : EuclideanSpace ℝ (Fin n)) : ⟪k, x⟫ = ∑ i, k i * x i := by
    simp [PiLp.inner_apply, mul_comm]
  have hsum : (⟪k, U.2.1⟫ * Y.1 + U.1 * ⟪k, Y.2.1⟫,
      ⟪k, U.2.1⟫ • Y.2.1 + (e.pressureVariation U Y / U.1) • k, ⟪k, U.2.1⟫ * Y.2.2) =
      ∑ i, k i • (U.2.1 i * Y.1 + U.1 * Y.2.1 i,
        U.2.1 i • Y.2.1 + (e.pressureVariation U Y / U.1) • EuclideanSpace.single i (1 : ℝ),
        U.2.1 i * Y.2.2) := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · simp only [Prod.fst_sum, Prod.smul_fst, smul_eq_mul, hk, Finset.sum_mul, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    · ext j
      simp only [Prod.snd_sum, Prod.fst_sum, Prod.smul_snd, Prod.smul_fst, PiLp.add_apply,
        PiLp.smul_apply, WithLp.ofLp_sum, Finset.sum_apply, smul_eq_mul, hk, mul_add,
        Finset.sum_add_distrib, Finset.sum_mul, PiLp.single_apply]
      simp [mul_assoc, mul_comm]
    · simp only [Prod.snd_sum, Prod.smul_snd, smul_eq_mul, hk, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hsum, map_sum, WithLp.ofLp_sum, Matrix.sum_mulVec]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [smul_mulVec, materialCoefficient_mulVec, map_smul, WithLp.ofLp_smul]

variable {e}

/-- The bilinear form of the symmetrizer at an admissible state is
`(ρ ∂_ρP)⁻¹ δP(Y) δP(Z) + ρ ⟪y, y'⟫ + σ σ'`, where `δP = ∂_ρP r + ∂_sP σ` is the variation of the
pressure. -/
theorem dotProduct_symmetrizer_mulVec {U : ℝ × EuclideanSpace ℝ (Fin n) × ℝ}
    (hU : (U.1, U.2.2) ∈ e.domain) (Y Z : ℝ × EuclideanSpace ℝ (Fin n) × ℝ) :
    (stateEquiv n Y).ofLp ⬝ᵥ e.symmetrizer U *ᵥ (stateEquiv n Z).ofLp =
      e.pressureVariation U Y * e.pressureVariation U Z /
          (U.1 * e.densityDerivative (U.1, U.2.2)) +
        U.1 * ⟪Y.2.1, Z.2.1⟫ + Y.2.2 * Z.2.2 := by
  have hρ : U.1 ≠ 0 := (e.domain_subset hU).1.ne'
  have hP := (e.densityDerivative_pos hU).ne'
  rw [symmetrizer_mulVec, stateEquiv_dotProduct]
  simp only [pressureVariation_def, real_inner_smul_right]
  field_simp
  ring

/-- At an admissible state `U`, a variation `Y = (r, y, σ)` with
`a⁻¹ δP(Y)² + ρ |y|² + σ² = 0` for some `a > 0` is zero, where `δP = ∂_ρP r + ∂_sP σ` is the
variation of the pressure. -/
theorem eq_zero_of_pressureVariation_sq_div_add_eq_zero {U : ℝ × EuclideanSpace ℝ (Fin n) × ℝ}
    (hU : (U.1, U.2.2) ∈ e.domain) {a : ℝ} (ha : 0 < a) {Y : ℝ × EuclideanSpace ℝ (Fin n) × ℝ}
    (h : e.pressureVariation U Y ^ 2 / a + U.1 * ‖Y.2.1‖ ^ 2 + Y.2.2 ^ 2 = 0) : Y = 0 := by
  have hρ : 0 < U.1 := (e.domain_subset hU).1
  have h₁ : 0 ≤ e.pressureVariation U Y ^ 2 / a := by positivity
  have h₂ : 0 ≤ U.1 * ‖Y.2.1‖ ^ 2 := by positivity
  -- The entropy, the velocity and then the density vanish.
  have hσ : Y.2.2 = 0 := by nlinarith [sq_nonneg Y.2.2]
  have hy : Y.2.1 = 0 := by
    have : U.1 * ‖Y.2.1‖ ^ 2 = 0 := by nlinarith [sq_nonneg Y.2.2]
    simpa [hρ.ne'] using this
  have hr : Y.1 = 0 := by
    have : e.pressureVariation U Y ^ 2 / a = 0 := by nlinarith [sq_nonneg Y.2.2]
    simpa [pressureVariation_def, hσ, ha.ne', (e.densityDerivative_pos hU).ne'] using this
  exact Prod.ext hr (Prod.ext hy hσ)

/-- At an admissible state the symmetrizer is positive definite. -/
theorem posDef_symmetrizer {U : ℝ × EuclideanSpace ℝ (Fin n) × ℝ}
    (hU : (U.1, U.2.2) ∈ e.domain) : (e.symmetrizer U).PosDef := by
  have hρ : 0 < U.1 := (e.domain_subset hU).1
  have hP := e.densityDerivative_pos hU
  refine posDef_iff_dotProduct_mulVec.2 ⟨?_, fun x hx ↦ ?_⟩
  · ext j k
    simp only [conjTranspose_apply, star_trivial, symmetrizer, submatrix_apply, of_apply]
    rcases stateIndexEquiv n j with _ | _ | j <;> rcases stateIndexEquiv n k with _ | _ | k <;>
      simp [eq_comm]
  obtain ⟨Y, hY⟩ : ∃ Y, x = (stateEquiv n Y).ofLp :=
    ⟨(stateEquiv n).symm (WithLp.toLp 2 x), by simp⟩
  rw [hY, star_trivial, dotProduct_symmetrizer_mulVec hU, real_inner_self_eq_norm_sq, ← sq, ← sq]
  refine lt_of_le_of_ne (by positivity) fun h₀ ↦ hx ?_
  rw [hY, eq_zero_of_pressureVariation_sq_div_add_eq_zero hU (mul_pos hρ hP) h₀.symm, map_zero,
    WithLp.ofLp_zero]

/-- At an admissible state every product `S(U) Mⁱ(U)` is symmetric. -/
theorem isHermitian_symmetrizer_mul_materialCoefficient (i : Fin n)
    {U : ℝ × EuclideanSpace ℝ (Fin n) × ℝ} (hU : (U.1, U.2.2) ∈ e.domain) :
    (e.symmetrizer U * e.materialCoefficient i U).IsHermitian := by
  have hρ : U.1 ≠ 0 := (e.domain_subset hU).1.ne'
  have hP := (e.densityDerivative_pos hU).ne'
  have hsymm (Y Z : ℝ × EuclideanSpace ℝ (Fin n) × ℝ) :
      (stateEquiv n Y).ofLp ⬝ᵥ
          (e.symmetrizer U * e.materialCoefficient i U) *ᵥ (stateEquiv n Z).ofLp =
        U.2.1 i * (e.pressureVariation U Y * e.pressureVariation U Z /
            (U.1 * e.densityDerivative (U.1, U.2.2)) + U.1 * ⟪Y.2.1, Z.2.1⟫ + Y.2.2 * Z.2.2) +
          (e.pressureVariation U Y * Z.2.1 i + e.pressureVariation U Z * Y.2.1 i) := by
    rw [← mulVec_mulVec, materialCoefficient_mulVec, dotProduct_symmetrizer_mulVec hU]
    simp only [inner_add_right, real_inner_smul_right, EuclideanSpace.inner_single_right,
      conj_trivial, one_mul]
    simp only [pressureVariation_def]
    field_simp
    ring
  ext j k
  have h (j k) : (e.symmetrizer U * e.materialCoefficient i U) j k =
      Pi.single j 1 ⬝ᵥ (e.symmetrizer U * e.materialCoefficient i U) *ᵥ Pi.single k 1 := by simp
  have hj (j : Fin (n + 2)) : (Pi.single j 1 : Fin (n + 2) → ℝ) =
      (stateEquiv n ((stateEquiv n).symm (WithLp.toLp 2 (Pi.single j 1)))).ofLp := by simp
  rw [conjTranspose_apply, star_trivial, h, h, hj j, hj k, hsymm, hsymm, real_inner_comm]
  ring

/-! ### The symmetric hyperbolic system -/

variable (e) in
/-- The vectors of the states `(ρ, v, s)` with `(ρ, s)` admissible. -/
def stateDomain (n : ℕ) : Set (EuclideanSpace ℝ (Fin (n + 2))) :=
  {u | (((stateEquiv n).symm u).1, ((stateEquiv n).symm u).2.2) ∈ e.domain}

/-- A vector is admissible when the density and entropy of its state are. -/
@[simp]
theorem mem_stateDomain {u : EuclideanSpace ℝ (Fin (n + 2))} :
    u ∈ e.stateDomain n ↔
      (((stateEquiv n).symm u).1, ((stateEquiv n).symm u).2.2) ∈ e.domain := Iff.rfl

variable (e) in
/-- The admissible states form an open set. -/
theorem isOpen_stateDomain (n : ℕ) : IsOpen (e.stateDomain n) :=
  e.isOpen_domain.preimage (by fun_prop)

private theorem contDiff_density_entropy :
    ContDiff ℝ ∞ fun u : EuclideanSpace ℝ (Fin (n + 2)) ↦
      (((stateEquiv n).symm u).1, ((stateEquiv n).symm u).2.2) := by
  fun_prop

/-- On the admissible states the density and the two derivatives of the pressure are smooth, and
the density does not vanish. -/
private theorem contDiffOn_density_pressureDerivatives :
    ContDiffOn ℝ ∞ (fun u ↦ ((stateEquiv n).symm u).1) (e.stateDomain n) ∧
      ContDiffOn ℝ ∞ (fun u ↦ e.densityDerivative
        (((stateEquiv n).symm u).1, ((stateEquiv n).symm u).2.2)) (e.stateDomain n) ∧
      ContDiffOn ℝ ∞ (fun u ↦ e.entropyDerivative
        (((stateEquiv n).symm u).1, ((stateEquiv n).symm u).2.2)) (e.stateDomain n) ∧
      ∀ u ∈ e.stateDomain n, ((stateEquiv n).symm u).1 ≠ 0 :=
  ⟨ContDiff.contDiffOn (by fun_prop),
    e.contDiffOn_densityDerivative.comp contDiff_density_entropy.contDiffOn fun _ h ↦ h,
    e.contDiffOn_entropyDerivative.comp contDiff_density_entropy.contDiffOn fun _ h ↦ h,
    fun _ hu ↦ (e.domain_subset hu).1.ne'⟩

/-- The symmetrizer is smooth on the admissible states. -/
private theorem contDiffOn_symmetrizer :
    ContDiffOn ℝ ∞ (fun u ↦ e.symmetrizer ((stateEquiv n).symm u)) (e.stateDomain n) := by
  obtain ⟨hρ, hP, hS, hρ₀⟩ := contDiffOn_density_pressureDerivatives (e := e) (n := n)
  have hP₀ (u) (hu : u ∈ e.stateDomain n) := (e.densityDerivative_pos hu).ne'
  refine contDiffOn_pi.2 fun j ↦ contDiffOn_pi.2 fun k ↦ ?_
  simp only [symmetrizer, submatrix_apply, of_apply]
  rcases stateIndexEquiv n j with _ | _ | j <;> rcases stateIndexEquiv n k with _ | _ | k
  · exact hP.div hρ hρ₀
  · exact hS.div hρ hρ₀
  · exact contDiffOn_const
  · exact hS.div hρ hρ₀
  · exact contDiffOn_const.add ((hS.pow 2).div (hρ.mul hP) fun u hu ↦
      mul_ne_zero (hρ₀ u hu) (hP₀ u hu))
  · exact contDiffOn_const
  · exact contDiffOn_const
  · exact contDiffOn_const
  · by_cases h : j = k
    · simpa [h] using hρ
    · simpa [h] using contDiffOn_const

/-- The matrices of the normal form are smooth on the admissible states. -/
private theorem contDiffOn_materialCoefficient (i : Fin n) :
    ContDiffOn ℝ ∞ (fun u ↦ e.materialCoefficient i ((stateEquiv n).symm u)) (e.stateDomain n) := by
  obtain ⟨hρ, hP, hS, hρ₀⟩ := contDiffOn_density_pressureDerivatives (e := e) (n := n)
  have hv : ContDiffOn ℝ ∞ (fun u ↦ ((stateEquiv n).symm u).2.1 i) (e.stateDomain n) :=
    (contDiff_euclidean.1
      (contDiff_fst.comp (contDiff_snd.comp (stateEquiv n).symm.contDiff)) i).contDiffOn
  have hPρ := hP.div hρ hρ₀
  have hSρ := hS.div hρ hρ₀
  refine contDiffOn_pi.2 fun j ↦ contDiffOn_pi.2 fun k ↦ ?_
  simp only [materialCoefficient, submatrix_apply, of_apply]
  rcases stateIndexEquiv n j with _ | _ | j <;> rcases stateIndexEquiv n k with _ | _ | k
  · exact hv
  · exact contDiffOn_const
  · by_cases h : k = i
    · simpa [h] using hρ
    · simpa [h] using contDiffOn_const
  · exact contDiffOn_const
  · exact hv
  · exact contDiffOn_const
  · by_cases h : j = i
    · simp only [h, ite_true]
      exact hPρ
    · simpa [h] using contDiffOn_const
  · by_cases h : j = i
    · simp only [h, ite_true]
      exact hSρ
    · simpa [h] using contDiffOn_const
  · by_cases h : j = k
    · simpa [h] using hv
    · simpa [h] using contDiffOn_const

variable (e) in
/-- **The compressible Euler equations as a quasilinear symmetric hyperbolic system.** The states
are the vectors `(ρ, v, s)` with `(ρ, s)` admissible, the time coefficient is the symmetrizer `S`,
the spatial coefficients are the products `S Mⁱ`, and the source is zero. -/
noncomputable def quasilinearSystem (n : ℕ) : QuasilinearSystem n (n + 2) :=
  .ofSymmetrizer (e.stateDomain n) (e.isOpen_stateDomain n)
    (fun u ↦ e.symmetrizer ((stateEquiv n).symm u))
    (fun i u ↦ e.materialCoefficient i ((stateEquiv n).symm u)) (fun _ ↦ 0)
    contDiffOn_symmetrizer contDiffOn_materialCoefficient contDiffOn_const
    (fun _ hu ↦ posDef_symmetrizer hu)
    fun i _ hu ↦ isHermitian_symmetrizer_mul_materialCoefficient i hu

/-- The admissible states of the symmetric hyperbolic Euler system. -/
@[simp]
theorem quasilinearSystem_domain : (e.quasilinearSystem n).domain = e.stateDomain n :=
  QuasilinearSystem.ofSymmetrizer_domain ..

/-- The time coefficient of the symmetric hyperbolic Euler system is the symmetrizer. -/
theorem quasilinearSystem_timeCoefficient {U : ℝ × EuclideanSpace ℝ (Fin n) × ℝ}
    (hU : (U.1, U.2.2) ∈ e.domain) :
    (e.quasilinearSystem n).timeCoefficient (stateEquiv n U) = e.symmetrizer U := by
  simp [quasilinearSystem, hU]

/-- The spatial coefficients of the symmetric hyperbolic Euler system are the products
`S(U) Mⁱ(U)`. -/
theorem quasilinearSystem_spaceCoefficient (i : Fin n) {U : ℝ × EuclideanSpace ℝ (Fin n) × ℝ}
    (hU : (U.1, U.2.2) ∈ e.domain) :
    (e.quasilinearSystem n).spaceCoefficient i (stateEquiv n U) =
      e.symmetrizer U * e.materialCoefficient i U := by
  simp [quasilinearSystem, hU]

/-- The symmetric hyperbolic Euler system has no source. -/
@[simp]
theorem quasilinearSystem_source : (e.quasilinearSystem n).source = 0 := by
  ext u
  simp [quasilinearSystem]

/-- The symbol of the symmetric hyperbolic Euler system is `S(U) (ζ₀ + Σᵢ ζᵢ Mⁱ(U))`. -/
theorem quasilinearSystem_symbol {U : ℝ × EuclideanSpace ℝ (Fin n) × ℝ}
    (hU : (U.1, U.2.2) ∈ e.domain) (ζ : (ℝ × EuclideanSpace ℝ (Fin n)) →L[ℝ] ℝ) :
    (e.quasilinearSystem n).symbol (stateEquiv n U) ζ =
      e.symmetrizer U *
        (ζ (1, 0) • 1 + ∑ i, ζ (0, EuclideanSpace.single i 1) • e.materialCoefficient i U) := by
  have hu : stateEquiv n U ∈ e.stateDomain n := by simpa using hU
  simp [quasilinearSystem, QuasilinearSystem.ofSymmetrizer_symbol (hu := hu)]

/-- A linear map on spacetime is determined on spatial vectors by the basis vectors. -/
private theorem map_zero_mk_eq_sum {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A : (ℝ × EuclideanSpace ℝ (Fin n)) →L[ℝ] F) (w : EuclideanSpace ℝ (Fin n)) :
    A (0, w) = ∑ i, w i • A (0, EuclideanSpace.single i 1) := by
  simpa [map_sum] using (congrArg (A.comp (ContinuousLinearMap.inr ℝ ℝ _))
    ((EuclideanSpace.basisFun (Fin n) ℝ).sum_repr w)).symm

/-- The vector `ρ⁻¹ Σᵢ (∂ᵢP) eᵢ`, with `∂ᵢP` the variations of the pressure along the spatial
derivatives of a field, represents `ρ⁻¹` times the spatial derivative of the pressure. -/
private theorem inner_sum_pressureVariation_smul {D : Set (ℝ × EuclideanSpace ℝ (Fin n))}
    {U : ℝ × EuclideanSpace ℝ (Fin n) → ℝ × EuclideanSpace ℝ (Fin n) × ℝ}
    {q : ℝ × EuclideanSpace ℝ (Fin n)} (hq : UniqueDiffWithinAt ℝ D q)
    (hU : DifferentiableWithinAt ℝ U D q) (hmem : ((U q).1, (U q).2.2) ∈ e.domain)
    (w : EuclideanSpace ℝ (Fin n)) :
    ⟪∑ i, (e.pressureVariation (U q)
        (fderivWithin ℝ U D q (0, EuclideanSpace.single i 1)) / (U q).1) •
          EuclideanSpace.single i (1 : ℝ), w⟫ =
      ((U q).1)⁻¹ * fderivWithin ℝ (fun r ↦ e.pressure ((U r).1, (U r).2.2)) D q (0, w) := by
  rw [map_zero_mk_eq_sum, sum_inner, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [fderivWithin_pressure_apply hq hU hmem, real_inner_smul_left,
    EuclideanSpace.inner_single_left, map_one, one_mul, smul_eq_mul]
  ring

/-- The left side of the normal form `∂ₜU + Σᵢ Mⁱ(U) ∂ᵢU`, for the derivative `A` of a field with
value `U`: its components are `Bρ + ρ div v`, `Bv + ρ⁻¹ ∇P` and `Bs`. -/
private theorem normalForm_eq (U : ℝ × EuclideanSpace ℝ (Fin n) × ℝ)
    (A : (ℝ × EuclideanSpace ℝ (Fin n)) →L[ℝ] ℝ × EuclideanSpace ℝ (Fin n) × ℝ) :
    (stateEquiv n (A (1, 0))).ofLp + ∑ i, e.materialCoefficient i U *ᵥ
        (stateEquiv n (A (0, EuclideanSpace.single i 1))).ofLp =
      (stateEquiv n ((A (1, U.2.1)).1 + U.1 * ∑ i, (A (0, EuclideanSpace.single i 1)).2.1 i,
        (A (1, U.2.1)).2.1 + ∑ i, (e.pressureVariation U (A (0, EuclideanSpace.single i 1)) / U.1) •
          EuclideanSpace.single i 1, (A (1, U.2.1)).2.2)).ofLp := by
  have hA : A (1, U.2.1) = A (1, 0) + ∑ i, U.2.1 i • A (0, EuclideanSpace.single i 1) := by
    rw [← map_zero_mk_eq_sum, ← map_add]
    simp
  simp only [materialCoefficient_mulVec]
  rw [stateEquiv_ofLp_add_sum]
  congr 2
  rw [hA]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp only [Prod.fst_add, Prod.fst_sum, Prod.smul_fst, smul_eq_mul, Finset.sum_add_distrib,
      Finset.mul_sum, add_assoc]
  · simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sum, Prod.snd_sum, Prod.smul_fst,
      Prod.smul_snd, Finset.sum_add_distrib, add_assoc]
  · simp only [Prod.snd_add, Prod.snd_sum, Prod.smul_snd, smul_eq_mul]

/-- At a point of a field whose density and entropy are admissible, the normal form
`∂ₜU + Σᵢ Mⁱ(U) ∂ᵢU` vanishes exactly when the Euler equations in material form hold there. -/
private theorem normalForm_eq_zero_iff {D : Set (ℝ × EuclideanSpace ℝ (Fin n))}
    {U : ℝ × EuclideanSpace ℝ (Fin n) → ℝ × EuclideanSpace ℝ (Fin n) × ℝ}
    {q : ℝ × EuclideanSpace ℝ (Fin n)} (hq : UniqueDiffWithinAt ℝ D q)
    (hd : DifferentiableWithinAt ℝ U D q) (hmem : ((U q).1, (U q).2.2) ∈ e.domain) :
    (fderivWithin ℝ (fun q ↦ stateEquiv n (U q)) D q (1, 0)).ofLp +
        ∑ i, e.materialCoefficient i (U q) *ᵥ (fderivWithin ℝ (fun q ↦ stateEquiv n (U q)) D q
          (0, EuclideanSpace.single i 1)).ofLp = (0 : EuclideanSpace ℝ (Fin (n + 2))).ofLp ↔
      (fderivWithin ℝ U D q (1, (U q).2.1)).1 =
          -(U q).1 * ∑ i, (fderivWithin ℝ U D q (0, EuclideanSpace.single i 1)).2.1 i ∧
        (∀ w : EuclideanSpace ℝ (Fin n),
          ⟪(fderivWithin ℝ U D q (1, (U q).2.1)).2.1, w⟫ = -((U q).1)⁻¹ *
            fderivWithin ℝ (fun r ↦ e.pressure ((U r).1, (U r).2.2)) D q (0, w)) ∧
        (fderivWithin ℝ U D q (1, (U q).2.1)).2.2 = 0 := by
  have hT (y : ℝ × EuclideanSpace ℝ (Fin n)) : fderivWithin ℝ (fun q ↦ stateEquiv n (U q)) D q y =
      stateEquiv n (fderivWithin ℝ U D q y) :=
    congr($((stateEquiv n).comp_fderivWithin (f := U) hq) y)
  have hP := inner_sum_pressureVariation_smul hq hd hmem
  simp only [hT, normalForm_eq]
  rw [(WithLp.ofLp_injective 2).eq_iff, ← map_zero (stateEquiv n),
    (stateEquiv n).injective.eq_iff, Prod.ext_iff, Prod.ext_iff]
  simp only [Prod.fst_zero, Prod.snd_zero]
  refine and_congr ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩ (and_congr_left fun _ ↦ ?_)
  rw [← sub_neg_eq_add, sub_eq_zero]
  refine ⟨fun h w ↦ by rw [h, inner_neg_left, hP w, neg_mul],
    fun h ↦ ext_inner_right ℝ fun w ↦ ?_⟩
  rw [h w, inner_neg_left, hP w, neg_mul]

/-- The classical solutions of the symmetric hyperbolic Euler system are the classical solutions
of the compressible Euler equations. -/
theorem isClassicalSolution_quasilinearSystem_iff {D : Set (ℝ × EuclideanSpace ℝ (Fin n))}
    {U : ℝ × EuclideanSpace ℝ (Fin n) → ℝ × EuclideanSpace ℝ (Fin n) × ℝ} :
    (e.quasilinearSystem n).IsClassicalSolution D (fun q ↦ stateEquiv n (U q)) ↔
      e.IsSolution D U := by
  rw [quasilinearSystem, QuasilinearSystem.ofSymmetrizer_isClassicalSolution_iff]
  simp only [ContinuousLinearEquiv.symm_apply_apply, MapsTo, mem_stateDomain]
  have hC : ContDiffOn ℝ 1 (fun q ↦ stateEquiv n (U q)) D ↔ ContDiffOn ℝ 1 U D :=
    (stateEquiv n).comp_contDiffOn_iff
  rw [hC]
  constructor
  · rintro ⟨hD, hU, hmem, heq⟩
    have h (q) (hq : q ∈ D) := (normalForm_eq_zero_iff (hD q hq)
      (hU.differentiableOn one_ne_zero q hq) (hmem hq)).1 (heq q hq)
    exact ⟨hD, hU, hmem, fun q hq ↦ (h q hq).1, fun q hq ↦ (h q hq).2.1, fun q hq ↦ (h q hq).2.2⟩
  · intro h
    exact ⟨h.uniqueDiffOn, h.contDiffOn, h.mem_domain, fun q hq ↦
      (normalForm_eq_zero_iff (h.uniqueDiffOn q hq)
        (h.contDiffOn.differentiableOn one_ne_zero q hq) (h.mem_domain q hq)).2
        ⟨h.mass q hq, h.momentum q hq, h.entropy q hq⟩⟩

end EquationOfState

end TauCeti.CompressibleEuler
