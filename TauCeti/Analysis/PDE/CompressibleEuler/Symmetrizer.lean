/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.CompressibleEuler.Solution
public import TauCeti.Analysis.PDE.SymmetricHyperbolic.Quasilinear
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Symmetric hyperbolic formulation of the full compressible Euler equations

For a full equation of state `(𝒪, P)` with `α = ∂_ρ P > 0`, `β = ∂_s P` and sound speed
`c = √α`, pack a fluid state `(ρ, v, s) ∈ ℝ × ℝⁿ × ℝ` into `ℝⁿ⁺²` via
`TauCeti.CompressibleEuler.stateEquiv` with density at index `0`, velocity at indices
`1, …, n`, and entropy at `n + 1`. In material form the full Euler equations read
`∂ₜ U + ∑ᵢ Mⁱ(U) ∂ᵢ U = 0`, where `Mⁱ(U)` has `vⁱ` on the diagonal, `ρ` at `(ρ, vⁱ)`,
`α / ρ` at `(vⁱ, ρ)`, and `β / ρ` at `(vⁱ, s)`. Multiplying on the left by the symmetric
positive definite symmetrizer

    S = [[α / ρ, 0, β / ρ], [0, ρ Iₙ, 0], [β / ρ, 0, 1 + β² / (ρ α)]]

yields `A⁰ = S`, `Aⁱ = S Mⁱ = vⁱ S + w eᵢᵀ + eᵢ wᵀ` (with `w = α e₀ + β e_{n+1}` the pressure
differential vector in state space), and `F = 0`. This defines the quasilinear symmetric
hyperbolic system `TauCeti.CompressibleEuler.EquationOfState.quasilinearSystem`.

Because `S` is positive definite on the admissible state region, a `C¹` fluid field is a classical
solution of the full Euler system (`EquationOfState.IsSolution`) exactly when its packed form is a
classical solution of `quasilinearSystem`
(`TauCeti.CompressibleEuler.EquationOfState.isSolution_iff_isClassicalSolution`). The entries of the
coefficient matrices are recorded explicitly, and for an entropy-independent law the symmetrizer is
the diagonal matrix `diag(c² / ρ, ρ, …, ρ, 1)`. The principal symbol of the system, its
characteristic variety and the cones dominating it are analysed in
`TauCeti.Analysis.PDE.CompressibleEuler.Symbol`.

## References

* A. Majda, *Compressible Fluid Flow and Systems of Conservation Laws in Several Space Variables*,
  Springer (1984), Chapter 2, §2.1.
* C. M. Dafermos, *Hyperbolic Conservation Laws in Continuum Physics*, 4th ed. (2016), Chapter V,
  §5.1.
* D. Christodoulou and S. Miao, *Compressible Flow and Euler's Equations*, Surveys of Modern
  Mathematics 9 (2014), equations (2.1)–(2.3).
-/

public section

open Set Matrix ContinuousLinearMap
open scoped ContDiff Matrix.Norms.Elementwise RealInnerProductSpace

namespace TauCeti.CompressibleEuler

/-! ### Packing full fluid states into `ℝ^{n + 2}` -/

/-- The linear equivalence packing a fluid state `(ρ, v, s)` into `ℝ^{n + 2}`, placing density at
index `0`, velocity component `v i` at `i.castSucc.succ`, and entropy at `Fin.last (n + 1)`. -/
private def stateLinearEquiv (n : ℕ) :
    (ℝ × EuclideanSpace ℝ (Fin n) × ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (n + 2)) where
  toFun u := WithLp.toLp 2 (Fin.cons u.1 (Fin.snoc u.2.1.ofLp u.2.2))
  invFun x := (x 0, WithLp.toLp 2 (fun i : Fin n ↦ x i.castSucc.succ), x (Fin.last (n + 1)))
  map_add' u v := by
    ext k
    refine Fin.cases ?_ (fun j ↦ Fin.lastCases ?_ (fun i ↦ ?_) j) k <;> simp
  map_smul' r u := by
    ext k
    refine Fin.cases ?_ (fun j ↦ Fin.lastCases ?_ (fun i ↦ ?_) j) k <;> simp
  left_inv u := by
    refine Prod.ext (by simp) (Prod.ext ?_ ?_)
    · ext i
      simp
    · simp [← Fin.succ_last]
  right_inv x := by
    ext k
    refine Fin.cases ?_ (fun j ↦ Fin.lastCases ?_ (fun i ↦ ?_) j) k <;> simp [Fin.succ_last]

/-- Continuous linear equivalence packing a fluid state `(ρ, v, s)` into `ℝ^{n + 2}`, placing
density at index `0`, velocity component `v i` at `i.castSucc.succ`, and entropy at
`Fin.last (n + 1)`. -/
noncomputable def stateEquiv (n : ℕ) :
    (ℝ × EuclideanSpace ℝ (Fin n) × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin (n + 2)) :=
  (stateLinearEquiv n).toContinuousLinearEquiv

/-- The zeroth coordinate of a packed fluid state is its density. -/
@[simp]
theorem stateEquiv_apply_zero {n : ℕ} (u : ℝ × EuclideanSpace ℝ (Fin n) × ℝ) :
    stateEquiv n u 0 = u.1 := by
  simp [stateEquiv, stateLinearEquiv]

/-- The `i.castSucc.succ` coordinate of a packed fluid state is the `i`-th velocity component. -/
@[simp]
theorem stateEquiv_apply_castSucc_succ {n : ℕ} (u : ℝ × EuclideanSpace ℝ (Fin n) × ℝ) (i : Fin n) :
    stateEquiv n u i.castSucc.succ = u.2.1 i := by
  simp [stateEquiv, stateLinearEquiv]

/-- The last coordinate of a packed fluid state is its entropy. -/
@[simp]
theorem stateEquiv_apply_last {n : ℕ} (u : ℝ × EuclideanSpace ℝ (Fin n) × ℝ) :
    stateEquiv n u (Fin.last (n + 1)) = u.2.2 := by
  simp [stateEquiv, stateLinearEquiv, ← Fin.succ_last]

/-- Unpacking a vector in `ℝ^{n + 2}` reads its zeroth coordinate as density. -/
@[simp]
theorem stateEquiv_symm_apply_fst {n : ℕ} (U : EuclideanSpace ℝ (Fin (n + 2))) :
    ((stateEquiv n).symm U).1 = U 0 := (rfl)

/-- Unpacking a vector in `ℝ^{n + 2}` reads its `i.castSucc.succ` coordinate as the `i`-th velocity
component. -/
@[simp]
theorem stateEquiv_symm_apply_snd_fst {n : ℕ} (U : EuclideanSpace ℝ (Fin (n + 2))) (i : Fin n) :
    ((stateEquiv n).symm U).2.1 i = U i.castSucc.succ := (rfl)

/-- Unpacking a vector in `ℝ^{n + 2}` reads its last coordinate as entropy. -/
@[simp]
theorem stateEquiv_symm_apply_snd_snd {n : ℕ} (U : EuclideanSpace ℝ (Fin (n + 2))) :
    ((stateEquiv n).symm U).2.2 = U (Fin.last (n + 1)) := (rfl)

namespace EquationOfState

variable (e : EquationOfState)

/-! ### Symmetrizer, material coefficients, and quasilinear system -/

/-- The pressure differential vector `(∂_ρ P, 0, …, 0, ∂_s P)` in packed state coordinates, where
the density derivative sits at index `0` and the entropy derivative at index `n + 1`. -/
noncomputable def pressureVec (n : ℕ) (U : EuclideanSpace ℝ (Fin (n + 2))) :
    Fin (n + 2) → ℝ :=
  e.densityDerivative (U 0, U (Fin.last (n + 1))) • Pi.single 0 1 +
    e.entropyDerivative (U 0, U (Fin.last (n + 1))) • Pi.single (Fin.last (n + 1)) 1

/-- Unfolds `pressureVec` into its density and entropy basis components. -/
theorem pressureVec_def (n : ℕ) (U : EuclideanSpace ℝ (Fin (n + 2))) :
    e.pressureVec n U =
      e.densityDerivative (U 0, U (Fin.last (n + 1))) • Pi.single 0 1 +
        e.entropyDerivative (U 0, U (Fin.last (n + 1))) • Pi.single (Fin.last (n + 1)) 1 := (rfl)

/-- The zeroth component of `pressureVec` is `∂_ρ P`. -/
@[simp]
theorem pressureVec_zero {n : ℕ} (U : EuclideanSpace ℝ (Fin (n + 2))) :
    e.pressureVec n U 0 = e.densityDerivative (U 0, U (Fin.last (n + 1))) := by
  simp [pressureVec]

/-- Every velocity component of `pressureVec` vanishes. -/
@[simp]
theorem pressureVec_castSucc_succ {n : ℕ} (U : EuclideanSpace ℝ (Fin (n + 2)))
    (i : Fin n) : e.pressureVec n U i.castSucc.succ = 0 := by
  have h2 : i.castSucc.succ ≠ Fin.last (n + 1) := by
    rw [← Fin.succ_last]
    exact (Fin.succ_injective _).ne (Fin.castSucc_lt_last i).ne
  simp [pressureVec, h2]

/-- The last component of `pressureVec` is `∂_s P`. -/
@[simp]
theorem pressureVec_last {n : ℕ} (U : EuclideanSpace ℝ (Fin (n + 2))) :
    e.pressureVec n U (Fin.last (n + 1)) = e.entropyDerivative (U 0, U (Fin.last (n + 1))) := by
  simp [pressureVec]

/-- The Euler symmetrizer in packed state coordinates, `(ρ α)⁻¹ w wᵀ + diag(0, ρ, …, ρ, 1)` with
`w = pressureVec` and `α = ∂_ρ P`: in `((ρ, v), s)` block form
`[[α / ρ, 0, β / ρ], [0, ρ Iₙ, 0], [β / ρ, 0, 1 + β² / (ρ α)]]`. -/
noncomputable def symmetrizer (n : ℕ) (U : EuclideanSpace ℝ (Fin (n + 2))) :
    Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ :=
  (U 0 * e.densityDerivative (U 0, U (Fin.last (n + 1))))⁻¹ •
      vecMulVec (e.pressureVec n U) (e.pressureVec n U) +
    diagonal (Fin.cons 0 (Fin.snoc (fun _ : Fin n ↦ U 0) 1))

/-- Unfolds `symmetrizer` into its rank-one and diagonal parts. -/
theorem symmetrizer_def (n : ℕ) (U : EuclideanSpace ℝ (Fin (n + 2))) :
    e.symmetrizer n U =
      (U 0 * e.densityDerivative (U 0, U (Fin.last (n + 1))))⁻¹ •
          vecMulVec (e.pressureVec n U) (e.pressureVec n U) +
        diagonal (Fin.cons 0 (Fin.snoc (fun _ : Fin n ↦ U 0) 1)) := (rfl)

/-- The spatial flux matrix `Aⁱ = S Mⁱ = vⁱ S + w eᵢᵀ + eᵢ wᵀ` in packed state coordinates, where
`S` is the symmetrizer, `w` the pressure differential vector and `eᵢ` the `i`-th velocity unit
vector. -/
noncomputable def spatialFlux (n : ℕ) (i : Fin n) (U : EuclideanSpace ℝ (Fin (n + 2))) :
    Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ :=
  U i.castSucc.succ • e.symmetrizer n U +
    vecMulVec (e.pressureVec n U) (Pi.single i.castSucc.succ 1) +
    vecMulVec (Pi.single i.castSucc.succ 1) (e.pressureVec n U)

/-- Unfolds `spatialFlux` in terms of `symmetrizer` and `pressureVec`. -/
theorem spatialFlux_def (n : ℕ) (i : Fin n) (U : EuclideanSpace ℝ (Fin (n + 2))) :
    e.spatialFlux n i U =
      U i.castSucc.succ • e.symmetrizer n U +
        vecMulVec (e.pressureVec n U) (Pi.single i.castSucc.succ 1) +
        vecMulVec (Pi.single i.castSucc.succ 1) (e.pressureVec n U) := (rfl)

/-- The `i`-th spatial coefficient matrix `Mⁱ(U)` of the material form of the full compressible
Euler system in packed state coordinates: `vⁱ` on the diagonal, `ρ` at `(0, i + 1)`, `∂_ρ P / ρ`
at `(i + 1, 0)`, and `∂_s P / ρ` at `(i + 1, n + 1)`. -/
noncomputable def materialCoefficient (n : ℕ) (i : Fin n)
    (U : EuclideanSpace ℝ (Fin (n + 2))) : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ :=
  U i.castSucc.succ • 1 +
    U 0 • vecMulVec (Pi.single 0 1) (Pi.single i.castSucc.succ 1) +
    (U 0)⁻¹ • vecMulVec (Pi.single i.castSucc.succ 1) (e.pressureVec n U)

/-- Unfolds `materialCoefficient` into its diagonal and rank-one terms. -/
theorem materialCoefficient_def (n : ℕ) (i : Fin n) (U : EuclideanSpace ℝ (Fin (n + 2))) :
    e.materialCoefficient n i U =
      U i.castSucc.succ • 1 +
        U 0 • vecMulVec (Pi.single 0 1) (Pi.single i.castSucc.succ 1) +
        (U 0)⁻¹ • vecMulVec (Pi.single i.castSucc.succ 1) (e.pressureVec n U) := (rfl)

private theorem isHermitian_symmetrizer {n : ℕ} (U : EuclideanSpace ℝ (Fin (n + 2))) :
    (e.symmetrizer n U).IsHermitian := by
  have h1 : (vecMulVec (e.pressureVec n U) (e.pressureVec n U)).IsHermitian := by
    rw [isHermitian_iff_isSymm, IsSymm, transpose_vecMulVec]
  exact (h1.smul (IsSelfAdjoint.all _)).add
    (isHermitian_diagonal_of_self_adjoint _ (IsSelfAdjoint.all _))

private theorem isHermitian_spatialFlux {n : ℕ} (i : Fin n) (U : EuclideanSpace ℝ (Fin (n + 2))) :
    (e.spatialFlux n i U).IsHermitian := by
  have hcross : (vecMulVec (e.pressureVec n U) (Pi.single i.castSucc.succ 1) +
      vecMulVec (Pi.single i.castSucc.succ 1) (e.pressureVec n U)).IsHermitian := by
    rw [isHermitian_iff_isSymm, IsSymm]
    ext k l
    simp [vecMulVec_apply, add_comm, mul_comm]
  rw [spatialFlux, add_assoc]
  exact ((e.isHermitian_symmetrizer U).smul (IsSelfAdjoint.all _)).add hcross

/-- The quadratic form of the Euler symmetrizer:
`xᵀ S x = (ρ ∂_ρ P)⁻¹ (w · x)² + x_{n + 1}² + ρ ∑ᵢ xᵢ₊₁²`. -/
theorem dotProduct_symmetrizer_mulVec {n : ℕ} (U : EuclideanSpace ℝ (Fin (n + 2)))
    (x : Fin (n + 2) → ℝ) :
    x ⬝ᵥ e.symmetrizer n U *ᵥ x =
      (U 0 * e.densityDerivative (U 0, U (Fin.last (n + 1))))⁻¹ *
          (e.pressureVec n U ⬝ᵥ x) ^ 2 +
        (x (Fin.last (n + 1))) ^ 2 +
        U 0 * ∑ i : Fin n, (x i.castSucc.succ) ^ 2 := by
  have hv : x ⬝ᵥ vecMulVec (e.pressureVec n U) (e.pressureVec n U) *ᵥ x =
      (e.pressureVec n U ⬝ᵥ x) ^ 2 := by
    simp [vecMulVec_mulVec, dotProduct_comm x, sq]
  have hd : x ⬝ᵥ diagonal (Fin.cons 0 (Fin.snoc (fun _ : Fin n ↦ U 0) 1)) *ᵥ x =
      (x (Fin.last (n + 1))) ^ 2 + U 0 * ∑ i : Fin n, (x i.castSucc.succ) ^ 2 := by
    rw [dotProduct, Fin.sum_univ_succ, Fin.sum_univ_castSucc]
    simp only [mulVec_diagonal, Fin.cons_zero, Fin.cons_succ, Fin.snoc_castSucc, Fin.snoc_last,
      zero_mul, mul_zero, zero_add, one_mul, Finset.mul_sum]
    rw [Fin.succ_last, add_comm]
    congr 1
    · ring
    · refine Finset.sum_congr rfl fun i _ ↦ by ring
  rw [symmetrizer, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul,
    hv, hd, add_assoc]

private theorem posDef_symmetrizer {n : ℕ} {U : EuclideanSpace ℝ (Fin (n + 2))}
    (hU : (U 0, U (Fin.last (n + 1))) ∈ e.domain) :
    (e.symmetrizer n U).PosDef := by
  have hρ : 0 < U 0 := (e.domain_subset hU).1
  have hα : 0 < e.densityDerivative (U 0, U (Fin.last (n + 1))) := e.densityDerivative_pos hU
  refine PosDef.of_dotProduct_mulVec_pos (e.isHermitian_symmetrizer U) fun x hx ↦ ?_
  rw [star_trivial, e.dotProduct_symmetrizer_mulVec]
  have h1 : 0 ≤ (U 0 * e.densityDerivative (U 0, U (Fin.last (n + 1))))⁻¹ *
      (e.pressureVec n U ⬝ᵥ x) ^ 2 := by positivity
  have h2 : 0 ≤ (x (Fin.last (n + 1))) ^ 2 := sq_nonneg _
  have h3 : 0 ≤ U 0 * ∑ i : Fin n, (x i.castSucc.succ) ^ 2 :=
    mul_nonneg hρ.le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  by_contra hle
  have hle' : (U 0 * e.densityDerivative (U 0, U (Fin.last (n + 1))))⁻¹ *
      (e.pressureVec n U ⬝ᵥ x) ^ 2 + (x (Fin.last (n + 1))) ^ 2 +
      U 0 * ∑ i : Fin n, (x i.castSucc.succ) ^ 2 ≤ 0 := not_lt.mp hle
  have hz1 : (U 0 * e.densityDerivative (U 0, U (Fin.last (n + 1))))⁻¹ *
      (e.pressureVec n U ⬝ᵥ x) ^ 2 = 0 := by linarith [hle']
  have hz2 : x (Fin.last (n + 1)) = 0 := sq_eq_zero_iff.mp (by linarith [hle'])
  have hz3 : ∑ i : Fin n, (x i.castSucc.succ) ^ 2 = 0 :=
    (mul_eq_zero.mp (by linarith [hle'] :
      U 0 * ∑ i : Fin n, (x i.castSucc.succ) ^ 2 = 0)).resolve_left hρ.ne'
  have hvel (i : Fin n) : x i.castSucc.succ = 0 :=
    sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hz3 i
      (Finset.mem_univ i))
  have hwx : e.pressureVec n U ⬝ᵥ x = 0 := by
    have hpos : (U 0 * e.densityDerivative (U 0, U (Fin.last (n + 1))))⁻¹ ≠ 0 := by positivity
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hz1).resolve_left hpos)
  have hz0 : x 0 = 0 := by
    rw [dotProduct, Fin.sum_univ_succ, Fin.sum_univ_castSucc, Fin.succ_last,
      e.pressureVec_zero, e.pressureVec_last, hz2, mul_zero, add_zero] at hwx
    simp only [hvel, mul_zero, Finset.sum_const_zero, add_zero] at hwx
    exact (mul_eq_zero.mp hwx).resolve_left hα.ne'
  exact hx <| funext fun k ↦
    Fin.cases hz0 (fun j ↦ Fin.lastCases (by simpa [Fin.succ_last] using hz2) hvel j) k

private theorem contDiffOn_pair {n : ℕ} :
    ContDiffOn ℝ ∞ (fun U : EuclideanSpace ℝ (Fin (n + 2)) ↦ (U 0, U (Fin.last (n + 1))))
      {U | (U 0, U (Fin.last (n + 1))) ∈ e.domain} :=
  ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (n + 2))).contDiff.prodMk
    (EuclideanSpace.proj (𝕜 := ℝ) (Fin.last (n + 1))).contDiff).contDiffOn

private theorem contDiffOn_pressureVec_apply {n : ℕ} (k : Fin (n + 2)) :
    ContDiffOn ℝ ∞ (fun U : EuclideanSpace ℝ (Fin (n + 2)) ↦ e.pressureVec n U k)
      {U | (U 0, U (Fin.last (n + 1))) ∈ e.domain} := by
  have hα := e.contDiffOn_densityDerivative.comp (e.contDiffOn_pair (n := n)) fun _ h ↦ h
  have hβ := e.contDiffOn_entropyDerivative.comp (e.contDiffOn_pair (n := n)) fun _ h ↦ h
  simpa [pressureVec, Pi.add_apply, Pi.smul_apply] using
    (hα.mul contDiffOn_const).add (hβ.mul contDiffOn_const)

private theorem contDiffOn_symmetrizer {n : ℕ} :
    ContDiffOn ℝ ∞ (e.symmetrizer n) {U | (U 0, U (Fin.last (n + 1))) ∈ e.domain} := by
  have hρ : ContDiffOn ℝ ∞ (fun U : EuclideanSpace ℝ (Fin (n + 2)) ↦ U 0)
      {U | (U 0, U (Fin.last (n + 1))) ∈ e.domain} :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (n + 2))).contDiff.contDiffOn
  have hα := e.contDiffOn_densityDerivative.comp (e.contDiffOn_pair (n := n)) fun _ h ↦ h
  have hinv : ContDiffOn ℝ ∞
      (fun U : EuclideanSpace ℝ (Fin (n + 2)) ↦
        (U 0 * e.densityDerivative (U 0, U (Fin.last (n + 1))))⁻¹)
      {U | (U 0, U (Fin.last (n + 1))) ∈ e.domain} :=
    (hρ.mul hα).inv fun U hU ↦
      mul_ne_zero (e.domain_subset hU).1.ne' (e.densityDerivative_pos hU).ne'
  refine contDiffOn_pi' fun k ↦ contDiffOn_pi' fun l ↦ ?_
  have hdiag : ContDiffOn ℝ ∞
      (fun U : EuclideanSpace ℝ (Fin (n + 2)) ↦
        diagonal (Fin.cons (0 : ℝ) (Fin.snoc (fun _ : Fin n ↦ U 0) 1)) k l)
      {U | (U 0, U (Fin.last (n + 1))) ∈ e.domain} := by
    by_cases hkl : k = l
    · subst hkl
      refine Fin.cases ?_ (fun j ↦ Fin.lastCases ?_ (fun i ↦ ?_) j) k
      · simpa using contDiffOn_const
      · simpa [Fin.succ_last] using contDiffOn_const
      · simpa using hρ
    · simpa [diagonal_apply_ne _ hkl] using contDiffOn_const
  simpa [symmetrizer, vecMulVec_apply] using
    (hinv.mul ((e.contDiffOn_pressureVec_apply k).mul (e.contDiffOn_pressureVec_apply l))).add hdiag

private theorem contDiffOn_spatialFlux {n : ℕ} (i : Fin n) :
    ContDiffOn ℝ ∞ (e.spatialFlux n i) {U | (U 0, U (Fin.last (n + 1))) ∈ e.domain} := by
  have hvi : ContDiffOn ℝ ∞ (fun U : EuclideanSpace ℝ (Fin (n + 2)) ↦ U i.castSucc.succ)
      {U | (U 0, U (Fin.last (n + 1))) ∈ e.domain} :=
    (EuclideanSpace.proj (𝕜 := ℝ) i.castSucc.succ).contDiff.contDiffOn
  refine contDiffOn_pi' fun k ↦ contDiffOn_pi' fun l ↦ ?_
  have hS := (contDiffOn_pi.mp (contDiffOn_pi.mp e.contDiffOn_symmetrizer k)) l
  simpa [spatialFlux, vecMulVec_apply] using
    ((hvi.mul hS).add ((e.contDiffOn_pressureVec_apply k).mul contDiffOn_const)).add
      (contDiffOn_const.mul (e.contDiffOn_pressureVec_apply l))

/-- **The full compressible Euler equations as a quasilinear symmetric hyperbolic system.**
The state space is the open subset `{U : (U 0, U (last (n + 1))) ∈ e.domain}` of `ℝ^{n + 2}`
(representing `(ρ, v, s)` via `stateEquiv n`), the time coefficient is the symmetrizer `S`, the
spatial coefficients are `Aⁱ = S Mⁱ`, and the source is zero. Coefficients vanish outside the
admissible state domain. -/
noncomputable def quasilinearSystem (n : ℕ) : QuasilinearSystem n (n + 2) where
  domain := {U | (U 0, U (Fin.last (n + 1))) ∈ e.domain}
  isOpen_domain := e.isOpen_domain.preimage
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (n + 2))).continuous.prodMk
      (EuclideanSpace.proj (𝕜 := ℝ) (Fin.last (n + 1))).continuous)
  timeCoefficient := Set.indicator {U | (U 0, U (Fin.last (n + 1))) ∈ e.domain}
    (e.symmetrizer n)
  spaceCoefficient i := Set.indicator {U | (U 0, U (Fin.last (n + 1))) ∈ e.domain}
    (e.spatialFlux n i)
  source := 0
  contDiffOn_timeCoefficient := e.contDiffOn_symmetrizer.congr fun _ h ↦ indicator_of_mem h _
  contDiffOn_spaceCoefficient i := (e.contDiffOn_spatialFlux i).congr fun _ h ↦ indicator_of_mem h _
  contDiffOn_source := contDiffOn_const
  posDef_timeCoefficient _ hU := by
    simpa [indicator_of_mem hU] using e.posDef_symmetrizer hU
  isHermitian_spaceCoefficient i _ hU := by
    simpa [indicator_of_mem hU] using e.isHermitian_spatialFlux i _
  timeCoefficient_of_notMem _ hU := indicator_of_notMem hU _
  spaceCoefficient_of_notMem _ _ hU := indicator_of_notMem hU _
  source_of_notMem _ _ := rfl

/-- A packed state lies in the domain of the Euler system exactly when its density–entropy pair is
admissible for `e`. -/
@[simp]
theorem mem_quasilinearSystem_domain_iff {n : ℕ} {U : EuclideanSpace ℝ (Fin (n + 2))} :
    U ∈ (e.quasilinearSystem n).domain ↔ (U 0, U (Fin.last (n + 1))) ∈ e.domain := Iff.rfl

/-- The full compressible Euler system has zero source. -/
@[simp]
theorem quasilinearSystem_source (n : ℕ) : (e.quasilinearSystem n).source = 0 := (rfl)

/-- At an admissible state, the time coefficient of the Euler system is the symmetrizer. -/
theorem timeCoefficient_eq_symmetrizer {n : ℕ}
    {U : EuclideanSpace ℝ (Fin (n + 2))} (hU : U ∈ (e.quasilinearSystem n).domain) :
    (e.quasilinearSystem n).timeCoefficient U = e.symmetrizer n U :=
  indicator_of_mem hU _

/-- At an admissible state, the `i`-th spatial coefficient of the Euler system is the flux matrix
`S Mⁱ`. -/
theorem spaceCoefficient_eq_spatialFlux {n : ℕ} (i : Fin n)
    {U : EuclideanSpace ℝ (Fin (n + 2))} (hU : U ∈ (e.quasilinearSystem n).domain) :
    (e.quasilinearSystem n).spaceCoefficient i U = e.spatialFlux n i U :=
  indicator_of_mem hU _

/-- At an admissible state, the `(0, 0)` entry of `A⁰(U)` is `∂_ρ P / ρ`. -/
@[simp]
theorem timeCoefficient_quasilinearSystem_zero_zero {n : ℕ} {U : EuclideanSpace ℝ (Fin (n + 2))}
    (hU : U ∈ (e.quasilinearSystem n).domain) :
    (e.quasilinearSystem n).timeCoefficient U 0 0 =
      e.densityDerivative (U 0, U (Fin.last (n + 1))) / U 0 := by
  have hα : e.densityDerivative (U 0, U (Fin.last (n + 1))) ≠ 0 :=
    (e.densityDerivative_pos hU).ne'
  rw [e.timeCoefficient_eq_symmetrizer hU]
  simp only [symmetrizer, Matrix.add_apply, Matrix.smul_apply, vecMulVec_apply,
    e.pressureVec_zero, diagonal_apply_eq, Fin.cons_zero, add_zero, smul_eq_mul]
  field_simp

/-- At an admissible state, the `(0, n + 1)` entry of `A⁰(U)` is `∂_s P / ρ`. -/
@[simp]
theorem timeCoefficient_quasilinearSystem_zero_last {n : ℕ} {U : EuclideanSpace ℝ (Fin (n + 2))}
    (hU : U ∈ (e.quasilinearSystem n).domain) :
    (e.quasilinearSystem n).timeCoefficient U 0 (Fin.last (n + 1)) =
      e.entropyDerivative (U 0, U (Fin.last (n + 1))) / U 0 := by
  have hα : e.densityDerivative (U 0, U (Fin.last (n + 1))) ≠ 0 :=
    (e.densityDerivative_pos hU).ne'
  have hne : (0 : Fin (n + 2)) ≠ Fin.last (n + 1) := by simp [Fin.ext_iff]
  rw [e.timeCoefficient_eq_symmetrizer hU]
  simp only [symmetrizer, Matrix.add_apply, Matrix.smul_apply, vecMulVec_apply,
    e.pressureVec_zero, e.pressureVec_last, diagonal_apply_ne _ hne, add_zero, smul_eq_mul]
  field_simp

/-- At an admissible state, the `(n + 1, 0)` entry of `A⁰(U)` is `∂_s P / ρ`. -/
@[simp]
theorem timeCoefficient_quasilinearSystem_last_zero {n : ℕ} {U : EuclideanSpace ℝ (Fin (n + 2))}
    (hU : U ∈ (e.quasilinearSystem n).domain) :
    (e.quasilinearSystem n).timeCoefficient U (Fin.last (n + 1)) 0 =
      e.entropyDerivative (U 0, U (Fin.last (n + 1))) / U 0 := by
  have hsym := (e.quasilinearSystem n).posDef_timeCoefficient U hU |>.isHermitian
  have h := congrFun (congrFun hsym.eq (Fin.last (n + 1))) 0
  simpa using h.symm.trans (e.timeCoefficient_quasilinearSystem_zero_last hU)

/-- At an admissible state, the `(n + 1, n + 1)` entry of `A⁰(U)` is
`1 + (∂_s P)² / (ρ ∂_ρ P)`. -/
@[simp]
theorem timeCoefficient_quasilinearSystem_last_last {n : ℕ} {U : EuclideanSpace ℝ (Fin (n + 2))}
    (hU : U ∈ (e.quasilinearSystem n).domain) :
    (e.quasilinearSystem n).timeCoefficient U (Fin.last (n + 1)) (Fin.last (n + 1)) =
      1 + e.entropyDerivative (U 0, U (Fin.last (n + 1))) ^ 2 /
        (U 0 * e.densityDerivative (U 0, U (Fin.last (n + 1)))) := by
  rw [e.timeCoefficient_eq_symmetrizer hU]
  simp only [symmetrizer, Matrix.add_apply, Matrix.smul_apply, vecMulVec_apply,
    e.pressureVec_last, diagonal_apply_eq, smul_eq_mul]
  rw [← Fin.succ_last, Fin.cons_succ, Fin.snoc_last]
  ring

/-- At an admissible state, the velocity block of `A⁰(U)` is `ρ Iₙ`. -/
@[simp]
theorem timeCoefficient_quasilinearSystem_vel_vel {n : ℕ} {U : EuclideanSpace ℝ (Fin (n + 2))}
    (hU : U ∈ (e.quasilinearSystem n).domain) (i j : Fin n) :
    (e.quasilinearSystem n).timeCoefficient U i.castSucc.succ j.castSucc.succ =
      if i = j then U 0 else 0 := by
  rw [e.timeCoefficient_eq_symmetrizer hU]
  by_cases hij : i = j
  · subst hij
    simp [symmetrizer, vecMulVec_apply, e.pressureVec_castSucc_succ]
  · simp [symmetrizer, vecMulVec_apply, e.pressureVec_castSucc_succ, hij]

/-- At an admissible state, the `(0, i + 1)` entry of `A⁰(U)` vanishes. -/
@[simp]
theorem timeCoefficient_quasilinearSystem_zero_vel {n : ℕ} {U : EuclideanSpace ℝ (Fin (n + 2))}
    (hU : U ∈ (e.quasilinearSystem n).domain) (i : Fin n) :
    (e.quasilinearSystem n).timeCoefficient U 0 i.castSucc.succ = 0 := by
  rw [e.timeCoefficient_eq_symmetrizer hU]
  simp [symmetrizer, vecMulVec_apply, (Fin.succ_ne_zero _).symm]

/-- At an admissible state, the `(i + 1, 0)` entry of `A⁰(U)` vanishes. -/
@[simp]
theorem timeCoefficient_quasilinearSystem_vel_zero {n : ℕ} {U : EuclideanSpace ℝ (Fin (n + 2))}
    (hU : U ∈ (e.quasilinearSystem n).domain) (i : Fin n) :
    (e.quasilinearSystem n).timeCoefficient U i.castSucc.succ 0 = 0 := by
  rw [e.timeCoefficient_eq_symmetrizer hU]
  simp [symmetrizer, vecMulVec_apply]

/-- At an admissible state, the `(n + 1, i + 1)` entry of `A⁰(U)` vanishes. -/
@[simp]
theorem timeCoefficient_quasilinearSystem_last_vel {n : ℕ} {U : EuclideanSpace ℝ (Fin (n + 2))}
    (hU : U ∈ (e.quasilinearSystem n).domain) (i : Fin n) :
    (e.quasilinearSystem n).timeCoefficient U (Fin.last (n + 1)) i.castSucc.succ = 0 := by
  have hne : Fin.last (n + 1) ≠ i.castSucc.succ := by
    rw [← Fin.succ_last]
    exact (Fin.succ_injective _).ne (Fin.castSucc_lt_last i).ne'
  rw [e.timeCoefficient_eq_symmetrizer hU]
  simp [symmetrizer, vecMulVec_apply, hne]

/-- At an admissible state, the `(i + 1, n + 1)` entry of `A⁰(U)` vanishes. -/
@[simp]
theorem timeCoefficient_quasilinearSystem_vel_last {n : ℕ} {U : EuclideanSpace ℝ (Fin (n + 2))}
    (hU : U ∈ (e.quasilinearSystem n).domain) (i : Fin n) :
    (e.quasilinearSystem n).timeCoefficient U i.castSucc.succ (Fin.last (n + 1)) = 0 := by
  have hne : i.castSucc.succ ≠ Fin.last (n + 1) := by
    rw [← Fin.succ_last]
    exact (Fin.succ_injective _).ne (Fin.castSucc_lt_last i).ne
  rw [e.timeCoefficient_eq_symmetrizer hU]
  simp [symmetrizer, vecMulVec_apply, hne]

/-- For an entropy-independent (barotropic) equation of state, the symmetrizer `A⁰(U)` is diagonal
with entries `(c² / ρ, ρ, …, ρ, 1)`. -/
theorem timeCoefficient_quasilinearSystem_toEquationOfState {n : ℕ}
    (b : BarotropicEquationOfState) {U : EuclideanSpace ℝ (Fin (n + 2))}
    (hU : U ∈ (b.toEquationOfState.quasilinearSystem n).domain) :
    (b.toEquationOfState.quasilinearSystem n).timeCoefficient U =
      diagonal (Fin.cons (b.soundSpeed (U 0) ^ 2 / U 0) (Fin.snoc (fun _ : Fin n ↦ U 0) 1)) := by
  have hρ : U 0 ∈ b.domain := by simpa using hU
  have hα : b.toEquationOfState.densityDerivative (U 0, U (Fin.last (n + 1))) =
      b.soundSpeed (U 0) ^ 2 := by
    simp [b.soundSpeed_sq hρ]
  have hα0 : b.soundSpeed (U 0) ^ 2 ≠ 0 := pow_ne_zero 2 (b.soundSpeed_pos hρ).ne'
  have hpv : b.toEquationOfState.pressureVec n U =
      b.soundSpeed (U 0) ^ 2 • Pi.single 0 1 := by
    simp [pressureVec, hα]
  rw [b.toEquationOfState.timeCoefficient_eq_symmetrizer hU, symmetrizer, hpv, hα,
    smul_vecMulVec, vecMulVec_smul, smul_smul, smul_smul]
  ext k l
  by_cases hkl : k = l
  · subst hkl
    refine Fin.cases ?_ (fun j ↦ Fin.lastCases ?_ (fun i ↦ ?_) j) k
    · simp only [Matrix.add_apply, Matrix.smul_apply, vecMulVec_apply, Pi.single_eq_same,
        diagonal_apply_eq, Fin.cons_zero, mul_one, add_zero, smul_eq_mul]
      field_simp [hα0]
    · simp [vecMulVec_apply, Fin.succ_last]
    · simp [vecMulVec_apply]
  · have hzero : ((Pi.single (0 : Fin (n + 2)) (1 : ℝ) : Fin (n + 2) → ℝ) k) *
        ((Pi.single (0 : Fin (n + 2)) (1 : ℝ) : Fin (n + 2) → ℝ) l) = 0 := by
      by_cases hk : k = 0
      · subst hk
        simp [Pi.single_eq_of_ne (Ne.symm hkl)]
      · simp [Pi.single_eq_of_ne hk]
    simp [vecMulVec_apply, diagonal_apply_ne _ hkl, hzero]

/-- At an admissible state, multiplying the material coefficient matrix `Mⁱ(U)` on the left by the
symmetrizer `A⁰(U) = S` yields the spatial flux matrix `Aⁱ(U)`. -/
theorem timeCoefficient_mul_materialCoefficient {n : ℕ} (i : Fin n)
    {U : EuclideanSpace ℝ (Fin (n + 2))} (hU : U ∈ (e.quasilinearSystem n).domain) :
    (e.quasilinearSystem n).timeCoefficient U * e.materialCoefficient n i U =
      (e.quasilinearSystem n).spaceCoefficient i U := by
  have hρ : U 0 ≠ 0 := (e.domain_subset hU).1.ne'
  have hα : e.densityDerivative (U 0, U (Fin.last (n + 1))) ≠ 0 :=
    (e.densityDerivative_pos hU).ne'
  have hS0 : e.symmetrizer n U *ᵥ Pi.single 0 1 = (U 0)⁻¹ • e.pressureVec n U := by
    rw [symmetrizer, add_mulVec, smul_mulVec, vecMulVec_mulVec, op_smul_eq_smul,
      dotProduct_single, mul_one, e.pressureVec_zero]
    have hdiag : diagonal (Fin.cons (0 : ℝ) (Fin.snoc (fun _ : Fin n ↦ U 0) 1)) *ᵥ
        Pi.single (0 : Fin (n + 2)) (1 : ℝ) = 0 := by
      ext k
      rw [mulVec_diagonal]
      refine Fin.cases ?_ (fun j ↦ ?_) k <;> simp
    rw [hdiag, add_zero, smul_smul]
    congr 1
    field_simp
  have hSi : e.symmetrizer n U *ᵥ Pi.single i.castSucc.succ 1 =
      U 0 • Pi.single i.castSucc.succ 1 := by
    rw [symmetrizer, add_mulVec, smul_mulVec, vecMulVec_mulVec, op_smul_eq_smul,
      dotProduct_single, mul_one, e.pressureVec_castSucc_succ, zero_smul, smul_zero, zero_add]
    ext k
    rw [mulVec_diagonal]
    by_cases hk : k = i.castSucc.succ
    · subst hk
      simp
    · simp [Pi.single_eq_of_ne hk]
  rw [e.timeCoefficient_eq_symmetrizer hU,
    e.spaceCoefficient_eq_spatialFlux i hU]
  simp only [materialCoefficient, spatialFlux, mul_add, Matrix.mul_smul, mul_one, mul_vecMulVec,
    hS0, hSi, smul_vecMulVec, smul_smul, mul_inv_cancel₀ hρ, inv_mul_cancel₀ hρ, one_smul]

/-! ### Equivalence of classical solutions -/

/-- The directional derivative of pressure along a differentiable fluid field expands through
`pressureVec`. -/
private theorem fderivWithin_pressure_eq_dotProduct {n : ℕ}
    {D : Set (ℝ × EuclideanSpace ℝ (Fin n))} {q : ℝ × EuclideanSpace ℝ (Fin n)}
    {U : ℝ × EuclideanSpace ℝ (Fin n) → ℝ × EuclideanSpace ℝ (Fin n) × ℝ}
    (hq : UniqueDiffWithinAt ℝ D q) (hU : DifferentiableWithinAt ℝ U D q)
    (hmem : ((U q).1, (U q).2.2) ∈ e.domain) (w : EuclideanSpace ℝ (Fin n)) :
    fderivWithin ℝ (fun r ↦ e.pressure ((U r).1, (U r).2.2)) D q (0, w) =
      e.pressureVec n (stateEquiv n (U q)) ⬝ᵥ
        (stateEquiv n (fderivWithin ℝ U D q (0, w))).ofLp := by
  have hp : HasFDerivAt e.pressure (fderiv ℝ e.pressure ((U q).1, (U q).2.2))
      ((U q).1, (U q).2.2) :=
    ((e.contDiffOn_pressure.contDiffAt (e.isOpen_domain.mem_nhds hmem)).differentiableAt
      (by simp)).hasFDerivAt
  have hpair : HasFDerivWithinAt (fun r ↦ ((U r).1, (U r).2.2))
      (((fst ℝ ℝ _).comp (fderivWithin ℝ U D q)).prod
        ((snd ℝ _ ℝ).comp ((snd ℝ ℝ _).comp (fderivWithin ℝ U D q)))) D q :=
    hU.hasFDerivWithinAt.fst.prodMk hU.hasFDerivWithinAt.snd.snd
  have hcomp : fderivWithin ℝ (fun r ↦ e.pressure ((U r).1, (U r).2.2)) D q =
      (fderiv ℝ e.pressure ((U q).1, (U q).2.2)).comp
        (((fst ℝ ℝ _).comp (fderivWithin ℝ U D q)).prod
          ((snd ℝ _ ℝ).comp ((snd ℝ ℝ _).comp (fderivWithin ℝ U D q)))) :=
    (hp.comp_hasFDerivWithinAt q hpair).fderivWithin hq
  rw [hcomp, dotProduct, Fin.sum_univ_succ, Fin.sum_univ_castSucc]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    e.fderiv_pressure_apply hmem, Fin.succ_last, e.pressureVec_zero, e.pressureVec_castSucc_succ,
    e.pressureVec_last, stateEquiv_apply_zero, stateEquiv_apply_last, zero_mul,
    Finset.sum_const_zero]
  ring

/-- Expanding `(1, v)` in the standard spatial basis splits the material derivative of
`stateEquiv ∘ U`. -/
private theorem fderivWithin_stateEquiv_material {n : ℕ}
    (D : Set (ℝ × EuclideanSpace ℝ (Fin n))) (q : ℝ × EuclideanSpace ℝ (Fin n))
    (U : ℝ × EuclideanSpace ℝ (Fin n) → ℝ × EuclideanSpace ℝ (Fin n) × ℝ) :
    (stateEquiv n (fderivWithin ℝ U D q (1, 0))).ofLp +
        ∑ i, (U q).2.1 i •
          (stateEquiv n (fderivWithin ℝ U D q (0, EuclideanSpace.single i 1))).ofLp =
      (stateEquiv n (fderivWithin ℝ U D q (1, (U q).2.1))).ofLp := by
  have hv : ((1 : ℝ), (U q).2.1) =
      (1, 0) + ∑ i, (U q).2.1 i • ((0 : ℝ), EuclideanSpace.single i 1) := by
    rw [Prod.ext_iff]
    refine ⟨by simp [Prod.fst_sum], ?_⟩
    simpa [Prod.snd_sum, EuclideanSpace.basisFun_apply] using
      ((EuclideanSpace.basisFun (Fin n) ℝ).sum_repr (U q).2.1).symm
  have hB : fderivWithin ℝ U D q (1, (U q).2.1) =
      fderivWithin ℝ U D q (1, 0) +
        ∑ i, (U q).2.1 i • fderivWithin ℝ U D q (0, EuclideanSpace.single i 1) := by
    conv_lhs => rw [hv]
    rw [map_add, map_sum]
    simp_rw [map_smul]
  rw [hB, map_add, map_sum]
  simp [map_smul]

/-- The material coefficient matrix `Mⁱ` acting on the packed spatial derivative: the velocity row
`vⁱ` times the packed derivative, plus the density and entropy rows of the material form. -/
private theorem materialCoefficient_mulVec {n : ℕ}
    {D : Set (ℝ × EuclideanSpace ℝ (Fin n))} {q : ℝ × EuclideanSpace ℝ (Fin n)}
    {U : ℝ × EuclideanSpace ℝ (Fin n) → ℝ × EuclideanSpace ℝ (Fin n) × ℝ}
    (hq : UniqueDiffWithinAt ℝ D q) (hU : DifferentiableWithinAt ℝ U D q)
    (hmem : ((U q).1, (U q).2.2) ∈ e.domain) (i : Fin n) :
    e.materialCoefficient n i (stateEquiv n (U q)) *ᵥ
        (stateEquiv n (fderivWithin ℝ U D q (0, EuclideanSpace.single i 1))).ofLp =
      (U q).2.1 i • (stateEquiv n (fderivWithin ℝ U D q (0, EuclideanSpace.single i 1))).ofLp +
        ((U q).1 * (fderivWithin ℝ U D q (0, EuclideanSpace.single i 1)).2.1 i) •
          Pi.single 0 1 +
        (((U q).1)⁻¹ * fderivWithin ℝ (fun r ↦ e.pressure ((U r).1, (U r).2.2)) D q
            (0, EuclideanSpace.single i 1)) • Pi.single i.castSucc.succ 1 := by
  simp only [materialCoefficient, stateEquiv_apply_castSucc_succ, stateEquiv_apply_zero,
    add_mulVec, smul_mulVec, one_mulVec, vecMulVec_mulVec, op_smul_eq_smul, single_dotProduct,
    one_mul, smul_smul, ← e.fderivWithin_pressure_eq_dotProduct hq hU hmem]

/-- The material left-hand side `∂ₜ V + ∑ᵢ Mⁱ(V) ∂ᵢ V` evaluated on a packed `C¹` fluid field
`V = stateEquiv n ∘ U` has components `(Bρ + ρ div v, (Bv + ρ⁻¹ ∇P)ᵢ, Bs)`. -/
private theorem material_lhs_stateEquiv {n : ℕ}
    {D : Set (ℝ × EuclideanSpace ℝ (Fin n))} {q : ℝ × EuclideanSpace ℝ (Fin n)}
    {U : ℝ × EuclideanSpace ℝ (Fin n) → ℝ × EuclideanSpace ℝ (Fin n) × ℝ}
    (hq : UniqueDiffWithinAt ℝ D q) (hU : DifferentiableWithinAt ℝ U D q)
    (hmem : ((U q).1, (U q).2.2) ∈ e.domain) :
    (fderivWithin ℝ (stateEquiv n ∘ U) D q (1, 0)).ofLp +
        ∑ i, e.materialCoefficient n i (stateEquiv n (U q)) *ᵥ
          (fderivWithin ℝ (stateEquiv n ∘ U) D q (0, EuclideanSpace.single i 1)).ofLp =
      (stateEquiv n
        ((fderivWithin ℝ U D q (1, (U q).2.1)).1 +
            (U q).1 * ∑ i, (fderivWithin ℝ U D q (0, EuclideanSpace.single i 1)).2.1 i,
          WithLp.toLp 2 fun i ↦ (fderivWithin ℝ U D q (1, (U q).2.1)).2.1 i +
            ((U q).1)⁻¹ * fderivWithin ℝ (fun r ↦ e.pressure ((U r).1, (U r).2.2)) D q
              (0, EuclideanSpace.single i 1),
          (fderivWithin ℝ U D q (1, (U q).2.1)).2.2)).ofLp := by
  have hcomp (y) : fderivWithin ℝ (stateEquiv n ∘ U) D q y =
      stateEquiv n (fderivWithin ℝ U D q y) := by rw [(stateEquiv n).comp_fderivWithin hq]; rfl
  have hB' := fderivWithin_stateEquiv_material (n := n) D q U
  simp only [hcomp, e.materialCoefficient_mulVec hq hU hmem, Finset.sum_add_distrib]
  ext k
  refine Fin.cases ?_ (fun j ↦ Fin.lastCases ?_ (fun i ↦ ?_) j) k
  · have h0 := congrFun hB' 0
    simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same,
      mul_one, Pi.single_eq_of_ne (Fin.succ_ne_zero _).symm, mul_zero, Finset.sum_const_zero,
      add_zero, ← Finset.mul_sum, stateEquiv_apply_zero] at h0 ⊢
    linarith
  · have hkli (i : Fin n) :
        (Pi.single i.castSucc.succ (1 : ℝ) : Fin (n + 2) → ℝ) (Fin.last (n + 1)) = 0 := by
      refine Pi.single_eq_of_ne ?_ _
      rw [← Fin.succ_last]
      exact (Fin.succ_injective _).ne (Fin.castSucc_lt_last i).ne'
    have hkl0 : (Pi.single (0 : Fin (n + 2)) (1 : ℝ) : Fin (n + 2) → ℝ) (Fin.last (n + 1)) = 0 :=
      Pi.single_eq_of_ne (by simp [Fin.ext_iff]) _
    have hlast := congrFun hB' (Fin.last (n + 1))
    simp only [Fin.succ_last, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      hkl0, hkli, mul_zero, Finset.sum_const_zero, add_zero, stateEquiv_apply_last] at hlast ⊢
    exact hlast
  · have hsum : (∑ l : Fin n, (((U q).1)⁻¹ *
        fderivWithin ℝ (fun r ↦ e.pressure ((U r).1, (U r).2.2)) D q
          (0, EuclideanSpace.single l 1)) *
        (Pi.single l.castSucc.succ (1 : ℝ) : Fin (n + 2) → ℝ) i.castSucc.succ) =
        ((U q).1)⁻¹ * fderivWithin ℝ (fun r ↦ e.pressure ((U r).1, (U r).2.2)) D q
          (0, EuclideanSpace.single i 1) := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro l _ hli
        have hne : i.castSucc.succ ≠ l.castSucc.succ :=
          fun h ↦ hli (Fin.castSucc_injective _ (Fin.succ_injective _ h)).symm
        simp [Pi.single_eq_of_ne hne]
      · simp
    have hi := congrFun hB' i.castSucc.succ
    simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Pi.single_eq_of_ne (Fin.succ_ne_zero _), mul_zero, Finset.sum_const_zero, add_zero, hsum,
      stateEquiv_apply_castSucc_succ] at hi ⊢
    linarith

/-- Pointwise equivalence between the quasilinear system equation on `stateEquiv n ∘ U` and the
material Euler equations on `U`. -/
private theorem quasilinearSystem_equation_iff {n : ℕ}
    {D : Set (ℝ × EuclideanSpace ℝ (Fin n))} {q : ℝ × EuclideanSpace ℝ (Fin n)}
    {U : ℝ × EuclideanSpace ℝ (Fin n) → ℝ × EuclideanSpace ℝ (Fin n) × ℝ}
    (hq : UniqueDiffWithinAt ℝ D q) (hU : DifferentiableWithinAt ℝ U D q)
    (hmem : ((U q).1, (U q).2.2) ∈ e.domain) :
    ((e.quasilinearSystem n).timeCoefficient (stateEquiv n (U q)) *ᵥ
        (fderivWithin ℝ (stateEquiv n ∘ U) D q (1, 0)).ofLp +
      ∑ i, (e.quasilinearSystem n).spaceCoefficient i (stateEquiv n (U q)) *ᵥ
        (fderivWithin ℝ (stateEquiv n ∘ U) D q (0, EuclideanSpace.single i 1)).ofLp = 0) ↔
    ((fderivWithin ℝ U D q (1, (U q).2.1)).1 =
        -(U q).1 * ∑ i, (fderivWithin ℝ U D q (0, EuclideanSpace.single i 1)).2.1 i ∧
      (∀ w : EuclideanSpace ℝ (Fin n),
        ⟪(fderivWithin ℝ U D q (1, (U q).2.1)).2.1, w⟫ =
          -((U q).1)⁻¹ * fderivWithin ℝ (fun r ↦ e.pressure ((U r).1, (U r).2.2)) D q (0, w)) ∧
      (fderivWithin ℝ U D q (1, (U q).2.1)).2.2 = 0) := by
  have hdom : stateEquiv n (U q) ∈ (e.quasilinearSystem n).domain := by simpa using hmem
  have hS := (e.quasilinearSystem n).posDef_timeCoefficient _ hdom
  have hfactor :
      (e.quasilinearSystem n).timeCoefficient (stateEquiv n (U q)) *ᵥ
          (fderivWithin ℝ (stateEquiv n ∘ U) D q (1, 0)).ofLp +
        ∑ i, (e.quasilinearSystem n).spaceCoefficient i (stateEquiv n (U q)) *ᵥ
          (fderivWithin ℝ (stateEquiv n ∘ U) D q (0, EuclideanSpace.single i 1)).ofLp =
        (e.quasilinearSystem n).timeCoefficient (stateEquiv n (U q)) *ᵥ
          ((fderivWithin ℝ (stateEquiv n ∘ U) D q (1, 0)).ofLp +
            ∑ i, e.materialCoefficient n i (stateEquiv n (U q)) *ᵥ
              (fderivWithin ℝ (stateEquiv n ∘ U) D q (0, EuclideanSpace.single i 1)).ofLp) := by
    simp_rw [← e.timeCoefficient_mul_materialCoefficient _ hdom, ← mulVec_mulVec,
      ← mulVec_sum, mulVec_add]
  rw [hfactor, ← mulVec_zero ((e.quasilinearSystem n).timeCoefficient (stateEquiv n (U q))),
    hS.mulVec_injective.eq_iff, e.material_lhs_stateEquiv hq hU hmem]
  have hzero (y : ℝ × EuclideanSpace ℝ (Fin n) × ℝ) : (stateEquiv n y).ofLp = 0 ↔ y = 0 := by
    rw [← WithLp.ofLp_zero (p := 2) (V := Fin (n + 2) → ℝ),
      (WithLp.ofLp_injective 2).eq_iff, map_eq_zero_iff _ (stateEquiv n).injective]
  rw [hzero, Prod.mk_eq_zero, Prod.mk_eq_zero]
  refine and_congr (by constructor <;> intro h <;> linarith) (and_congr ?_ Iff.rfl)
  refine ⟨fun hv w ↦ ?_, fun hv ↦ ?_⟩
  · have hcoord (i : Fin n) : (fderivWithin ℝ U D q (1, (U q).2.1)).2.1 i =
        -((U q).1)⁻¹ * fderivWithin ℝ (fun r ↦ e.pressure ((U r).1, (U r).2.2)) D q
          (0, EuclideanSpace.single i 1) := by
      have := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v i) hv
      simp only [PiLp.zero_apply] at this
      linarith
    have hw : ((0 : ℝ), w) = ∑ i, w i • ((0 : ℝ), EuclideanSpace.single i 1) := by
      rw [Prod.ext_iff]
      refine ⟨by simp [Prod.fst_sum], ?_⟩
      simpa [Prod.snd_sum, EuclideanSpace.basisFun_apply] using
        ((EuclideanSpace.basisFun (Fin n) ℝ).sum_repr w).symm
    conv_rhs => rw [hw, map_sum]
    simp only [map_smul, smul_eq_mul, Finset.mul_sum, PiLp.inner_apply, RCLike.inner_apply,
      conj_trivial, hcoord]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  · ext i
    have h := hv (EuclideanSpace.single i 1)
    simp only [EuclideanSpace.inner_single_right, one_mul, conj_trivial, PiLp.zero_apply] at h ⊢
    linarith

/-- **Equivalence of classical solutions.** A fluid field `U = (ρ, v, s)` is a classical solution of
the full compressible Euler system on `D` if and only if its packed form `stateEquiv n ∘ U` is a
classical solution of the symmetric hyperbolic system `e.quasilinearSystem n` on `D`. -/
theorem isSolution_iff_isClassicalSolution {n : ℕ}
    {D : Set (ℝ × EuclideanSpace ℝ (Fin n))}
    {U : ℝ × EuclideanSpace ℝ (Fin n) → ℝ × EuclideanSpace ℝ (Fin n) × ℝ} :
    e.IsSolution D U ↔ (e.quasilinearSystem n).IsClassicalSolution D (stateEquiv n ∘ U) := by
  constructor
  · intro h
    refine ⟨h.uniqueDiffOn, (stateEquiv n).comp_contDiffOn_iff.mpr h.contDiffOn,
      fun q hq ↦ by simpa using h.mem_domain q hq, fun q hq ↦ ?_⟩
    simp only [Function.comp_apply, quasilinearSystem_source, Pi.zero_apply, WithLp.ofLp_zero]
    exact (e.quasilinearSystem_equation_iff (h.uniqueDiffOn q hq)
      ((h.contDiffOn.differentiableOn one_ne_zero) q hq) (h.mem_domain q hq)).mpr
      ⟨h.mass q hq, h.momentum q hq, h.entropy q hq⟩
  · intro h
    have hcont : ContDiffOn ℝ 1 U D := (stateEquiv n).comp_contDiffOn_iff.mp h.contDiffOn_state
    have hmem : ∀ q ∈ D, ((U q).1, (U q).2.2) ∈ e.domain :=
      fun q hq ↦ by simpa using h.mapsTo_state hq
    have hparts (q) (hq : q ∈ D) :=
      (e.quasilinearSystem_equation_iff (h.uniqueDiffOn q hq)
        ((hcont.differentiableOn one_ne_zero) q hq) (hmem q hq)).mp
        (by simpa [quasilinearSystem_source] using h.equation q hq)
    exact ⟨h.uniqueDiffOn, hcont, hmem, fun q hq ↦ (hparts q hq).1,
      fun q hq ↦ (hparts q hq).2.1, fun q hq ↦ (hparts q hq).2.2⟩

/-- A packed field `V` is a classical solution of `e.quasilinearSystem n` on `D` if and only if its
unpacked form `(stateEquiv n).symm ∘ V` is a classical solution of the full compressible Euler
system on `D`. -/
theorem isClassicalSolution_quasilinearSystem_iff {n : ℕ}
    {D : Set (ℝ × EuclideanSpace ℝ (Fin n))}
    {V : ℝ × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 2))} :
    (e.quasilinearSystem n).IsClassicalSolution D V ↔
      e.IsSolution D ((stateEquiv n).symm ∘ V) := by
  have hcomp : stateEquiv n ∘ ((stateEquiv n).symm ∘ V) = V := by
    ext q k
    simp
  rw [e.isSolution_iff_isClassicalSolution, hcomp]

end EquationOfState

end TauCeti.CompressibleEuler

