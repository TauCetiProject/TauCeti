/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import TauCeti.Analysis.HeisenbergModel.WeilOperators
public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup
public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.NoncompactPart
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import TauCeti.Topology.Algebra.Matrix.UnitaryGroup.SecondCountable
import TauCeti.Analysis.InnerProductSpace.Euclidean.Space
import TauCeti.Analysis.Matrix.DeterminantBound.L2OpNorm
import TauCeti.Data.Matrix.Block
import TauCeti.Analysis.Complex.Circle.Basic
import TauCeti.LinearAlgebra.Matrix.Diagonal
import TauCeti.LinearAlgebra.Matrix.Diagonal.Sign
import TauCeti.LinearAlgebra.Matrix.DotProduct
import TauCeti.Analysis.SpecialFunctions.Gaussian.Accretive.Basic
import TauCeti.Analysis.SpecialFunctions.Gaussian.Reproducing
import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.MeasurePreserving
import TauCeti.Analysis.HeisenbergModel.Transport
import TauCeti.Analysis.Normed.Ring.Units
import TauCeti.MeasureTheory.Function.Lp.SMulMeasure
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Unitary
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.Basic

/-!
# The Fock model of `U(ε)`: datum, vacuum and multiplier

For a finite type `ι` and signs `ε : ι → ℤˣ`, let `U(ε)` be the unitary group of the hermitian form
`star x ⬝ᵥ diag(ε) *ᵥ y` on `ι → ℂ` (`Matrix.unitaryGroupOf (signMatrix ε)`, which is `U(p, q)` for
`p` positive and `q` negative signs). This file builds the Fock model of the Weil representation of
`U(ε)` as a reproducing model in the sense of `TauCeti.ReproducingModel`.

The Heisenberg datum on `ι → ℂ` is `β_ε(x, y) = exp ((y* ε x - x* ε y) / 2)`, the measure is
`π^{-|ι|} dx`, and the Gaussian `e(x) = exp (-|x|² / 2)` is a vacuum: with the holomorphic
coordinates `ζ(x) i = conj (x i)` for `ε i = 1` and `ζ(x) i = x i` for `ε i = -1`, a translate of
the vacuum is `β_ε(y, x) e(x - y) = e(x) e(y) exp (∑ i, conj (ζ(y) i) ζ(x) i)`, so the vacuum
identity is the Gaussian reproducing formula `TauCeti.integral_cexp_reproducing`.

The group `U(ε)` acts on `ι → ℂ` by matrices, preserving `β_ε` and the measure, and
`Δ_∞(u) = conj (det u₋₋)`, for the block `u₋₋` of `u` on the indices of sign `-1`, is a multiplier.
Its cocycle is trivial: the double integral defining it is the Gaussian `exp (-z* A z)` on
`(ι → ℂ)²` of the strictly accretive matrix `A = ½ (J* J + (1, 1 + ε; 1 - ε, 1))`,
`J = diag(h, g h)`, whose integral is `π^{2|ι|} / det A`
(`TauCeti.integral_cexp_neg_star_dotProduct_mulVec`), and `A` factors into three block matrices
whose determinants give `det A = Δ_∞(g) Δ_∞(h) Δ_∞((g h)⁻¹)`. So the Weil operators of `Δ_∞` form a
jointly continuous representation `ω_ε` of `U(ε)` on the Fock space `𝓕(ε) = M(β_ε, e)` preserving
`⟨·, ·⟩`, with `‖ω_ε(u)‖ ≤ ‖e‖ ‖u‖^{|ι|}` for the operator norm of the standard hermitian norm.

## Main definitions

* `TauCeti.Fock.unitaryGroup`: the group `U(ε)`, with topological group isomorphism
  `TauCeti.Fock.signMatrixEquiv : U(diag ε)(ℂ) ≃ₜ* U(ε)`.
* `TauCeti.Fock.indefiniteUnitaryGroupEquiv`: the topological group isomorphism `U(p, q) ≃ₜ* U(ε)`
  that sorts the indices of `ε` into the positive ones `p` and the others `q`.
* `TauCeti.Fock.blockDiagonalSubalgebra`: the algebra of block diagonal matrices for the
  sign blocks of `ε`, the centralizer of `signMatrix ε`.
* `TauCeti.Fock.diagTorus`: the diagonal torus of `U(ε)`, `diag t` for `t : ι → Circle`, with
  continuity `TauCeti.Fock.continuous_diagTorus`.
* `TauCeti.Fock.heisenbergDatum`, `TauCeti.Fock.gaussian`, `TauCeti.Fock.measure`: `β_ε`, `e` and
  `π^{-|ι|} dx`.
* `TauCeti.Fock.holomorphicCoord`: the holomorphic coordinates `ζ`.
* `TauCeti.Fock.multiplier`: the multiplier `Δ_∞`.
* `TauCeti.Fock.FockSpace`, `TauCeti.Fock.weilRep`: the Fock space `𝓕(ε)` and the Weil
  representation `ω_ε`.

## Main results

* `TauCeti.Fock.gaussian_mulVec_of_conjTranspose_mul_self`,
  `TauCeti.Fock.gaussian_mulVec_of_mem_matrixUnitaryGroup`: the Gaussian is invariant under
  matrices with orthonormal columns, in particular unitary matrices; the proof is adapted from
  Tau Ceti pull request #51036 by sqrt-of-2.
* `TauCeti.Fock.measurePreserving_mulVec_of_conjTranspose_mul_self`: a matrix with orthonormal
  columns between index sets of the same size preserves the measure `π^{-|ι|} dx`.
* `TauCeti.Fock.heisenbergDatum_mul_gaussian`, `TauCeti.Fock.isVacuum_gaussian`: the reproducing
  kernel of the Gaussian, and the Gaussian is a vacuum.
* `TauCeti.Fock.heisenbergRep_vacuum_apply_of_signMatrix_mulVec_eq`: the values
  `exp (x* y - (|x|² + |y|²) / 2)` of the translate of the vacuum by a vector `y` with `ε y = y`.
* `TauCeti.Fock.measurePreserving_holomorphicCoord`: `ζ` preserves the measure `π^{-|ι|} dx`.
* `TauCeti.Fock.toSquareBlock_inv`: for `g ∈ U(ε)`, the block of `g⁻¹` on the indices of one sign
  is the conjugate transpose of that of `g`; `TauCeti.Fock.negBlock_inv` is the case of sign `-1`.
* `TauCeti.Fock.det_toSquareBlock_transpose_inv`: for `g ∈ U(ε)`, the block of `(g⁻¹)ᵀ` on the
  indices of one sign has the conjugate determinant of that of `g`.
* `TauCeti.Fock.cocycle_multiplier`: the cocycle of `Δ_∞` is trivial, so `Δ_∞` does not vanish
  (`TauCeti.Fock.multiplier_ne_zero`).
* `TauCeti.Fock.norm_multiplier_le`, `TauCeti.Fock.norm_weilRep_le`,
  `TauCeti.Fock.continuous_weilRep`: the bounds `|Δ_∞(u)| ≤ ‖u‖^{|ι|}` and
  `‖ω_ε(u)‖ ≤ ‖e‖ ‖u‖^{|ι|}`, and the joint continuity of `ω_ε`.
* `TauCeti.Fock.weilRep_eq_integral`: the Weil operator of `g` as an integral of coherent states.
* `TauCeti.Fock.weilRep_vacuum_apply_zero`: the overlap of `ω_ε(u) e` with the vacuum is
  `(ω_ε(u) e)(0) = det(u₋₋)⁻¹`.
* `TauCeti.Fock.mem_blockDiagonalSubalgebra_iff_exists_fromBlocks`: the block diagonal matrices
  for `ε` are the matrices `diag(a, b)`, with blocks on the indices of sign `1` and `-1`.
* `TauCeti.Fock.mem_unitarySubgroup_of_signBlocks`: an element of `U(ε)` that does not mix the
  signs of `ε` is a unitary matrix.
* `Matrix.compactPart_mem_blockDiagonalSubalgebra`,
  `Matrix.compactPart_eq_self_iff_mem_blockDiagonalSubalgebra`: the `ε`-compact part of any matrix
  lies in `blockDiagonalSubalgebra ε`, and a matrix equals its own `ε`-compact part iff it lies
  there.

## Provenance

Adapted from grh-lean (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic,
PBC), file `src/Lib/Weil/Fock/Basic.lean` (`New.Fock.realHeisenberg`, `New.Fock.realVac`,
`New.Fock.posProj`, `New.Fock.holomorphicCoord`, `New.Fock.principalMinor_sign_eq_det`,
`New.Fock.realMultiplier`, `New.Fock.norm_realMultiplier_le`, `New.Fock.beta_mul_realVac`,
`New.Fock.isVacuum_realVac`, `New.Fock.realMultiplier_mul_integral_eq_one`, `New.Fock.realAction`,
`New.Fock.fockSpace`, `New.Fock.realWeil`), with `New.Fock.realWeil_vacVector_apply_zero` from
`src/Lib/Weil/Fock/PolynomialVectors.lean` and `New.Fock.norm_realWeil_le` from
`src/Lib/Weil/Fock/OscillatorPair.lean`. The vacuum identity uses Tau Ceti's Gaussian reproducing
formula in place of the source's accretive Gaussian integral.
`measurePreserving_mulVec_of_conjTranspose_mul_self` generalises the change of variables in
`New.Space.Splitting.IsAdapted.map_projReal_eq_integral_frameAt` in
`src/Lib/Weil/MixedModel/RealTheta.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from grh-lean).
`weilRep_eq_integral` is adapted from a step of `New.Fock.fockMoment_realWeil_le` in
`src/Lib/Weil/Fock/WeightedNorms.lean` of the same repository and commit.
The subalgebra `blockDiagonalSubalgebra` and the diagonal torus `diagTorus` below follow
`New.blockDiagAlg` and `New.diagTorus` in `src/Lib/DiscreteSeries/FlenstedJensen/Defs.lean`
(grh-lean at 72fead1), and `mem_blockDiagonalSubalgebra_iff_exists_fromBlocks` follows
`New.exists_eq_signBlocks` in `src/Lib/DiscreteSeries/FlenstedJensen/FlagDensities.lean` there.
`holomorphicCoord_neg_left` is adapted from the step `h_coord` of `New.map_negSource_modDatum` in
`src/Lib/Weil/DualPair/KernelLaws.lean` (grh-lean at 72fead1).
`det_negBlock_transpose` is adapted from the step `Δ_transpose` of `New.flipCoords_map_omega` in
`src/Lib/Weil/DualPair/Flip.lean` (grh-lean at 72fead1).
`diagonal_ite_eq_smul_signMatrix` is ported from `New.diagonal_sign_eq` in
`src/Lib/SiegelWeil/Tower/TestVector.lean` of the community repository at the commit above.
`toSquareBlock_inv` is adapted from `U.principalMinor_coe_inv` in
`src/Lib/General/LinearAlgebra/HermitianMatrices.lean` of the same repository and commit
(Copyright 2026 Anthropic, PBC).

## References

* V. Bargmann, *On a Hilbert space of analytic functions and an associated integral transform,
  part I*, Comm. Pure Appl. Math. 14 (1961), 187–214.
* M. Kashiwara, M. Vergne, *On the Segal–Shale–Weil representations and harmonic polynomials*,
  Invent. Math. 44 (1978), 1–48.
* R. Howe, *Transcending classical invariant theory*, J. Amer. Math. Soc. 2 (1989), 535–552.
* G. B. Folland, *Harmonic analysis in phase space*, Ann. of Math. Stud. 122 (1989), Chapter 1.
-/

public noncomputable section

open MeasureTheory Matrix Complex Finset
open scoped ComplexConjugate ComplexOrder

namespace TauCeti.Fock

variable {ι : Type*}

/-! ### Signs and the sign matrix -/

section Signs

variable {ε : ι → ℤˣ}

@[simp]
theorem sign_mul_sign (i : ι) : ((ε i : ℤ) : ℂ) * ((ε i : ℤ) : ℂ) = 1 := by
  rcases Int.units_eq_one_or (ε i) with h | h <;> simp [h]

theorem conj_sign (i : ι) : conj ((ε i : ℤ) : ℂ) = ((ε i : ℤ) : ℂ) := by
  simp

theorem norm_sign (i : ι) : ‖((ε i : ℤ) : ℂ)‖ = 1 := by
  rcases Int.units_eq_one_or (ε i) with h | h <;> simp [h]

end Signs

section SignMatrix

variable [DecidableEq ι] (ε : ι → ℤˣ)

/-- The diagonal matrix `diag(ε)` of a sign vector `ε : ι → ℤˣ`, over `ℂ`. -/
def signMatrix : Matrix ι ι ℂ := diagonal fun i ↦ ((ε i : ℤ) : ℂ)

theorem signMatrix_eq_diagonal : signMatrix ε = diagonal fun i ↦ ((ε i : ℤ) : ℂ) := (rfl)

/-- The sign matrix of the constant sign vector `1` is the identity matrix. -/
@[simp]
theorem signMatrix_one : signMatrix (1 : ι → ℤˣ) = 1 := by
  simp [signMatrix_eq_diagonal]

/-- Negating the signs negates the sign matrix. -/
@[simp]
theorem signMatrix_neg : signMatrix (-ε) = -signMatrix ε := by
  simp only [signMatrix_eq_diagonal, Pi.neg_apply, Units.val_neg, Int.cast_neg, diagonal_neg]

/-- The sign matrix of a concatenation of sign vectors is block diagonal. -/
theorem signMatrix_sumElim {ι' : Type*} [DecidableEq ι'] (ε' : ι' → ℤˣ) :
    signMatrix (Sum.elim ε ε') = fromBlocks (signMatrix ε) 0 0 (signMatrix ε') := by
  simp only [signMatrix_eq_diagonal]
  exact Matrix.diagonal_comp_sumElim (fun v : ℤˣ ↦ ((v : ℤ) : ℂ)) ε ε'

/-- The projection on the coordinates of sign `σ` is `(1 + σ S) / 2`, with `S` the matrix of the
signs. -/
theorem diagonal_ite_eq_smul_signMatrix (σ : ℤˣ) :
    diagonal (fun i ↦ if ε i = σ then (1 : ℂ) else 0) =
      (2⁻¹ : ℂ) • (1 + ((σ : ℤ) : ℂ) • signMatrix ε) := by
  ext i j
  rw [signMatrix_eq_diagonal]
  by_cases hij : i = j
  · subst hij
    obtain rfl | rfl := Int.units_eq_one_or σ <;> obtain h | h := Int.units_eq_one_or (ε i) <;>
      simp [h] <;> norm_num
  · simp [hij]

variable {ε}

@[simp]
theorem conjTranspose_signMatrix : (signMatrix ε)ᴴ = signMatrix ε := by
  simp [signMatrix]

@[simp]
theorem signMatrix_mul_signMatrix [Fintype ι] : signMatrix ε * signMatrix ε = 1 := by
  simp [signMatrix, diagonal_mul_diagonal, ← diagonal_one]

end SignMatrix

section UnitaryGroup

variable [Fintype ι] [DecidableEq ι] {ε : ι → ℤˣ}

theorem isUnit_signMatrix : IsUnit (signMatrix ε) :=
  ⟨⟨_, _, signMatrix_mul_signMatrix, signMatrix_mul_signMatrix⟩, rfl⟩

theorem signMatrix_mem_unitary : signMatrix ε ∈ unitary (Matrix ι ι ℂ) := by
  rw [signMatrix_eq_diagonal]
  exact diagonal_intCast_units_mem_unitary ε

theorem inv_signMatrix : (signMatrix ε)⁻¹ = signMatrix ε :=
  inv_eq_left_inv signMatrix_mul_signMatrix

/-- A vector supported on the coordinates of positive sign is fixed by the matrix of the signs. -/
theorem signMatrix_mulVec_eq_of_forall_eq_zero {y : ι → ℂ} (hy : ∀ i ∉ {i | ε i = 1}, y i = 0) :
    signMatrix ε *ᵥ y = y := by
  ext i
  rw [signMatrix_eq_diagonal, mulVec_diagonal]
  by_cases hi : ε i = 1
  · simp [hi]
  · simp [hy i hi]

/-! ### The unitary group, block diagonal matrices and the diagonal torus -/

variable (ε) in
/-- The unitary group `U(ε)` of the hermitian form `star x ⬝ᵥ diag(ε) *ᵥ y` on `ι → ℂ`. -/
abbrev unitaryGroup : Subgroup (GL ι ℂ) := Matrix.unitaryGroupOf (signMatrix ε)

variable (ε) in
/-- The topological group isomorphism `U(diag ε)(ℂ) ≃ₜ* U(ε)` given by
`TauCeti.Fock.signMatrix_eq_diagonal`. -/
def signMatrixEquiv :
    unitaryGroupOf (diagonal fun i ↦ ((ε i : ℤ) : ℂ)) ≃ₜ* unitaryGroup ε :=
  { MulEquiv.subgroupCongr (congrArg unitaryGroupOf (signMatrix_eq_diagonal ε)).symm with
    continuous_toFun := continuous_induced_rng.2 continuous_subtypeVal
    continuous_invFun := continuous_induced_rng.2 continuous_subtypeVal }

variable (ε) in
/-- `signMatrixEquiv` preserves the underlying matrix in `GL ι ℂ`. -/
@[simp]
theorem coe_signMatrixEquiv (u : unitaryGroupOf (diagonal fun i ↦ ((ε i : ℤ) : ℂ))) :
    (signMatrixEquiv ε u : GL ι ℂ) = u :=
  MulEquiv.subgroupCongr_apply (congrArg unitaryGroupOf (signMatrix_eq_diagonal ε)).symm u

variable (ε) in
/-- `(signMatrixEquiv ε).symm` preserves the underlying matrix in `GL ι ℂ`. -/
@[simp]
theorem coe_signMatrixEquiv_symm (u : unitaryGroup ε) :
    ((signMatrixEquiv ε).symm u : GL ι ℂ) = u :=
  MulEquiv.subgroupCongr_symm_apply (congrArg unitaryGroupOf (signMatrix_eq_diagonal ε)).symm u

omit [Fintype ι] in
variable (ε) in
/-- Sorting the indices of `ε` into the positive ones and the others turns `diag ε` into the
form `diag(1, -1)` of `U(p, q)`. -/
theorem signMatrix_eq_reindex_indefiniteDiagonal :
    signMatrix ε = reindex (Equiv.sumCompl fun i ↦ ε i = 1) (Equiv.sumCompl fun i ↦ ε i = 1)
      (LieAlgebra.Orthogonal.indefiniteDiagonal {i // ε i = 1} {i // ¬ε i = 1} ℂ) := by
  rw [LieAlgebra.Orthogonal.indefiniteDiagonal, reindex_apply, submatrix_diagonal_equiv,
    signMatrix_eq_diagonal]
  congr 1
  funext i
  rcases Int.units_eq_one_or (ε i) with hi | hi
  · simp [Equiv.sumCompl_symm_apply_of_pos (p := fun i ↦ ε i = 1) hi, hi]
  · have hi' : ¬ε i = 1 := by simp [hi]
    simp [Equiv.sumCompl_symm_apply_of_neg (p := fun i ↦ ε i = 1) hi', hi]

/-- Sorting the indices of `ε` turns a Gram matrix for `diag ε` into one for `diag(1, -1)`. -/
theorem conjTranspose_submatrix_mul_signMatrix_mul_submatrix {b : Type*}
    (X : Matrix ({i // ε i = 1} ⊕ {i // ¬ε i = 1}) b ℂ) :
    (X.submatrix (Equiv.sumCompl fun i ↦ ε i = 1).symm id)ᴴ * signMatrix ε *
        X.submatrix (Equiv.sumCompl fun i ↦ ε i = 1).symm id =
      Xᴴ * LieAlgebra.Orthogonal.indefiniteDiagonal {i // ε i = 1} {i // ¬ε i = 1} ℂ * X := by
  rw [signMatrix_eq_reindex_indefiniteDiagonal ε, reindex_apply, conjTranspose_submatrix,
    submatrix_mul_equiv, submatrix_mul_equiv, submatrix_id_id]

variable (ε) in
/-- The topological group isomorphism `U(p, q) ≃ₜ* U(ε)`, where `U(p, q)` is the unitary group of
`diag(1, -1)` for the positive indices `p` of `ε` and the others `q`, that renumbers rows and
columns by sorting the indices of `ε` (`TauCeti.Fock.signMatrix_eq_reindex_indefiniteDiagonal`). -/
def indefiniteUnitaryGroupEquiv :
    TauCeti.Matrix.indefiniteUnitaryGroup {i // ε i = 1} {i // ¬ε i = 1} ℂ ≃ₜ* unitaryGroup ε :=
  (GeneralLinearGroup.reindexContinuousMulEquiv ℂ (Equiv.sumCompl fun i ↦ ε i = 1)).ofSubgroups
    _ _ <| by
    rw [unitaryGroup, signMatrix_eq_reindex_indefiniteDiagonal,
      ← Equiv.map_reindexGL_unitaryGroupOf]
    refine congrArg (fun f ↦ Subgroup.map f _) (MonoidHom.ext fun g ↦ ?_)
    exact congrFun (GeneralLinearGroup.coe_reindexContinuousMulEquiv _) g

variable (ε) in
/-- The image of `g` under `indefiniteUnitaryGroupEquiv` is `g` with rows and columns renumbered. -/
@[simp]
theorem coe_indefiniteUnitaryGroupEquiv
    (g : TauCeti.Matrix.indefiniteUnitaryGroup {i // ε i = 1} {i // ¬ε i = 1} ℂ) :
    (indefiniteUnitaryGroupEquiv ε g : GL ι ℂ) = (Equiv.sumCompl fun i ↦ ε i = 1).reindexGL ℂ g :=
  Units.ext <| by simp [indefiniteUnitaryGroupEquiv]

variable (ε) in
/-- The image of `g` under `(indefiniteUnitaryGroupEquiv ε).symm` is `g` with rows and columns
renumbered back. -/
@[simp]
theorem coe_indefiniteUnitaryGroupEquiv_symm (g : unitaryGroup ε) :
    ((indefiniteUnitaryGroupEquiv ε).symm g : GL ({i // ε i = 1} ⊕ {i // ¬ε i = 1}) ℂ) =
      (Equiv.sumCompl fun i ↦ ε i = 1).symm.reindexGL ℂ g :=
  Units.ext <| by simp [indefiniteUnitaryGroupEquiv]

/-- For the constant sign vector `1`, `U(1)` is the unitary subgroup of `GL ι ℂ`. -/
theorem unitaryGroup_one : unitaryGroup (1 : ι → ℤˣ) = unitarySubgroup (GL ι ℂ) := by
  rw [unitaryGroup, signMatrix_one, unitaryGroupOf_one]

/-- `U(1)` is compact, being the unitary subgroup of `GL ι ℂ`. -/
instance : CompactSpace (unitaryGroup (1 : ι → ℤˣ)) :=
  isCompact_iff_compactSpace.1 <| by
    rw [unitaryGroup_one]
    exact Matrix.GeneralLinearGroup.isCompact_unitarySubgroup

/-- For `g ∈ U(ε)`, `g • x = g *ᵥ x`. -/
theorem smul_def (g : unitaryGroup ε) (x : ι → ℂ) :
    g • x = ((g : GL ι ℂ) : Matrix ι ι ℂ) *ᵥ x := rfl

/-- The algebra of complex matrices commuting with `diag ε`, that is, the block diagonal
matrices for the sign blocks of `ε`: the centralizer of the sign matrix
`TauCeti.Fock.signMatrix ε`. -/
def blockDiagonalSubalgebra (ε : ι → ℤˣ) : Subalgebra ℂ (Matrix ι ι ℂ) :=
  Subalgebra.centralizer ℂ {signMatrix ε}

/-- Definitional unfolding of `TauCeti.Fock.blockDiagonalSubalgebra`. -/
theorem blockDiagonalSubalgebra_def (ε : ι → ℤˣ) :
    blockDiagonalSubalgebra ε = Subalgebra.centralizer ℂ {signMatrix ε} := (rfl)

/-- A matrix lies in `TauCeti.Fock.blockDiagonalSubalgebra ε` if and only if it commutes with
the sign matrix `diag ε`. -/
theorem mem_blockDiagonalSubalgebra {ε : ι → ℤˣ} {x : Matrix ι ι ℂ} :
    x ∈ blockDiagonalSubalgebra ε ↔ Commute x (signMatrix ε) := by
  rw [blockDiagonalSubalgebra_def, Subalgebra.mem_centralizer_iff]
  exact ⟨fun h ↦ (h _ (Set.mem_singleton _)).symm, fun h _ hy ↦
    (Set.mem_singleton_iff.mp hy) ▸ h.symm⟩

/-- A matrix lies in `TauCeti.Fock.blockDiagonalSubalgebra ε` if and only if its entries
vanish across the sign blocks: `x i j = 0` whenever `ε i ≠ ε j`. -/
theorem mem_blockDiagonalSubalgebra_iff_apply_eq_zero {ε : ι → ℤˣ} {x : Matrix ι ι ℂ} :
    x ∈ blockDiagonalSubalgebra ε ↔ ∀ i j, ε i ≠ ε j → x i j = 0 := by
  rw [mem_blockDiagonalSubalgebra, signMatrix_eq_diagonal, Commute.symm_iff]
  refine TauCeti.commute_diagonal_iff.trans ?_
  constructor
  · intro h i j hij
    exact h i j (fun hceq ↦ hij (Units.ext (Int.cast_injective hceq)))
  · intro h i j hcast
    exact h i j (fun heq ↦ hcast (by rw [heq]))

/-- An element of `U(ε)` that does not mix the signs of `ε` is a unitary matrix. -/
theorem mem_unitarySubgroup_of_signBlocks (g : unitaryGroup ε)
    (hg : ∀ i j, ε i ≠ ε j → ((g : GL ι ℂ) : Matrix ι ι ℂ) i j = 0) :
    (g : GL ι ℂ) ∈ unitarySubgroup (GL ι ℂ) :=
  mem_unitarySubgroup_GL_iff_mem_unitaryGroup.2 <|
    (Matrix.mem_unitary_iff_commute_of_mem_unitaryGroupOf isUnit_signMatrix g.property).2 <|
      mem_blockDiagonalSubalgebra.1 (mem_blockDiagonalSubalgebra_iff_apply_eq_zero.2 hg)

/-- An element of `U(ε)` that agrees with the identity outside the negative block is a unitary
matrix. -/
theorem mem_unitarySubgroup_of_negRows (g : unitaryGroup ε)
    (hg : ∀ i j, ε i ≠ -1 ∨ ε j ≠ -1 → g.val.val i j = (1 : Matrix ι ι ℂ) i j) :
    g.val ∈ unitarySubgroup (GL ι ℂ) := by
  refine mem_unitarySubgroup_of_signBlocks g fun i j hij ↦ ?_
  have hpos : ε i ≠ -1 ∨ ε j ≠ -1 := by
    by_cases hi : ε i = -1
    · exact Or.inr (fun hj ↦ hij (hi.trans hj.symm))
    · exact Or.inl hi
  rw [hg i j hpos, Matrix.one_apply_ne (fun h ↦ hij (congrArg ε h))]

/-- A matrix is block diagonal for `ε` if and only if it is `diag(a, b)` for a matrix `a` on the
indices of sign `1` and a matrix `b` on the other indices, those of sign `-1`. -/
theorem mem_blockDiagonalSubalgebra_iff_exists_fromBlocks {ε : ι → ℤˣ}
    {x : Matrix ι ι ℂ} :
    x ∈ blockDiagonalSubalgebra ε ↔
      ∃ (a : Matrix {i // ε i = 1} {i // ε i = 1} ℂ) (b : Matrix {i // ¬ε i = 1} {i // ¬ε i = 1} ℂ),
        reindex (Equiv.sumCompl (ε · = 1)) (Equiv.sumCompl (ε · = 1)) (fromBlocks a 0 0 b) = x := by
  rw [mem_blockDiagonalSubalgebra_iff_apply_eq_zero]
  refine ⟨fun hx ↦ ⟨x.toBlock (ε · = 1) (ε · = 1), x.toBlock (¬ε · = 1) (¬ε · = 1), ?_⟩, ?_⟩
  · rw [← Equiv.eq_symm_apply]
    ext (i | i) (j | j)
    · simp
    · simpa using (hx i j fun h ↦ j.property (h ▸ i.property)).symm
    · simpa using (hx i j fun h ↦ i.property (h ▸ j.property)).symm
    · simp
  · rintro ⟨a, b, rfl⟩ i j hij
    obtain ⟨i | i, rfl⟩ := (Equiv.sumCompl (ε · = 1)).surjective i <;>
      obtain ⟨j | j, rfl⟩ := (Equiv.sumCompl (ε · = 1)).surjective j
    · exact absurd (i.property.trans j.property.symm) hij
    · simp
    · simp
    · exact absurd (((Int.units_eq_one_or _).resolve_left i.property).trans
        ((Int.units_eq_one_or _).resolve_left j.property).symm) hij

/-- Every diagonal matrix lies in `TauCeti.Fock.blockDiagonalSubalgebra ε`. -/
@[simp]
theorem diagonal_mem_blockDiagonalSubalgebra (ε : ι → ℤˣ) (d : ι → ℂ) :
    Matrix.diagonal d ∈ blockDiagonalSubalgebra ε := by
  rw [mem_blockDiagonalSubalgebra_iff_apply_eq_zero]
  intro i j hij
  exact Matrix.diagonal_apply_ne d fun h ↦ hij (congrArg ε h)

/-- A matrix unit `single i j c` with `ε i = ε j` lies in
`TauCeti.Fock.blockDiagonalSubalgebra ε`. -/
theorem single_mem_blockDiagonalSubalgebra {i j : ι} (h : ε i = ε j) (c : ℂ) :
    Matrix.single i j c ∈ blockDiagonalSubalgebra ε := by
  rw [mem_blockDiagonalSubalgebra_iff_apply_eq_zero]
  intro a b hab
  rw [Matrix.single_apply]
  split_ifs with h'
  · exact absurd (h'.1 ▸ h'.2 ▸ h) hab
  · rfl

/-- The `ε`-compact part of any matrix lies in `TauCeti.Fock.blockDiagonalSubalgebra ε`. -/
@[simp]
theorem _root_.Matrix.compactPart_mem_blockDiagonalSubalgebra (ε : ι → ℤˣ) (x : Matrix ι ι ℂ) :
    Matrix.compactPart ε x ∈ blockDiagonalSubalgebra ε := by
  rw [mem_blockDiagonalSubalgebra_iff_apply_eq_zero]
  intro i j hij
  simp [hij]

/-- A matrix equals its own `Matrix.compactPart ε` if and only if it lies in
`TauCeti.Fock.blockDiagonalSubalgebra ε`. -/
theorem _root_.Matrix.compactPart_eq_self_iff_mem_blockDiagonalSubalgebra {ε : ι → ℤˣ}
    {x : Matrix ι ι ℂ} :
    Matrix.compactPart ε x = x ↔ x ∈ blockDiagonalSubalgebra ε :=
  Matrix.compactPart_eq_self_iff.trans mem_blockDiagonalSubalgebra_iff_apply_eq_zero.symm

/-- For the sign vector `ε = 1` the block diagonal algebra is everything: the sign
matrix `diag 1` is the identity, which commutes with every matrix. -/
@[simp]
theorem blockDiagonalSubalgebra_one : blockDiagonalSubalgebra (1 : ι → ℤˣ) = ⊤ := by
  rw [eq_top_iff]
  intro x _
  rw [mem_blockDiagonalSubalgebra, signMatrix_one]
  exact Commute.one_right x

/-- The diagonal matrix `diag t` preserves the form `diag ε`: on each diagonal entry,
conjugation acts through `star (t i) * t i = 1`. -/
theorem star_diagonal_mul_signMatrix_mul_diagonal (ε : ι → ℤˣ) (t : ι → Circle) :
    star (Matrix.diagonal fun i ↦ (t i : ℂ)) * signMatrix ε *
      Matrix.diagonal (fun i ↦ (t i : ℂ)) = signMatrix ε := by
  rw [signMatrix_eq_diagonal, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
    Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  refine congrArg Matrix.diagonal (funext fun i ↦ ?_)
  simp only [Pi.star_apply]
  rw [mul_assoc, mul_left_comm, Unitary.star_mul_self_of_mem (t i).coe_mem_unitary, mul_one]

/-- The **diagonal torus**: for a tuple `t` of complex numbers of modulus one, the diagonal
matrix `diag t` as an element of the unitary group `U(ε)`, as a monoid homomorphism in `t`.
It preserves the form `diag ε` because conjugation acts on each diagonal entry by its
inverse. -/
def diagTorus (ε : ι → ℤˣ) : (ι → Circle) →* unitaryGroup ε where
  toFun t := Matrix.unitaryGroupOf.ofMatrix isUnit_signMatrix
    (Matrix.diagonal fun i ↦ (t i : ℂ)) (star_diagonal_mul_signMatrix_mul_diagonal ε t)
  map_one' := by
    ext
    simp [Matrix.unitaryGroupOf.val_ofMatrix]
  map_mul' := by
    intro s t
    apply Matrix.unitaryGroupOf.ext
    simp only [Matrix.unitaryGroupOf.val_ofMatrix, Subgroup.coe_mul, Units.val_mul,
      Matrix.diagonal_mul_diagonal, Pi.mul_apply, Circle.coe_mul]

/-- The matrix underlying `TauCeti.Fock.diagTorus ε t` is `diag t`. -/
@[simp]
theorem val_diagTorus (ε : ι → ℤˣ) (t : ι → Circle) :
    ((diagTorus ε t : GL ι ℂ) : Matrix ι ι ℂ) = Matrix.diagonal fun i ↦ (t i : ℂ) :=
  Matrix.unitaryGroupOf.val_ofMatrix _ _ _

/-- The diagonal torus map `TauCeti.Fock.diagTorus ε : (ι → Circle) →* U(ε)` is continuous. -/
@[fun_prop]
theorem continuous_diagTorus (ε : ι → ℤˣ) : Continuous (diagTorus ε) := by
  refine Continuous.subtype_mk ?_ _
  rw [(IsOpenUnits.isOpenEmbedding_unitsVal (M := Matrix ι ι ℂ)).isEmbedding.continuous_iff]
  have hdiag : Continuous fun t : ι → Circle ↦ Matrix.diagonal fun i ↦ (t i : ℂ) :=
    Continuous.matrix_diagonal
      (continuous_pi fun i ↦ continuous_subtypeVal.comp (continuous_apply i))
  exact hdiag.congr fun t ↦ (val_diagTorus ε t).symm

end UnitaryGroup

/-! ### The signed hermitian form and the Heisenberg datum -/

section HeisenbergDatum

variable [Fintype ι]

theorem star_dotProduct_signMatrix_mulVec {ε : ι → ℤˣ} [DecidableEq ι] (x y : ι → ℂ) :
    star x ⬝ᵥ signMatrix ε *ᵥ y = ∑ i, ((ε i : ℤ) : ℂ) * (conj (x i) * y i) := by
  simp only [signMatrix, mulVec_diagonal, dotProduct, Pi.star_apply, RCLike.star_def]
  exact sum_congr rfl fun i _ ↦ by ring

variable [DecidableEq ι] {ε : ι → ℤˣ}

theorem conj_star_dotProduct_signMatrix_mulVec (x y : ι → ℂ) :
    conj (star x ⬝ᵥ signMatrix ε *ᵥ y) = star y ⬝ᵥ signMatrix ε *ᵥ x := by
  simp only [star_dotProduct_signMatrix_mulVec, map_sum, map_mul, conj_sign, conj_conj]
  exact sum_congr rfl fun i _ ↦ by ring

variable (ε) in
/-- The Heisenberg datum `β_ε(x, y) = exp ((y* ε x - x* ε y) / 2)` on `ι → ℂ`, of modulus one since
the exponent is purely imaginary. -/
def heisenbergDatum : HeisenbergDatum (ι → ℂ) where
  toFun x y := cexp ((star y ⬝ᵥ signMatrix ε *ᵥ x - star x ⬝ᵥ signMatrix ε *ᵥ y) / 2)
  map_add_left' x x' y := by
    rw [← Complex.exp_add]
    congr 1
    simp only [mulVec_add, dotProduct_add, star_add, add_dotProduct]
    ring
  map_add_right' x y y' := by
    rw [← Complex.exp_add]
    congr 1
    simp only [mulVec_add, dotProduct_add, star_add, add_dotProduct]
    ring
  apply_self' x := by simp
  norm_apply' x y := by
    rw [Complex.norm_exp, ← conj_star_dotProduct_signMatrix_mulVec]
    simp
  continuous_uncurry' := by
    simp only [star_dotProduct_signMatrix_mulVec]
    fun_prop

theorem heisenbergDatum_apply (x y : ι → ℂ) :
    heisenbergDatum ε x y =
      cexp ((star y ⬝ᵥ signMatrix ε *ᵥ x - star x ⬝ᵥ signMatrix ε *ᵥ y) / 2) := (rfl)

open scoped InnerProductSpace in
/-- For any choice of signs, the commutator with the signed frequency vector scaled by
`-I / 2` is the real plane wave of frequency `t`. -/
theorem heisenbergDatum_sq_eq_exp_inner_mul_I (ε : ι → ℤˣ) (t : EuclideanSpace ℂ ι)
    (y : ι → ℂ) :
    heisenbergDatum ε y ((-I / 2) • (signMatrix ε *ᵥ t.ofLp)) ^ 2 =
      exp (⟪WithLp.toLp 2 y, t⟫_ℝ * I) := by
  rw [heisenbergDatum_apply, ← conj_star_dotProduct_signMatrix_mulVec,
    ← Complex.exp_natCast_mul, EuclideanSpace.real_inner_eq_re_inner,
    EuclideanSpace.inner_eq_star_dotProduct]
  congr 1
  rw [mulVec_smul, mulVec_mulVec, signMatrix_mul_signMatrix, one_mulVec,
    dotProduct_smul, dotProduct_comm t.ofLp, re_eq_add_conj]
  simp [map_ofNat]
  ring

open scoped InnerProductSpace in
/-- The commutator characters of the signed Fock datum detect every nonzero point. -/
theorem exists_heisenbergDatum_sq_ne_one (ε : ι → ℤˣ) (y : ι → ℂ) (hy : y ≠ 0) :
    ∃ x, heisenbergDatum ε y x ^ 2 ≠ 1 := by
  let v : EuclideanSpace ℂ ι := WithLp.toLp 2 y
  have hv : ⟪v, v⟫_ℝ ≠ 0 := inner_self_ne_zero.mpr (by simpa [v] using hy)
  let t := (Real.pi / ⟪v, v⟫_ℝ) • v
  refine ⟨_, (heisenbergDatum_sq_eq_exp_inner_mul_I ε t y).trans_ne ?_⟩
  rw [inner_smul_right, div_mul_cancel₀ _ hv, Complex.exp_pi_mul_I]
  norm_num

/-- Negating the signs conjugates the Heisenberg datum: `conj β_ε(x, y) = β_{-ε}(x, y)`. -/
theorem conj_heisenbergDatum (x y : ι → ℂ) :
    conj (heisenbergDatum ε x y) = heisenbergDatum (-ε) x y := by
  -- Conjugation swaps the arguments, and negating `ε` swaps the two terms of the exponent back.
  rw [HeisenbergDatum.conj_apply, heisenbergDatum_apply, heisenbergDatum_apply, signMatrix_neg]
  simp only [neg_mulVec, dotProduct_neg, neg_sub_neg]

end HeisenbergDatum

/-! ### The Gaussian and the normalized measure -/

section Gaussian

variable [Fintype ι]

variable (ι) in
/-- The Gaussian `e(x) = exp (-|x|² / 2)` on `ι → ℂ`, for the Euclidean norm `|x|`. -/
def gaussian (x : ι → ℂ) : ℂ := cexp (-(∑ i, (‖x i‖ : ℂ) ^ 2) / 2)

theorem gaussian_apply (x : ι → ℂ) : gaussian ι x = cexp (-(∑ i, (‖x i‖ : ℂ) ^ 2) / 2) := (rfl)

/-- The Gaussian is `1` at the origin. -/
@[simp]
theorem gaussian_zero : gaussian ι 0 = 1 := by
  simp [gaussian_apply]

/-- The modulus of the Gaussian: `|e(x)| = exp (-|x|² / 2)`. -/
theorem norm_gaussian (x : ι → ℂ) : ‖gaussian ι x‖ = Real.exp (-(∑ i, ‖x i‖ ^ 2) / 2) := by
  rw [gaussian_apply, Complex.norm_exp]
  congr 1
  simp [← ofReal_pow, -ofReal_sum]

/-- The Gaussian is positive, so it is its own modulus: `(|e(x)| : ℂ) = e(x)`. -/
@[simp]
theorem ofReal_norm_gaussian (x : ι → ℂ) : (‖gaussian ι x‖ : ℂ) = gaussian ι x := by
  rw [norm_gaussian, gaussian_apply, Complex.ofReal_exp]
  norm_cast

/-- The Gaussian `e(x) = exp (-|x|² / 2)` is inverted by `exp (|x|² / 2)`. -/
theorem cexp_mul_gaussian (x : ι → ℂ) :
    cexp ((∑ i, (‖x i‖ : ℂ) ^ 2) / 2) * gaussian ι x = 1 := by
  rw [gaussian_apply, ← Complex.exp_add, neg_div, add_neg_cancel, Complex.exp_zero]

/-- The Gaussian `e(x) = exp (-|x|² / 2)` does not vanish. -/
@[simp]
theorem gaussian_ne_zero (x : ι → ℂ) : gaussian ι x ≠ 0 :=
  right_ne_zero_of_mul_eq_one (cexp_mul_gaussian x)

/-- `conj (e(x)) e(x) = exp (-|x|²)` for the Gaussian `e`. -/
theorem conj_gaussian_mul_gaussian (x : ι → ℂ) :
    conj (gaussian ι x) * gaussian ι x = (Real.exp (-∑ i, ‖x i‖ ^ 2) : ℂ) := by
  rw [Complex.conj_mul', norm_gaussian, ← ofReal_pow, ← Real.exp_natCast_mul]
  congr 2
  ring

theorem gaussian_eq_exp_star_dotProduct (x : ι → ℂ) : gaussian ι x = cexp (-(star x ⬝ᵥ x) / 2) := by
  simp [gaussian, dotProduct, ← Complex.conj_mul']

@[fun_prop]
theorem continuous_gaussian : Continuous (gaussian ι) := by
  unfold gaussian
  fun_prop

variable (ι) in
/-- The measure `π^{-|ι|} dx` on `ι → ℂ`, for Lebesgue measure `dx`. -/
def measure : Measure (ι → ℂ) := ENNReal.ofReal ((1 / Real.pi) ^ Fintype.card ι) • volume

theorem measure_def :
    measure ι = ENNReal.ofReal ((1 / Real.pi) ^ Fintype.card ι) • volume := (rfl)

/-- Integrability for `μ = π^{-|ι|} dx` is integrability for Lebesgue measure. -/
theorem integrable_measure_iff {E : Type*} [TopologicalSpace E] [ContinuousENorm E]
    {f : (ι → ℂ) → E} : Integrable f (measure ι) ↔ Integrable f := by
  rw [measure_def, ← ENNReal.ofNNReal_toNNReal, Measure.coe_nnreal_smul,
    ← memLp_one_iff_integrable, ← memLp_one_iff_integrable]
  exact memLp_smul_measure_nnreal_iff (by positivity)

instance : (measure ι).IsAddHaarMeasure :=
  Measure.IsAddHaarMeasure.smul _ (by simp [Real.pi_pos]) ENNReal.ofReal_ne_top

private theorem gaussian_eq_exp_sum (x : ι → ℂ) :
    gaussian ι x = cexp (-∑ i, (1 / 2 : ℂ) * (‖x i‖ : ℂ) ^ 2 + ∑ i, (0 : ℂ) * x i +
      ∑ i, (0 : ℂ) * conj (x i)) := by
  simp [gaussian, ← mul_sum, div_eq_inv_mul]

theorem integrable_gaussian : Integrable (gaussian ι) (measure ι) := by
  have h := integrable_cexp_neg_sum_mul_norm_sq_add (ι := ι) (a := fun _ ↦ 1 / 2)
    (fun _ ↦ by norm_num) 0 0
  simp only [Pi.zero_apply] at h
  rw [integrable_measure_iff, funext gaussian_eq_exp_sum]
  exact h

end Gaussian

/-! ### Holomorphic coordinates -/

section HolomorphicCoord

variable {ε : ι → ℤˣ}

variable (ε) in
/-- The holomorphic coordinates `ζ(x)`: `ζ(x) i` is `conj (x i)` if `ε i = 1` and `x i` if
`ε i = -1`. -/
def holomorphicCoord (x : ι → ℂ) : ι → ℂ := fun i ↦ if ε i = 1 then conj (x i) else x i

theorem holomorphicCoord_apply (x : ι → ℂ) (i : ι) :
    holomorphicCoord ε x i = if ε i = 1 then conj (x i) else x i := (rfl)

@[simp]
theorem holomorphicCoord_apply_of_eq_one {x : ι → ℂ} {i : ι} (h : ε i = 1) :
    holomorphicCoord ε x i = conj (x i) := by
  simp [holomorphicCoord_apply, h]

@[simp]
theorem holomorphicCoord_apply_of_eq_neg_one {x : ι → ℂ} {i : ι} (h : ε i = -1) :
    holomorphicCoord ε x i = x i := by
  simp [holomorphicCoord_apply, h]

@[fun_prop]
theorem continuous_holomorphicCoord : Continuous (holomorphicCoord (ι := ι) ε) :=
  continuous_pi fun i ↦ by simp only [holomorphicCoord]; split_ifs <;> fun_prop

theorem holomorphicCoord_sub (x y : ι → ℂ) :
    holomorphicCoord ε (x - y) = holomorphicCoord ε x - holomorphicCoord ε y := by
  ext i
  simp only [holomorphicCoord, Pi.sub_apply]
  split_ifs <;> simp

@[simp]
theorem norm_holomorphicCoord_apply (x : ι → ℂ) (i : ι) : ‖holomorphicCoord ε x i‖ = ‖x i‖ := by
  simp only [holomorphicCoord]
  split_ifs <;> simp

/-- Negating the signs conjugates the holomorphic coordinates: `ζ_{-ε}(x) = conj ∘ ζ_ε(x)`. -/
theorem holomorphicCoord_neg_left (x : ι → ℂ) :
    holomorphicCoord (-ε) x = conj ∘ holomorphicCoord ε x := by
  funext i
  rcases Int.units_eq_one_or (ε i) with h | h <;> simp [h]

@[simp]
theorem holomorphicCoord_holomorphicCoord (x : ι → ℂ) :
    holomorphicCoord ε (holomorphicCoord ε x) = x := by
  ext i
  simp only [holomorphicCoord]
  split_ifs <;> simp

/-- The holomorphic coordinates `ζ` are a measurable embedding, being a measurable involution. -/
theorem measurableEmbedding_holomorphicCoord :
    MeasurableEmbedding (holomorphicCoord (ι := ι) ε) :=
  have hm : Measurable (holomorphicCoord (ι := ι) ε) := .of_eval fun i ↦ by
    simp_rw [holomorphicCoord_apply]
    split_ifs
    · exact Complex.continuous_conj.measurable.comp (measurable_pi_apply i)
    · exact measurable_pi_apply i
  (MeasurableEquiv.ofInvolutive _ holomorphicCoord_holomorphicCoord hm).measurableEmbedding

end HolomorphicCoord

section FiniteCoordinates

variable [Fintype ι] {ε : ι → ℤˣ}

/-- The holomorphic coordinates `ζ` preserve the measure `π^{-|ι|} dx`: on each coordinate `ζ` is
the identity or the complex conjugation, a linear isometry of `ℂ`. -/
theorem measurePreserving_holomorphicCoord :
    MeasurePreserving (holomorphicCoord ε) (measure ι) (measure ι) := by
  -- `ζ` acts coordinatewise, so it is a product of measure-preserving maps of `ℂ`.
  have hζ : holomorphicCoord ε = fun (x : ι → ℂ) i ↦ if ε i = 1 then conj (x i) else x i :=
    funext fun x ↦ funext fun i ↦ holomorphicCoord_apply x i
  have h : MeasurePreserving (holomorphicCoord ε) (volume : Measure (ι → ℂ)) volume := by
    rw [hζ]
    refine volume_preserving_pi (α' := fun _ : ι ↦ ℂ) (β' := fun _ : ι ↦ ℂ)
      (f := fun i (z : ℂ) ↦ if ε i = 1 then conj z else z) fun i ↦ ?_
    split_ifs
    · exact Complex.conjLIE.measurePreserving
    · exact MeasurePreserving.id _
  rw [measure_def]
  exact h.smul_measure _

/-- The Gaussian is invariant under the holomorphic coordinates: `e(ζ(x)) = e(x)`. -/
@[simp]
theorem gaussian_holomorphicCoord (x : ι → ℂ) :
    gaussian ι (holomorphicCoord ε x) = gaussian ι x := by
  simp [gaussian_apply]

/-- The phase `S(v, y) = ∑ i, conj (ζ(v) i) * ζ(y) i` is bounded by `|ι| ‖v‖ ‖y‖`, for the sup
norms. -/
theorem norm_phase_le (v y : ι → ℂ) :
    ‖∑ i, conj (holomorphicCoord ε v i) * holomorphicCoord ε y i‖ ≤
      Fintype.card ι * ‖v‖ * ‖y‖ :=
  calc ‖∑ i, conj (holomorphicCoord ε v i) * holomorphicCoord ε y i‖
      ≤ ∑ _i : ι, ‖v‖ * ‖y‖ := (norm_sum_le _ _).trans (sum_le_sum fun i _ ↦ by
        rw [norm_mul, RCLike.norm_conj, norm_holomorphicCoord_apply, norm_holomorphicCoord_apply]
        exact mul_le_mul (norm_le_pi_norm v i) (norm_le_pi_norm y i) (norm_nonneg _)
          (norm_nonneg _))
    _ = Fintype.card ι * ‖v‖ * ‖y‖ := by simp [mul_assoc]

end FiniteCoordinates

/-! ### The reproducing kernel and the Gaussian vacuum -/

section Vacuum

variable [Fintype ι] [DecidableEq ι] {ε : ι → ℤˣ}

/-- **The reproducing kernel of the Gaussian**: with `ζ` the holomorphic coordinates,
`β(y, x) e(x - y) = e(x) e(y) exp (∑ i, conj (ζ(y) i) * ζ(x) i)`. -/
theorem heisenbergDatum_mul_gaussian (x y : ι → ℂ) :
    heisenbergDatum ε y x * gaussian ι (x - y) =
      gaussian ι x * gaussian ι y *
        cexp (∑ i, conj (holomorphicCoord ε y i) * holomorphicCoord ε x i) := by
  simp only [heisenbergDatum_apply, gaussian, ← Complex.exp_add]
  congr 1
  rw [← sub_eq_zero]
  simp only [star_dotProduct_signMatrix_mulVec, sum_div, ← sum_neg_distrib, ← sum_sub_distrib,
    ← sum_add_distrib]
  refine sum_eq_zero fun i _ ↦ ?_
  simp only [holomorphicCoord, Pi.sub_apply, ← Complex.conj_mul', map_sub]
  rcases Int.units_eq_one_or (ε i) with h | h <;> simp [h] <;> ring

/-- The integrand of the vacuum identity, as a product of the exponentials of
`TauCeti.integral_cexp_reproducing`. -/
private theorem gaussian_mul_heisenbergDatum (x y z : ι → ℂ) :
    gaussian ι z * (heisenbergDatum ε z y *
        (heisenbergDatum ε (z + y) x * gaussian ι (x - (z + y)))) =
      gaussian ι y * gaussian ι x *
        cexp (∑ i, conj (holomorphicCoord ε y i) * holomorphicCoord ε x i) *
        (cexp (∑ i, -conj (holomorphicCoord ε y i) *
            (if decide (ε i = 1) then conj (z i) else z i)) *
          cexp (((1 : ℝ) : ℂ) * ∑ i, conj (if decide (ε i = 1) then conj (z i) else z i) *
            holomorphicCoord ε x i) *
          cexp (-((1 : ℝ) : ℂ) * ∑ i, (‖z i‖ : ℂ) ^ 2)) := by
  simp only [heisenbergDatum_apply, gaussian, ← Complex.exp_add]
  congr 1
  rw [← sub_eq_zero]
  simp only [star_dotProduct_signMatrix_mulVec, sum_div, ← sum_neg_distrib, ← sum_sub_distrib,
    ← sum_add_distrib, mul_sum, ofReal_one]
  refine sum_eq_zero fun i _ ↦ ?_
  simp only [holomorphicCoord, Pi.sub_apply, Pi.add_apply, ← Complex.conj_mul', map_sub, map_add]
  rcases Int.units_eq_one_or (ε i) with h | h <;> simp [h] <;> ring

/-- The Gaussian is a vacuum for `β_ε` and the measure `π^{-|ι|} dx`. -/
instance isVacuum_gaussian : (heisenbergDatum ε).IsVacuum (measure ι) (gaussian ι) where
  continuous := continuous_gaussian
  integrable := integrable_gaussian
  apply_zero := gaussian_zero
  apply_neg x := by simp [gaussian]
  conj_apply x := by rw [← ofReal_norm_gaussian, Complex.conj_ofReal]
  integral_mul_apply y x := by
    simp_rw [gaussian_mul_heisenbergDatum, integral_const_mul]
    rw [measure, integral_cexp_reproducing one_pos]
    simp [← Complex.exp_add, mul_assoc]

/-! ### Invariance under matrices with orthonormal columns -/

/-- The Gaussian is invariant under a matrix with orthonormal columns: `e(A x) = e(x)` for
`A : Matrix κ ι ℂ` with `Aᴴ A = 1`. -/
theorem gaussian_mulVec_of_conjTranspose_mul_self {κ : Type*} [Fintype κ] {A : Matrix κ ι ℂ}
    (hA : Aᴴ * A = 1) (x : ι → ℂ) : gaussian κ (A *ᵥ x) = gaussian ι x := by
  rw [gaussian_eq_exp_star_dotProduct, gaussian_eq_exp_star_dotProduct,
    ← star_dotProduct_conjTranspose_mul_mulVec, hA, one_mulVec]

/-- The Gaussian is invariant under a matrix that is unitary for the ordinary metric. -/
@[simp]
theorem gaussian_mulVec_of_mem_matrixUnitaryGroup {U : Matrix ι ι ℂ}
    (hU : U ∈ Matrix.unitaryGroup ι ℂ) (x : ι → ℂ) : gaussian ι (U *ᵥ x) = gaussian ι x :=
  gaussian_mulVec_of_conjTranspose_mul_self
    (by rw [← star_eq_conjTranspose]; exact Matrix.mem_unitaryGroup_iff'.1 hU) x

/-- A matrix with orthonormal columns between index sets of the same size carries the Fock
measure to the Fock measure: `x ↦ A x` is measure preserving for `A : Matrix κ ι ℂ` with
`Aᴴ A = 1` and `|κ| = |ι|`. -/
theorem measurePreserving_mulVec_of_conjTranspose_mul_self {κ : Type*} [Fintype κ]
    {A : Matrix κ ι ℂ} (hA : Aᴴ * A = 1) (h_card : Fintype.card κ = Fintype.card ι) :
    MeasurePreserving (A *ᵥ ·) (measure ι) (measure κ) := by
  classical
  have h_right : A * Aᴴ = 1 := (mul_eq_one_comm_of_card_eq _ _ _ h_card.symm).1 hA
  let φ : (ι → ℂ) ≃ₜ+ (κ → ℂ) :=
    { toFun := (A *ᵥ ·)
      invFun := (Aᴴ *ᵥ ·)
      left_inv y := by simp only [mulVec_mulVec, hA, one_mulVec]
      right_inv y := by simp only [mulVec_mulVec, h_right, one_mulVec]
      map_add' := mulVec_add _
      continuous_toFun := continuous_const.matrix_mulVec continuous_id
      continuous_invFun := continuous_const.matrix_mulVec continuous_id }
  exact ReproducingModel.measurePreserving_of_vacuum (φ := φ) (β := heisenbergDatum (1 : κ → ℤˣ))
    (β' := heisenbergDatum (1 : ι → ℤˣ)) (e := gaussian κ) (e' := gaussian ι) _ _
    (gaussian_mulVec_of_conjTranspose_mul_self hA)

end Vacuum

/-! ### Principal blocks indexed by sign -/

section Blocks

variable {ε : ι → ℤˣ}

variable (ε) in
/-- The block `u₋₋` of a square matrix on the indices of sign `-1`. -/
def negBlock (u : Matrix ι ι ℂ) : Matrix {i // ε i = -1} {i // ε i = -1} ℂ :=
  u.submatrix Subtype.val Subtype.val

@[simp]
theorem negBlock_apply (u : Matrix ι ι ℂ) (i j : {i // ε i = -1}) : negBlock ε u i j = u i j :=
  (rfl)

variable (ε) in
/-- The block `u₊₊` of a square matrix on the indices of sign other than `-1`, that is, of
sign `1`. -/
def posBlock (u : Matrix ι ι ℂ) : Matrix {i // ε i ≠ -1} {i // ε i ≠ -1} ℂ :=
  u.submatrix Subtype.val Subtype.val

@[simp]
theorem posBlock_apply (u : Matrix ι ι ℂ) (i j : {i // ε i ≠ -1}) : posBlock ε u i j = u i j :=
  (rfl)

variable (ε) in
/-- The block of a matrix on the indices of sign `-1` is its negative block. -/
theorem toSquareBlock_neg_one (u : Matrix ι ι ℂ) : u.toSquareBlock ε (-1) = negBlock ε u := by
  ext i j
  simp

variable (ε) in
/-- The block `u₋₋` of a positive definite matrix is positive definite, being a principal
submatrix. -/
theorem posDef_negBlock {u : Matrix ι ι ℂ} (hu : u.PosDef) : (negBlock ε u).PosDef :=
  hu.submatrix Subtype.val_injective

variable (ε) in
/-- The block `u₊₊` of a positive definite matrix is positive definite, being a principal
submatrix. -/
theorem posDef_posBlock {u : Matrix ι ι ℂ} (hu : u.PosDef) : (posBlock ε u).PosDef :=
  hu.submatrix Subtype.val_injective

end Blocks

variable [Fintype ι] [DecidableEq ι] {ε : ι → ℤˣ}

/-- Reindexing a matrix along `e` and the signs along `e` does not change the determinant of the
block on the indices of sign `-1`. -/
theorem det_negBlock_submatrix {κ : Type*} [Fintype κ] [DecidableEq κ] (e : ι ≃ κ)
    (u : Matrix ι ι ℂ) :
    (negBlock (ε ∘ e.symm) (u.submatrix e.symm e.symm)).det = (negBlock ε u).det := by
  have h_block : negBlock (ε ∘ e.symm) (u.submatrix e.symm e.symm) =
      (negBlock ε u).submatrix (e.symm.subtypeEquiv fun _ ↦ Iff.rfl)
        (e.symm.subtypeEquiv fun _ ↦ Iff.rfl) := by
    ext i j
    simp
  rw [h_block, det_submatrix_equiv_self]

/-- The block on the indices of sign `-1` of `uᵀ` has the determinant of that of `u`. -/
theorem det_negBlock_transpose (u : Matrix ι ι ℂ) : (negBlock ε uᵀ).det = (negBlock ε u).det := by
  rw [negBlock, negBlock, ← transpose_submatrix, det_transpose]

/-- The block on the indices of sign `-1` of a block-diagonal matrix `diag(A, D)`, for the
concatenated signs, has determinant `det A₋₋ · det D₋₋`. -/
theorem det_negBlock_fromBlocks {κ : Type*} [Fintype κ] [DecidableEq κ] {ε' : κ → ℤˣ}
    (A : Matrix ι ι ℂ) (D : Matrix κ κ ℂ) :
    (negBlock (Sum.elim ε ε') (fromBlocks A 0 0 D)).det =
      (negBlock ε A).det * (negBlock ε' D).det := by
  -- The indices of sign `-1` of `ι ⊕ κ` are those of `ι` followed by those of `κ`.
  have h_block : negBlock (Sum.elim ε ε') (fromBlocks A 0 0 D) =
      (fromBlocks (negBlock ε A) 0 0 (negBlock ε' D)).submatrix Equiv.subtypeSum
        Equiv.subtypeSum := by
    ext ⟨i | i, hi⟩ ⟨j | j, hj⟩ <;> rfl
  rw [h_block]
  exact (det_submatrix_equiv_self _ _).trans (det_fromBlocks_zero₂₁ _ _ _)

/-- The inverse of a signed unitary matrix is `J gᴴ J`, where `J = signMatrix ε`. -/
theorem val_inv_unitaryGroup (g : unitaryGroup ε) :
    (((g⁻¹ : unitaryGroup ε) : GL ι ℂ) : Matrix ι ι ℂ) =
      signMatrix ε * ((g : GL ι ℂ) : Matrix ι ι ℂ)ᴴ * signMatrix ε := by
  rw [Subgroup.coe_inv, val_inv_of_mem_unitaryGroupOf isUnit_signMatrix g.property, inv_signMatrix,
    star_eq_conjTranspose]

/-- The block of `g⁻¹` on the indices of one sign is the conjugate transpose of that of `g`, for
`g ∈ U(ε)`. -/
theorem toSquareBlock_inv (g : unitaryGroup ε) (σ : ℤˣ) :
    (((g⁻¹ : unitaryGroup ε) : GL ι ℂ) : Matrix ι ι ℂ).toSquareBlock ε σ =
      (((g : GL ι ℂ) : Matrix ι ι ℂ).toSquareBlock ε σ)ᴴ := by
  rw [val_inv_unitaryGroup, signMatrix_eq_diagonal]
  ext i j
  have hi : ε i = σ := i.property
  have hj : ε j = σ := j.property
  rcases Int.units_eq_one_or σ with rfl | rfl <;>
    simp [toSquareBlock_def, diagonal_mul, mul_diagonal, hi, hj]

/-- The block of `(g⁻¹)ᵀ` on the indices of one sign has the conjugate determinant of that of `g`,
for `g ∈ U(ε)`. -/
theorem det_toSquareBlock_transpose_inv (g : unitaryGroup ε) (σ : ℤˣ) :
    ((((g⁻¹ : unitaryGroup ε) : GL ι ℂ) : Matrix ι ι ℂ)ᵀ.toSquareBlock ε σ).det =
      conj (((g : GL ι ℂ) : Matrix ι ι ℂ).toSquareBlock ε σ).det := by
  have h_tr : (((g⁻¹ : unitaryGroup ε) : GL ι ℂ) : Matrix ι ι ℂ)ᵀ.toSquareBlock ε σ =
      ((((g⁻¹ : unitaryGroup ε) : GL ι ℂ) : Matrix ι ι ℂ).toSquareBlock ε σ)ᵀ := by
    ext i j
    simp [toSquareBlock_def]
  rw [h_tr, det_transpose, toSquareBlock_inv, det_conjTranspose, Complex.star_def]

/-- The negative block of `g⁻¹` is the conjugate transpose of that of `g`, for `g ∈ U(ε)`. -/
theorem negBlock_inv (g : unitaryGroup ε) :
    negBlock ε (((g⁻¹ : unitaryGroup ε) : GL ι ℂ) : Matrix ι ι ℂ) =
      (negBlock ε ((g : GL ι ℂ) : Matrix ι ι ℂ))ᴴ := by
  simpa only [toSquareBlock_neg_one] using toSquareBlock_inv g (-1)

theorem continuous_negBlock_det :
    Continuous fun g : unitaryGroup ε ↦ (negBlock ε ((g : GL ι ℂ) : Matrix ι ι ℂ)).det :=
  ((Units.continuous_val.comp continuous_subtypeVal).matrix_submatrix _ _).matrix_det

theorem measurePreserving_smul (g : unitaryGroup ε) :
    MeasurePreserving (g • · : (ι → ℂ) → ι → ℂ) (measure ι) (measure ι) := by
  simpa only [smul_def] using
    unitaryGroupOf.measurePreserving_mulVec isUnit_signMatrix g (measure ι)

/-! ### The multiplier -/

variable (ε) in
/-- The multiplier `Δ_∞(u) = conj (det u₋₋)` of `U(ε)` for `β_ε` and `π^{-|ι|} dx`. -/
def multiplier : (heisenbergDatum ε).Multiplier (measure ι) (unitaryGroup ε) where
  toFun g := conj (negBlock ε ((g : GL ι ℂ) : Matrix ι ι ℂ)).det
  apply_smul_smul g x y := by
    simp only [heisenbergDatum_apply, smul_def,
      (mem_unitaryGroupOf_iff_forall_dotProduct.mp g.property)]
  measurePreserving_smul := measurePreserving_smul
  continuous_toFun := Complex.continuous_conj.comp continuous_negBlock_det
  map_one' := by simp [negBlock, submatrix_one _ Subtype.val_injective]
  map_inv' g := by rw [negBlock_inv, det_conjTranspose, Complex.star_def]

theorem multiplier_apply (g : unitaryGroup ε) :
    multiplier ε g = conj (negBlock ε ((g : GL ι ℂ) : Matrix ι ι ℂ)).det := (rfl)

open scoped Matrix.Norms.L2Operator in
/-- `|Δ_∞(u)| ≤ ‖u‖^{|ι|}` for the operator norm of the standard hermitian norm. -/
theorem norm_multiplier_le (g : unitaryGroup ε) :
    ‖multiplier ε g‖ ≤ ‖((g : GL ι ℂ) : Matrix ι ι ℂ)‖ ^ Fintype.card ι := by
  rw [multiplier_apply, RCLike.norm_conj]
  refine (Matrix.norm_det_le_l2_opNorm_pow _).trans ?_
  calc ‖negBlock ε ((g : GL ι ℂ) : Matrix ι ι ℂ)‖ ^ Fintype.card {i // ε i = -1}
      ≤ ‖((g : GL ι ℂ) : Matrix ι ι ℂ)‖ ^ Fintype.card {i // ε i = -1} :=
        pow_le_pow_left₀ (norm_nonneg _)
          (l2_opNorm_submatrix_le _ Subtype.val_injective Subtype.val_injective) _
    _ ≤ ‖((g : GL ι ℂ) : Matrix ι ι ℂ)‖ ^ Fintype.card ι := by
      cases isEmpty_or_nonempty ι
      · simp
      · exact pow_le_pow_right₀
          (one_le_norm_val_of_mem_unitaryGroupOf signMatrix_mem_unitary g.property)
          (Fintype.card_subtype_le _)

/-! ### The cocycle is trivial -/

variable (ε) in
/-- The projection `P₊` onto the coordinates of sign `1`. -/
private def posProj : Matrix ι ι ℂ := diagonal fun i ↦ if ε i = 1 then 1 else 0

section
omit [Fintype ι]

private theorem signMatrix_eq_posProj_sub : signMatrix ε = posProj ε - (1 - posProj ε) := by
  rw [signMatrix, posProj, ← diagonal_one, diagonal_sub, diagonal_sub]
  congr 1
  funext i
  rcases Int.units_eq_one_or (ε i) with h | h <;> simp [h]

private theorem conjTranspose_posProj : (posProj ε)ᴴ = posProj ε := by
  simp [posProj]

end

private theorem posProj_mul_posProj : posProj ε * posProj ε = posProj ε := by
  simp [posProj]

variable (ε) in
/-- `P₊ + P₋ x`, for the projections `P₊` and `P₋ = 1 - P₊` onto the coordinates of sign `1` and
`-1`. -/
private def posProjAdd (x : Matrix ι ι ℂ) : Matrix ι ι ℂ := posProj ε + (1 - posProj ε) * x

/-- The determinant of `P₊ + P₋ x` is the minor of `x` on the indices of sign `-1`. -/
private theorem det_posProjAdd (x : Matrix ι ι ℂ) : (posProjAdd ε x).det = (negBlock ε x).det := by
  let e := Equiv.sumCompl fun i ↦ ε i = -1
  have h_pos (i : {i // ¬ ε i = -1}) : ε i = 1 := (Int.units_eq_one_or _).resolve_right i.property
  have h_blocks : (posProjAdd ε x).submatrix e e =
      fromBlocks (negBlock ε x) (x.submatrix Subtype.val Subtype.val) 0 1 := by
    ext (i | i) (j | j)
    · simp [e, posProjAdd, negBlock, posProj, sub_mul, diagonal_mul, diagonal_apply, i.property]
    · simp [e, posProjAdd, posProj, sub_mul, diagonal_mul, diagonal_apply, i.property]
    · have h_ne : (i : ι) ≠ j := fun h ↦ i.property (h ▸ j.property)
      simp [e, posProjAdd, posProj, sub_mul, diagonal_mul, h_pos, h_ne]
    · simp [e, posProjAdd, posProj, sub_mul, diagonal_mul, diagonal_apply, Matrix.one_apply, h_pos,
        Subtype.ext_iff]
  rw [← det_submatrix_equiv_self e, h_blocks, det_fromBlocks_zero₂₁, det_one, mul_one]

/-- `conj (det (P₊ + P₋ x)) = Δ_∞(x)`. -/
private theorem conj_det_posProjAdd (x : unitaryGroup ε) :
    conj (posProjAdd ε ((x : GL ι ℂ) : Matrix ι ι ℂ)).det = multiplier ε x := by
  rw [det_posProjAdd, multiplier_apply]

/-- `det (P₊ + P₋ x⁻¹) = Δ_∞(x)`. -/
private theorem det_posProjAdd_inv (x : unitaryGroup ε) :
    (posProjAdd ε (((x⁻¹ : unitaryGroup ε) : GL ι ℂ) : Matrix ι ι ℂ)).det = multiplier ε x := by
  rw [det_posProjAdd, negBlock_inv, det_conjTranspose, multiplier_apply, Complex.star_def]

variable (ε) in
/-- The matrix `A = ½ (J* J + (1, 1 + ε; 1 - ε, 1))`, `J = diag(h, g h)`, of the Gaussian on
`(ι → ℂ)²` whose integral is the cocycle of `Δ_∞` at `(g, h)`. -/
private def cocycleMatrix (g h : unitaryGroup ε) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ :=
  (2⁻¹ : ℂ) • ((fromBlocks ((h : GL ι ℂ) : Matrix ι ι ℂ) 0 0
      (((g * h : unitaryGroup ε) : GL ι ℂ) : Matrix ι ι ℂ))ᴴ *
      fromBlocks ((h : GL ι ℂ) : Matrix ι ι ℂ) 0 0
        (((g * h : unitaryGroup ε) : GL ι ℂ) : Matrix ι ι ℂ) +
      fromBlocks 1 (1 + signMatrix ε) (1 - signMatrix ε) 1)

/-- For `u ∈ U(ε)`, `½ (u* u + 1) = P₊ + u* P₋ u`, as `u* (P₊ - P₋) u = P₊ - P₋`. -/
private theorem two_inv_smul_conjTranspose_mul_add_one (u : unitaryGroup ε) :
    (2⁻¹ : ℂ) • ((((u : GL ι ℂ) : Matrix ι ι ℂ))ᴴ * ((u : GL ι ℂ) : Matrix ι ι ℂ) + 1) =
      posProj ε +
        (((u : GL ι ℂ) : Matrix ι ι ℂ))ᴴ * (1 - posProj ε) * ((u : GL ι ℂ) : Matrix ι ι ℂ) := by
  have hu := mem_unitaryGroupOf_iff.mp u.property
  rw [star_eq_conjTranspose, signMatrix_eq_posProj_sub] at hu
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one] at hu ⊢
  linear_combination (norm := module) (2⁻¹ : ℂ) • hu

/-- For `u ∈ U(ε)`, `½ (u* u + 1) = P₋ + u* P₊ u`, as `u* (P₊ - P₋) u = P₊ - P₋`. -/
private theorem two_inv_smul_conjTranspose_mul_add_one' (u : unitaryGroup ε) :
    (2⁻¹ : ℂ) • ((((u : GL ι ℂ) : Matrix ι ι ℂ))ᴴ * ((u : GL ι ℂ) : Matrix ι ι ℂ) + 1) =
      (1 - posProj ε) +
        (((u : GL ι ℂ) : Matrix ι ι ℂ))ᴴ * posProj ε * ((u : GL ι ℂ) : Matrix ι ι ℂ) := by
  have hu := mem_unitaryGroupOf_iff.mp u.property
  rw [star_eq_conjTranspose, signMatrix_eq_posProj_sub] at hu
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one] at hu ⊢
  linear_combination (norm := module) (-2⁻¹ : ℂ) • hu

/-- The blocks of the cocycle matrix, by the unitarity of `h` and `k = g h`:
`A = (P₊ + h* P₋ h, P₊; P₋, P₋ + k* P₊ k)`. -/
private theorem cocycleMatrix_eq_fromBlocks (g h : unitaryGroup ε) :
    cocycleMatrix ε g h = fromBlocks
      (posProj ε +
        (((h : GL ι ℂ) : Matrix ι ι ℂ))ᴴ * (1 - posProj ε) * ((h : GL ι ℂ) : Matrix ι ι ℂ))
      (posProj ε) (1 - posProj ε)
      ((1 - posProj ε) + (((g * h : unitaryGroup ε) : GL ι ℂ) : Matrix ι ι ℂ)ᴴ * posProj ε *
        (((g * h : unitaryGroup ε) : GL ι ℂ) : Matrix ι ι ℂ)) := by
  rw [← two_inv_smul_conjTranspose_mul_add_one, ← two_inv_smul_conjTranspose_mul_add_one',
    cocycleMatrix, fromBlocks_conjTranspose, fromBlocks_multiply, fromBlocks_add, fromBlocks_smul,
    signMatrix_eq_posProj_sub]
  simp only [conjTranspose_zero, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
  congr 1 <;> module

/-- The cocycle matrix factors as `X* M Y` with `T x = P₊ + P₋ x`, `k = g h` and
`X = (T h, P₋; 0, T k⁻¹ k)`, `M = (P₊, -P₋; 1, 1)`, `Y = (1, 1; -T h, -T h + T g⁻¹ k)`:
indeed `M Y = (T h, P₊; P₋ (1 - h), P₋ + P₊ k)`. -/
private theorem cocycleMatrix_eq_mul (g h : unitaryGroup ε) :
    cocycleMatrix ε g h =
      (fromBlocks (posProjAdd ε ((h : GL ι ℂ) : Matrix ι ι ℂ)) (1 - posProj ε) 0
          (posProjAdd ε ((((g * h)⁻¹ : unitaryGroup ε) : GL ι ℂ) : Matrix ι ι ℂ) *
            (((g * h : unitaryGroup ε) : GL ι ℂ) : Matrix ι ι ℂ)))ᴴ *
        fromBlocks (posProj ε) (posProj ε - 1) 1 1 *
        fromBlocks 1 1 (-posProjAdd ε ((h : GL ι ℂ) : Matrix ι ι ℂ))
          (-posProjAdd ε ((h : GL ι ℂ) : Matrix ι ι ℂ) +
            posProjAdd ε (((g⁻¹ : unitaryGroup ε) : GL ι ℂ) : Matrix ι ι ℂ) *
              (((g * h : unitaryGroup ε) : GL ι ℂ) : Matrix ι ι ℂ)) := by
  have hPP (x : Matrix ι ι ℂ) : posProj ε * (posProj ε * x) = posProj ε * x := by
    rw [← Matrix.mul_assoc, posProj_mul_posProj]
  have hGK : (((g⁻¹ : unitaryGroup ε) : GL ι ℂ) : Matrix ι ι ℂ) *
      (((g * h : unitaryGroup ε) : GL ι ℂ) : Matrix ι ι ℂ) = ((h : GL ι ℂ) : Matrix ι ι ℂ) := by
    rw [← Units.val_mul, ← Subgroup.coe_mul, inv_mul_cancel_left]
  have hKK : ((((g * h : unitaryGroup ε) : GL ι ℂ) : Matrix ι ι ℂ))ᴴ *
      (((((g * h)⁻¹ : unitaryGroup ε) : GL ι ℂ) : Matrix ι ι ℂ))ᴴ = 1 := by
    rw [← conjTranspose_mul, ← Units.val_mul, ← Subgroup.coe_mul, inv_mul_cancel]
    simp
  rw [cocycleMatrix_eq_fromBlocks, fromBlocks_conjTranspose, fromBlocks_multiply,
    fromBlocks_multiply]
  simp only [posProjAdd, conjTranspose_add, conjTranspose_mul, conjTranspose_sub, conjTranspose_one,
    conjTranspose_zero, conjTranspose_posProj, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub,
    Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, Matrix.zero_mul, Matrix.mul_neg,
    Matrix.mul_assoc, hPP, hGK, hKK, posProj_mul_posProj]
  congr 1 <;> abel

/-- The determinant of the cocycle matrix is `Δ_∞(g) Δ_∞(h) Δ_∞((g h)⁻¹)`. -/
private theorem det_cocycleMatrix (g h : unitaryGroup ε) :
    (cocycleMatrix ε g h).det = multiplier ε g * multiplier ε h * multiplier ε (g * h)⁻¹ := by
  set k : unitaryGroup ε := g * h
  have h_det_k : conj (((k : GL ι ℂ) : Matrix ι ι ℂ)).det * (((k : GL ι ℂ) : Matrix ι ι ℂ)).det =
      1 := by
    rw [conj_mul', norm_det_eq_one_of_mem_unitaryGroupOf isUnit_signMatrix k.property]
    simp
  have h_middle : posProj ε - (posProj ε - 1) * 1 = 1 := by simp
  rw [cocycleMatrix_eq_mul, det_mul, det_mul, det_conjTranspose, det_fromBlocks_zero₂₁,
    det_fromBlocks_one₂₂, det_fromBlocks_one₁₁, h_middle, Matrix.mul_one, sub_neg_eq_add,
    neg_add_cancel_comm, det_one, det_mul, det_mul, Complex.star_def, map_mul, map_mul,
    conj_det_posProjAdd, conj_det_posProjAdd, det_posProjAdd_inv]
  linear_combination (multiplier ε g * multiplier ε h * multiplier ε k⁻¹) * h_det_k

/-- The quadratic form of the Gaussian integrand of the cocycle is strictly accretive. -/
private theorem isStrictlyAccretive_cocycleMatrix (g h : unitaryGroup ε) :
    (cocycleMatrix ε g h).IsStrictlyAccretive := by
  set J : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ := fromBlocks ((h : GL ι ℂ) : Matrix ι ι ℂ) 0 0
    (((g * h : unitaryGroup ε) : GL ι ℂ) : Matrix ι ι ℂ)
  set C : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ := fromBlocks 1 1 0 0
  have h_add : cocycleMatrix ε g h + (cocycleMatrix ε g h)ᴴ = Jᴴ * J + Cᴴ * C := by
    simp only [cocycleMatrix, J, C, conjTranspose_smul, conjTranspose_add, conjTranspose_mul,
      conjTranspose_conjTranspose, fromBlocks_conjTranspose, conjTranspose_one, conjTranspose_zero,
      conjTranspose_sub, conjTranspose_signMatrix, fromBlocks_multiply, fromBlocks_add,
      fromBlocks_smul, star_inv₀, star_ofNat, Matrix.mul_one, Matrix.mul_zero,
      Matrix.zero_mul, add_zero, zero_add, fromBlocks_inj]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> module
  rw [isStrictlyAccretive_iff_posDef, h_add]
  refine (PosDef.conjTranspose_mul_self J ?_).add_posSemidef (posSemidef_conjTranspose_mul_self C)
  rw [mulVec_injective_iff_isUnit, isUnit_iff_isUnit_det]
  simpa [J, det_fromBlocks_zero₂₁] using
    ⟨(isUnits_det_units (h : GL ι ℂ)).ne_zero, (isUnits_det_units (g : GL ι ℂ)).ne_zero,
      (isUnits_det_units (h : GL ι ℂ)).ne_zero⟩

/-- The integrand of the cocycle is the Gaussian `exp (-z* A z)` of `z = (x, y)`. -/
private theorem cocycle_integrand (g h : unitaryGroup ε) (x y : ι → ℂ) :
    gaussian ι (h • x) * gaussian ι ((g * h) • y) * heisenbergDatum ε x y * gaussian ι (x + y) =
      cexp (-(star (Sum.elim x y) ⬝ᵥ cocycleMatrix ε g h *ᵥ (Sum.elim x y - 0))) := by
  simp only [gaussian_eq_exp_star_dotProduct, heisenbergDatum_apply, smul_def, ← Complex.exp_add]
  congr 1
  simp only [cocycleMatrix, sub_zero, fromBlocks_conjTranspose, fromBlocks_multiply,
    Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, conjTranspose_zero, fromBlocks_add,
    smul_mulVec, fromBlocks_mulVec, Function.star_sumElim, sumElim_dotProduct_sumElim, add_mulVec,
    sub_mulVec, one_mulVec, dotProduct_add, dotProduct_sub, dotProduct_smul, star_add,
    add_dotProduct, Sum.elim_comp_inl, Sum.elim_comp_inr, star_dotProduct_conjTranspose_mul_mulVec,
    smul_eq_mul]
  ring

/-- **The cocycle of `Δ_∞` is trivial**: for `g, h ∈ U(ε)`,
`Δ_∞(g) Δ_∞(h) Δ_∞((gh)⁻¹) ∫∫ e(hx) e(ghy) β_ε(x, y) e(x + y) dμ(x) dμ(y) = 1`. -/
theorem cocycle_multiplier (g h : unitaryGroup ε) :
    (multiplier ε).cocycle (gaussian ι) g h = 1 := by
  set A := cocycleMatrix ε g h
  have hA : A.IsStrictlyAccretive := isStrictlyAccretive_cocycleMatrix g h
  have h_det : A.det = multiplier ε g * multiplier ε h * multiplier ε (g * h)⁻¹ :=
    det_cocycleMatrix g h
  have h_gauss := integral_cexp_neg_star_dotProduct_mulVec hA 0
  -- Write the Gaussian integral over `ι ⊕ ι → ℂ` as an iterated integral.
  have h_int : Integrable (fun z : ι ⊕ ι → ℂ ↦ cexp (-(star z ⬝ᵥ A *ᵥ (z - 0)))) :=
    .of_integral_ne_zero (by
      rw [h_gauss]
      exact mul_ne_zero (by simp [Real.pi_ne_zero]) (inv_ne_zero hA.det_ne_zero))
  have h_mp := volume_measurePreserving_sumPiEquivProdPi_symm fun _ : ι ⊕ ι ↦ ℂ
  have h_symm (x y : ι → ℂ) :
      (MeasurableEquiv.sumPiEquivProdPi fun _ : ι ⊕ ι ↦ ℂ).symm (x, y) = Sum.elim x y := by
    ext (i | i) <;> rfl
  have h_int' : Integrable (fun p ↦ cexp (-(star ((MeasurableEquiv.sumPiEquivProdPi
      fun _ : ι ⊕ ι ↦ ℂ).symm p) ⬝ᵥ A *ᵥ ((MeasurableEquiv.sumPiEquivProdPi
        fun _ : ι ⊕ ι ↦ ℂ).symm p - 0)))) (volume.prod volume) :=
    (h_mp.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).mpr h_int
  rw [← h_mp.integral_comp', Measure.volume_eq_prod, integral_prod _ h_int'] at h_gauss
  simp only [h_symm] at h_gauss
  rw [HeisenbergDatum.Multiplier.cocycle_def]
  simp_rw [cocycle_integrand, measure_def, integral_smul_measure]
  rw [integral_smul, h_gauss, ← h_det, ENNReal.toReal_ofReal (by positivity), Fintype.card_sum]
  have hd := hA.det_ne_zero
  generalize A.det = d at hd ⊢
  simp only [Complex.real_smul, ofReal_pow, ofReal_div, ofReal_one]
  field_simp
  rw [one_div, inv_pow, inv_pow, ← pow_mul, ← mul_two]
  exact inv_mul_cancel₀ (pow_ne_zero _ (by exact_mod_cast Real.pi_ne_zero))

/-- `Δ_∞(g) ≠ 0` for `g ∈ U(ε)`, since the cocycle of `Δ_∞` is trivial. -/
theorem multiplier_ne_zero (g : unitaryGroup ε) : multiplier ε g ≠ 0 := by
  intro hzero
  have h := cocycle_multiplier (ε := ε) g 1
  simp [HeisenbergDatum.Multiplier.cocycle_def, hzero] at h

/-! ### The Fock space and the Weil representation -/

variable (ε) in
/-- The *Fock space* `𝓕(ε) = M(β_ε, e)`: the integrable functions on `ι → ℂ` reproduced by twisted
convolution with the Gaussian, with the `L¹` norm for `π^{-|ι|} dx`. -/
abbrev FockSpace : Type _ := ReproducingModel (heisenbergDatum ε) (measure ι) (gaussian ι)

/-- If `ε y = y`, the translate `ϱ(y) e` of the vacuum has the value
`exp (x* y - (|x|² + |y|²) / 2)` at `x`. -/
theorem heisenbergRep_vacuum_apply_of_signMatrix_mulVec_eq {y : ι → ℂ}
    (hy : signMatrix ε *ᵥ y = y) (x : ι → ℂ) :
    (ReproducingModel.heisenbergRep y ReproducingModel.vacuum : FockSpace ε) x =
      cexp (star x ⬝ᵥ y - (star x ⬝ᵥ x + star y ⬝ᵥ y) / 2) := by
  have h : star y ⬝ᵥ signMatrix ε *ᵥ x = star y ⬝ᵥ x := by
    rw [dotProduct_mulVec, ← conjTranspose_signMatrix, ← star_mulVec, hy]
  rw [ReproducingModel.heisenbergRep_apply, ReproducingModel.vacuum_apply,
    gaussian_eq_exp_star_dotProduct, heisenbergDatum_apply, hy, h, ← Complex.exp_add]
  congr 1
  simp only [star_sub, sub_dotProduct, dotProduct_sub]
  ring

variable (ε) in
/-- The *Weil representation* `ω_ε` of `U(ε)` on the Fock space, the Weil representation of the
multiplier `Δ_∞`, whose cocycle is trivial. It preserves `⟨·, ·⟩`
(`TauCeti.ReproducingModel.innerSL_weilRep`) and moves the Heisenberg operators
(`TauCeti.ReproducingModel.weilRep_heisenbergRep`). -/
abbrev weilRep : unitaryGroup ε →* FockSpace ε →L[ℂ] FockSpace ε :=
  ReproducingModel.weilRep (gaussian ι) (multiplier ε) cocycle_multiplier

open scoped Matrix.Norms.L2Operator in
/-- `‖ω_ε(u)‖ ≤ ‖e‖ ‖u‖^{|ι|}` for the operator norm of the standard hermitian norm. -/
theorem norm_weilRep_le (g : unitaryGroup ε) :
    ‖weilRep ε g‖ ≤ ‖(ReproducingModel.vacuum : FockSpace ε)‖ *
        ‖((g : GL ι ℂ) : Matrix ι ι ℂ)‖ ^ Fintype.card ι :=
  (ReproducingModel.norm_weilRep_le _ _ _).trans
    (mul_le_mul_of_nonneg_left (norm_multiplier_le g) (norm_nonneg _))

/-- The Weil representation of `U(ε)` is jointly continuous. -/
theorem continuous_weilRep :
    Continuous fun p : unitaryGroup ε × FockSpace ε ↦ weilRep ε p.1 p.2 :=
  ReproducingModel.continuous_weilRep _ _

/-- The Weil operator as an integral: `ω(g) v = Δ_∞(g) ∫ v(y) ϱ(g y) e dμ(y)`. -/
theorem weilRep_eq_integral (g : unitaryGroup ε) (v : FockSpace ε) :
    weilRep ε g v = multiplier ε g • ∫ y, v y •
      ReproducingModel.heisenbergRep (g • y) ReproducingModel.vacuum ∂measure ι := by
  rw [ReproducingModel.weilRep_apply_eq, ReproducingModel.weilOp_apply_eq,
    HeisenbergDatum.Representation.integrated_apply]
  simp only [HeisenbergDatum.Representation.twist_apply]

/-- The overlap of `ω_ε(u) e` with the vacuum is the inverse of the determinant of the block
`u₋₋` of `u` on the coordinates of sign `-1`. -/
@[simp]
theorem weilRep_vacuum_apply_zero (u : unitaryGroup ε) :
    weilRep ε u ReproducingModel.vacuum 0 = (negBlock ε ((u : GL ι ℂ) : Matrix ι ι ℂ)).det⁻¹ := by
  have h := ReproducingModel.conj_mul_weilRep_vacuum_apply_zero (multiplier ε) u
    cocycle_multiplier
  rw [multiplier_apply, conj_conj] at h
  exact eq_inv_of_mul_eq_one_right h

end TauCeti.Fock
