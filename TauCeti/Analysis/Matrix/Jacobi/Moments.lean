/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.Jacobi.Basic
public import TauCeti.Probability.Distributions.Dirichlet.Density
public import TauCeti.Analysis.Calculus.FDeriv.PartialDerivatives
public import TauCeti.Data.Fin.Interleave
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import TauCeti.Algebra.BigOperators.Fin.PrefixProducts
import TauCeti.Analysis.Matrix.Jacobi.Reconstruction
import TauCeti.Topology.Order.FiniteFamily

/-!
# The Jacobi moment map and spectral chart bijection

This file constructs the coordinate equivalences, moment maps, and triangular Jacobian for real
Jacobi matrices with strictly positive subdiagonal entries:

* `TauCeti.jacobiCoordEquiv` and `TauCeti.jacobiSpectralCoordEquiv` package the tridiagonal entries
  `(a, b)` and the spectral chart coordinates `(lam, q')` into `Fin (2 * n + 1) → ℝ` while
  preserving Lebesgue measure.
* `TauCeti.jacobiMomentMap` sends interleaved tridiagonal coordinates `(a 0, b 0, …, a n)` to
  the moment vector `r ↦ (J ^ (r + 1)) 0 0`. Its `(r, j)` partial derivatives vanish for `r < j`.
  The diagonal entries equal `(∏ m < k, b m) ^ 2` at `(2 * k, 2 * k)` and
  `2 * (∏ m < k, b m) ^ 2 * b k` at `(2 * k + 1, 2 * k + 1)`.
  The matrix-level triangularity and diagonal formulas are exposed by
  `TauCeti.isLowerTriangular_toMatrix'_fderiv_jacobiMomentMap`,
  `TauCeti.toMatrix'_fderiv_jacobiMomentMap_apply_even`, and
  `TauCeti.toMatrix'_fderiv_jacobiMomentMap_apply_odd`; these determinant calculations prove
  `TauCeti.det_fderiv_jacobiMomentMap`. Injectivity on `b > 0`
  (`TauCeti.injOn_jacobiMomentMap`) follows by recursively solving each moment for its leading
  coordinate: it is linear in `a k` and quadratic in `b k`.
* Combining injectivity of the Jacobi moment map with the spectral reconstruction theorem from
  `TauCeti.Analysis.Matrix.Jacobi.Reconstruction` shows that `TauCeti.jacobiSpectralChart` maps
  `TauCeti.jacobiDomain n` bijectively onto `TauCeti.jacobiSpectralDomain n`, and that
  `TauCeti.jacobiSpectralMomentMap` is injective on
  `TauCeti.jacobiSpectralCoordEquiv n '' TauCeti.jacobiSpectralDomain n`, with the same moment-map
  image as `TauCeti.jacobiMomentMap n` on
  `TauCeti.jacobiCoordEquiv n '' TauCeti.jacobiDomain n`.

This module extracts and adapts the formalization from
[TauCetiProject/TauCeti#43456](https://github.com/TauCetiProject/TauCeti/pull/43456).

## References

* I. Dumitriu and A. Edelman, *Matrix models for beta ensembles*, J. Math. Phys. 43 (2002),
  5830–5847.
* G. W. Anderson, A. Guionnet, and O. Zeitouni, *An Introduction to Random Matrices*, Cambridge
  University Press, 2010, §4.5.1.
-/

public section

noncomputable section

open Matrix MeasureTheory Set TauCeti.Probability

namespace TauCeti

/-! ### Coordinate equivalences and domains -/

/-- Index equivalence `Fin (n + 1) ⊕ {i // i ≠ Fin.last n} ≃ Fin (2 * n + 1)`, placing
eigenvalue indices at `0, …, n` and spectral chart weight indices at `n + 1, …, 2 * n`. -/
def jacobiSpectralCoordIndexEquiv (n : ℕ) :
    Fin (n + 1) ⊕ {i : Fin (n + 1) // i ≠ Fin.last n} ≃ Fin (2 * n + 1) :=
  (Equiv.sumCongr (Equiv.refl _) (finSuccAboveEquiv (Fin.last n)).symm).trans
    (finSumFinEquiv.trans (finCongr (by omega)))

/-- Coordinate index of a nonterminal Dirichlet weight in `jacobiSpectralCoordEquiv n`. -/
def jacobiSpectralCoordWeightIndex (n : ℕ)
    (j : {i : Fin (n + 1) // i ≠ Fin.last n}) :
    Fin (2 * n + 1) :=
  ⟨n + 1 + j.val.val, by
    have hj : j.val.val < n := Fin.lt_last_iff_ne_last.mpr j.property
    omega⟩

@[simp]
theorem jacobiSpectralCoordWeightIndex_val (n : ℕ)
    (j : {i : Fin (n + 1) // i ≠ Fin.last n}) :
    (jacobiSpectralCoordWeightIndex n j).val = n + 1 + j.val.val := by
  simp [jacobiSpectralCoordWeightIndex]

/-- The left block of `jacobiSpectralCoordIndexEquiv` indexes eigenvalue coordinates. -/
@[simp]
theorem jacobiSpectralCoordIndexEquiv_inl (n : ℕ) (k : Fin (n + 1)) :
    jacobiSpectralCoordIndexEquiv n (.inl k) = ⟨k.val, by omega⟩ := by
  ext
  simp [jacobiSpectralCoordIndexEquiv, finSumFinEquiv]

/-- The right block of `jacobiSpectralCoordIndexEquiv` indexes spectral weights. -/
@[simp]
theorem jacobiSpectralCoordIndexEquiv_inr (n : ℕ)
    (j : {i : Fin (n + 1) // i ≠ Fin.last n}) :
    jacobiSpectralCoordIndexEquiv n (.inr j) = jacobiSpectralCoordWeightIndex n j := by
  ext
  simp [jacobiSpectralCoordIndexEquiv, jacobiSpectralCoordWeightIndex, finSumFinEquiv,
    finSuccAboveEquiv_symm_apply_last]

/-- Volume-preserving measurable equivalence interleaving `(a, b)` into `Fin (2 * n + 1) → ℝ`. -/
def jacobiCoordEquiv (n : ℕ) :
    (Fin (n + 1) → ℝ) × (Fin n → ℝ) ≃ᵐ (Fin (2 * n + 1) → ℝ) :=
  (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin (n + 1) ⊕ Fin n => ℝ)).symm.trans
    (MeasurableEquiv.piCongrLeft (fun _ : Fin (2 * n + 1) => ℝ)
      (finSuccSumFinInterleaveEquiv n))

/-- Volume-preserving measurable equivalence concatenating `(lam, q')` into
`Fin (2 * n + 1) → ℝ`. -/
def jacobiSpectralCoordEquiv (n : ℕ) :
    (Fin (n + 1) → ℝ) × ({i : Fin (n + 1) // i ≠ Fin.last n} → ℝ) ≃ᵐ (Fin (2 * n + 1) → ℝ) :=
  (MeasurableEquiv.sumPiEquivProdPi
    (fun _ : Fin (n + 1) ⊕ {i : Fin (n + 1) // i ≠ Fin.last n} => ℝ)).symm.trans
    (MeasurableEquiv.piCongrLeft (fun _ : Fin (2 * n + 1) => ℝ) (jacobiSpectralCoordIndexEquiv n))

/-- Even coordinates of `jacobiCoordEquiv n (a, b)` recover the diagonal entries `a`. -/
@[simp]
theorem jacobiCoordEquiv_apply_even (n : ℕ) (a : Fin (n + 1) → ℝ) (b : Fin n → ℝ)
    (k : Fin (n + 1)) :
    jacobiCoordEquiv n (a, b) ⟨2 * k.val, by omega⟩ = a k := by
  have hindex : finSuccSumFinInterleaveEquiv n (.inl k) = ⟨2 * k.val, by omega⟩ :=
    Fin.ext (val_finSuccSumFinInterleaveEquiv_inl k)
  rw [← hindex]
  simp [jacobiCoordEquiv, MeasurableEquiv.trans_apply, MeasurableEquiv.piCongrLeft,
    MeasurableEquiv.sumPiEquivProdPi]

/-- Odd coordinates of `jacobiCoordEquiv n (a, b)` recover the subdiagonal entries `b`. -/
@[simp]
theorem jacobiCoordEquiv_apply_odd (n : ℕ) (a : Fin (n + 1) → ℝ) (b : Fin n → ℝ) (k : Fin n) :
    jacobiCoordEquiv n (a, b) ⟨2 * k.val + 1, by omega⟩ = b k := by
  have hindex : finSuccSumFinInterleaveEquiv n (.inr k) = ⟨2 * k.val + 1, by omega⟩ :=
    Fin.ext (val_finSuccSumFinInterleaveEquiv_inr k)
  rw [← hindex]
  simp [jacobiCoordEquiv, MeasurableEquiv.trans_apply, MeasurableEquiv.piCongrLeft,
    MeasurableEquiv.sumPiEquivProdPi]

/-- The diagonal component of `(jacobiCoordEquiv n).symm x` reads the even entries of `x`. -/
@[simp]
theorem jacobiCoordEquiv_symm_fst (n : ℕ) (x : Fin (2 * n + 1) → ℝ) (k : Fin (n + 1)) :
    ((jacobiCoordEquiv n).symm x).1 k = x ⟨2 * k.val, by omega⟩ := by
  have hx := congrFun ((jacobiCoordEquiv n).apply_symm_apply x) ⟨2 * k.val, by omega⟩
  rw [← hx]
  exact (jacobiCoordEquiv_apply_even n _ _ k).symm

/-- The subdiagonal component of `(jacobiCoordEquiv n).symm x` reads the odd entries of `x`. -/
@[simp]
theorem jacobiCoordEquiv_symm_snd (n : ℕ) (x : Fin (2 * n + 1) → ℝ) (k : Fin n) :
    ((jacobiCoordEquiv n).symm x).2 k = x ⟨2 * k.val + 1, by omega⟩ := by
  have hx := congrFun ((jacobiCoordEquiv n).apply_symm_apply x) ⟨2 * k.val + 1, by omega⟩
  rw [← hx]
  exact (jacobiCoordEquiv_apply_odd n _ _ k).symm

/-- The first `n + 1` coordinates of `jacobiSpectralCoordEquiv n (lam, q')` recover `lam`. -/
@[simp]
theorem jacobiSpectralCoordEquiv_apply_left (n : ℕ) (lam : Fin (n + 1) → ℝ)
    (q' : {i : Fin (n + 1) // i ≠ Fin.last n} → ℝ) (k : Fin (n + 1)) :
    jacobiSpectralCoordEquiv n (lam, q') ⟨k.val, by omega⟩ = lam k := by
  simpa [jacobiSpectralCoordEquiv, MeasurableEquiv.trans_apply, MeasurableEquiv.coe_piCongrLeft,
    MeasurableEquiv.coe_sumPiEquivProdPi_symm]
    using Equiv.piCongrLeft_sumInl (fun _ : Fin (2 * n + 1) => ℝ)
      (jacobiSpectralCoordIndexEquiv n) lam q' k

/-- The last `n` coordinates of `jacobiSpectralCoordEquiv n (lam, q')` recover `q'`. -/
@[simp]
theorem jacobiSpectralCoordEquiv_apply_right (n : ℕ) (lam : Fin (n + 1) → ℝ)
    (q' : {i : Fin (n + 1) // i ≠ Fin.last n} → ℝ) (j : {i : Fin (n + 1) // i ≠ Fin.last n}) :
    jacobiSpectralCoordEquiv n (lam, q') (jacobiSpectralCoordWeightIndex n j) = q' j := by
  simpa [jacobiSpectralCoordEquiv, MeasurableEquiv.trans_apply, MeasurableEquiv.coe_piCongrLeft,
    MeasurableEquiv.coe_sumPiEquivProdPi_symm]
    using Equiv.piCongrLeft_sumInr (fun _ : Fin (2 * n + 1) => ℝ)
      (jacobiSpectralCoordIndexEquiv n) lam q' j

/-- The eigenvalue component of `(jacobiSpectralCoordEquiv n).symm y`
reads the first `n + 1` entries. -/
@[simp]
theorem jacobiSpectralCoordEquiv_symm_fst (n : ℕ) (y : Fin (2 * n + 1) → ℝ) (k : Fin (n + 1)) :
    ((jacobiSpectralCoordEquiv n).symm y).1 k = y ⟨k.val, by omega⟩ := by
  have hy := congrFun ((jacobiSpectralCoordEquiv n).apply_symm_apply y) ⟨k.val, by omega⟩
  rw [← hy]
  exact (jacobiSpectralCoordEquiv_apply_left n _ _ k).symm

/-- The spectral-weight chart component of `(jacobiSpectralCoordEquiv n).symm y` reads the last `n`
entries. -/
@[simp]
theorem jacobiSpectralCoordEquiv_symm_snd (n : ℕ) (y : Fin (2 * n + 1) → ℝ)
    (j : {i : Fin (n + 1) // i ≠ Fin.last n}) :
    ((jacobiSpectralCoordEquiv n).symm y).2 j = y (jacobiSpectralCoordWeightIndex n j) := by
  have hy := congrFun ((jacobiSpectralCoordEquiv n).apply_symm_apply y)
    (jacobiSpectralCoordWeightIndex n j)
  rw [← hy]
  exact (jacobiSpectralCoordEquiv_apply_right n _ _ j).symm

/-- `jacobiCoordEquiv` preserves Lebesgue measure. -/
theorem measurePreserving_jacobiCoordEquiv (n : ℕ) :
    MeasurePreserving (jacobiCoordEquiv n) (volume.prod volume) volume := by
  have h1 := volume_measurePreserving_sumPiEquivProdPi_symm (fun _ : Fin (n + 1) ⊕ Fin n => ℝ)
  have h2 := measurePreserving_piCongrLeft (fun _ : Fin (2 * n + 1) => (volume : Measure ℝ))
    (finSuccSumFinInterleaveEquiv n)
  exact h2.comp h1

/-- `jacobiSpectralCoordEquiv` preserves Lebesgue measure. -/
theorem measurePreserving_jacobiSpectralCoordEquiv (n : ℕ) :
    MeasurePreserving (jacobiSpectralCoordEquiv n) (volume.prod volume) volume := by
  have h1 := volume_measurePreserving_sumPiEquivProdPi_symm
    (fun _ : Fin (n + 1) ⊕ {i : Fin (n + 1) // i ≠ Fin.last n} => ℝ)
  have h2 := measurePreserving_piCongrLeft (fun _ : Fin (2 * n + 1) => (volume : Measure ℝ))
    (jacobiSpectralCoordIndexEquiv n)
  exact h2.comp h1

/-- The positive-subdiagonal domain of Jacobi matrix parameters `(a, b)`. -/
def jacobiDomain (n : ℕ) : Set ((Fin (n + 1) → ℝ) × (Fin n → ℝ)) :=
  {p | ∀ j, 0 < p.2 j}

/-- Membership in `jacobiDomain n`, unfolded. -/
@[simp]
theorem mem_jacobiDomain_iff {n : ℕ} {p : (Fin (n + 1) → ℝ) × (Fin n → ℝ)} :
    p ∈ jacobiDomain n ↔ ∀ j, 0 < p.2 j := Iff.rfl

/-- The open spectral chart domain: strictly decreasing eigenvalues and spectral weights in the
interior of the standard simplex (represented in `dirichletChartRegion (Fin.last n)`). -/
def jacobiSpectralDomain (n : ℕ) :
    Set ((Fin (n + 1) → ℝ) × ({i : Fin (n + 1) // i ≠ Fin.last n} → ℝ)) :=
  {p | StrictAnti p.1 ∧ p.2 ∈ dirichletChartRegion (Fin.last n)}

/-- Membership in `jacobiSpectralDomain n`, unfolded. -/
@[simp]
theorem mem_jacobiSpectralDomain_iff {n : ℕ}
    {p : (Fin (n + 1) → ℝ) × ({i : Fin (n + 1) // i ≠ Fin.last n} → ℝ)} :
    p ∈ jacobiSpectralDomain n ↔ StrictAnti p.1 ∧ p.2 ∈ dirichletChartRegion (Fin.last n) := Iff.rfl

/-- `jacobiDomain n` is open. -/
theorem isOpen_jacobiDomain (n : ℕ) : IsOpen (jacobiDomain n) := by
  have h : jacobiDomain n = ⋂ j : Fin n, {p | 0 < p.2 j} := by
    ext p; simp [jacobiDomain]
  rw [h]
  exact isOpen_iInter_of_finite fun j =>
    isOpen_lt continuous_const ((continuous_apply j).comp continuous_snd)

/-- `jacobiDomain n` is measurable. -/
theorem measurableSet_jacobiDomain (n : ℕ) : MeasurableSet (jacobiDomain n) :=
  (isOpen_jacobiDomain n).measurableSet

/-- `jacobiSpectralDomain n` is open. -/
theorem isOpen_jacobiSpectralDomain (n : ℕ) : IsOpen (jacobiSpectralDomain n) := by
  exact (isOpen_setOf_strictAnti.preimage continuous_fst).inter
    ((isOpen_dirichletChartRegion (Fin.last n)).preimage continuous_snd)

/-- `jacobiSpectralDomain n` is measurable. -/
theorem measurableSet_jacobiSpectralDomain (n : ℕ) : MeasurableSet (jacobiSpectralDomain n) :=
  (isOpen_jacobiSpectralDomain n).measurableSet

/-- The spectral chart map sending Jacobi parameters `(a, b)` to the pair of ordered eigenvalues
and the first `n` spectral weights (omitting `Fin.last n`). -/
def jacobiSpectralChart (n : ℕ) (p : (Fin (n + 1) → ℝ) × (Fin n → ℝ)) :
    (Fin (n + 1) → ℝ) × ({i : Fin (n + 1) // i ≠ Fin.last n} → ℝ) :=
  (jacobiEigenvalues p.1 p.2, fun j => jacobiSpectralWeight p.1 p.2 j.val)

/-- The first component of `jacobiSpectralChart` is the ordered eigenvalue vector. -/
@[simp]
theorem jacobiSpectralChart_fst (n : ℕ) (p : (Fin (n + 1) → ℝ) × (Fin n → ℝ)) :
    (jacobiSpectralChart n p).1 = jacobiEigenvalues p.1 p.2 := by rfl

/-- The second component of `jacobiSpectralChart` records the non-last spectral weights. -/
@[simp]
theorem jacobiSpectralChart_snd (n : ℕ) (p : (Fin (n + 1) → ℝ) × (Fin n → ℝ))
    (j : {i : Fin (n + 1) // i ≠ Fin.last n}) :
    (jacobiSpectralChart n p).2 j = jacobiSpectralWeight p.1 p.2 j.val := by rfl

/-- Reconstructing the full vector of spectral weights from the spectral chart recovers
`jacobiSpectralWeight` on `jacobiDomain n`. -/
theorem dirichletChart_jacobiSpectralChart_snd {n : ℕ} {p : (Fin (n + 1) → ℝ) × (Fin n → ℝ)}
    (hp : p ∈ jacobiDomain n) (k : Fin (n + 1)) :
    dirichletChart (Fin.last n) (jacobiSpectralChart n p).2 k = jacobiSpectralWeight p.1 p.2 k := by
  have hbne : ∀ j, p.2 j ≠ 0 := fun j => (hp j).ne'
  have h := (dirichletChart_eq_self_iff (Fin.last n)
    (WithLp.toLp 2 (jacobiSpectralWeight p.1 p.2))).2
      (sum_jacobiSpectralWeight (a := p.1) hbne)
  simpa [jacobiSpectralChart] using
    congrArg (fun w : EuclideanSpace ℝ (Fin (n + 1)) => w k) h

/-- The spectral chart map is globally measurable. -/
@[fun_prop]
theorem measurable_jacobiSpectralChart (n : ℕ) : Measurable (jacobiSpectralChart n) := by
  refine measurable_jacobiEigenvalues.prodMk (measurable_pi_iff.mpr fun j => ?_)
  exact (measurable_pi_apply j.val).comp measurable_jacobiSpectralWeight

/-- The Jacobi spectral chart is continuous on the positive-subdiagonal domain. -/
theorem continuousOn_jacobiSpectralChart (n : ℕ) :
    ContinuousOn (jacobiSpectralChart n) (jacobiDomain n) := by
  have hweight : ContinuousOn
      (fun p : (Fin (n + 1) → ℝ) × (Fin n → ℝ) => jacobiSpectralWeight p.1 p.2)
      (jacobiDomain n) :=
    continuousOn_jacobiSpectralWeight.mono fun p hp j => (hp j).ne'
  refine continuous_jacobiEigenvalues.continuousOn.prodMk ?_
  refine continuousOn_pi.mpr fun j => ?_
  exact (continuous_apply j.val).comp_continuousOn hweight

/-- The Jacobi moment map sending interleaved tridiagonal coordinates `x` to the first `2 * n + 1`
moments `r ↦ (J ^ (r + 1)) 0 0`. -/
def jacobiMomentMap (n : ℕ) (x : Fin (2 * n + 1) → ℝ) (r : Fin (2 * n + 1)) : ℝ :=
  let p := (jacobiCoordEquiv n).symm x
  (symmJacobi p.1 p.2 ^ (r.val + 1)) 0 0

/-- The `r`-th coordinate of the moment map is the `(r + 1)`-st moment, the `(0, 0)` entry of
`J ^ (r + 1)`. -/
theorem jacobiMomentMap_apply (n : ℕ) (x : Fin (2 * n + 1) → ℝ) (r : Fin (2 * n + 1)) :
    jacobiMomentMap n x r =
      (symmJacobi ((jacobiCoordEquiv n).symm x).1 ((jacobiCoordEquiv n).symm x).2 ^
        (r.val + 1)) 0 0 := by
  simp [jacobiMomentMap]

/-- Evaluating the moment map on interleaved Jacobi coordinates gives the corresponding matrix
moment. -/
@[simp]
theorem jacobiMomentMap_jacobiCoordEquiv_apply (n : ℕ) (a : Fin (n + 1) → ℝ)
    (b : Fin n → ℝ) (r : Fin (2 * n + 1)) :
    jacobiMomentMap n (jacobiCoordEquiv n (a, b)) r =
      (symmJacobi a b ^ (r.val + 1)) 0 0 := by
  simp [jacobiMomentMap]

/-- The spectral moment map sending spectral chart coordinates `y` to the first `2 * n + 1`
moments `r ↦ ∑ k, dirichletChart (Fin.last n) q' k * lam k ^ (r + 1)`. -/
def jacobiSpectralMomentMap (n : ℕ) (y : Fin (2 * n + 1) → ℝ) (r : Fin (2 * n + 1)) : ℝ :=
  let p := (jacobiSpectralCoordEquiv n).symm y
  ∑ k : Fin (n + 1), dirichletChart (Fin.last n) p.2 k * p.1 k ^ (r.val + 1)

/-- Coordinate formula for `jacobiSpectralMomentMap`. -/
theorem jacobiSpectralMomentMap_apply (n : ℕ) (y : Fin (2 * n + 1) → ℝ) (r : Fin (2 * n + 1)) :
    jacobiSpectralMomentMap n y r =
      ∑ k : Fin (n + 1), dirichletChart (Fin.last n) ((jacobiSpectralCoordEquiv n).symm y).2 k *
        ((jacobiSpectralCoordEquiv n).symm y).1 k ^ (r.val + 1) := by rfl

/-- Evaluating the spectral moment map on spectral coordinates gives the corresponding moment. -/
@[simp]
theorem jacobiSpectralMomentMap_jacobiSpectralCoordEquiv_apply (n : ℕ) (lam : Fin (n + 1) → ℝ)
    (q' : {i : Fin (n + 1) // i ≠ Fin.last n} → ℝ) (r : Fin (2 * n + 1)) :
    jacobiSpectralMomentMap n (jacobiSpectralCoordEquiv n (lam, q')) r =
      ∑ k : Fin (n + 1), dirichletChart (Fin.last n) q' k * lam k ^ (r.val + 1) := by
  simp only [jacobiSpectralMomentMap_apply, MeasurableEquiv.symm_apply_apply]

/-- The Jacobi and spectral moment maps commute with `jacobiSpectralChart` on `jacobiDomain n`. -/
theorem jacobiSpectralMomentMap_jacobiSpectralChart {n : ℕ} {p : (Fin (n + 1) → ℝ) × (Fin n → ℝ)}
    (hp : p ∈ jacobiDomain n) :
    jacobiSpectralMomentMap n (jacobiSpectralCoordEquiv n (jacobiSpectralChart n p)) =
      jacobiMomentMap n (jacobiCoordEquiv n p) := by
  have hbne : ∀ j, p.2 j ≠ 0 := fun j => (hp j).ne'
  funext r
  simp only [jacobiSpectralMomentMap, jacobiMomentMap, MeasurableEquiv.symm_apply_apply]
  rw [symmJacobi_pow_apply_zero_zero hbne (r.val + 1)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [dirichletChart_jacobiSpectralChart_snd hp k, jacobiSpectralChart_fst]

/-! ### Triangular structure and Jacobian of the Jacobi moment map -/

/-- `(symmJacobi a b ^ m) i 0` depends only on interleaved coordinates `< m + i.val`. -/
private theorem symmJacobi_pow_eq_of_eq_lt {n : ℕ} {a a' : Fin (n + 1) → ℝ} {b b' : Fin n → ℝ}
    (m : ℕ) (i : Fin (n + 1))
    (ha : ∀ j : Fin (n + 1), 2 * j.val < m + i.val → a j = a' j)
    (hb : ∀ j : Fin n, 2 * j.val + 1 < m + i.val → b j = b' j) :
    (symmJacobi a b ^ m) i 0 = (symmJacobi a' b' ^ m) i 0 := by
  induction m generalizing i with
  | zero => simp
  | succ m ih =>
      rw [symmJacobi_pow_succ_apply, symmJacobi_pow_succ_apply]
      have h1 : a i * (symmJacobi a b ^ m) i 0 = a' i * (symmJacobi a' b' ^ m) i 0 := by
        by_cases hmi : m < i.val
        · rw [symmJacobi_pow_apply_eq_zero_of_lt a b m hmi,
          symmJacobi_pow_apply_eq_zero_of_lt a' b' m hmi, mul_zero, mul_zero]
        · rw [ha i (by omega),
            ih i (fun j hj => ha j (by omega)) (fun j hj => hb j (by omega))]
      have hstep (j : Fin (n + 1)) (l : Fin n) (hj : j.val ≤ i.val + 1)
          (hl : m < j.val ∨ 2 * l.val + 1 < (m + 1) + i.val) :
          b l * (symmJacobi a b ^ m) j 0 = b' l * (symmJacobi a' b' ^ m) j 0 := by
        rcases hl with hsmall | hcoord
        · rw [symmJacobi_pow_apply_eq_zero_of_lt a b m hsmall,
            symmJacobi_pow_apply_eq_zero_of_lt a' b' m hsmall, mul_zero, mul_zero]
        · rw [hb l hcoord,
            ih j (fun x hx => ha x (by omega)) (fun x hx => hb x (by omega))]
      have h2 : (if h : i.val < n then
          b ⟨i.val, h⟩ * (symmJacobi a b ^ m) ⟨i.val + 1, by omega⟩ 0 else 0) =
          (if h : i.val < n then
          b' ⟨i.val, h⟩ * (symmJacobi a' b' ^ m) ⟨i.val + 1, by omega⟩ 0 else 0) := by
        by_cases h : i.val < n
        · simpa only [dite_eq_left h] using
            hstep ⟨i.val + 1, by omega⟩ ⟨i.val, h⟩ (by simp) (by simp; omega)
        · simp only [dite_eq_right h]
      have h3 : (if h : 0 < i.val then
          b ⟨i.val - 1, by omega⟩ * (symmJacobi a b ^ m) ⟨i.val - 1, by omega⟩ 0 else 0) =
          (if h : 0 < i.val then
          b' ⟨i.val - 1, by omega⟩ * (symmJacobi a' b' ^ m) ⟨i.val - 1, by omega⟩ 0 else 0) := by
        by_cases h : 0 < i.val
        · simpa only [dite_eq_left h] using
            hstep ⟨i.val - 1, by omega⟩ ⟨i.val - 1, by omega⟩ (by simp; omega)
              (by simp; omega)
        · simp only [dite_eq_right h]
      rw [h1, h2, h3]

private theorem symmJacobi_pow_step_down_eq {n : ℕ}
    {a a' : Fin (n + 1) → ℝ} {b b' : Fin n → ℝ}
    (k m : ℕ) (i : Fin (n + 1)) (hik : i.val ≤ k) (hm : m + i.val ≤ 2 * k + 1)
    (ha : ∀ j : Fin (n + 1), 2 * j.val < m + (i.val - 1) → a j = a' j)
    (hb : ∀ j : Fin n, j.val < k → b j = b' j) :
    (if h : 0 < i.val then
      b' ⟨i.val - 1, by omega⟩ * (symmJacobi a' b' ^ m) ⟨i.val - 1, by omega⟩ 0 else 0) =
    (if h : 0 < i.val then
      b ⟨i.val - 1, by omega⟩ * (symmJacobi a b ^ m) ⟨i.val - 1, by omega⟩ 0 else 0) := by
  by_cases h : 0 < i.val
  · rw [dite_eq_left h, dite_eq_left h,
      (hb ⟨i.val - 1, by omega⟩ (by dsimp only; omega)).symm,
      (symmJacobi_pow_eq_of_eq_lt m ⟨i.val - 1, by omega⟩
        (fun j hj => ha j (by simpa using hj))
        (fun j hj => hb j (by dsimp only at hj; omega))).symm]
  · rw [dite_eq_right h, dite_eq_right h]

/-- The step-up contribution transports a difference through the next product factor. -/
private theorem symmJacobi_pow_step_up_sub {n : ℕ}
    {a a' : Fin (n + 1) → ℝ} {b b' : Fin n → ℝ}
    (k m : ℕ) (i : Fin (n + 1)) (hin : i.val < n) (hik : i.val < k)
    (hb : ∀ j : Fin n, j.val < k → b j = b' j) (d : ℝ)
    (hih : (symmJacobi a' b' ^ m) ⟨i.val + 1, by omega⟩ 0 -
        (symmJacobi a b ^ m) ⟨i.val + 1, by omega⟩ 0 =
      (∏ j ∈ Finset.univ.filter (fun j : Fin n => j.val < k), b j) *
      (∏ j ∈ Finset.univ.filter (fun j : Fin n => i.val + 1 ≤ j.val ∧ j.val < k), b j) * d) :
    b' ⟨i.val, hin⟩ * (symmJacobi a' b' ^ m) ⟨i.val + 1, by omega⟩ 0 -
      b ⟨i.val, hin⟩ * (symmJacobi a b ^ m) ⟨i.val + 1, by omega⟩ 0 =
      (∏ j ∈ Finset.univ.filter (fun j : Fin n => j.val < k), b j) *
      (∏ j ∈ Finset.univ.filter (fun j : Fin n => i.val ≤ j.val ∧ j.val < k), b j) * d := by
  rw [(hb ⟨i.val, hin⟩ hik).symm, Fin.prod_filter_val_Ico_eq_mul_prod_succ_bot b i.val k hin hik]
  calc
    _ = b ⟨i.val, hin⟩ * ((symmJacobi a' b' ^ m) ⟨i.val + 1, by omega⟩ 0 -
        (symmJacobi a b ^ m) ⟨i.val + 1, by omega⟩ 0) := by ring
    _ = _ := by rw [hih]; ring

/-- Leading linear dependence of `(J ^ m) i 0` on `a k` when `m + i = 2 * k + 1` and `i ≤ k`. -/
private theorem symmJacobi_pow_sub_even {n : ℕ} {a a' : Fin (n + 1) → ℝ} {b b' : Fin n → ℝ}
    (k : Fin (n + 1)) (m : ℕ) (i : Fin (n + 1))
    (hmi : m + i.val = 2 * k.val + 1) (hik : i.val ≤ k.val)
    (ha : ∀ j : Fin (n + 1), j.val < k.val → a j = a' j)
    (hb : ∀ j : Fin n, j.val < k.val → b j = b' j) :
    (symmJacobi a' b' ^ m) i 0 - (symmJacobi a b ^ m) i 0 =
      (∏ j ∈ Finset.univ.filter (fun j : Fin n => j.val < k.val), b j) *
      (∏ j ∈ Finset.univ.filter (fun j : Fin n => i.val ≤ j.val ∧ j.val < k.val), b j) *
      (a' k - a k) := by
  induction m generalizing i with
  | zero => omega
  | succ m ih =>
      rw [symmJacobi_pow_succ_apply a' b' _ _ 0, symmJacobi_pow_succ_apply a b _ _ 0]
      have hprev : (symmJacobi a' b' ^ m) i 0 = (symmJacobi a b ^ m) i 0 :=
        (symmJacobi_pow_eq_of_eq_lt m i
          (fun j hj => ha j (by omega)) (fun j hj => hb j (by omega))).symm
      have hdn := symmJacobi_pow_step_down_eq k.val m i hik (by omega)
        (fun j hj => ha j (by omega)) hb
      by_cases heq : i.val = k.val
      · have hik_eq : i = k := Fin.ext heq
        subst hik_eq
        have hmk : m = i.val := by omega
        subst hmk
        have hup : (if h : i.val < n then
            b' ⟨i.val, h⟩ * (symmJacobi a' b' ^ i.val) ⟨i.val + 1, by omega⟩ 0 else 0) = 0 ∧
            (if h : i.val < n then
            b ⟨i.val, h⟩ * (symmJacobi a b ^ i.val) ⟨i.val + 1, by omega⟩ 0 else 0) = 0 := by
          by_cases h : i.val < n
          · rw [dite_eq_left h, dite_eq_left h,
              symmJacobi_pow_apply_eq_zero_of_lt a' b' i.val (i := ⟨i.val + 1, by omega⟩) (by simp),
              symmJacobi_pow_apply_eq_zero_of_lt a b i.val (i := ⟨i.val + 1, by omega⟩) (by simp),
              mul_zero, mul_zero]
            exact ⟨rfl, rfl⟩
          · rw [dite_eq_right h, dite_eq_right h]; exact ⟨rfl, rfl⟩
        have hemp : Finset.univ.filter (fun j : Fin n => i.val ≤ j.val ∧ j.val < i.val) = ∅ := by
          ext j; simp
        rw [hup.1, hup.2, hprev, hdn, hemp, Finset.prod_empty, mul_one,
          symmJacobi_pow_val_apply_self_zero]
        ring
      · have hilt : i.val < k.val := by omega
        have hin : i.val < n := by omega
        have hai : a' i = a i := (ha i hilt).symm
        have hih := ih ⟨i.val + 1, by omega⟩ (by simp; omega) (by simp; omega)
        have hup := symmJacobi_pow_step_up_sub k.val m i hin hilt hb (a' k - a k) hih
        rw [dite_eq_left hin, dite_eq_left hin, hprev, hai, hdn]
        calc _ = b' ⟨i.val, hin⟩ * (symmJacobi a' b' ^ m) ⟨i.val + 1, by omega⟩ 0 -
              b ⟨i.val, hin⟩ * (symmJacobi a b ^ m) ⟨i.val + 1, by omega⟩ 0 := by ring
          _ = _ := hup

/-- Leading quadratic dependence of `(J ^ m) i 0` on `b k` when `m + i = 2 * k + 2` and `i ≤ k`. -/
private theorem symmJacobi_pow_sub_odd {n : ℕ} {a a' : Fin (n + 1) → ℝ} {b b' : Fin n → ℝ}
    (k : Fin n) (m : ℕ) (i : Fin (n + 1))
    (hmi : m + i.val = 2 * k.val + 2) (hik : i.val ≤ k.val)
    (ha : ∀ j : Fin (n + 1), j.val ≤ k.val → a j = a' j)
    (hb : ∀ j : Fin n, j.val < k.val → b j = b' j) :
    (symmJacobi a' b' ^ m) i 0 - (symmJacobi a b ^ m) i 0 =
      (∏ j ∈ Finset.univ.filter (fun j : Fin n => j.val < k.val), b j) *
      (∏ j ∈ Finset.univ.filter (fun j : Fin n => i.val ≤ j.val ∧ j.val < k.val), b j) *
      (b' k ^ 2 - b k ^ 2) := by
  induction m generalizing i with
  | zero => omega
  | succ m ih =>
      rw [symmJacobi_pow_succ_apply a' b' _ _ 0, symmJacobi_pow_succ_apply a b _ _ 0]
      have hin : i.val < n := by omega
      have hai : a' i = a i := (ha i hik).symm
      have hprev : (symmJacobi a' b' ^ m) i 0 = (symmJacobi a b ^ m) i 0 :=
        (symmJacobi_pow_eq_of_eq_lt m i
          (fun j hj => ha j (by omega)) (fun j hj => hb j (by omega))).symm
      have hdn := symmJacobi_pow_step_down_eq k.val m i hik (by omega)
        (fun j hj => ha j (by omega)) hb
      by_cases heq : i.val = k.val
      · have hmk : m = k.val + 1 := by omega
        subst hmk
        have hi_eq : (⟨i.val, hin⟩ : Fin n) = k := Fin.ext heq
        have hi1_eq : (⟨i.val + 1, by omega⟩ : Fin (n + 1)) = k.succ := Fin.ext (by simp [heq])
        have hset : Finset.univ.filter (fun j : Fin n => j.val < k.val + 1) =
            insert k (Finset.univ.filter (fun j : Fin n => j.val < k.val)) := by
          simpa only [Nat.lt_succ_iff, ← Fin.le_def, ← Fin.lt_def,
            Finset.filter_ge_eq_Iic, Finset.filter_gt_eq_Iio] using
            (Finset.insert_Iio k).symm
        have hself_aux (a₀ : Fin (n + 1) → ℝ) (b₀ : Fin n → ℝ) :
            (symmJacobi a₀ b₀ ^ (k.val + 1)) k.succ 0 =
              b₀ k * ∏ j ∈ Finset.univ.filter (fun j : Fin n => j.val < k.val), b₀ j := by
          have h1 := symmJacobi_pow_val_apply_self_zero a₀ b₀ k.succ
          simp only [Fin.val_succ] at h1
          rw [h1, hset, Finset.prod_insert (by simp)]
        have hself := hself_aux a b
        have hself' : (symmJacobi a' b' ^ (k.val + 1)) k.succ 0 =
            b' k * ∏ j ∈ Finset.univ.filter (fun j : Fin n => j.val < k.val), b j := by
          rw [hself_aux a' b']
          congr 1
          exact Finset.prod_congr rfl fun j hj => (hb j (Finset.mem_filter.mp hj).2).symm
        have hemp : Finset.univ.filter (fun j : Fin n => i.val ≤ j.val ∧ j.val < k.val) = ∅ := by
          ext j; simp; omega
        rw [dite_eq_left hin, dite_eq_left hin, hi_eq, hi1_eq, hai, hprev, hdn, hself, hself',
          hemp, Finset.prod_empty, mul_one]
        ring
      · have hilt : i.val < k.val := by omega
        have hih := ih ⟨i.val + 1, by omega⟩ (by simp; omega) (by simp; omega)
        have hup := symmJacobi_pow_step_up_sub k.val m i hin hilt hb (b' k ^ 2 - b k ^ 2) hih
        rw [dite_eq_left hin, dite_eq_left hin, hprev, hai, hdn]
        calc _ = b' ⟨i.val, hin⟩ * (symmJacobi a' b' ^ m) ⟨i.val + 1, by omega⟩ 0 -
              b ⟨i.val, hin⟩ * (symmJacobi a b ^ m) ⟨i.val + 1, by omega⟩ 0 := by ring
          _ = _ := hup

/-- Specialization of `symmJacobi_pow_sub_even` at `i = 0`. -/
private theorem jacobiMomentMap_sub_even {n : ℕ} {x x' : Fin (2 * n + 1) → ℝ} (k : Fin (n + 1))
    (h : ∀ c : Fin (2 * n + 1), c.val < 2 * k.val → x c = x' c) :
    jacobiMomentMap n x' ⟨2 * k.val, by omega⟩ - jacobiMomentMap n x ⟨2 * k.val, by omega⟩ =
      (∏ j ∈ Finset.univ.filter (fun j : Fin n => j.val < k.val),
        ((jacobiCoordEquiv n).symm x).2 j) ^ 2 *
      (x' ⟨2 * k.val, by omega⟩ - x ⟨2 * k.val, by omega⟩) := by
  have h0 := symmJacobi_pow_sub_even (a := ((jacobiCoordEquiv n).symm x).1)
    (a' := ((jacobiCoordEquiv n).symm x').1) (b := ((jacobiCoordEquiv n).symm x).2)
    (b' := ((jacobiCoordEquiv n).symm x').2) k (2 * k.val + 1) 0 (by simp) (by simp)
    (fun j hj => by simpa using h ⟨2 * j.val, by omega⟩ (by simp; omega))
    (fun j hj => by simpa using h ⟨2 * j.val + 1, by omega⟩ (by simp; omega))
  simp only [jacobiMomentMap, Fin.val_zero, zero_le, true_and, jacobiCoordEquiv_symm_fst] at h0 ⊢
  rw [h0, ← sq]

/-- Specialization of `symmJacobi_pow_sub_odd` at `i = 0`. -/
private theorem jacobiMomentMap_sub_odd {n : ℕ} {x x' : Fin (2 * n + 1) → ℝ} (k : Fin n)
    (h : ∀ c : Fin (2 * n + 1), c.val < 2 * k.val + 1 → x c = x' c) :
    jacobiMomentMap n x' ⟨2 * k.val + 1, by omega⟩ -
        jacobiMomentMap n x ⟨2 * k.val + 1, by omega⟩ =
      (∏ j ∈ Finset.univ.filter (fun j : Fin n => j.val < k.val),
        ((jacobiCoordEquiv n).symm x).2 j) ^ 2 *
      (x' ⟨2 * k.val + 1, by omega⟩ ^ 2 - x ⟨2 * k.val + 1, by omega⟩ ^ 2) := by
  have h0 := symmJacobi_pow_sub_odd (a := ((jacobiCoordEquiv n).symm x).1)
    (a' := ((jacobiCoordEquiv n).symm x').1) (b := ((jacobiCoordEquiv n).symm x).2)
    (b' := ((jacobiCoordEquiv n).symm x').2) k (2 * k.val + 2) 0 (by simp) (by simp)
    (fun j hj => by simpa using h ⟨2 * j.val, by omega⟩ (by simp; omega))
    (fun j hj => by simpa using h ⟨2 * j.val + 1, by omega⟩ (by simp; omega))
  simp only [jacobiMomentMap, Fin.val_zero, zero_le, true_and, jacobiCoordEquiv_symm_snd] at h0 ⊢
  rw [h0, ← sq]

/-- The Jacobi moment map is injective on the positive-subdiagonal image
`jacobiCoordEquiv n '' jacobiDomain n`. -/
theorem injOn_jacobiMomentMap (n : ℕ) :
    InjOn (jacobiMomentMap n) (jacobiCoordEquiv n '' jacobiDomain n) := by
  rintro x ⟨p, hp, rfl⟩ x' ⟨p', hp', rfl⟩ hΦ
  have hzero (c : Fin (2 * n + 1)) :
      jacobiMomentMap n (jacobiCoordEquiv n p') c -
        jacobiMomentMap n (jacobiCoordEquiv n p) c = 0 := by
    rw [congrFun hΦ c]
    ring
  have hcancel (k : ℕ) {u v : ℝ}
      (h : 0 = (∏ j ∈ Finset.univ.filter (fun j : Fin n => j.val < k), p.2 j) ^ 2 *
        (u - v)) : u = v := by
    have hprod :
        (∏ j ∈ Finset.univ.filter (fun j : Fin n => j.val < k), p.2 j) ^ 2 ≠ 0 :=
      pow_ne_zero 2 (Finset.prod_ne_zero_iff.mpr fun j _ => (hp j).ne')
    exact sub_eq_zero.mp ((mul_eq_zero.mp h.symm).resolve_left hprod)
  have hcoord : ∀ r : ℕ, ∀ hr : r < 2 * n + 1,
      jacobiCoordEquiv n p ⟨r, hr⟩ = jacobiCoordEquiv n p' ⟨r, hr⟩ := by
    intro r
    induction r using Nat.strong_induction_on with
    | ind r ih =>
        intro hr
        have hlt : ∀ c : Fin (2 * n + 1), c.val < r →
            jacobiCoordEquiv n p c = jacobiCoordEquiv n p' c := fun c hc => ih c.val hc c.isLt
        by_cases heven : r % 2 = 0
        · let k : Fin (n + 1) := ⟨r / 2, by omega⟩
          have hrk : (⟨r, hr⟩ : Fin (2 * n + 1)) = ⟨2 * k.val, by omega⟩ :=
            Fin.ext (by simp [k]; omega)
          have hsub := jacobiMomentMap_sub_even (x := jacobiCoordEquiv n p)
            (x' := jacobiCoordEquiv n p') k (fun c hc => hlt c (by simp [k] at hc; omega))
          rw [hzero, MeasurableEquiv.symm_apply_apply] at hsub
          rw [hrk]
          exact (hcancel k.val hsub).symm
        · let k : Fin n := ⟨r / 2, by omega⟩
          have hrk : (⟨r, hr⟩ : Fin (2 * n + 1)) = ⟨2 * k.val + 1, by omega⟩ :=
            Fin.ext (by simp [k]; omega)
          have hsub := jacobiMomentMap_sub_odd (x := jacobiCoordEquiv n p)
            (x' := jacobiCoordEquiv n p') k (fun c hc => hlt c (by simp [k] at hc; omega))
          rw [hzero, MeasurableEquiv.symm_apply_apply] at hsub
          have hsq : jacobiCoordEquiv n p' ⟨2 * k.val + 1, by omega⟩ ^ 2 =
              jacobiCoordEquiv n p ⟨2 * k.val + 1, by omega⟩ ^ 2 := by
            exact hcancel k.val hsub
          rw [jacobiCoordEquiv_apply_odd, jacobiCoordEquiv_apply_odd] at hsq
          rw [hrk, jacobiCoordEquiv_apply_odd, jacobiCoordEquiv_apply_odd]
          exact ((sq_eq_sq₀ (hp' k).le (hp k).le).mp hsq).symm
  funext r
  exact hcoord r.val r.isLt

/-- Every entry of `(symmJacobi p.1 p.2 ^ m)` is differentiable in the interleaved coordinates. -/
private theorem differentiable_symmJacobi_pow_entry (n : ℕ) (m : ℕ) (i j : Fin (n + 1)) :
    Differentiable ℝ fun x : Fin (2 * n + 1) → ℝ =>
      (symmJacobi ((jacobiCoordEquiv n).symm x).1 ((jacobiCoordEquiv n).symm x).2 ^ m) i j := by
  induction m generalizing i j with
  | zero => simp
  | succ m ih =>
      simp_rw [pow_succ', Matrix.mul_apply]
      refine Differentiable.fun_sum fun r _ => ?_
      have hJ : Differentiable ℝ fun x : Fin (2 * n + 1) → ℝ =>
          symmJacobi ((jacobiCoordEquiv n).symm x).1 ((jacobiCoordEquiv n).symm x).2 i r := by
        simp_rw [symmJacobi_apply]
        split_ifs
        · simpa using differentiable_apply (⟨2 * i.val, by omega⟩ : Fin (2 * n + 1))
        · simpa using differentiable_apply (⟨2 * i.val + 1, by omega⟩ : Fin (2 * n + 1))
        · simpa using differentiable_apply (⟨2 * r.val + 1, by omega⟩ : Fin (2 * n + 1))
        · exact differentiable_const 0
      exact hJ.mul (ih r j)

/-- The Jacobi moment map is globally differentiable. -/
theorem differentiable_jacobiMomentMap (n : ℕ) : Differentiable ℝ (jacobiMomentMap n) := by
  rw [differentiable_pi]
  intro r
  exact differentiable_symmJacobi_pow_entry n (r.val + 1) 0 0

private theorem deriv_const_add_mul_sub {g : ℝ → ℝ} {x g' : ℝ} (A C : ℝ)
    (hg : HasDerivAt g g' x) :
    deriv (fun t => A + C * (g t - g x)) x = C * g' :=
  ((hg.sub_const (g x)).const_mul C |>.const_add A).deriv

/-- The derivative matrix of the Jacobi moment map at `jacobiCoordEquiv n (a, b)` is lower
triangular. -/
theorem isLowerTriangular_toMatrix'_fderiv_jacobiMomentMap (n : ℕ) (a : Fin (n + 1) → ℝ)
    (b : Fin n → ℝ) :
    (LinearMap.toMatrix'
      (fderiv ℝ (jacobiMomentMap n) (jacobiCoordEquiv n (a, b)) :
        (Fin (2 * n + 1) → ℝ) →ₗ[ℝ] (Fin (2 * n + 1) → ℝ))).IsLowerTriangular := by
  let x := jacobiCoordEquiv n (a, b)
  intro r j hrj
  have hrj' : r.val < j.val := hrj
  rw [toMatrix'_fderiv_apply (differentiable_jacobiMomentMap n x) r j]
  have hconst : ∀ t, jacobiMomentMap n (Function.update x j t) r = jacobiMomentMap n x r := by
    intro t
    exact (symmJacobi_pow_eq_of_eq_lt (r.val + 1) 0
      (fun k hk => by
        simp only [jacobiCoordEquiv_symm_fst]
        have hne : (⟨2 * k.val, by omega⟩ : Fin (2 * n + 1)) ≠ j := by
          intro heq
          have hv : 2 * k.val = j.val := congrArg Fin.val heq
          simp only [Fin.val_zero, add_zero] at hk
          omega
        exact (Function.update_of_ne hne t x).symm)
      (fun k hk => by
        simp only [jacobiCoordEquiv_symm_snd]
        have hne : (⟨2 * k.val + 1, by omega⟩ : Fin (2 * n + 1)) ≠ j := by
          intro heq
          have hv : 2 * k.val + 1 = j.val := congrArg Fin.val heq
          simp only [Fin.val_zero, add_zero] at hk
          omega
        exact (Function.update_of_ne hne t x).symm)).symm
  simp_rw [hconst]
  exact deriv_const (x j) _

/-- Even-coordinate diagonal entries of the Jacobi moment-map Jacobian. -/
theorem toMatrix'_fderiv_jacobiMomentMap_apply_even (n : ℕ) (a : Fin (n + 1) → ℝ)
    (b : Fin n → ℝ) (k : Fin (n + 1)) :
    (LinearMap.toMatrix'
      (fderiv ℝ (jacobiMomentMap n) (jacobiCoordEquiv n (a, b)) :
        (Fin (2 * n + 1) → ℝ) →ₗ[ℝ] (Fin (2 * n + 1) → ℝ)))
        ⟨2 * k.val, by omega⟩ ⟨2 * k.val, by omega⟩ =
      (∏ j ∈ Finset.univ.filter (fun j : Fin n => j.val < k.val), b j) ^ 2 := by
  let x := jacobiCoordEquiv n (a, b)
  rw [toMatrix'_fderiv_apply (differentiable_jacobiMomentMap n x) _ _]
  have hfn : (fun t => jacobiMomentMap n (Function.update x ⟨2 * k.val, by omega⟩ t)
      ⟨2 * k.val, by omega⟩) =
      fun t => jacobiMomentMap n x ⟨2 * k.val, by omega⟩ +
        (∏ j ∈ Finset.univ.filter (fun j : Fin n => j.val < k.val), b j) ^ 2 *
          (t - x ⟨2 * k.val, by omega⟩) := by
    funext t
    have hsub := jacobiMomentMap_sub_even (x := x)
      (x' := Function.update x ⟨2 * k.val, by omega⟩ t)
      k fun c hc => (Function.update_of_ne (by intro heq; subst heq; simp at hc) t x).symm
    simp only [x, MeasurableEquiv.symm_apply_apply, Function.update_self] at hsub
    linarith
  rw [hfn]
  rw [deriv_const_add_mul_sub _ _ (hasDerivAt_id' (x ⟨2 * k.val, by omega⟩)), mul_one]

/-- Odd-coordinate diagonal entries of the Jacobi moment-map Jacobian. -/
theorem toMatrix'_fderiv_jacobiMomentMap_apply_odd (n : ℕ) (a : Fin (n + 1) → ℝ)
    (b : Fin n → ℝ) (k : Fin n) :
    (LinearMap.toMatrix'
      (fderiv ℝ (jacobiMomentMap n) (jacobiCoordEquiv n (a, b)) :
        (Fin (2 * n + 1) → ℝ) →ₗ[ℝ] (Fin (2 * n + 1) → ℝ)))
        ⟨2 * k.val + 1, by omega⟩ ⟨2 * k.val + 1, by omega⟩ =
      2 * (∏ j ∈ Finset.univ.filter (fun j : Fin n => j.val < k.val), b j) ^ 2 * b k := by
  let x := jacobiCoordEquiv n (a, b)
  rw [toMatrix'_fderiv_apply (differentiable_jacobiMomentMap n x) _ _]
  have hfn : (fun t => jacobiMomentMap n (Function.update x ⟨2 * k.val + 1, by omega⟩ t)
      ⟨2 * k.val + 1, by omega⟩) =
      fun t => jacobiMomentMap n x ⟨2 * k.val + 1, by omega⟩ +
        (∏ j ∈ Finset.univ.filter (fun j : Fin n => j.val < k.val), b j) ^ 2 *
          (t ^ 2 - x ⟨2 * k.val + 1, by omega⟩ ^ 2) := by
    funext t
    have hsub := jacobiMomentMap_sub_odd (x := x)
      (x' := Function.update x ⟨2 * k.val + 1, by omega⟩ t)
      k fun c hc => (Function.update_of_ne (by intro heq; subst heq; simp at hc) t x).symm
    simp only [x, MeasurableEquiv.symm_apply_apply, Function.update_self] at hsub
    linarith
  rw [hfn]
  rw [deriv_const_add_mul_sub _ _ (hasDerivAt_pow 2 _)]
  simp only [x, jacobiCoordEquiv_apply_odd]
  ring

/-- Combine the products of the even and odd diagonal entries. -/
private theorem prod_prefix_sq_mul {M : Type*} [CommMonoid M] (n : ℕ) (c : M)
    (b : Fin n → M) :
    (∏ k : Fin (n + 1), (∏ j ∈ Finset.univ.filter (fun j : Fin n => j.val < k.val), b j) ^ 2) *
      (∏ k : Fin n,
        c * (∏ j ∈ Finset.univ.filter (fun j : Fin n => j.val < k.val), b j) ^ 2 * b k) =
      c ^ n * ∏ j : Fin n, b j ^ (4 * (n - j.val) - 1) := by
  have hsplit : ∏ k : Fin n,
      (c * (∏ j ∈ Finset.univ.filter (fun j : Fin n => j.val < k.val), b j) ^ 2 * b k) =
      c ^ n * (∏ k : Fin n, (∏ j ∈ Finset.univ.filter (fun j : Fin n => j.val < k.val), b j) ^ 2) *
        ∏ k : Fin n, b k := by
    simp_rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [hsplit, Fin.prod_prefix_pow_succ b 2]
  simp only [← Fin.lt_def, Finset.filter_gt_eq_Iio, Fin.prod_prefix_pow]
  calc
    (∏ j : Fin n, b j ^ (2 * (n - j.val))) *
        (c ^ n * (∏ j : Fin n, b j ^ (2 * (n - 1 - j.val))) * ∏ j : Fin n, b j)
      = c ^ n * ((∏ j : Fin n, b j ^ (2 * (n - j.val))) *
          (∏ j : Fin n, b j ^ (2 * (n - 1 - j.val))) * ∏ j : Fin n, b j) := by ac_rfl
    _ = c ^ n * ∏ j : Fin n, b j ^ (4 * (n - j.val) - 1) := by
        congr 1
        rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun j _ => ?_
        rw [← pow_add, ← pow_succ]
        congr 1
        omega

/-- **Jacobian determinant of the Jacobi moment map**: at `x = jacobiCoordEquiv n (a, b)`, the
Fréchet derivative has determinant `2 ^ n * ∏ j, b j ^ (4 * (n - j) - 1)`. Its matrix is lower
triangular by `isLowerTriangular_toMatrix'_fderiv_jacobiMomentMap`. -/
theorem det_fderiv_jacobiMomentMap (n : ℕ) (a : Fin (n + 1) → ℝ) (b : Fin n → ℝ) :
    (fderiv ℝ (jacobiMomentMap n) (jacobiCoordEquiv n (a, b))).det =
      2 ^ n * ∏ j : Fin n, b j ^ (4 * (n - j.val) - 1) := by
  let x := jacobiCoordEquiv n (a, b)
  let M := LinearMap.toMatrix'
    (fderiv ℝ (jacobiMomentMap n) x : (Fin (2 * n + 1) → ℝ) →ₗ[ℝ] (Fin (2 * n + 1) → ℝ))
  have hlt : M.IsLowerTriangular := by
    simpa [M] using isLowerTriangular_toMatrix'_fderiv_jacobiMomentMap n a b
  have hdiag_even : ∀ k : Fin (n + 1), M ⟨2 * k.val, by omega⟩ ⟨2 * k.val, by omega⟩ =
      (∏ j ∈ Finset.univ.filter (fun j : Fin n => j.val < k.val), b j) ^ 2 := by
    intro k
    simpa [M] using toMatrix'_fderiv_jacobiMomentMap_apply_even n a b k
  have hdiag_odd : ∀ k : Fin n, M ⟨2 * k.val + 1, by omega⟩ ⟨2 * k.val + 1, by omega⟩ =
      2 * (∏ j ∈ Finset.univ.filter (fun j : Fin n => j.val < k.val), b j) ^ 2 * b k := by
    intro k
    simpa [M] using toMatrix'_fderiv_jacobiMomentMap_apply_odd n a b k
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix', Matrix.det_of_isLowerTriangular M hlt]
  rw [← (finSuccSumFinInterleaveEquiv n).prod_comp (fun r => M r r), Fintype.prod_sum_type]
  have heven (k : Fin (n + 1)) :
      finSuccSumFinInterleaveEquiv n (.inl k) = ⟨2 * k.val, by omega⟩ :=
    Fin.ext (val_finSuccSumFinInterleaveEquiv_inl k)
  have hodd (k : Fin n) :
      finSuccSumFinInterleaveEquiv n (.inr k) = ⟨2 * k.val + 1, by omega⟩ :=
    Fin.ext (val_finSuccSumFinInterleaveEquiv_inr k)
  simp only [heven, hodd, hdiag_even, hdiag_odd]
  exact prod_prefix_sq_mul n 2 b

/-! ### Bijectivity of the spectral chart and injectivity of the spectral moment map -/

/-- The spectral chart maps `jacobiDomain n` onto `jacobiSpectralDomain n`. -/
theorem image_jacobiSpectralChart_jacobiDomain (n : ℕ) :
    jacobiSpectralChart n '' jacobiDomain n = jacobiSpectralDomain n := by
  ext ⟨lam, q'⟩
  constructor
  · rintro ⟨⟨a, b⟩, hb, h⟩
    have hlam : jacobiEigenvalues a b = lam := congrArg Prod.fst h
    have hq' :
        (fun j : {i : Fin (n + 1) // i ≠ Fin.last n} => jacobiSpectralWeight a b j.val) = q' :=
      congrArg Prod.snd h
    have hbne : ∀ j, b j ≠ 0 := fun j => (hb j).ne'
    refine ⟨hlam ▸ strictAnti_jacobiEigenvalues hbne, ?_⟩
    have hfull : WithLp.toLp 2 (jacobiSpectralWeight a b) ∈
        dirichletChart (Fin.last n) '' dirichletChartRegion (Fin.last n) := by
      rw [dirichletChart_image_region]
      exact ⟨fun k => jacobiSpectralWeight_pos hbne k, sum_jacobiSpectralWeight hbne⟩
    obtain ⟨z, hz, hzq⟩ := hfull
    have hz_eq : z = fun j : {i : Fin (n + 1) // i ≠ Fin.last n} =>
        jacobiSpectralWeight a b j.val := by
      apply dirichletChart_injective (Fin.last n)
      exact hzq.trans ((dirichletChart_eq_self_iff (Fin.last n)
        (WithLp.toLp 2 (jacobiSpectralWeight a b))).2 (sum_jacobiSpectralWeight hbne)).symm
    rw [← hq', ← hz_eq]
    exact hz
  · rintro ⟨hlam, hq'⟩
    obtain ⟨a, b, hb, hlam_eq, hq_eq⟩ :=
      exists_jacobiEigenvalues_eq_and_jacobiSpectralWeight_eq hlam
      (dirichletChart_pos hq') (sum_dirichletChart (Fin.last n) q')
    refine ⟨(a, b), hb, Prod.ext hlam_eq (funext fun j => ?_)⟩
    dsimp only [jacobiSpectralChart]
    rw [congrFun hq_eq j.val]
    exact dirichletChart_apply_coe (Fin.last n) q' j

/-- The spectral chart is injective on `jacobiDomain n`. -/
theorem injOn_jacobiSpectralChart (n : ℕ) :
    InjOn (jacobiSpectralChart n) (jacobiDomain n) := by
  intro p₁ hp₁ p₂ hp₂ h
  have hΦ : jacobiMomentMap n (jacobiCoordEquiv n p₁) =
      jacobiMomentMap n (jacobiCoordEquiv n p₂) := by
    rw [← jacobiSpectralMomentMap_jacobiSpectralChart hp₁,
      ← jacobiSpectralMomentMap_jacobiSpectralChart hp₂, h]
  exact (jacobiCoordEquiv n).injective
    (injOn_jacobiMomentMap n ⟨p₁, hp₁, rfl⟩ ⟨p₂, hp₂, rfl⟩ hΦ)

/-- The spectral moment map is injective on
`jacobiSpectralCoordEquiv n '' jacobiSpectralDomain n`. -/
theorem injOn_jacobiSpectralMomentMap (n : ℕ) :
    InjOn (jacobiSpectralMomentMap n) (jacobiSpectralCoordEquiv n '' jacobiSpectralDomain n) := by
  rintro y₁ ⟨s₁, hs₁, rfl⟩ y₂ ⟨s₂, hs₂, rfl⟩ hG
  rw [← image_jacobiSpectralChart_jacobiDomain n] at hs₁ hs₂
  obtain ⟨p₁, hp₁, rfl⟩ := hs₁
  obtain ⟨p₂, hp₂, rfl⟩ := hs₂
  rw [jacobiSpectralMomentMap_jacobiSpectralChart hp₁,
    jacobiSpectralMomentMap_jacobiSpectralChart hp₂] at hG
  have hp := (jacobiCoordEquiv n).injective
    (injOn_jacobiMomentMap n ⟨p₁, hp₁, rfl⟩ ⟨p₂, hp₂, rfl⟩ hG)
  rw [hp]

/-- The images of the Jacobi and spectral moment maps agree on their respective domains. -/
theorem image_jacobiMomentMap_eq_image_jacobiSpectralMomentMap (n : ℕ) :
    jacobiMomentMap n '' (jacobiCoordEquiv n '' jacobiDomain n) =
      jacobiSpectralMomentMap n '' (jacobiSpectralCoordEquiv n '' jacobiSpectralDomain n) := by
  rw [← image_jacobiSpectralChart_jacobiDomain n]
  ext z
  constructor
  · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    exact ⟨jacobiSpectralCoordEquiv n (jacobiSpectralChart n p),
      ⟨jacobiSpectralChart n p, ⟨p, hp, rfl⟩, rfl⟩,
      jacobiSpectralMomentMap_jacobiSpectralChart hp⟩
  · rintro ⟨_, ⟨_, ⟨p, hp, rfl⟩, rfl⟩, rfl⟩
    exact ⟨jacobiCoordEquiv n p, ⟨p, hp, rfl⟩,
      (jacobiSpectralMomentMap_jacobiSpectralChart hp).symm⟩

end TauCeti
