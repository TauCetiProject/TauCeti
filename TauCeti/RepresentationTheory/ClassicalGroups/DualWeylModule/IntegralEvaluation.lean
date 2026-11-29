/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Basic.NNReal.Basic
public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Defs
public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.SchurMatrix
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex
import TauCeti.Analysis.Matrix.Normed
import TauCeti.Combinatorics.Young.Diagram
import TauCeti.LinearAlgebra.Matrix.AbsoluteValue
import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Evaluation

/-!
# Integral evaluations in a moved basis

Evaluation vectors in the basis dual to the standard bideterminants still span after an
invertible row change of the evaluation grid. Evaluating on matrices of roots of unity
then gives uniform bounds on the individual coordinates at every conjugate. Integrality
can be checked in the local frame, by applying the entrywise integrality criterion to
the matrix expressed in that frame.

The root-of-unity grid follows the use of `New.GL.ext_weylEval` in `New.span_isShort_eq_top`
(`New/UpperBound/Size/ShortColumns.lean` of [grh-lean][short-proof]).

[short-proof]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src
-/

public section

open Finset Matrix MvPolynomial Set
open scoped NNReal

namespace TauCeti.DualWeylModule

/-- On a box with infinite sides, evaluation after an invertible row change still spans the
Weyl module in dual bideterminant coordinates. A nonvanishing condition may be imposed on
points of the original box. -/
theorem span_range_eval_bideterminant_mul_eq_top {K : Type*} [Field K] {N n : ℕ}
    (μ : YoungDiagram) (hμ : μ.colLen 0 ≤ n) (A : GL (Fin N) K)
    {s : Fin N × Fin n → Set K} (hs : ∀ p, (s p).Infinite)
    {g : MvPolynomial (Fin N × Fin n) K} (hg : g ≠ 0) :
    Submodule.span K (Set.range fun x : {x ∈ Set.pi univ s | eval x g ≠ 0} ↦
      evalVector μ hμ ((A : Matrix (Fin N) (Fin N) K) *
        Matrix.of (fun i j ↦ x.val (i, j)))) = ⊤ := by
  classical
  let v (x : {x ∈ Set.pi univ s | eval x g ≠ 0}) :=
    evalVector μ hμ (Matrix.of (fun i j ↦ x.val (i, j)))
  have hv : Submodule.span K (Set.range v) = ⊤ := by
    have h (x : {x ∈ Set.pi univ s | eval x g ≠ 0}) :
        v x = fun T ↦ eval x.val (bideterminant K μ hμ (ssytFilling T)) := by
      ext T
      simp only [v, evalVector_apply, Matrix.of_apply, Prod.mk.eta]
    rw [funext h]
    exact span_range_eval_bideterminant_eq_top μ hμ hs hg
  let S := (Matrix.GeneralLinearGroup.toLin (schurRep μ 0 A)).toLinearEquiv
  have hS (x : {x ∈ Set.pi univ s | eval x g ≠ 0}) :
      S (v x) = evalVector μ hμ ((A : Matrix (Fin N) (Fin N) K) *
        Matrix.of (fun i j ↦ x.val (i, j))) := by
    simpa only [S, v, LinearMap.GeneralLinearGroup.coe_toLinearEquiv,
      Matrix.GeneralLinearGroup.toLin_apply, Matrix.mulVecLin_apply, coe_schurRep_apply,
      zpow_zero, Units.val_one, one_smul] using
      schurMatrix_mulVec_evalVector μ hμ (A : Matrix (Fin N) (Fin N) K)
        (Matrix.of (fun i j ↦ x.val (i, j)))
  calc
    _ = (Submodule.span K (Set.range v)).map S.toLinearMap := by
      rw [Submodule.map_span, LinearEquiv.coe_coe, ← Set.range_comp]
      exact congrArg (Submodule.span K ∘ Set.range) (funext fun x ↦ (hS x).symm)
    _ = ⊤ := by rw [hv, Submodule.map_top, LinearMap.range_eq_top.mpr S.surjective]

/-- Evaluating a bideterminant gives the product of the corresponding numerical column minors. -/
theorem eval_bideterminant_eq_prod_det {R : Type*} [CommRing R] {N n : ℕ}
    (μ : YoungDiagram) (hμ : μ.colLen 0 ≤ n) (T : ∀ i j : ℕ, (i, j) ∈ μ → Fin N)
    (Y : Matrix (Fin N) (Fin n) R) :
    eval (fun p ↦ Y p.1 p.2) (bideterminant R μ hμ T) =
      ∏ j ∈ range (μ.rowLen 0), (Y.submatrix
        (fun a : Fin (μ.colLen j) ↦ T a j (YoungDiagram.mem_iff_lt_colLen.mpr a.isLt))
        (Fin.castLE ((μ.colLen_anti 0 j (Nat.zero_le j)).trans hμ))).det := by
  simp only [← aeval_eq_eval, bideterminant_eq_prod_range R μ hμ T le_rfl,
    map_prod, columnMinor_def, aeval_mvPolynomialMinor]

/-- The value of a bideterminant is integral over the base ring when every matrix entry is. -/
theorem isIntegral_eval_bideterminant {B R : Type*} [CommRing B] [CommRing R] [Algebra B R]
    {N n : ℕ} (μ : YoungDiagram) (hμ : μ.colLen 0 ≤ n)
    (T : ∀ i j : ℕ, (i, j) ∈ μ → Fin N) {Y : Matrix (Fin N) (Fin n) R}
    (hY : ∀ i j, IsIntegral B (Y i j)) :
    IsIntegral B (eval (fun p ↦ Y p.1 p.2) (bideterminant R μ hμ T)) := by
  rw [eval_bideterminant_eq_prod_det]
  exact IsIntegral.prod _ fun j _ ↦ IsIntegral.det fun a b ↦ hY _ _

/-- Applying a ring homomorphism to the value of a bideterminant is the same as mapping the
entries of the evaluation matrix first. -/
@[simp]
theorem map_eval_bideterminant {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    {N n : ℕ} (μ : YoungDiagram) (hμ : μ.colLen 0 ≤ n)
    (T : ∀ i j : ℕ, (i, j) ∈ μ → Fin N) (Y : Matrix (Fin N) (Fin n) R) :
    f (eval (fun p ↦ Y p.1 p.2) (bideterminant R μ hμ T)) =
      eval (fun p ↦ Y.map f p.1 p.2) (bideterminant S μ hμ T) := by
  simp only [MvPolynomial.map_eval, map_bideterminant, Function.comp_def, Matrix.map_apply]

/-- A diagram with `μ.card` boxes gives a coordinate bound of `(n * B) ^ μ.card` for
bideterminants evaluated at matrices with `n` columns whose entries have absolute value at
most `B`. -/
theorem abv_eval_bideterminant_le {R : Type*} [CommRing R] {N n : ℕ}
    (μ : YoungDiagram) (hμ : μ.colLen 0 ≤ n) (T : ∀ i j : ℕ, (i, j) ∈ μ → Fin N)
    (abv : AbsoluteValue R ℝ) {Y : Matrix (Fin N) (Fin n) R} {B : ℝ≥0}
    (hY : ∀ i j, abv (Y i j) ≤ B) :
    abv (eval (fun p ↦ Y p.1 p.2) (bideterminant R μ hμ T)) ≤ ((n : ℝ) * B) ^ μ.card := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · rw [Subsingleton.elim (eval _ _) 0, map_zero]
    positivity
  rw [eval_bideterminant_eq_prod_det, abv.map_prod]
  have hcard : ∑ j ∈ range (μ.rowLen 0), μ.colLen j = μ.card := by
    simpa only [YoungDiagram.rowLen_transpose, YoungDiagram.card_transpose] using
      (μ.transpose.card_eq_sum_range_rowLen (by simp : μ.transpose.colLen 0 ≤ μ.rowLen 0)).symm
  rw [← hcard, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_le_prod₀ (fun _ _ ↦ abv.nonneg _) fun j _ ↦ ?_
  apply (Matrix.abv_det_le_prod_sum_abv' _ abv).trans
  have heq : (∏ _ : Fin (μ.colLen j), (n : ℝ) * B) = ((n : ℝ) * B) ^ μ.colLen j := by
    simp
  simp only [← heq, Matrix.submatrix_apply]
  refine Finset.prod_le_prod₀ (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abv.nonneg _) fun a _ ↦ ?_
  have hj := (μ.colLen_anti 0 j (Nat.zero_le j)).trans hμ
  calc
    _ ≤ ∑ _b : Fin (μ.colLen j), (B : ℝ) := Finset.sum_le_sum fun b _ ↦ hY _ _
    _ = (μ.colLen j : ℝ) * B := by simp [nsmul_eq_mul]
    _ ≤ n * B := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj) B.coe_nonneg

/-- After an invertible change of rows `A`, evaluation on the root-of-unity grid gives a
spanning family in dual bideterminant coordinates. If the entries of `A` are algebraic
integers with all conjugates bounded by `B`, then the coordinates of the family are also
algebraic integers, with all conjugates bounded by `(n * N * B) ^ μ.card`. -/
theorem span_bounded_integral_bideterminant_evaluations {N n : ℕ}
    (μ : YoungDiagram) (hμ : μ.colLen 0 ≤ n) (A : GL (Fin N) ℂ) {B : ℝ≥0}
    (hA : ∀ i j, IsIntegral ℤ ((A : Matrix (Fin N) (Fin N) ℂ) i j))
    (hB : ∀ (σ : ℂ ≃+* ℂ) i j, ‖σ ((A : Matrix (Fin N) (Fin N) ℂ) i j)‖ ≤ B) :
    ∃ V : Set (BoundedSSYT N μ → ℂ), Submodule.span ℂ V = ⊤ ∧
      ∀ v ∈ V, (∃ X : Matrix (Fin N) (Fin n) ℂ,
        (∀ i j, ∃ m : ℕ, 0 < m ∧ X i j ^ m = 1) ∧
        v = evalVector μ hμ ((A : Matrix (Fin N) (Fin N) ℂ) * X)) ∧
        ∀ T, IsIntegral ℤ (v T) ∧ ∀ σ : ℂ ≃+* ℂ, ‖σ (v T)‖ ≤ ((n : ℝ) * N * B) ^ μ.card := by
  let s : Set ℂ := {z | ∃ m : ℕ, 0 < m ∧ z ^ m = 1}
  have hs : s.Infinite := by
    let ζ (m : ℕ) := Complex.exp (2 * Real.pi * Complex.I / (↑(m + 1) : ℂ))
    have hζ (m : ℕ) : IsPrimitiveRoot (ζ m) (m + 1) :=
      Complex.isPrimitiveRoot_exp (m + 1) (Nat.succ_ne_zero m)
    have hinj : Function.Injective ζ := fun a b hab ↦ Nat.succ.inj <| calc
      a + 1 = orderOf (ζ a) := (hζ a).eq_orderOf
      _ = orderOf (ζ b) := congrArg orderOf hab
      _ = b + 1 := (hζ b).eq_orderOf.symm
    exact (Set.infinite_range_of_injective hinj).mono (by
      rintro _ ⟨m, rfl⟩
      exact ⟨m + 1, Nat.succ_pos _, (hζ m).pow_eq_one⟩)
  refine ⟨_, span_range_eval_bideterminant_mul_eq_top μ hμ A (fun _ ↦ hs)
    (g := 1) one_ne_zero, ?_⟩
  rintro _ ⟨x, rfl⟩
  let X := Matrix.of (fun i j ↦ x.val (i, j))
  have hX (i : Fin N) (j : Fin n) : ∃ m : ℕ, 0 < m ∧ (X i j) ^ m = 1 :=
    Set.mem_pi.mp x.property.1 (i, j) (Set.mem_univ _)
  refine ⟨⟨X, hX, rfl⟩, fun T ↦ ?_⟩
  simp only [evalVector_apply]
  refine ⟨isIntegral_eval_bideterminant μ hμ (ssytFilling T) fun i j ↦ ?_, fun σ ↦ ?_⟩
  · rw [Matrix.mul_apply]
    apply IsIntegral.sum
    intro k _
    obtain ⟨m, hm, hx⟩ := hX k j
    exact (hA i k).mul (IsIntegral.of_pow hm (hx ▸ isIntegral_one))
  · have hmap := map_eval_bideterminant σ.toRingHom μ hμ (ssytFilling T)
      ((A : Matrix (Fin N) (Fin N) ℂ) * X)
    rw [Matrix.map_mul] at hmap
    have hnorm := abv_eval_bideterminant_le μ hμ (ssytFilling T) (NormedField.toAbsoluteValue ℂ)
      (B := (N : ℝ≥0) * B) (Y := (A : Matrix (Fin N) (Fin N) ℂ).map σ.toRingHom * X.map σ.toRingHom)
    have hbound (i : Fin N) (j : Fin n) := Matrix.norm_mul_apply_le_of_le
      ((A : Matrix (Fin N) (Fin N) ℂ).map σ.toRingHom) (X.map σ.toRingHom) i j
      (hB σ i) (b := 1) fun k ↦ by
        obtain ⟨m, hm, hx⟩ := hX k j
        have hpow : (σ (X k j)) ^ m = 1 := by rw [← map_pow, hx, map_one]
        exact (Complex.norm_eq_one_of_pow_eq_one hpow hm.ne').le
    have h := hnorm fun i j ↦ by
      simpa only [NormedField.toAbsoluteValue_apply, Fintype.card_fin, mul_one, NNReal.coe_mul,
        NNReal.coe_natCast] using hbound i j
    rw [← hmap, NormedField.toAbsoluteValue_apply] at h
    rw [mul_assoc]
    exact h

end TauCeti.DualWeylModule
