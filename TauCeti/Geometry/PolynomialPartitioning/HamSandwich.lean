/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TauCeti.Algebra.MvPolynomial.SignSets
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.Topology.Algebra.MvPolynomial
import TauCeti.Data.Finsupp.Weight
import TauCeti.Geometry.Euclidean.HamSandwich
import TauCeti.MeasureTheory.Measure.MvPolynomialZeroLocus

/-!
# The polynomial ham sandwich theorem for measures that vanish on hypersurfaces

The polynomial ham sandwich theorem of Stone and Tukey: fewer than `(n + D choose n)` finite
measures on `ℝⁿ`, each of which gives measure zero to the zero set of every nonzero polynomial of
degree at most `D`, are simultaneously bisected by one nonzero polynomial `f` of degree at most
`D`, in the strong sense that the two open sides `MvPolynomial.posSet f` and
`MvPolynomial.negSet f` carry equal mass for each measure. This applies in particular to every
finite measure absolutely continuous with respect to Lebesgue measure, since the zero set of a
nonzero polynomial is Lebesgue-null.

The variables form any finite type `σ`, and `n` is its cardinality.

## Main declarations

* `MvPolynomial.exists_polynomial_measure_posSet_eq_measure_negSet`: the polynomial ham sandwich
  theorem for measures that vanish on the zero sets of nonzero polynomials of degree at most `D`.
* `MvPolynomial.exists_polynomial_measure_posSet_eq_measure_negSet_of_absolutelyContinuous`: the
  same for measures absolutely continuous with respect to Lebesgue measure.

## Implementation notes

The proof applies the ham sandwich theorem for hyperplanes, `TauCeti.ham_sandwich`, after the
Veronese map, which sends `x` to the vector of values at `x` of the nonconstant monomials of
degree at most `D`. There are `(n + D choose n) - 1` such monomials, and an affine hyperplane
pulls back along the Veronese map to the zero set of a nonzero polynomial of degree at most `D`.

## References

* Larry Guth and Nets Hawk Katz, *On the Erdős distinct distances problem in the plane*,
  Ann. of Math. 181 (2015), Theorem 4.3 and its proof.
* Haim Kaplan, Jiří Matoušek and Micha Sharir, *Simple proofs of classical theorems in discrete
  geometry via the Guth–Katz polynomial partitioning technique*, Discrete Comput. Geom. 48 (2012),
  Theorem 2.5 and its proof.
* A. H. Stone and J. W. Tukey, *Generalized sandwich theorems*, Duke Math. J. 9 (1942),
  356–359.
-/

public section

open MeasureTheory Set

namespace MvPolynomial

variable {σ : Type*} [Fintype σ] {D : ℕ}

open scoped Classical in
/-- The exponents of the nonconstant monomials of degree at most `D`. -/
private noncomputable def veroneseIndex (σ : Type*) [Fintype σ] (D : ℕ) : Finset (σ →₀ ℕ) :=
  (Finsupp.finite_of_degree_le (σ := σ) D).toFinset.erase 0

private theorem mem_veroneseIndex {d : σ →₀ ℕ} :
    d ∈ veroneseIndex σ D ↔ d ≠ 0 ∧ d.degree ≤ D := by
  classical
  simp [veroneseIndex]

/-- There are `(n + D choose n) - 1` nonconstant monomials of degree at most `D`. -/
private theorem card_veroneseIndex :
    (veroneseIndex σ D).card + 1 = (Fintype.card σ + D).choose (Fintype.card σ) := by
  classical
  have h0 : (0 : σ →₀ ℕ) ∈ (Finsupp.finite_of_degree_le (σ := σ) D).toFinset := by simp
  rw [veroneseIndex, Finset.card_erase_add_one h0, ← Nat.card_eq_card_finite_toFinset,
    Set.coe_ofPred, Finsupp.card_degree_le_eq_choose, add_comm]

/-- The Veronese map: the values at `x` of the nonconstant monomials of degree at most `D`. -/
private noncomputable def veronese (D : ℕ) (x : σ → ℝ) :
    EuclideanSpace ℝ (veroneseIndex σ D) :=
  WithLp.toLp 2 fun d => eval x (monomial d.val 1)

private theorem continuous_veronese : Continuous (veronese (σ := σ) D) :=
  (PiLp.continuous_toLp 2 _).comp <| continuous_pi fun _ => continuous_eval _

/-- The polynomial whose zero set is the preimage of the hyperplane `⟪a, y⟫ = b` under the
Veronese map. -/
private noncomputable def veronesePoly (a : EuclideanSpace ℝ (veroneseIndex σ D)) (b : ℝ) :
    MvPolynomial σ ℝ :=
  ∑ d, monomial d.val (a d) - C b

private theorem eval_veronesePoly (a : EuclideanSpace ℝ (veroneseIndex σ D)) (b : ℝ)
    (x : σ → ℝ) : eval x (veronesePoly a b) = inner ℝ a (veronese D x) - b := by
  simp [veronesePoly, veronese, PiLp.inner_apply, eval_monomial, mul_comm]

private theorem veronesePoly_ne_zero {a : EuclideanSpace ℝ (veroneseIndex σ D)} (ha : a ≠ 0)
    (b : ℝ) : veronesePoly a b ≠ 0 := by
  classical
  obtain ⟨d, hd⟩ : ∃ d, a d ≠ 0 := by
    by_contra! h
    exact ha (PiLp.ext h)
  have hcoeff : (veronesePoly a b).coeff d.val = a d := by
    have hd0 : d.val ≠ 0 := (mem_veroneseIndex.1 d.property).1
    simp [veronesePoly, coeff_monomial, coeff_C, hd0]
  intro h
  exact hd (by simpa [h] using hcoeff.symm)

private theorem totalDegree_veronesePoly_le (a : EuclideanSpace ℝ (veroneseIndex σ D)) (b : ℝ) :
    (veronesePoly a b).totalDegree ≤ D := by
  refine (totalDegree_sub_C_le _ _).trans <| (totalDegree_finsetSum _ _).trans <|
    Finset.sup_le fun d _ => (totalDegree_monomial_le _ _).trans ?_
  simpa [Finsupp.sum, Finsupp.degree_apply] using (mem_veroneseIndex.1 d.property).2

/-- **The polynomial ham sandwich theorem** of Stone and Tukey, for measures that vanish on
hypersurfaces. Let `σ` be a finite type with `n` elements. Fewer than `(n + D choose n)` finite
measures on `σ → ℝ`, each giving measure zero to the zero set of every nonzero polynomial of total
degree at most `D`, are bisected by one nonzero polynomial `f` of total degree at most `D`: the
two open sides `posSet f` and `negSet f` have equal measure for each of them. -/
theorem exists_polynomial_measure_posSet_eq_measure_negSet {ι : Type*} [Fintype ι]
    (hι : Fintype.card ι < (Fintype.card σ + D).choose (Fintype.card σ))
    (μ : ι → Measure (σ → ℝ)) [∀ i, IsFiniteMeasure (μ i)]
    (hμ : ∀ i (g : MvPolynomial σ ℝ), g ≠ 0 → g.totalDegree ≤ D → μ i (zeroSet g) = 0) :
    ∃ f : MvPolynomial σ ℝ, f ≠ 0 ∧ f.totalDegree ≤ D ∧
      ∀ i, μ i (posSet f) = μ i (negSet f) := by
  rw [← card_veroneseIndex, Nat.lt_succ_iff] at hι
  rcases (veroneseIndex σ D).eq_empty_or_nonempty with hS | hS
  · -- Without nonconstant monomials there are no measures, and `1` is a bisecting polynomial.
    have : IsEmpty ι := Fintype.card_eq_zero_iff.1 (by simpa [hS] using hι)
    exact ⟨1, one_ne_zero, by simp, isEmptyElim⟩
  have : Nonempty (veroneseIndex σ D) := hS.to_subtype
  have hv : Measurable (veronese (σ := σ) D) := continuous_veronese.measurable
  -- The preimages of the hyperplane and of its two open sides under the Veronese map.
  have hzero (a : EuclideanSpace ℝ (veroneseIndex σ D)) (b : ℝ) :
      veronese D ⁻¹' {y | inner ℝ a y = b} = zeroSet (veronesePoly a b) := by
    ext x
    simp [eval_veronesePoly, sub_eq_zero]
  have hneg (a : EuclideanSpace ℝ (veroneseIndex σ D)) (b : ℝ) :
      veronese D ⁻¹' {y | inner ℝ a y < b} = negSet (veronesePoly a b) := by
    ext x
    simp [eval_veronesePoly]
  have hpos (a : EuclideanSpace ℝ (veroneseIndex σ D)) (b : ℝ) :
      veronese D ⁻¹' {y | b < inner ℝ a y} = posSet (veronesePoly a b) := by
    ext x
    simp [eval_veronesePoly]
  obtain ⟨a, ha, b, hab⟩ := TauCeti.ham_sandwich (fun i => (μ i).map (veronese D))
    (fun i a ha b => by
      rw [Measure.map_apply hv (measurableSet_eq_fun (by fun_prop) measurable_const), hzero]
      exact hμ i _ (veronesePoly_ne_zero ha b) (totalDegree_veronesePoly_le a b))
    (fun _ => by simpa using hι)
  refine ⟨veronesePoly a b, veronesePoly_ne_zero ha b, totalDegree_veronesePoly_le a b,
    fun i => ?_⟩
  have h := hab i
  rw [Measure.map_apply hv (measurableSet_lt (by fun_prop) measurable_const),
    Measure.map_apply hv (measurableSet_lt measurable_const (by fun_prop)), hneg, hpos] at h
  exact h.symm

/-- **The polynomial ham sandwich theorem** of Stone and Tukey, for measures absolutely
continuous with respect to Lebesgue measure. Let `σ` be a finite type with `n` elements. Fewer
than `(n + D choose n)` finite measures on `σ → ℝ` that are absolutely continuous with respect to
Lebesgue measure are bisected by one nonzero polynomial `f` of total degree at most `D`: the two
open sides `posSet f` and `negSet f` have equal measure for each of them. -/
theorem exists_polynomial_measure_posSet_eq_measure_negSet_of_absolutelyContinuous
    {ι : Type*} [Fintype ι] (hι : Fintype.card ι < (Fintype.card σ + D).choose (Fintype.card σ))
    (μ : ι → Measure (σ → ℝ)) [∀ i, IsFiniteMeasure (μ i)] (hμ : ∀ i, μ i ≪ volume) :
    ∃ f : MvPolynomial σ ℝ, f ≠ 0 ∧ f.totalDegree ≤ D ∧
      ∀ i, μ i (posSet f) = μ i (negSet f) :=
  exists_polynomial_measure_posSet_eq_measure_negSet hι μ fun i g hg _ =>
    hμ i (by rw [zeroSet_def]; exact volume_setOfPred_eval_eq_zero g hg)

end MvPolynomial
