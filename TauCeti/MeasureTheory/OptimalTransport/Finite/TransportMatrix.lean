/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Matrix.Basic
public import TauCeti.MeasureTheory.OptimalTransport.Coupling
public import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Finite transport plans as matrices

On finite spaces, a probability mass function on a product is the same data as a nonnegative
matrix of total mass one. Prescribing its two marginals says exactly that the row and column sums
of this matrix are the prescribed probability vectors.

This file packages that correspondence. `TauCeti.TransportMatrix μ ν` is the type of
`ℝ≥0∞`-valued matrices with row sums `μ` and column sums `ν`, and
`TauCeti.transportMatrixEquiv` identifies it with the subtype of product PMFs whose two
pushforwards are `μ` and `ν`. The codomain `ℝ≥0∞` makes nonnegativity intrinsic, rather than
a separate side condition. `TauCeti.TransportMatrix.isCoupling_toPMF_toMeasure` identifies the
associated measure as a coupling of the marginal measures.

The entries are also read as a real-valued function `TauCeti.TransportMatrix.toRealFun` on the
product, whose row and column sums are the real marginal masses, and the total
`TauCeti.TransportMatrix.cost` of a matrix against a real cost function is recorded here. Both
are basic transportation-matrix API rather than duality results, and the cost is allowed to be
negative because the finite transport problem is a linear program.

It is the representation used by the finite primal and dual problems, as in
`TauCeti.MeasureTheory.OptimalTransport.Finite.Duality`.
-/

public section

noncomputable section

open scoped BigOperators ENNReal

namespace TauCeti

universe u v

variable {ι : Type u} {κ : Type v}

section Matrix

variable [Fintype ι] [Fintype κ]

/-- A finite transportation matrix with prescribed row distribution `μ` and column distribution
`ν`. Nonnegativity is built into the `ℝ≥0∞`-valued matrix. -/
structure TransportMatrix (μ : PMF ι) (ν : PMF κ) where
  /-- The mass assigned to each source-target pair. -/
  matrix : Matrix ι κ ℝ≥0∞
  /-- Every row has the mass prescribed by the source distribution. -/
  row_sum : ∀ i, ∑ j, matrix i j = μ i
  /-- Every column has the mass prescribed by the target distribution. -/
  col_sum : ∀ j, ∑ i, matrix i j = ν j

/-- Nonnegative real arrays with the row and column sums prescribed by `μ` and `ν`. -/
abbrev RealPlans (μ : PMF ι) (ν : PMF κ) : Set (ι × κ → ℝ) :=
  {f | (∀ q, 0 ≤ f q) ∧ (∀ i, ∑ j, f (i, j) = (μ i).toReal) ∧
    ∀ j, ∑ i, f (i, j) = (ν j).toReal}

attribute [simp] TransportMatrix.row_sum TransportMatrix.col_sum

/-- An entry of a real plan is at most the mass of its row. -/
theorem le_toReal_fst_of_mem_realPlans {μ : PMF ι} {ν : PMF κ} {f : ι × κ → ℝ}
    (hf : f ∈ RealPlans μ ν) (q : ι × κ) : f q ≤ (μ q.1).toReal := by
  rw [← hf.2.1 q.1]
  exact Finset.single_le_sum (fun j _ ↦ hf.1 (q.1, j)) (Finset.mem_univ q.2)

/-- An entry of a real plan is at most the mass of its column. -/
theorem le_toReal_snd_of_mem_realPlans {μ : PMF ι} {ν : PMF κ} {f : ι × κ → ℝ}
    (hf : f ∈ RealPlans μ ν) (q : ι × κ) : f q ≤ (ν q.2).toReal := by
  rw [← hf.2.2 q.2]
  exact Finset.single_le_sum (fun i _ ↦ hf.1 (i, q.2)) (Finset.mem_univ q.1)

/-- Every entry of a feasible plan between singleton carriers has mass one. -/
theorem apply_eq_one_of_mem_realPlans_unique [Unique ι] [Unique κ] {μ : PMF ι} {ν : PMF κ}
    {F : ι × κ → ℝ} (hF : F ∈ RealPlans μ ν) (q : ι × κ) : F q = 1 := by
  obtain ⟨i, j⟩ := q
  simpa [Subsingleton.elim j default, PMF.apply_eq_one_of_subsingleton] using hF.2.1 i

/-- Feasibility of a real plan on singleton carriers fixes its only entry. -/
theorem mem_realPlans_unique_iff [Unique ι] [Unique κ] (μ : PMF ι) (ν : PMF κ) (F : ι × κ → ℝ) :
    F ∈ RealPlans μ ν ↔ F default = 1 := by
  refine ⟨fun h ↦ apply_eq_one_of_mem_realPlans_unique h _, fun h ↦ ?_⟩
  have hF (q : ι × κ) : F q = 1 := (congrArg F (Subsingleton.elim q default)).trans h
  exact ⟨fun _ ↦ by simp [hF], fun _ ↦ by simp [hF, PMF.apply_eq_one_of_subsingleton],
    fun _ ↦ by simp [hF, PMF.apply_eq_one_of_subsingleton]⟩

namespace TransportMatrix

variable {μ : PMF ι} {ν : PMF κ}

/-- Coerce a transportation matrix to its entries, allowing the notation `A i j`. -/
instance : CoeFun (TransportMatrix μ ν) fun _ ↦ ι → κ → ℝ≥0∞ :=
  ⟨TransportMatrix.matrix⟩

/-- Transportation matrices are equal when all their entries are equal. -/
@[ext]
theorem ext {A B : TransportMatrix μ ν} (h : ∀ i j, A i j = B i j) : A = B := by
  cases A with
  | mk A hArow hAcol =>
    cases B with
    | mk B hBrow hBcol =>
      have : A = B := Matrix.ext fun i j ↦ h i j
      subst this
      rfl

/-- The independent transportation matrix, whose entries are products of marginal masses. -/
def independent (μ : PMF ι) (ν : PMF κ) : TransportMatrix μ ν where
  matrix i j := μ i * ν j
  row_sum i := by
    rw [← Finset.mul_sum]
    simpa only [tsum_fintype, mul_one] using congrArg (μ i * ·) ν.tsum_coe
  col_sum j := by
    rw [← Finset.sum_mul]
    simpa only [tsum_fintype, one_mul] using congrArg (· * ν j) μ.tsum_coe

@[simp]
theorem independent_apply (μ : PMF ι) (ν : PMF κ) (i : ι) (j : κ) :
    independent μ ν i j = μ i * ν j := by
  rfl

/-- A transportation matrix gives a probability mass function on the product by reading its
entries as point masses. -/
def toPMF (A : TransportMatrix μ ν) : PMF (ι × κ) :=
  PMF.ofFintype (fun p ↦ A p.1 p.2) <| by
    rw [Fintype.sum_prod_type]
    calc
      ∑ i, ∑ j, A i j = ∑ i, μ i := Finset.sum_congr rfl fun i _ ↦ A.row_sum i
      _ = 1 := by simpa only [tsum_fintype] using μ.tsum_coe

@[simp]
theorem toPMF_apply (A : TransportMatrix μ ν) (p : ι × κ) : A.toPMF p = A p.1 p.2 :=
  by rfl

/-- Every entry of a transportation matrix is finite: it is bounded by a marginal mass. -/
theorem apply_ne_top (A : TransportMatrix μ ν) (i : ι) (j : κ) : A i j ≠ ⊤ := by
  refine ne_top_of_le_ne_top (μ.apply_ne_top i) ?_
  rw [← A.row_sum i]
  exact Finset.single_le_sum (f := fun j ↦ A i j) (fun _ _ ↦ zero_le) (Finset.mem_univ j)

/-- Every entry of a transportation matrix is at most its row mass. -/
theorem apply_le_row (A : TransportMatrix μ ν) (i : ι) (j : κ) : A i j ≤ μ i := by
  rw [← A.row_sum i]
  exact Finset.single_le_sum (f := fun j ↦ A i j) (fun _ _ ↦ zero_le) (Finset.mem_univ j)

/-- Every entry of a transportation matrix is at most its column mass. -/
theorem apply_le_col (A : TransportMatrix μ ν) (i : ι) (j : κ) : A i j ≤ ν j := by
  rw [← A.col_sum j]
  exact Finset.single_le_sum (f := fun i ↦ A i j) (fun _ _ ↦ zero_le) (Finset.mem_univ i)

/-- The entries of a transportation matrix, read as a real-valued function on the product. -/
def toRealFun (A : TransportMatrix μ ν) (q : ι × κ) : ℝ := (A q.1 q.2).toReal

/-- The defining formula for the real-valued entries. -/
@[simp]
theorem toRealFun_apply (A : TransportMatrix μ ν) (q : ι × κ) :
    A.toRealFun q = (A q.1 q.2).toReal := (rfl)

/-- The real-valued entries of a transportation matrix are nonnegative. -/
theorem toRealFun_nonneg (A : TransportMatrix μ ν) (q : ι × κ) : 0 ≤ A.toRealFun q :=
  ENNReal.toReal_nonneg

/-- The real-valued row sums are the masses of the source distribution. -/
theorem sum_toRealFun_row (A : TransportMatrix μ ν) (i : ι) :
    ∑ j, A.toRealFun (i, j) = (μ i).toReal := by
  simp only [toRealFun_apply]
  rw [← ENNReal.toReal_sum fun j _ ↦ A.apply_ne_top i j, A.row_sum]

/-- The real-valued column sums are the masses of the target distribution. -/
theorem sum_toRealFun_col (A : TransportMatrix μ ν) (j : κ) :
    ∑ i, A.toRealFun (i, j) = (ν j).toReal := by
  simp only [toRealFun_apply]
  rw [← ENNReal.toReal_sum fun i _ ↦ A.apply_ne_top i j, A.col_sum]

/-- The real entries of a transportation matrix form a real plan. -/
theorem toRealFun_mem_realPlans (A : TransportMatrix μ ν) :
    A.toRealFun ∈ RealPlans μ ν :=
  ⟨A.toRealFun_nonneg, A.sum_toRealFun_row, A.sum_toRealFun_col⟩

/-- Convert a nonnegative real plan with prescribed marginals to a transportation matrix. -/
def ofRealFun {f : ι × κ → ℝ} (hf : f ∈ RealPlans μ ν) : TransportMatrix μ ν where
  matrix i j := ENNReal.ofReal (f (i, j))
  row_sum i := by
    rw [← ENNReal.ofReal_sum_of_nonneg fun j _ ↦ hf.1 (i, j), hf.2.1 i,
      ENNReal.ofReal_toReal (μ.apply_ne_top i)]
  col_sum j := by
    rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ hf.1 (i, j), hf.2.2 j,
      ENNReal.ofReal_toReal (ν.apply_ne_top j)]

/-- The entries of a matrix converted from a real plan. -/
@[simp]
theorem ofRealFun_apply {f : ι × κ → ℝ} (hf : f ∈ RealPlans μ ν) (i : ι) (j : κ) :
    ofRealFun hf i j = ENNReal.ofReal (f (i, j)) := by
  rfl

/-- Converting a real plan to a matrix preserves every real entry. -/
@[simp]
theorem toRealFun_ofRealFun {f : ι × κ → ℝ} (hf : f ∈ RealPlans μ ν) :
    (ofRealFun hf).toRealFun = f := by
  funext q
  rw [toRealFun_apply]
  exact ENNReal.toReal_ofReal (hf.1 q)

/-- Converting the real entries of a transportation matrix back recovers the matrix. -/
@[simp]
theorem ofRealFun_toRealFun (A : TransportMatrix μ ν) :
    ofRealFun A.toRealFun_mem_realPlans = A := by
  apply ext
  intro i j
  rw [ofRealFun_apply, toRealFun_apply, ENNReal.ofReal_toReal (A.apply_ne_top i j)]

/-- The real-valued entries of a transportation matrix have total mass one. -/
theorem sum_toRealFun (A : TransportMatrix μ ν) : ∑ p, A.toRealFun p = 1 := by
  simpa only [toRealFun_apply, toPMF_apply] using PMF.sum_toReal_eq_one A.toPMF

/-- The total cost of a finite transportation matrix. The cost function is real-valued, so
negative costs are allowed. -/
def cost (c : ι × κ → ℝ) (A : TransportMatrix μ ν) : ℝ := ∑ q, c q * A.toRealFun q

/-- The defining formula for the cost. The body of the definition is not exposed, so this is
the lemma downstream modules should rewrite with. -/
theorem cost_def (c : ι × κ → ℝ) (A : TransportMatrix μ ν) :
    A.cost c = ∑ q, c q * A.toRealFun q := (rfl)

/-- The cost of a matrix converted from a real plan is the cost of that plan. -/
theorem cost_ofRealFun (c : ι × κ → ℝ) {f : ι × κ → ℝ} (hf : f ∈ RealPlans μ ν) :
    (ofRealFun hf).cost c = ∑ q, c q * f q := by
  rw [cost_def, toRealFun_ofRealFun]

/-- Adding a constant to every entry of a cost adds that constant to the matrix cost. -/
@[simp]
theorem cost_add_const (c : ι × κ → ℝ) (A : TransportMatrix μ ν) (a : ℝ) :
    A.cost (fun p ↦ c p + a) = A.cost c + a := by
  simp only [cost_def, add_mul, Finset.sum_add_distrib, ← Finset.mul_sum, A.sum_toRealFun,
    mul_one]

end TransportMatrix

end Matrix

namespace TransportMatrix

variable [Fintype ι] [Fintype κ]
variable {μ : PMF ι} {ν : PMF κ}

/-- The PMF associated to a transportation matrix has the prescribed first marginal. -/
@[simp]
theorem map_fst_toPMF (A : TransportMatrix μ ν) : A.toPMF.map Prod.fst = μ :=
  (A.toPMF.map_fst_eq_iff_fintype μ).2 A.row_sum

/-- The PMF associated to a transportation matrix has the prescribed second marginal. -/
@[simp]
theorem map_snd_toPMF (A : TransportMatrix μ ν) : A.toPMF.map Prod.snd = ν :=
  (A.toPMF.map_snd_eq_iff_fintype ν).2 A.col_sum

/-- The transportation matrix obtained by recording the point masses of a finite product PMF
with prescribed marginals. -/
def ofPMF (π : PMF (ι × κ)) (hμ : π.map Prod.fst = μ) (hν : π.map Prod.snd = ν) :
    TransportMatrix μ ν where
  matrix i j := π (i, j)
  row_sum := (π.map_fst_eq_iff_fintype μ).1 hμ
  col_sum := (π.map_snd_eq_iff_fintype ν).1 hν

@[simp]
theorem ofPMF_apply (π : PMF (ι × κ)) (hμ : π.map Prod.fst = μ)
    (hν : π.map Prod.snd = ν) (i : ι) (j : κ) :
    ofPMF π hμ hν i j = π (i, j) := by
  rfl

@[simp]
theorem toPMF_ofPMF (π : PMF (ι × κ)) (hμ : π.map Prod.fst = μ)
    (hν : π.map Prod.snd = ν) : (ofPMF π hμ hν).toPMF = π := by
  ext p
  rfl

@[simp]
theorem ofPMF_toPMF (A : TransportMatrix μ ν) :
    ofPMF A.toPMF A.map_fst_toPMF A.map_snd_toPMF = A := by
  ext i j
  rfl

end TransportMatrix

variable [Fintype ι] [Fintype κ]

/-- Finite product PMFs with prescribed marginals are equivalent to nonnegative transportation
matrices with the corresponding row and column sums. -/
def transportMatrixEquiv (μ : PMF ι) (ν : PMF κ) :
    {π : PMF (ι × κ) // π.map Prod.fst = μ ∧ π.map Prod.snd = ν} ≃
      TransportMatrix μ ν where
  toFun π := TransportMatrix.ofPMF π π.property.1 π.property.2
  invFun A := ⟨A.toPMF, A.map_fst_toPMF, A.map_snd_toPMF⟩
  left_inv π := by
    apply Subtype.ext
    exact TransportMatrix.toPMF_ofPMF (μ := μ) (ν := ν) π.val π.property.1 π.property.2
  right_inv := TransportMatrix.ofPMF_toPMF

@[simp]
theorem transportMatrixEquiv_apply (μ : PMF ι) (ν : PMF κ)
    (π : {π : PMF (ι × κ) // π.map Prod.fst = μ ∧ π.map Prod.snd = ν})
    (i : ι) (j : κ) :
    transportMatrixEquiv μ ν π i j = π.val (i, j) :=
  by rfl

@[simp]
theorem transportMatrixEquiv_symm_apply (μ : PMF ι) (ν : PMF κ)
    (A : TransportMatrix μ ν) (p : ι × κ) :
    ((transportMatrixEquiv μ ν).symm A).val p = A p.1 p.2 := by
  rfl

section Measure

variable [MeasurableSpace ι] [MeasurableSpace κ] {μ : PMF ι} {ν : PMF κ}

/-- The measure a finite transportation matrix defines is a coupling of the two marginals. -/
theorem TransportMatrix.isCoupling_toPMF_toMeasure (A : TransportMatrix μ ν) :
    IsCoupling A.toPMF.toMeasure μ.toMeasure ν.toMeasure where
  fst_eq := by
    rw [MeasureTheory.Measure.fst,
      PMF.toMeasure_map Prod.fst A.toPMF measurable_fst, A.map_fst_toPMF]
  snd_eq := by
    rw [MeasureTheory.Measure.snd,
      PMF.toMeasure_map Prod.snd A.toPMF measurable_snd, A.map_snd_toPMF]

variable [MeasurableSingletonClass ι] [MeasurableSingletonClass κ]

/-- Every coupling of finite probability laws is represented by a transportation matrix. -/
theorem IsCoupling.exists_transportMatrix {π : MeasureTheory.Measure (ι × κ)}
    (hπ : IsCoupling π μ.toMeasure ν.toMeasure) :
    ∃ A : TransportMatrix μ ν, A.toPMF.toMeasure = π := by
  have : MeasureTheory.IsProbabilityMeasure π := hπ.isProbabilityMeasure
  have hμ : π.toPMF.map Prod.fst = μ := by
    apply PMF.toMeasure_injective
    rw [← PMF.toMeasure_map _ _ measurable_fst, MeasureTheory.Measure.toPMF_toMeasure]
    exact hπ.fst_eq
  have hν : π.toPMF.map Prod.snd = ν := by
    apply PMF.toMeasure_injective
    rw [← PMF.toMeasure_map _ _ measurable_snd, MeasureTheory.Measure.toPMF_toMeasure]
    exact hπ.snd_eq
  exact ⟨TransportMatrix.ofPMF π.toPMF hμ hν, by simp⟩

end Measure

end TauCeti
