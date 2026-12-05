/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.FirstMinimum
public import TauCeti.LinearAlgebra.Matrix.Diagonal
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ShortBasis
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Hyperbolic
public import TauCeti.Algebra.Lie.Orthogonal.Basic
public import TauCeti.Analysis.SpecialFunctions.Log.Base

/-!
# Dyadic profiles and dual bases for definite Hermitian lattices

For a definite framed Hermitian space `V` over a CM field `E` and a full lattice `L`, the
short-basis theorem (`exists_basis_traceCoords_sq_le_discr_relIndex`) supplies a basis of
`E^n` by vectors of `L` whose trace lengths are bounded by a quantity depending only on
`E`, the rank and the dual index `[Lᵛ : L ∩ Lᵛ]`. This file builds the two pieces of
reduction data that the finite-volume argument reads off such a basis.

* The **dyadic profile**: each basis vector has a length in `(2 ^ (x i - 1), 2 ^ (x i)]`
  for an integer `x i`, so rescaling its archimedean coordinates by `2 ^ (-x i)` lands
  in the closed unit ball of the Euclidean space of archimedean coordinates — a fixed
  compact set, independent of the basis. The exponents satisfy `∑ i, x i ≤ c` for an
  explicit `c` built from the short-basis bound. This is the dyadic-profile package of
  adelic reduction theory, expressed through the archimedean coordinates and the vector
  length of `FirstMinimum.lean` in place of a frame length at an adelic matrix.

* The **dual basis**: the basis dual to a rational basis for the Gram form,
  `formDual`, obtained by inverting `Mᴴ * J` for a matrix `M` of basis vectors, with
  the columns indexed by a finset optionally set to zero (`formDualOff`, through
  `Finset.projectionOff` from `TauCeti/LinearAlgebra/Matrix/Diagonal.lean`). These
  facts hold for *every* basis and carry no integrality information about the
  lattice: for every basis `b` of `E^n`, `Mᴴ * J` has unit determinant
  (`isUnit_det_star_toMatrix_mul_gram`), so the dual vectors pair with the columns
  to the Kronecker delta (`gramForm_col_dualVec`); and for every matrix the dual
  vectors lie in the Hermitian dual of the integral span of the columns
  (`dualVec_mem_gramDual_span`; for singular `Mᴴ * J` the inverse is zero). That span
  may be a proper sublattice of `L`, so this is weaker than membership in the dual
  of `L`. The predicate `IsNondegenerateIsotropicOff` records the two conditions of
  the source's dual-basis package that are not automatic for the discarded finset
  — unit determinant, and isotropy of the columns indexed by it. The source's
  integrality and boundedness conditions (pairings and frames ranging in fixed
  finite or compact sets) are not part of the predicate defined here.

The definitions `formDual` and `formDualOff` and the pairing identity
follow `New.formDual` and `New.formDualOff` in
`src/Lib/Adelic/Reduction/FiniteVolume.lean` of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead1/grh), where the form
is carried by an invertible matrix over `E`; here the form is the Gram matrix of the
framed space, a plain matrix, so `formDual` is matrix-valued. The profile statement is
the analogue, for one definite space and its lattice, of
`New.Core.exists_isCompact_profileBases` in the same file: the compact set there is a
set of adelic matrices and the bound on the sum of the profile there is in terms of the
module of a determinant; here the compact set is the closed unit ball of archimedean
coordinates and the bound is the explicit short-basis bound.
-/

public section

open Matrix Module NumberField

namespace TauCeti.FramedHermitianSpace

variable {E ι : Type*} [Field E] [NumberField E] [IsCMField E] [Fintype ι] [DecidableEq ι]
  {s : ι → ℤˣ} (V : FramedHermitianSpace E s)

/-! ### The dual basis of a rational basis -/

/-- The matrix dual to the basis with columns `M` for the Gram form of `V`: the inverse
of `Mᴴ * J`, where `J` is the Gram matrix. When `Mᴴ * J` is invertible, its columns
pair with the columns of `M` to the Kronecker delta (`gramForm_col_dualVec`). -/
noncomputable def formDual (M : Matrix ι ι E) : Matrix ι ι E :=
  (star M * V.gram)⁻¹

/-- The defining equation of the dual matrix: `formDual M = (Mᴴ * J)⁻¹`. -/
theorem formDual_def (M : Matrix ι ι E) : V.formDual M = (star M * V.gram)⁻¹ := by
  simp only [formDual]

/-- The dual basis with the columns indexed by `t` set to zero: the product of the dual
matrix with the projection off `t`. -/
noncomputable def formDualOff (M : Matrix ι ι E) (t : Finset ι) : Matrix ι ι E :=
  V.formDual M * Finset.projectionOff t

/-- The defining equation of `formDualOff`: the dual matrix times the projection
off `t`. -/
theorem formDualOff_def (M : Matrix ι ι E) (t : Finset ι) :
    V.formDualOff M t = V.formDual M * Finset.projectionOff t := by
  simp only [formDualOff]

@[simp]
theorem formDualOff_apply (M : Matrix ι ι E) (t : Finset ι) (i j : ι) :
    V.formDualOff M t i j = if j ∈ t then 0 else V.formDual M i j := by
  rw [formDualOff_def, Finset.projectionOff_def, Matrix.mul_diagonal]
  by_cases hj : j ∈ t <;> simp [hj]

/-- The `j`-th vector of the dual basis: the `j`-th column of the dual matrix. -/
noncomputable def dualVec (M : Matrix ι ι E) (j : ι) : ι → E :=
  fun i ↦ V.formDual M i j

@[simp]
theorem dualVec_apply (M : Matrix ι ι E) (j k : ι) :
    V.dualVec M j k = V.formDual M k j := by
  simp only [dualVec]

/-- The Gram pairing of the `i`-th column of `M` with the `j`-th dual vector is the
Kronecker delta, provided `Mᴴ * J` has unit determinant. -/
theorem gramForm_col_dualVec (M : Matrix ι ι E) (hM : IsUnit (star M * V.gram).det)
    (i j : ι) :
    V.gramForm (fun k ↦ M k i) (V.dualVec M j) = if i = j then 1 else 0 := by
  have hW : star M * V.gram * V.formDual M = 1 := Matrix.mul_nonsing_inv _ hM
  have hdv : V.dualVec M j = V.formDual M *ᵥ Pi.single j 1 := by
    rw [Matrix.mulVec_single_one]
    funext k
    rw [dualVec_apply, Matrix.col_apply]
  have hcol : V.gram *ᵥ V.dualVec M j = (V.gram * V.formDual M) *ᵥ Pi.single j 1 := by
    rw [hdv, Matrix.mulVec_mulVec]
  rw [gramForm_apply, hcol, Matrix.mulVec_single_one]
  -- The `change` unfolds the dot product, the conjugate transpose applied to a
  -- column, and `Matrix.col`; none of these has an apply lemma in the form the
  -- sum below needs.
  change (∑ a, star (M a i) * (V.gram * V.formDual M) a j) = if i = j then 1 else 0
  calc (∑ a, star (M a i) * (V.gram * V.formDual M) a j)
      = (star M * (V.gram * V.formDual M)) i j := by
        conv_rhs => rw [Matrix.mul_apply]
        exact Finset.sum_congr rfl fun a _ ↦ by rw [Matrix.star_apply]
    _ = (star M * V.gram * V.formDual M) i j := by rw [Matrix.mul_assoc]
    _ = if i = j then 1 else 0 := by rw [hW, Matrix.one_apply]

/-- The columns of the truncated dual matrix `formDualOff M t` pair with the
columns of `M` to zero over the discarded indices `t` and to the Kronecker delta
off `t`, provided `Mᴴ * J` has unit determinant: the truncation exactly deletes the
dual vectors indexed by `t`. -/
theorem gramForm_col_formDualOff (M : Matrix ι ι E) (t : Finset ι)
    (hM : IsUnit (star M * V.gram).det) (i j : ι) :
    V.gramForm (fun k ↦ M k i) (fun k ↦ V.formDualOff M t k j) =
      if j ∈ t then 0 else if i = j then 1 else 0 := by
  by_cases hj : j ∈ t
  · have hzero : (fun k ↦ V.formDualOff M t k j) = 0 := by
      funext k
      simp [hj]
    rw [hzero]
    simp [hj]
  · have hdual : (fun k ↦ V.formDualOff M t k j) = V.dualVec M j := by
      funext k
      simp [hj]
    rw [hdual, V.gramForm_col_dualVec M hM i j]
    by_cases h : i = j <;> simp [h, hj]

/-- The dual vectors of a matrix with `Mᴴ * J` of unit determinant lie in the
Hermitian dual of the integral span of its columns: their pairings with every
integral combination of the columns are integral. -/
private theorem dualVec_mem_gramDual_span_of_isUnit_det (M : Matrix ι ι E)
    (hM : IsUnit (star M * V.gram).det) (j : ι) :
    V.dualVec M j ∈ V.gramDual
      (Submodule.span (𝓞 E) (Set.range fun i ↦ fun k ↦ M k i)) := by
  rw [mem_gramDual_iff]
  intro y hy
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨i, rfl⟩ := hy
    rw [← V.gramForm_star, V.gramForm_col_dualVec M hM i j]
    by_cases h : i = j
    · simp only [h, ite_true, star_one]
      exact ⟨1, map_one _⟩
    · simp only [h, ite_false, star_zero]
      exact ⟨0, map_zero _⟩
  | zero => simp
  | add y z _ _ hy hz =>
    rw [map_add]
    exact add_mem hy hz
  | smul a y _ hy =>
    rw [← algebraMap_smul E a y, map_smul, smul_eq_mul]
    obtain ⟨b, hb⟩ := hy
    exact ⟨a * b, by rw [map_mul, hb]⟩

/-- The dual vectors of any matrix lie in the Hermitian dual of the integral span
of its columns. When `Mᴴ * J` is singular its inverse is zero, so every dual vector
is zero. -/
theorem dualVec_mem_gramDual_span (M : Matrix ι ι E) (j : ι) :
    V.dualVec M j ∈ V.gramDual
      (Submodule.span (𝓞 E) (Set.range fun i ↦ fun k ↦ M k i)) := by
  by_cases hM : IsUnit (star M * V.gram).det
  · exact V.dualVec_mem_gramDual_span_of_isUnit_det M hM j
  · have hfd : V.formDual M = 0 := by
      rw [formDual_def, Matrix.nonsing_inv_apply_not_isUnit _ hM]
    have hzero : V.dualVec M j = 0 := by
      funext i
      simp [dualVec_apply, hfd]
    rw [hzero]
    exact zero_mem _

/-- The columns of `M` admit a dual basis for the Gram form of `V` (`Mᴴ * J` has unit
determinant), and the columns indexed by `t` span an isotropic subspace for the Gram
form.

This predicate carries no integrality condition. It is the nondegeneracy and
isotropy part of `New.IsBoundedDualBasis` in the source, which also requires the
Gram pairings, the adelic frame and the finite part to range in fixed finite or
compact sets. No such boundedness is asserted here: in rank one with Gram matrix
`1`, the matrix `M = 1 / N` satisfies this predicate at `∅` while its dual vector is
`N`, of arbitrary archimedean length. -/
structure IsNondegenerateIsotropicOff (M : Matrix ι ι E) (t : Finset ι) : Prop where
  /-- `Mᴴ * J` has unit determinant, so the dual vectors pair with the columns of
  `M` to the Kronecker delta (`gramForm_col_dualVec`). -/
  unit_det : IsUnit (star M * V.gram).det
  /-- The columns indexed by `t` are pairwise isotropic. -/
  isotropic : ∀ i ∈ t, ∀ j ∈ t, V.gramForm (fun k ↦ M k i) (fun k ↦ M k j) = 0

/-- Any matrix with `Mᴴ * J` of unit determinant satisfies the predicate at the empty
index set: no columns need to be discarded. -/
theorem isNondegenerateIsotropicOff_empty (M : Matrix ι ι E)
    (hM : IsUnit (star M * V.gram).det) :
    V.IsNondegenerateIsotropicOff M ∅ :=
  ⟨hM, fun i hi ↦ (Finset.notMem_empty i hi).elim⟩

open scoped NumberField.AdeleRing in
/-- **The isotropic field at a nonempty index set, when `p` is nonempty.** In the
hyperbolic space `H_p`, the identity matrix satisfies the predicate with the
whole first summand discarded: the columns indexed by `Sum.inl` are pairwise
isotropic for the hyperbolic Gram matrix `JD p E`, whose `inl`/`inl` block
vanishes, and `JD p E` has unit determinant (it is its own inverse). So, when
`p` is nonempty, the predicate has content at a nonempty `t`, not only at `∅`
as in `isNondegenerateIsotropicOff_empty`.

The hypotheses `hc : star c * c = -1` and `hε : ε + star ε = 1` are exactly the
inputs of `FramedHermitianSpace.hyperbolic`. Such a `c` is supplied by
`NumberField.IsCMField.exists_star_mul_self_eq_neg_one` when `E` contains a
primitive fourth and a primitive seventh root of unity, and such an `ε` is
supplied by `TauCeti.WeilData.traceOne`, from Weil data. The witness is
therefore conditional on those existence hypotheses. -/
theorem isNondegenerateIsotropicOff_hyperbolic_inl (p : Type*) [Fintype p] [DecidableEq p]
    {c ε : 𝔸ᶠ[E]} (hc : star c * c = -1) (hε : ε + star ε = 1) :
    (FramedHermitianSpace.hyperbolic p hc hε).IsNondegenerateIsotropicOff 1
      (Finset.univ.image Sum.inl) := by
  refine ⟨?_, ?_⟩
  · rw [FramedHermitianSpace.gram_hyperbolic]
    simpa using (Matrix.isUnit_iff_isUnit_det _).mp
      (LieAlgebra.Orthogonal.isUnit_JD p E)
  · intro i hi j hj
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨b, -, rfl⟩ := Finset.mem_image.mp hj
    have hcol : ∀ a : p, (fun k ↦ (1 : Matrix (p ⊕ p) (p ⊕ p) E) k (Sum.inl a)) =
        Pi.single (Sum.inl a) 1 := by
      intro a
      funext k
      simp [Pi.single_apply, Matrix.one_apply]
    rw [hcol a, hcol b, FramedHermitianSpace.gramForm_apply,
      FramedHermitianSpace.gram_hyperbolic, Matrix.mulVec_single_one]
    simp [dotProduct, LieAlgebra.Orthogonal.JD, Matrix.fromBlocks_apply₁₁]

/-- For every basis `b` of `E^n`, with `M` its matrix of columns, `Mᴴ * J` has unit
determinant. So every basis has a dual basis for the Gram form
(`gramForm_col_dualVec`), and it satisfies `IsNondegenerateIsotropicOff` at `∅`. -/
theorem isUnit_det_star_toMatrix_mul_gram (b : Basis ι E (ι → E)) :
    IsUnit (star ((Pi.basisFun E ι).toMatrix b) * V.gram).det := by
  have hdetM : IsUnit ((Pi.basisFun E ι).toMatrix b).det := by
    rw [← Basis.det_apply]
    exact (Pi.basisFun E ι).isUnit_det b
  have hdetStar : IsUnit (star ((Pi.basisFun E ι).toMatrix b)).det := by
    rw [Matrix.star_eq_conjTranspose, Matrix.det_conjTranspose]
    exact isUnit_star.mpr hdetM
  rw [Matrix.det_mul]
  exact hdetStar.mul ((Matrix.isUnit_iff_isUnit_det _).mp V.isUnit_gram)

/-! ### Dyadic profiles -/

/-- **Short basis with dyadic profile.** A full lattice `L` in a definite Hermitian
space has a basis `b` over `E` by vectors of `L` with squared trace length at most
`shortBound V L`, together with a dyadic profile `x : ι → ℤ` trapping each vector
length: `2 ^ (x i - 1) < ‖b i‖ ≤ 2 ^ (x i)`, so `2 ^ (-x i) * ‖b i‖ ∈ (1 / 2, 1]`, i.e.
the rescaled archimedean coordinates have norm in `(1 / 2, 1]`, and
`∑ i, x i ≤ k * ⌈log₂ √(2 * shortBound V L)⌉`.

The dual basis of `b` needs no separate statement: it exists for every basis
(`isUnit_det_star_toMatrix_mul_gram`, `gramForm_col_dualVec`). -/
theorem exists_short_basis_dyadicProfile
    (V : FramedHermitianSpace E (1 : ι → ℤˣ)) (L : Submodule (𝓞 E) (ι → E))
    [(L.restrictScalars ℤ).IsFullLattice ℚ] :
    ∃ (b : Basis ι E (ι → E)) (x : ι → ℤ),
      (∀ i, b i ∈ L ∧ ‖V.traceCoords (b i)‖ ^ 2 ≤ V.shortBound L) ∧
      (∀ i, (2 : ℝ) ^ (x i - 1) < V.vectorLength (b i) ∧
        V.vectorLength (b i) ≤ (2 : ℝ) ^ (x i) ∧
        (2 : ℝ) ^ (-(x i)) * V.vectorLength (b i) ≤ 1 ∧
        1 / 2 < (2 : ℝ) ^ (-(x i)) * V.vectorLength (b i)) ∧
      ∑ i, x i ≤ (Fintype.card ι : ℤ) * ⌈Real.logb 2 (Real.sqrt (2 * V.shortBound L))⌉ := by
  -- The short basis, and its vector lengths bounded by `√B / √2`.
  obtain ⟨b, hb⟩ := V.exists_basis_traceCoords_sq_le_discr_relIndex L
  have hb' : ∀ i, b i ∈ L ∧ ‖V.traceCoords (b i)‖ ^ 2 ≤ V.shortBound L :=
    fun i ↦ ⟨(hb i).1, by rw [shortBound_def]; exact (hb i).2⟩
  have hnorm' : ∀ i, Real.sqrt 2 * V.vectorLength (b i) ≤ Real.sqrt (V.shortBound L) := by
    intro i
    have hnorm : ‖V.traceCoords (b i)‖ ≤ Real.sqrt (V.shortBound L) :=
      Real.le_sqrt_of_sq_le (hb' i).2
    have htc : ‖V.traceCoords (b i)‖ = Real.sqrt 2 * V.vectorLength (b i) := by
      rw [traceCoords_apply, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg 2), vectorLength_def]
    rwa [htc] at hnorm
  -- The dyadic profile: `x i = n i + 1` with `2 ^ n i < ‖b i‖ ≤ 2 ^ (n i + 1)`.
  choose n hn using fun i ↦ exists_mem_Ioc_zpow (V.vectorLength_pos (b.ne_zero i))
    (by norm_num : (1 : ℝ) < 2)
  have hx : ∀ i, (2 : ℝ) ^ (n i) < V.vectorLength (b i) ∧
      V.vectorLength (b i) ≤ (2 : ℝ) ^ (n i + 1) := fun i ↦ hn i
  refine ⟨b, fun i ↦ n i + 1, hb', fun i ↦ ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · simpa using (hx i).1
  · exact (hx i).2
  · rw [_root_.zpow_neg, inv_mul_le_iff₀ (zpow_pos (by norm_num : (0 : ℝ) < 2) _)]
    simpa using (hx i).2
  · have hpos : (0 : ℝ) < (2 : ℝ) ^ (-(n i + 1)) := zpow_pos (by norm_num) _
    have h : -(n i + 1) + n i = -1 := by ring
    have e : (2 : ℝ) ^ (-(n i + 1)) * (2 : ℝ) ^ (n i) = 1 / 2 := by
      rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), h]
      norm_num
    calc (1 : ℝ) / 2 = (2 : ℝ) ^ (-(n i + 1)) * (2 : ℝ) ^ (n i) := e.symm
      _ < (2 : ℝ) ^ (-(n i + 1)) * V.vectorLength (b i) :=
        mul_lt_mul_of_pos_left (hx i).1 hpos
  -- The profile sum, from the length bound `√(2B) / 2 = √B / √2`.
  · have hv : ∀ i, V.vectorLength (b i) ≤ Real.sqrt (2 * V.shortBound L) / 2 := by
      intro i
      rw [Real.sqrt_mul zero_le_two, le_div_iff₀ two_pos]
      have h := mul_le_mul_of_nonneg_left (hnorm' i) (Real.sqrt_nonneg 2)
      rw [← mul_assoc, Real.mul_self_sqrt zero_le_two] at h
      linarith
    have hsum := Real.dyadicProfile_sum_le (fun i ↦ n i + 1)
      (fun i ↦ by simpa using (hx i).1) hv
    rwa [mul_div_cancel₀ _ two_ne_zero] at hsum

end TauCeti.FramedHermitianSpace
