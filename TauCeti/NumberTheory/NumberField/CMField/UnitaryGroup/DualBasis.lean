/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.FirstMinimum
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.RationalDual
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ShortBasis
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Dyadic profiles and integral dual bases for definite Hermitian lattices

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

* The **integral dual basis**: the basis dual to a rational basis for the Gram form,
  `formDual`, obtained by inverting `Mᴴ * J` for a matrix `M` of basis vectors, with
  the columns indexed by a finset optionally set to zero (`formDualOff`, through the
  projection `projectionOff`). The dual vectors pair with the original columns to the
  Kronecker delta and lie in the Hermitian dual of the integral span of the columns,
  so a short basis comes with a dual basis integral against its own span. This is the
  integrality half of the bounded-dual-basis package of the source: the source's
  further boundedness conditions (pairings and frames ranging in fixed compact sets)
  are not asserted here and await the adelic frame language.

The definitions `formDual`, `projectionOff` and `formDualOff` and the pairing identity
follow `New.formDual`, `New.projectionOff` and `New.formDualOff` in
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

/-- The diagonal matrix with entry `0` at the indices in `t` and `1` at the others. -/
def projectionOff (_V : FramedHermitianSpace E s) (t : Finset ι) : Matrix ι ι E :=
  diagonal fun i ↦ if i ∈ t then 0 else 1

@[simp]
theorem projectionOff_apply (t : Finset ι) (i j : ι) :
    V.projectionOff t i j = if i = j then (if i ∈ t then 0 else 1) else 0 := by
  simp [projectionOff, Matrix.diagonal_apply]

/-- The matrix dual to the basis with columns `M` for the Gram form of `V`: the inverse
of `Mᴴ * J`, where `J` is the Gram matrix. Its columns pair with the columns of `M` to
the Kronecker delta (`gramForm_col_formDual`). -/
noncomputable def formDual (M : Matrix ι ι E) : Matrix ι ι E :=
  (star M * V.gram)⁻¹

/-- The defining equation of the dual matrix: `formDual M = (Mᴴ * J)⁻¹`. -/
theorem formDual_def (M : Matrix ι ι E) : V.formDual M = (star M * V.gram)⁻¹ := by
  simp only [formDual]

/-- The dual basis with the columns indexed by `t` set to zero: the product of the dual
matrix with the projection off `t`. -/
noncomputable def formDualOff (M : Matrix ι ι E) (t : Finset ι) : Matrix ι ι E :=
  V.formDual M * V.projectionOff t

/-- The defining equation of `formDualOff`: the dual matrix times the projection
off `t`. -/
theorem formDualOff_def (M : Matrix ι ι E) (t : Finset ι) :
    V.formDualOff M t = V.formDual M * V.projectionOff t := by
  simp only [formDualOff]

theorem formDualOff_apply (M : Matrix ι ι E) (t : Finset ι) (i j : ι) :
    V.formDualOff M t i j = if j ∈ t then 0 else V.formDual M i j := by
  have h1 : (V.formDual M * V.projectionOff t) i j
      = V.formDual M i j * V.projectionOff t j j := by
    rw [Matrix.mul_apply, Finset.sum_eq_single j]
    · intro b _ hb
      simp [hb]
    · simp
  rw [formDualOff_def, h1, V.projectionOff_apply]
  by_cases hj : j ∈ t <;> simp [hj]

/-- The `j`-th vector of the dual basis: the `j`-th column of the dual matrix. -/
noncomputable def dualVec (M : Matrix ι ι E) (j : ι) : ι → E :=
  fun i ↦ V.formDual M i j

@[simp]
theorem dualVec_apply (M : Matrix ι ι E) (j k : ι) :
    V.dualVec M j k = V.formDual M k j := by
  simp only [dualVec]

/-- Conjugating the Gram pairing swaps its arguments. -/
theorem gramForm_star (x y : ι → E) : star (V.gramForm x y) = V.gramForm y x := by
  have hgram : ∀ i j : ι, star (V.gram i j) = V.gram j i := by
    intro i j
    have h := congrFun (congrFun V.isHermitian_gram.eq j) i
    simpa [Matrix.conjTranspose_apply] using h
  simp only [gramForm_apply, dotProduct, mulVec, Pi.star_apply, star_sum, star_mul,
    star_star, hgram]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring

/-- The Gram pairing of the `i`-th column of `M` with the `j`-th dual vector is the
Kronecker delta, provided `Mᴴ * J` has unit determinant. -/
theorem gramForm_col_formDual (M : Matrix ι ι E) (hM : IsUnit (star M * V.gram).det)
    (i j : ι) :
    V.gramForm (fun k ↦ M k i) (V.dualVec M j) = if i = j then 1 else 0 := by
  have hW : star M * V.gram * V.formDual M = 1 := Matrix.mul_nonsing_inv _ hM
  have hdv : V.dualVec M j = V.formDual M *ᵥ Pi.single j 1 := by
    rw [Matrix.mulVec_single_one]
    funext k
    rfl
  have hcol : V.gram *ᵥ V.dualVec M j = (V.gram * V.formDual M) *ᵥ Pi.single j 1 := by
    rw [hdv, Matrix.mulVec_mulVec]
  rw [gramForm_apply, hcol, Matrix.mulVec_single_one]
  -- The `change` unfolds the dot product, the conjugate transpose applied to a
  -- column, and `Matrix.col`; none of these has an apply lemma in the form the
  -- sum below needs.
  change (∑ a, star (M a i) * (V.gram * V.formDual M) a j) = if i = j then 1 else 0
  calc (∑ a, star (M a i) * (V.gram * V.formDual M) a j)
      = (star M * V.gram * V.formDual M) i j := by
        simp only [Matrix.mul_apply, Matrix.star_apply, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
    _ = if i = j then 1 else 0 := by rw [hW, Matrix.one_apply]

/-- The dual vectors of a basis lie in the Hermitian dual of the integral span of its
columns: their pairings with every integral combination of the columns are integral. -/
theorem dualVec_mem_gramDual_span (M : Matrix ι ι E) (hM : IsUnit (star M * V.gram).det)
    (j : ι) :
    V.dualVec M j ∈ V.gramDual
      (Submodule.span (𝓞 E) (Set.range fun i ↦ fun k ↦ M k i)) := by
  rw [mem_gramDual_iff]
  intro y hy
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨i, rfl⟩ := hy
    rw [← V.gramForm_star, V.gramForm_col_formDual M hM i j]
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
    have hsmul : a • y = (algebraMap (𝓞 E) E a) • y := by
      funext k
      simp [Algebra.smul_def, Pi.smul_apply, smul_eq_mul]
    rw [hsmul, map_smul, smul_eq_mul]
    obtain ⟨b, hb⟩ := hy
    exact ⟨a * b, by rw [map_mul, hb]⟩

/-- An integral dual basis for the columns of `M`, in the framed-space form: the
columns indexed by `t` span an isotropic subspace for the Gram form, and every dual
vector lies in the Hermitian dual of the integral span of the columns.

This is the integrality half of `New.IsBoundedDualBasis` in the source: that
predicate also requires the Gram pairings, the adelic frame and the finite part to
range in fixed finite or compact sets. No such boundedness is asserted here — in
rank one with Gram matrix `1`, the matrix `M = 1 / N` satisfies this predicate at
`∅` while its dual vector is `N`, of arbitrary archimedean length — and the
boundedness conditions await the adelic frame language in TauCeti. -/
structure IsIntegralDualBasis (M : Matrix ι ι E) (t : Finset ι) : Prop where
  /-- The columns indexed by `t` are pairwise isotropic. -/
  isotropic : ∀ i ∈ t, ∀ j ∈ t, V.gramForm (fun k ↦ M k i) (fun k ↦ M k j) = 0
  /-- Every dual vector lies in the dual of the integral span of the columns. -/
  dual_mem : ∀ j, V.dualVec M j ∈
    V.gramDual (Submodule.span (𝓞 E) (Set.range fun i ↦ fun k ↦ M k i))

/-- Any matrix with `Mᴴ * J` of unit determinant has an integral dual basis, with
the empty index set: no columns need to be discarded. -/
theorem isIntegralDualBasis_empty (M : Matrix ι ι E) (hM : IsUnit (star M * V.gram).det) :
    V.IsIntegralDualBasis M ∅ :=
  ⟨fun i hi ↦ (Finset.notMem_empty i hi).elim, fun j ↦ V.dualVec_mem_gramDual_span M hM j⟩

/-! ### Dyadic profiles -/

/-- The explicit short-basis bound of `exists_basis_traceCoords_sq_le_discr_relIndex`,
named for reference: `[E : ℚ] * k² * (|disc E|² * [Lᵛ : L ∩ Lᵛ]) ^ (1 / [E : ℚ])`. -/
noncomputable def shortBound (V : FramedHermitianSpace E (1 : ι → ℤˣ))
    (L : Submodule (𝓞 E) (ι → E)) : ℝ :=
  (finrank ℚ E : ℝ) * (Fintype.card ι : ℝ) ^ 2 *
    ((discr E).natAbs ^ 2 * L.toAddSubgroup.relIndex (V.gramDual L).toAddSubgroup : ℝ) ^
      ((finrank ℚ E : ℝ)⁻¹)

/-- The defining equation of `shortBound`. -/
theorem shortBound_def (V : FramedHermitianSpace E (1 : ι → ℤˣ))
    (L : Submodule (𝓞 E) (ι → E)) :
    V.shortBound L = (finrank ℚ E : ℝ) * (Fintype.card ι : ℝ) ^ 2 *
      ((discr E).natAbs ^ 2 * L.toAddSubgroup.relIndex (V.gramDual L).toAddSubgroup : ℝ) ^
        ((finrank ℚ E : ℝ)⁻¹) := by
  simp only [shortBound]

theorem shortBound_nonneg (V : FramedHermitianSpace E (1 : ι → ℤˣ))
    (L : Submodule (𝓞 E) (ι → E)) : 0 ≤ V.shortBound L := by
  have hq : (0 : ℝ) ≤ (discr E).natAbs ^ 2 *
      L.toAddSubgroup.relIndex (V.gramDual L).toAddSubgroup :=
    mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (Nat.cast_nonneg _)
  exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (Nat.cast_nonneg _) _))
    (Real.rpow_nonneg hq _)

theorem shortBound_pos_of_nonempty (V : FramedHermitianSpace E (1 : ι → ℤˣ))
    (L : Submodule (𝓞 E) (ι → E)) [Nonempty ι]
    [(L.restrictScalars ℤ).IsFullLattice ℚ] : 0 < V.shortBound L := by
  have hq : (0 : ℝ) < (discr E).natAbs ^ 2 *
      L.toAddSubgroup.relIndex (V.gramDual L).toAddSubgroup :=
    mul_pos (pow_pos (Nat.cast_pos.mpr (Int.natAbs_pos.mpr (discr_ne_zero E))) _)
      (Nat.cast_pos.mpr (V.relIndex_gramDual_ne_zero L).bot_lt)
  have hd : (0 : ℝ) < finrank ℚ E := Nat.cast_pos.mpr finrank_pos
  have hk : (0 : ℝ) < (Fintype.card ι : ℝ) ^ 2 :=
    pow_pos (Nat.cast_pos.mpr Fintype.card_pos) _
  exact mul_pos (mul_pos hd hk) (Real.rpow_pos_of_pos hq _)

/-- The sum of a dyadic profile is bounded by the number of coordinates times the
dyadic ceiling of `√(2 * shortBound)`, for any family of vectors whose dyadic lower
bound holds and whose lengths are bounded through the trace-coordinate bound. -/
theorem profile_sum_le (V : FramedHermitianSpace E (1 : ι → ℤˣ))
    (L : Submodule (𝓞 E) (ι → E))
    (x : ι → ℤ) (v : ι → ι → E)
    (hx : ∀ i, (2 : ℝ) ^ (x i - 1) < V.vectorLength (v i))
    (hv : ∀ i, Real.sqrt 2 * V.vectorLength (v i) ≤ Real.sqrt (V.shortBound L)) :
    ∑ i, x i ≤ (Fintype.card ι : ℤ) * ⌈Real.logb 2 (Real.sqrt (2 * V.shortBound L))⌉ := by
  -- `htwo` splits the exponent as `(x i - 1) + 1`; the `show` inside the `conv`
  -- is the ring identity performing that split, needed for `zpow_add_one₀`.
  have htwo : ∀ i, (2 : ℝ) ^ (x i) = (2 : ℝ) ^ (x i - 1) * 2 := by
    intro i
    conv_lhs => rw [show x i = (x i - 1) + 1 by ring]
    rw [zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0)]
  have hxi : ∀ i, x i ≤ ⌈Real.logb 2 (Real.sqrt (2 * V.shortBound L))⌉ := by
    intro i
    have hB : 0 < V.shortBound L := by
      have h1 : (0 : ℝ) < Real.sqrt 2 * V.vectorLength (v i) :=
        mul_pos (Real.sqrt_pos.mpr (by norm_num)) (lt_trans (zpow_pos (by norm_num) _) (hx i))
      exact Real.sqrt_pos.mp (lt_of_lt_of_le h1 (hv i))
    have hlt : (2 : ℝ) ^ (x i) < Real.sqrt (2 * V.shortBound L) := by
      calc (2 : ℝ) ^ (x i) = (2 : ℝ) ^ (x i - 1) * 2 := htwo i
        _ < V.vectorLength (v i) * 2 :=
          mul_lt_mul_of_pos_right (hx i) (by norm_num)
        _ = (Real.sqrt 2 * V.vectorLength (v i)) * Real.sqrt 2 := by
            conv_lhs => rw [← Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
            ring
        _ ≤ Real.sqrt (V.shortBound L) * Real.sqrt 2 :=
          mul_le_mul_of_nonneg_right (hv i) (Real.sqrt_nonneg 2)
        _ = Real.sqrt (2 * V.shortBound L) := by
            rw [mul_comm (2 : ℝ) (V.shortBound L), Real.sqrt_mul (V.shortBound_nonneg L)]
    have hlt2 : (x i : ℝ) < Real.logb 2 (Real.sqrt (2 * V.shortBound L)) := by
      by_contra h
      replace h := not_lt.mp h
      have hle : (2 : ℝ) ^ (Real.logb 2 (Real.sqrt (2 * V.shortBound L)))
          ≤ (2 : ℝ) ^ ((x i : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) h
      rw [Real.rpow_logb (by norm_num) (by norm_num)
        (Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < 2 * V.shortBound L)),
        Real.rpow_intCast] at hle
      exact not_lt.mpr hle hlt
    have hceil : (x i : ℝ) ≤ (⌈Real.logb 2 (Real.sqrt (2 * V.shortBound L))⌉ : ℝ) :=
      le_trans hlt2.le (Int.le_ceil _)
    exact_mod_cast hceil
  calc ∑ i, x i ≤ ∑ _i : ι, ⌈Real.logb 2 (Real.sqrt (2 * V.shortBound L))⌉ :=
        Finset.sum_le_sum fun i _ ↦ hxi i
    _ = (Fintype.card ι : ℤ) * ⌈Real.logb 2 (Real.sqrt (2 * V.shortBound L))⌉ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- **Short basis with dyadic profile and integral dual basis.** A full lattice `L` in a
definite Hermitian space has a basis `b` over `E` by vectors of `L` with squared trace
length at most `shortBound V L`, together with a dyadic profile `x : ι → ℤ` trapping
each vector length: `2 ^ (x i - 1) < ‖b i‖ ≤ 2 ^ (x i)`. Rescaling by `2 ^ (-x i)` puts
every vector length in `(1 / 2, 1]`, the length of the rescaled archimedean coordinates,
and `∑ i, x i ≤ k * ⌈log₂ √(2 * shortBound V L)⌉`. The dual basis of `b` is integral
against the integral span of the columns of `b`: it is an integral dual basis with
empty discarded index set. -/
theorem exists_short_basis_dyadicProfile_isIntegralDualBasis
    (V : FramedHermitianSpace E (1 : ι → ℤˣ)) (L : Submodule (𝓞 E) (ι → E))
    [(L.restrictScalars ℤ).IsFullLattice ℚ] :
    ∃ (b : Basis ι E (ι → E)) (x : ι → ℤ),
      (∀ i, b i ∈ L ∧ ‖V.traceCoords (b i)‖ ^ 2 ≤ V.shortBound L) ∧
      (∀ i, (2 : ℝ) ^ (x i - 1) < V.vectorLength (b i) ∧
        V.vectorLength (b i) ≤ (2 : ℝ) ^ (x i) ∧
        (2 : ℝ) ^ (-(x i)) * V.vectorLength (b i) ≤ 1 ∧
        1 / 2 < (2 : ℝ) ^ (-(x i)) * V.vectorLength (b i)) ∧
      ∑ i, x i ≤ (Fintype.card ι : ℤ) * ⌈Real.logb 2 (Real.sqrt (2 * V.shortBound L))⌉ ∧
      V.IsIntegralDualBasis ((Pi.basisFun E ι).toMatrix b) ∅ := by
  obtain ⟨b, hb⟩ := V.exists_basis_traceCoords_sq_le_discr_relIndex L
  have hnorm' : ∀ i, Real.sqrt 2 * V.vectorLength (b i) ≤ Real.sqrt (V.shortBound L) := by
    intro i
    have hnorm : ‖V.traceCoords (b i)‖ ≤ Real.sqrt (V.shortBound L) :=
      Real.le_sqrt_of_sq_le (hb i).2
    have htc : ‖V.traceCoords (b i)‖ = Real.sqrt 2 * V.vectorLength (b i) := by
      rw [traceCoords_apply, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg 2), vectorLength_def]
    rwa [htc] at hnorm
  choose n hn using fun i ↦ exists_mem_Ioc_zpow (V.vectorLength_pos (b.ne_zero i))
    (by norm_num : (1 : ℝ) < 2)
  have hx : ∀ i, (2 : ℝ) ^ (n i) < V.vectorLength (b i) ∧
      V.vectorLength (b i) ≤ (2 : ℝ) ^ (n i + 1) := fun i ↦ hn i
  refine ⟨b, fun i ↦ n i + 1, hb, fun i ↦ ⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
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
  · exact V.profile_sum_le L (fun i ↦ n i + 1) (fun i ↦ b i)
      (fun i ↦ by simpa using (hx i).1) hnorm'
  · have hdetM : IsUnit ((Pi.basisFun E ι).toMatrix b).det :=
      ⟨⟨((Pi.basisFun E ι).toMatrix b).det, (b.toMatrix (Pi.basisFun E ι)).det,
        by rw [← Matrix.det_mul, Basis.toMatrix_mul_toMatrix_flip, Matrix.det_one],
        by rw [← Matrix.det_mul, Basis.toMatrix_mul_toMatrix_flip, Matrix.det_one]⟩, rfl⟩
    have hdetStar : IsUnit (star ((Pi.basisFun E ι).toMatrix b)).det := by
      rw [Matrix.star_eq_conjTranspose, Matrix.det_conjTranspose, isUnit_iff_ne_zero] at *
      exact star_ne_zero.mpr hdetM
    have hdet : IsUnit (star ((Pi.basisFun E ι).toMatrix b) * V.gram).det := by
      rw [Matrix.det_mul]
      exact hdetStar.mul ((Matrix.isUnit_iff_isUnit_det _).mp V.isUnit_gram)
    exact V.isIntegralDualBasis_empty _ hdet

end TauCeti.FramedHermitianSpace
