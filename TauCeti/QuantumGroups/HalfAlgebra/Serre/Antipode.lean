/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Cartan.Datum.Symmetrizable
public import TauCeti.LinearAlgebra.Matrix.Cartan.RootForm
public import TauCeti.QuantumGroups.HalfAlgebra.Serre.Grading

import TauCeti.Algebra.Star.Free

/-!
# The braided reversal on the Serre half algebra

The braided antipode formula on the Serre presentation `T / I_S` reverses each word, changes
the sign of each letter, and multiplies by the product of the braiding coefficients between
pairs of letters. The coefficient depends only on the multidegree because the Cartan braiding
is symmetric. The resulting linear map has a scalar square on each homogeneous piece.
Identifying this map as an antipode requires the convolution identities with the Serre coproduct.

## References

* G. Lusztig, *Introduction to Quantum Groups*, Progress in Mathematics 110, Birkhäuser, 1993,
  §§1.1–1.2.
* M. Graña and I. Heckenberger, *On a factorization of graded Hopf algebras using Lyndon words*,
  Remark 3.10 (braided reversal in the tensor algebra).
-/

public section

namespace TauCeti.SymmetrizableDatum

variable {I : Type*} (A : SymmetrizableDatum I)

local notation "B" => A.symmetrizedMatrix.finsuppBilinForm
local notation "toRootLattice" => Finsupp.mapRange.addMonoidHom (Nat.castAddMonoidHom ℤ)

/-- The exponent in the braided antipode square formula for root degree `ν`.
It is the square norm of `ν` minus the sum of the simple-root square norms
weighted by their coefficients in `ν`. -/
noncomputable def braidedAntipodeSquareExponent (ν : I →₀ ℤ) : ℤ :=
  B ν ν - 2 * Finsupp.weight (fun i => (A.symmetrizer i : ℤ)) ν

/-- The square exponent is the difference of the root norm and the weighted diagonal term. -/
theorem braidedAntipodeSquareExponent_def (ν : I →₀ ℤ) :
    A.braidedAntipodeSquareExponent ν =
      B ν ν - 2 * Finsupp.weight (fun i => (A.symmetrizer i : ℤ)) ν := (rfl)

/-- The square exponent vanishes in degree zero. -/
@[simp]
theorem braidedAntipodeSquareExponent_zero : A.braidedAntipodeSquareExponent 0 = 0 := by
  simp [braidedAntipodeSquareExponent_def]

/-- The square exponent is zero on a simple root. -/
@[simp]
theorem braidedAntipodeSquareExponent_single (i : I) :
    A.braidedAntipodeSquareExponent (Finsupp.single i 1) = 0 := by
  rw [braidedAntipodeSquareExponent_def, Matrix.finsuppBilinForm_single_single,
    A.symmetrizedMatrix_apply_self]
  simp [Finsupp.weight_single]

/-- The exponent is even since the norm form is even. -/
theorem two_dvd_braidedAntipodeSquareExponent (ν : I →₀ ℤ) :
    2 ∣ A.braidedAntipodeSquareExponent ν := by
  rw [braidedAntipodeSquareExponent_def]
  exact dvd_sub (A.two_dvd_finsuppBilinForm_symmetrizedMatrix_self ν) (dvd_mul_right _ _)

/-- The square exponent gains twice the root pairing on adding degrees. -/
theorem braidedAntipodeSquareExponent_add (μ ν : I →₀ ℤ) :
    A.braidedAntipodeSquareExponent (μ + ν) =
      A.braidedAntipodeSquareExponent μ + A.braidedAntipodeSquareExponent ν +
        2 * B μ ν := by
  have hsymm := A.isSymm_symmetrizedMatrix.finsuppBilinForm
  simp only [braidedAntipodeSquareExponent_def, map_add, LinearMap.add_apply, ← hsymm.eq μ ν]
  ring

/-- The exponent of the antipode square in degree `mαᵢ + αⱼ` is `2dᵢm(m - 1 + aᵢⱼ)`. For `i ≠ j` it
vanishes exactly for `m = 0` and for `m = 1 - aᵢⱼ`, the degree of the quantum Serre element. -/
theorem braidedAntipodeSquareExponent_nsmul_single_add_single (i j : I) (m : ℕ) :
    A.braidedAntipodeSquareExponent
        (toRootLattice (m • Finsupp.single i 1 + Finsupp.single j 1)) =
      2 * A.symmetrizer i * m * (m - 1 + A.cartan i j) := by
  have h (n : ℕ) (k : I) : toRootLattice (Finsupp.single k n) = Finsupp.single k (n : ℤ) := by
    simp [Finsupp.mapRange.addMonoidHom_apply]
  have hm : A.braidedAntipodeSquareExponent (Finsupp.single i (m : ℤ)) =
      2 * A.symmetrizer i * m * (m - 1) := by
    rw [braidedAntipodeSquareExponent_def, Matrix.finsuppBilinForm_single_single,
      A.symmetrizedMatrix_apply_self]
    simp only [Finsupp.weight_single, smul_eq_mul]
    ring
  have hB : B (Finsupp.single i (m : ℤ)) (Finsupp.single j 1) =
      m * (A.symmetrizer i * A.cartan i j) := by
    rw [Matrix.finsuppBilinForm_single_single, symmetrizedMatrix_apply]
    ring
  simp only [Finsupp.smul_single, smul_eq_mul, mul_one, map_add, h, Nat.cast_one]
  rw [braidedAntipodeSquareExponent_add, braidedAntipodeSquareExponent_single, hm, hB]
  ring

/-- In a nonzero degree `ν` with `(ν, ν) ≤ 0` the exponent of the antipode square is negative. -/
theorem braidedAntipodeSquareExponent_neg_of_norm_nonpos {ν : I →₀ ℕ} (hν : ν ≠ 0)
    (h : B (toRootLattice ν) (toRootLattice ν) ≤ 0) :
    A.braidedAntipodeSquareExponent (toRootLattice ν) < 0 := by
  have hweight : 0 < Finsupp.weight (fun i => (A.symmetrizer i : ℤ)) (toRootLattice ν) := by
    rw [Finsupp.weight_apply, Finsupp.mapRange.addMonoidHom_apply,
      Finsupp.sum_mapRange_index (by simp)]
    refine Finsupp.sum_pos (fun i hi => ?_) hν
    exact mul_pos (Int.natCast_pos.mpr (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)))
      (Int.natCast_pos.mpr (A.symmetrizer_pos i))
  rw [braidedAntipodeSquareExponent_def]
  omega

/-- In a nonzero positive degree pairing nonpositively with each simple coroot, the square
exponent is strictly negative. -/
theorem braidedAntipodeSquareExponent_neg {ν : I →₀ ℕ} (hν : ν ≠ 0)
    (hcartan : ∀ i, Finsupp.weight (A.cartan i) ν ≤ 0) :
    A.braidedAntipodeSquareExponent (toRootLattice ν) < 0 := by
  have hnorm : B (toRootLattice ν) (toRootLattice ν) ≤ 0 := by
    rw [A.finsuppBilinForm_symmetrizedMatrix_mapRange_natCast, Finsupp.weight_apply, Finsupp.sum]
    exact Finset.sum_nonpos fun i _ =>
      nsmul_nonpos (mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg _) (hcartan i)) _
  exact A.braidedAntipodeSquareExponent_neg_of_norm_nonpos hν hnorm

end TauCeti.SymmetrizableDatum

open scoped DirectSum

noncomputable section

namespace TauCeti

open MulOpposite

variable {I X Y K : Type*} [AddCommGroup X] [AddCommGroup Y] [Field K]
variable (D : CartanDatum I X Y) (q : K)

local notation "H" => HalfSerre D q
local notation "𝒢" => halfSerreGradedPiece D q
local notation "B" => D.toSymmetrizableDatum.symmetrizedMatrix.finsuppBilinForm
local notation "E" => D.toSymmetrizableDatum.braidedAntipodeSquareExponent
local notation "toRootLattice" => Finsupp.mapRange.addMonoidHom (Nat.castAddMonoidHom ℤ)

/-- Word reversal as an algebra map from the Serre presentation to its opposite. -/
private def halfSerreReverseOp : H →ₐ[K] Hᵐᵒᵖ :=
  Ideal.Quotient.liftₐ (halfSerreIdeal D q)
    ((halfSerreMk D q).op.comp FreeAlgebra.starHom.toAlgHom) fun x hx => by
      have h := (halfSerreMk_eq_zero_iff D q _).mpr (star_mem_halfSerreIdeal_iff.mpr hx)
      simpa using congrArg op h

/-- Word reversal as a linear map on the Serre presentation. -/
def halfSerreReverse : H →ₗ[K] H :=
  (opLinearEquiv K).symm.toLinearMap ∘ₗ (halfSerreReverseOp D q).toLinearMap

/-- On representatives, word reversal is the free-algebra word reversal. -/
@[simp]
theorem halfSerreReverse_halfSerreMk (x : FreeAlgebra K I) :
    halfSerreReverse D q (halfSerreMk D q x) = halfSerreMk D q (star x) := by
  have h : (halfSerreReverseOp D q).comp (halfSerreMk D q) =
      (halfSerreMk D q).op.comp FreeAlgebra.starHom.toAlgHom :=
    Ideal.Quotient.liftₐ_comp ..
  simp only [halfSerreReverse, LinearMap.comp_apply, coe_opLinearEquiv_symm_toLinearMap,
    AlgHom.toLinearMap_apply]
  simpa using congrArg unop (AlgHom.congr_fun h x)

/-- Word reversal fixes the unit. -/
@[simp]
theorem halfSerreReverse_one : halfSerreReverse D q 1 = 1 := by
  simpa using halfSerreReverse_halfSerreMk D q 1

/-- Word reversal fixes the simple generators. -/
@[simp]
theorem halfSerreReverse_generator (i : I) :
    halfSerreReverse D q (halfSerreGenerator D q i) = halfSerreGenerator D q i := by
  simp [← halfSerreMk_ι]

/-- Word reversal reverses the order of multiplication. -/
@[simp]
theorem halfSerreReverse_mul (x y : H) :
    halfSerreReverse D q (x * y) = halfSerreReverse D q y * halfSerreReverse D q x := by
  simp [halfSerreReverse, unop_mul]

/-- Word reversal sends a product of simple generators to the product in reverse order. -/
theorem halfSerreReverse_list_prod (w : List I) :
    halfSerreReverse D q (w.map (halfSerreGenerator D q)).prod =
      (w.reverse.map (halfSerreGenerator D q)).prod := by
  induction w with
  | nil => simp
  | cons i w ih => simp [List.reverse_cons, ih]

/-- Word reversal is an involution. -/
@[simp]
theorem halfSerreReverse_halfSerreReverse (x : H) :
    halfSerreReverse D q (halfSerreReverse D q x) = x := by
  obtain ⟨x, rfl⟩ := halfSerreMk_surjective D q x
  simp

/-- Reversing a word preserves its multidegree, and hence preserves every graded piece. -/
theorem halfSerreReverse_mem_halfSerreGradedPiece {ν : I →₀ ℕ} {x : H} (hx : x ∈ 𝒢 ν) :
    halfSerreReverse D q x ∈ 𝒢 ν := by
  induction hx using GradedAlgebra.wordSpan_induction with
  | word w hw =>
    have hrev : (w.reverse.map (fun i => Finsupp.single i 1)).sum = ν := by
      simpa only [List.map_reverse, List.sum_reverse] using hw
    rw [halfSerreReverse_list_prod]
    exact GradedAlgebra.prod_mem_wordSpan_of_eq hrev
  | zero => simp
  | add x y _ _ hx hy => simpa only [map_add] using Submodule.add_mem _ hx hy
  | smul a x _ hx => simpa only [map_smul] using Submodule.smul_mem _ a hx

/-- The reversal coefficient on a homogeneous degree, including the sign of its height. -/
private def halfSerreAntipodeCoeff (ν : I →₀ ℕ) : K :=
  (-1) ^ ν.degree * q ^ (E (toRootLattice ν) / 2)

private theorem halfSerreAntipodeCoeff_def (ν : I →₀ ℕ) :
    halfSerreAntipodeCoeff D q ν =
      (-1) ^ ν.degree * q ^ (E (toRootLattice ν) / 2) := rfl

private theorem halfSerreAntipodeCoeff_add (hq : q ≠ 0) (μ ν : I →₀ ℕ) :
    halfSerreAntipodeCoeff D q (μ + ν) =
      q ^ B (toRootLattice μ) (toRootLattice ν) *
        (halfSerreAntipodeCoeff D q μ * halfSerreAntipodeCoeff D q ν) := by
  have hμ := D.toSymmetrizableDatum.two_dvd_braidedAntipodeSquareExponent (toRootLattice μ)
  have hν := D.toSymmetrizableDatum.two_dvd_braidedAntipodeSquareExponent (toRootLattice ν)
  have hsum : (E (toRootLattice μ) +
      E (toRootLattice ν) +
      2 * B (toRootLattice μ) (toRootLattice ν)) / 2 =
      E (toRootLattice μ) / 2 +
      E (toRootLattice ν) / 2 +
      B (toRootLattice μ) (toRootLattice ν) := by omega
  simp only [halfSerreAntipodeCoeff, map_add,
    D.toSymmetrizableDatum.braidedAntipodeSquareExponent_add, pow_add, hsum, zpow_add₀ hq]
  ac_rfl

variable [DecidableEq I]

/-- Extend a degreewise scalar multiple of word reversal linearly to the full Serre algebra. -/
private def halfSerreWeightedReverse (c : (I →₀ ℕ) → K) : H →ₗ[K] H :=
  (DirectSum.toModule K _ _ fun ν => c ν • (halfSerreReverse D q).comp (𝒢 ν).subtype).comp
    (DirectSum.decomposeLinearEquiv 𝒢).toLinearMap

private theorem halfSerreWeightedReverse_apply_of_mem (c : (I →₀ ℕ) → K)
    {ν : I →₀ ℕ} {x : H} (hx : x ∈ 𝒢 ν) :
    halfSerreWeightedReverse D q c x = c ν • halfSerreReverse D q x := by
  have h := DirectSum.decomposeLinearEquiv_apply_coe 𝒢 ν ⟨x, hx⟩
  simp only [halfSerreWeightedReverse, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, h,
    DirectSum.toModule_lof, LinearMap.smul_apply, Submodule.subtype_apply]

/-- The braided antipode formula on the Serre presentation, extended linearly from the graded
pieces. On a homogeneous piece it is signed word reversal weighted by the Cartan braiding. -/
def halfSerreAntipode : H →ₗ[K] H :=
  halfSerreWeightedReverse D q (halfSerreAntipodeCoeff D q)

/-- The antipode formula on a homogeneous element is the signed and weighted word reversal. -/
theorem halfSerreAntipode_apply_of_mem {ν : I →₀ ℕ} {x : H} (hx : x ∈ 𝒢 ν) :
    halfSerreAntipode D q x = ((-1 : K) ^ ν.degree *
      q ^ (E (toRootLattice ν) / 2)) • halfSerreReverse D q x :=
  halfSerreWeightedReverse_apply_of_mem D q _ hx

/-- The antipode formula preserves every homogeneous piece. -/
theorem halfSerreAntipode_mem_halfSerreGradedPiece {ν : I →₀ ℕ} {x : H}
    (hx : x ∈ 𝒢 ν) : halfSerreAntipode D q x ∈ 𝒢 ν := by
  rw [halfSerreAntipode_apply_of_mem D q hx]
  exact Submodule.smul_mem _ _ (halfSerreReverse_mem_halfSerreGradedPiece D q hx)

/-- The antipode formula fixes the unit. -/
@[simp]
theorem halfSerreAntipode_one : halfSerreAntipode D q 1 = 1 := by
  rw [halfSerreAntipode_apply_of_mem D q (SetLike.one_mem_graded 𝒢)]
  simp

/-- The antipode formula negates the simple generators. -/
@[simp]
theorem halfSerreAntipode_generator (i : I) :
    halfSerreAntipode D q (halfSerreGenerator D q i) = -halfSerreGenerator D q i := by
  rw [halfSerreAntipode_apply_of_mem D q (halfSerreGenerator_mem_halfSerreGradedPiece D q i)]
  simp [Finsupp.mapRange.addMonoidHom_apply]

/-- On homogeneous products the formula reverses the factors with the Cartan braiding. -/
theorem halfSerreAntipode_mul_of_mem (hq : q ≠ 0) {μ ν : I →₀ ℕ} {x y : H}
    (hx : x ∈ 𝒢 μ) (hy : y ∈ 𝒢 ν) :
    halfSerreAntipode D q (x * y) = q ^ B (toRootLattice μ) (toRootLattice ν) •
      (halfSerreAntipode D q y * halfSerreAntipode D q x) := by
  simp only [halfSerreAntipode_apply_of_mem D q (SetLike.mul_mem_graded hx hy),
    halfSerreAntipode_apply_of_mem D q hx, halfSerreAntipode_apply_of_mem D q hy,
    ← halfSerreAntipodeCoeff_def, halfSerreAntipodeCoeff_add D q hq, halfSerreReverse_mul,
    smul_mul_assoc, mul_smul_comm, smul_smul]

/-- The unit, simple-generator values and braided reversed-product rule characterize the
antipode formula. -/
theorem eq_halfSerreAntipode (hq : q ≠ 0) {S : H →ₗ[K] H}
    (hone : S 1 = 1) (hgen : ∀ i, S (halfSerreGenerator D q i) = -halfSerreGenerator D q i)
    (hmul : ∀ {μ ν : I →₀ ℕ} {x y : H}, x ∈ 𝒢 μ → y ∈ 𝒢 ν →
      S (x * y) = q ^ B (toRootLattice μ) (toRootLattice ν) • (S y * S x)) :
    S = halfSerreAntipode D q := by
  have hword (w : List I) :
      S (w.map (halfSerreGenerator D q)).prod =
        halfSerreAntipode D q (w.map (halfSerreGenerator D q)).prod := by
    induction w with
    | nil => simp [hone]
    | cons i w ih =>
      have hi := halfSerreGenerator_mem_halfSerreGradedPiece D q i
      have hw := GradedAlgebra.prod_mem_wordSpan (R := K) (halfSerreGenerator D q)
        (fun i => Finsupp.single i 1) w
      simp only [List.map_cons, List.prod_cons, hmul hi hw,
        halfSerreAntipode_mul_of_mem D q hq hi hw, hgen, halfSerreAntipode_generator, ih]
  refine DirectSum.decompose_lhom_ext 𝒢 fun ν => LinearMap.ext fun ⟨x, hx⟩ => ?_
  simp only [LinearMap.comp_apply, Submodule.subtype_apply]
  induction hx using GradedAlgebra.wordSpan_induction with
  | word w _ => exact hword w
  | zero => simp
  | add x y _ _ hx hy => simp [hx, hy]
  | smul a x _ hx => simp [hx]

/-- The square of the braided antipode formula acts by a scalar on each homogeneous component. -/
theorem halfSerreAntipode_halfSerreAntipode_of_mem {ν : I →₀ ℕ} {x : H}
    (hx : x ∈ 𝒢 ν) :
    halfSerreAntipode D q (halfSerreAntipode D q x) =
      q ^ E (toRootLattice ν) • x := by
  have hdouble := Int.ediv_mul_cancel
    (D.toSymmetrizableDatum.two_dvd_braidedAntipodeSquareExponent (toRootLattice ν))
  have hpow : q ^ (E (toRootLattice ν) / 2) *
      q ^ (E (toRootLattice ν) / 2) =
      q ^ E (toRootLattice ν) := by
    rw [← zpow_two, ← zpow_mul, hdouble]
  rw [halfSerreAntipode_apply_of_mem D q (halfSerreAntipode_mem_halfSerreGradedPiece D q hx),
    halfSerreAntipode_apply_of_mem D q hx, map_smul, halfSerreReverse_halfSerreReverse,
    smul_smul, mul_mul_mul_comm, ← mul_pow, hpow]
  simp

/-- The braided antipode formula is bijective for a nonzero parameter. -/
theorem halfSerreAntipode_bijective (hq : q ≠ 0) : Function.Bijective (halfSerreAntipode D q) := by
  let c := halfSerreAntipodeCoeff D q
  let S := halfSerreAntipode D q
  let T := halfSerreWeightedReverse D q fun ν => (c ν)⁻¹
  have hc (ν) : c ν ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) (zpow_ne_zero _ hq)
  have hS {ν x} (hx : x ∈ 𝒢 ν) : S x = c ν • halfSerreReverse D q x :=
    halfSerreWeightedReverse_apply_of_mem D q c hx
  have hT {ν x} (hx : x ∈ 𝒢 ν) : T x = (c ν)⁻¹ • halfSerreReverse D q x :=
    halfSerreWeightedReverse_apply_of_mem D q _ hx
  have hleft : T.comp S = LinearMap.id := by
    apply DirectSum.decompose_lhom_ext 𝒢
    intro ν
    ext ⟨x, hx⟩
    simp [hS hx, hT (halfSerreReverse_mem_halfSerreGradedPiece D q hx), smul_smul, hc ν]
  have hright : S.comp T = LinearMap.id := by
    apply DirectSum.decompose_lhom_ext 𝒢
    intro ν
    ext ⟨x, hx⟩
    simp [hT hx, hS (halfSerreReverse_mem_halfSerreGradedPiece D q hx), smul_smul, hc ν]
  have hl : Function.LeftInverse T S := fun x => DFunLike.congr_fun hleft x
  have hr : Function.RightInverse T S := fun x => DFunLike.congr_fun hright x
  exact ⟨hl.injective, hr.surjective⟩

/-- At a generic parameter the square of the braided antipode formula fixes a nonzero element of
degree `ν` exactly when the square exponent of `ν` vanishes. -/
theorem halfSerreAntipode_halfSerreAntipode_eq_self_iff (hq : IsGenericQuantumParameter q)
    {ν : I →₀ ℕ} {x : H} (hx : x ∈ 𝒢 ν) (hn : x ≠ 0) :
    halfSerreAntipode D q (halfSerreAntipode D q x) = x ↔ E (toRootLattice ν) = 0 := by
  rw [halfSerreAntipode_halfSerreAntipode_of_mem D q hx]
  refine ⟨fun h => hq.zpow_injective ?_, fun h => by rw [h, zpow_zero, one_smul]⟩
  exact smul_left_injective K hn (by simpa using h)

/-- At a generic parameter the square of the braided antipode formula has no nonzero fixed
vector in a nonzero degree pairing nonpositively with every simple coroot. -/
theorem eq_zero_of_halfSerreAntipode_halfSerreAntipode_eq_self (hq : IsGenericQuantumParameter q)
    {ν : I →₀ ℕ} {x : H} (hx : x ∈ 𝒢 ν) (hν : ν ≠ 0)
    (hcartan : ∀ i, Finsupp.weight (D.cartan i) ν ≤ 0)
    (hfix : halfSerreAntipode D q (halfSerreAntipode D q x) = x) : x = 0 := by
  by_contra hn
  have hneg := D.toSymmetrizableDatum.braidedAntipodeSquareExponent_neg hν (by simpa using hcartan)
  exact hneg.ne ((halfSerreAntipode_halfSerreAntipode_eq_self_iff D q hq hx hn).1 hfix)

end TauCeti
