/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Cartan.Datum.RootForm
public import TauCeti.QuantumGroups.HalfAlgebra.Serre.Grading

import TauCeti.Algebra.Star.Free

/-!
# The braided reversal on the Serre half algebra

The antipode formula on the Serre presentation `T / I_S` reverses each word, changes the sign of
each letter, and multiplies by the product of the braiding coefficients between pairs of letters.
The coefficient depends only on the multidegree because the Cartan braiding is symmetric. This
gives a linear map on the Serre presentation and determines its square on each homogeneous piece.

## References

* G. Lusztig, *Introduction to Quantum Groups*, Progress in Mathematics 110, Birkhäuser, 1993,
  §§1.1–1.2.
* M. Graña and I. Heckenberger, *On a factorization of graded Hopf algebras using Lyndon words*,
  Remark 3.10 (braided reversal in the tensor algebra).
-/

public section

open scoped DirectSum

noncomputable section

namespace TauCeti

open MulOpposite

variable {I X Y K : Type*} [AddCommGroup X] [AddCommGroup Y] [Field K]
variable (D : CartanDatum I X Y) (q : K)

local notation "H" => HalfSerre D q
local notation "𝒢" => halfSerreGradedPiece D q
local notation "B" => D.toSymmetrizableDatum.symmetrizedMatrix.finsuppBilinForm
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
theorem halfSerreReverse_reverse (x : H) :
    halfSerreReverse D q (halfSerreReverse D q x) = x := by
  obtain ⟨x, rfl⟩ := halfSerreMk_surjective D q x
  simp

/-- Reversing a word preserves its multidegree, and hence preserves every graded piece. -/
theorem halfSerreReverse_mem_gradedPiece {ν : I →₀ ℕ} {x : H} (hx : x ∈ 𝒢 ν) :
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

namespace CartanDatum

/-- The exponent in the square of the braided antipode on root degree `ν`.
It is the square norm of `ν` minus the sum of the square norms of its letters. -/
def braidedAntipodeSquareExponent (ν : I →₀ ℤ) : ℤ :=
  B ν ν - 2 * Finsupp.weight (fun i => (D.symmetrizer i : ℤ)) ν

/-- The square exponent is the difference of the root norm and the weighted diagonal term. -/
theorem braidedAntipodeSquareExponent_def (ν : I →₀ ℤ) :
    D.braidedAntipodeSquareExponent ν =
      B ν ν - 2 * Finsupp.weight (fun i => (D.symmetrizer i : ℤ)) ν := (rfl)

/-- The square exponent vanishes in degree zero. -/
@[simp]
theorem braidedAntipodeSquareExponent_zero : D.braidedAntipodeSquareExponent 0 = 0 := by
  simp [braidedAntipodeSquareExponent_def]

/-- The square exponent is zero on a simple root. -/
@[simp]
theorem braidedAntipodeSquareExponent_single (i : I) :
    D.braidedAntipodeSquareExponent (Finsupp.single i 1) = 0 := by
  rw [braidedAntipodeSquareExponent_def, Matrix.finsuppBilinForm_single_single,
    SymmetrizableDatum.symmetrizedMatrix_apply_self, toSymmetrizableDatum_symmetrizer]
  simp [Finsupp.weight_single]

/-- The exponent is even since the norm form is even. -/
theorem two_dvd_braidedAntipodeSquareExponent (ν : I →₀ ℤ) :
    2 ∣ D.braidedAntipodeSquareExponent ν := by
  rw [braidedAntipodeSquareExponent_def]
  exact dvd_sub (D.two_dvd_rootForm_self ν) (dvd_mul_right _ _)

/-- The square exponent gains twice the root pairing on adding degrees. -/
theorem braidedAntipodeSquareExponent_add (μ ν : I →₀ ℤ) :
    D.braidedAntipodeSquareExponent (μ + ν) =
      D.braidedAntipodeSquareExponent μ + D.braidedAntipodeSquareExponent ν +
        2 * B μ ν := by
  have hsymm := D.toSymmetrizableDatum.isSymm_symmetrizedMatrix.finsuppBilinForm
  simp only [braidedAntipodeSquareExponent_def, map_add, LinearMap.add_apply, ← hsymm.eq μ ν]
  ring

/-- In a nonzero positive degree pairing nonpositively with each simple coroot, the square
exponent is strictly negative. -/
theorem braidedAntipodeSquareExponent_neg {ν : I →₀ ℕ} (hν : ν ≠ 0)
    (hcartan : ∀ i, Finsupp.weight (D.cartan i) ν ≤ 0) :
    D.braidedAntipodeSquareExponent (toRootLattice ν) < 0 := by
  have hnorm : B (toRootLattice ν) (toRootLattice ν) ≤ 0 := by
    rw [D.rootForm_natCast, Finsupp.weight_apply, Finsupp.sum]
    exact Finset.sum_nonpos fun i _ =>
      nsmul_nonpos (mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg _) (hcartan i)) _
  have hweight : 0 < Finsupp.weight (fun i => (D.symmetrizer i : ℤ)) (toRootLattice ν) := by
    obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hν
    rw [Finsupp.weight_apply, Finsupp.mapRange.addMonoidHom_apply, Finsupp.sum_mapRange_index]
    · refine Finset.sum_pos' (fun j _ => ?_) ⟨i, hi, ?_⟩
      · exact mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
      · exact mul_pos (Int.natCast_pos.mpr (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)))
          (Int.natCast_pos.mpr (D.symmetrizer_pos i))
    · simp
  rw [braidedAntipodeSquareExponent_def]
  omega

end CartanDatum

/-- The reversal coefficient on a homogeneous degree, including the sign of its height. -/
private def halfSerreAntipodeCoeff (ν : I →₀ ℕ) : K :=
  (-1) ^ ν.degree * q ^ (D.braidedAntipodeSquareExponent (toRootLattice ν) / 2)

private theorem halfSerreAntipodeCoeff_def (ν : I →₀ ℕ) :
    halfSerreAntipodeCoeff D q ν =
      (-1) ^ ν.degree * q ^ (D.braidedAntipodeSquareExponent (toRootLattice ν) / 2) := rfl

private theorem halfSerreAntipodeCoeff_add (hq : q ≠ 0) (μ ν : I →₀ ℕ) :
    halfSerreAntipodeCoeff D q (μ + ν) =
      q ^ B (toRootLattice μ) (toRootLattice ν) *
        (halfSerreAntipodeCoeff D q μ * halfSerreAntipodeCoeff D q ν) := by
  have hμ := D.two_dvd_braidedAntipodeSquareExponent (toRootLattice μ)
  have hν := D.two_dvd_braidedAntipodeSquareExponent (toRootLattice ν)
  have hsum : (D.braidedAntipodeSquareExponent (toRootLattice μ) +
      D.braidedAntipodeSquareExponent (toRootLattice ν) +
      2 * B (toRootLattice μ) (toRootLattice ν)) / 2 =
      D.braidedAntipodeSquareExponent (toRootLattice μ) / 2 +
      D.braidedAntipodeSquareExponent (toRootLattice ν) / 2 +
      B (toRootLattice μ) (toRootLattice ν) := by omega
  simp only [halfSerreAntipodeCoeff, map_add,
    D.braidedAntipodeSquareExponent_add, pow_add, hsum, zpow_add₀ hq]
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
      q ^ (D.braidedAntipodeSquareExponent (toRootLattice ν) / 2)) • halfSerreReverse D q x :=
  halfSerreWeightedReverse_apply_of_mem D q _ hx

/-- The antipode formula preserves every homogeneous piece. -/
theorem halfSerreAntipode_mem_gradedPiece {ν : I →₀ ℕ} {x : H} (hx : x ∈ 𝒢 ν) :
    halfSerreAntipode D q x ∈ 𝒢 ν := by
  rw [halfSerreAntipode_apply_of_mem D q hx]
  exact Submodule.smul_mem _ _ (halfSerreReverse_mem_gradedPiece D q hx)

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

/-- On homogeneous products the antipode reverses the factors with the Cartan braiding. -/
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
theorem halfSerreAntipode_sq_apply_of_mem {ν : I →₀ ℕ} {x : H}
    (hx : x ∈ 𝒢 ν) :
    halfSerreAntipode D q (halfSerreAntipode D q x) =
      q ^ D.braidedAntipodeSquareExponent (toRootLattice ν) • x := by
  have hdouble := Int.ediv_mul_cancel (D.two_dvd_braidedAntipodeSquareExponent (toRootLattice ν))
  have hpow : q ^ (D.braidedAntipodeSquareExponent (toRootLattice ν) / 2) *
      q ^ (D.braidedAntipodeSquareExponent (toRootLattice ν) / 2) =
      q ^ D.braidedAntipodeSquareExponent (toRootLattice ν) := by
    rw [← zpow_two, ← zpow_mul, hdouble]
  rw [halfSerreAntipode_apply_of_mem D q (halfSerreAntipode_mem_gradedPiece D q hx),
    halfSerreAntipode_apply_of_mem D q hx, map_smul, halfSerreReverse_reverse,
    smul_smul, mul_mul_mul_comm, ← mul_pow, hpow]
  simp

/-- For a nonzero parameter the braided reversal is bijective, with inverse obtained by
inverting the scalar on each graded piece. -/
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
    simp [hS hx, hT (halfSerreReverse_mem_gradedPiece D q hx), smul_smul, hc ν]
  have hright : S.comp T = LinearMap.id := by
    apply DirectSum.decompose_lhom_ext 𝒢
    intro ν
    ext ⟨x, hx⟩
    simp [hT hx, hS (halfSerreReverse_mem_gradedPiece D q hx), smul_smul, hc ν]
  have hl : Function.LeftInverse T S := fun x => DFunLike.congr_fun hleft x
  have hr : Function.RightInverse T S := fun x => DFunLike.congr_fun hright x
  exact ⟨hl.injective, hr.surjective⟩

/-- At a generic parameter the square of the braided antipode has no nonzero fixed vector
in a nonzero degree pairing nonpositively with every simple coroot. -/
theorem eq_zero_of_halfSerreAntipode_sq_eq_self (hq : IsGenericQuantumParameter q)
    {ν : I →₀ ℕ} {x : H} (hx : x ∈ 𝒢 ν) (hν : ν ≠ 0)
    (hcartan : ∀ i, Finsupp.weight (D.cartan i) ν ≤ 0)
    (hfix : halfSerreAntipode D q (halfSerreAntipode D q x) = x) : x = 0 := by
  rw [halfSerreAntipode_sq_apply_of_mem D q hx] at hfix
  by_contra hn
  have hs : q ^ D.braidedAntipodeSquareExponent (toRootLattice ν) = q ^ (0 : ℤ) := by
    apply smul_left_injective K hn
    simpa using hfix
  exact (D.braidedAntipodeSquareExponent_neg hν hcartan).ne (hq.zpow_injective hs)

end TauCeti
