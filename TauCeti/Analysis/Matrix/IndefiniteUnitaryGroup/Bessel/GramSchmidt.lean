/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup
public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Graded.Bessel.Group
import Mathlib.Topology.Algebra.Group.Units
import TauCeti.Analysis.InnerProductSpace.GramSchmidt.Ortho
import TauCeti.Analysis.InnerProductSpace.GramSchmidt.Unitriangular
import TauCeti.Analysis.Matrix.Hermitian.IsotropicFrame
import TauCeti.Data.Matrix.Mul
import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.Inclusion

/-!
# Gram–Schmidt on Bessel frames

Take the columns of the inverse isometry indexed by the nonnegative part of the graded
string. Left translation by the Bessel subgroup changes each of these columns by a
combination of earlier ones. Thus their Euclidean Gram–Schmidt residuals are continuous
observables independent of the representative used to measure the Bessel length.
Conversely, for an odd string of length `2 * ϱ + 1` with `N ≠ 0`, some element of the unipotent
Bessel group carries the Bessel frame of `y` to its Gram–Schmidt residuals
(`TauCeti.exists_gradedBesselFrameVector_mul_eq_gramSchmidt`).

## Provenance

The frame, its invariance, and unipotent orthogonalization correspond to
`New.orthoFrame_besselS_mul` and `New.exists_frameVector_mul_eq_orthoFrame` in
`grh/src/New/Spanning/Bessel/Basic.lean` of [lsernau/grh-lean][short-proof].

[short-proof]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Spanning/Bessel/Basic.lean
-/

public section

open Finset Matrix InnerProductSpace

namespace TauCeti

variable {X : Type*} {s : ℕ}

variable {𝕜 : Type*} [RCLike 𝕜] [Fintype X] [DecidableEq X] {N : 𝕜}

local notation "G" => unitaryGroupOf (gradedGram X s N)

/-- The Bessel frame at `y` is the family of nonnegative-grade string columns of `y⁻¹`,
viewed as vectors with the Euclidean inner product. -/
def gradedBesselFrameVector (y : G) (i : Fin ((s + 1) / 2)) : EuclideanSpace 𝕜 (X ⊕ Fin s) :=
  WithLp.toLp 2 fun a ↦ ((y⁻¹ : GL (X ⊕ Fin s) 𝕜) : Matrix _ _ 𝕜) a (gradedBesselFrameIndex X s i)

/-- The coordinates of a frame vector are the corresponding entries of the inverse matrix. -/
@[simp] theorem gradedBesselFrameVector_apply (y : G) (i : Fin ((s + 1) / 2)) (a : X ⊕ Fin s) :
    gradedBesselFrameVector y i a =
      ((y⁻¹ : GL (X ⊕ Fin s) 𝕜) : Matrix _ _ 𝕜) a (gradedBesselFrameIndex X s i) := (rfl)

/-- A Bessel frame vector is the corresponding column of `y⁻¹` in `EuclideanSpace`. -/
theorem gradedBesselFrameVector_eq_toLp_col (y : G) (i : Fin ((s + 1) / 2)) :
    gradedBesselFrameVector y i =
      WithLp.toLp 2
        (((y⁻¹ : GL (X ⊕ Fin s) 𝕜) : Matrix _ _ 𝕜).col (gradedBesselFrameIndex X s i)) := by
  ext a
  simp only [gradedBesselFrameVector_apply, Matrix.col_apply]

/-- For `a < (s + 1) / 2`, the `a`-th Bessel frame vector is the `(.inr ⟨a, _⟩)`-column of `y⁻¹`
in `EuclideanSpace`. -/
theorem gradedBesselFrameVector_mk (y : G) (a : ℕ) (ha : a < (s + 1) / 2) :
    gradedBesselFrameVector y ⟨a, ha⟩ =
      WithLp.toLp 2
        (((y⁻¹ : GL (X ⊕ Fin s) 𝕜) : Matrix (X ⊕ Fin s) (X ⊕ Fin s) 𝕜).col
          (.inr ⟨a, by omega⟩)) := by
  rw [gradedBesselFrameVector_eq_toLp_col]
  simp only [gradedBesselFrameIndex_apply, Fin.castLE_mk]

/-- The `gradedGram`-pairing of two Bessel frame vectors of `y` equals the corresponding
entry of `gradedGram`. -/
theorem inner_gradedBesselFrameVector_toEuclideanLin_gradedGram (y : G)
    (i j : Fin ((s + 1) / 2)) :
    ⟪gradedBesselFrameVector y i,
      (gradedGram X s N).toEuclideanLin (gradedBesselFrameVector y j)⟫_𝕜 =
      gradedGram X s N (gradedBesselFrameIndex X s i) (gradedBesselFrameIndex X s j) := by
  let Y := ((y⁻¹ : GL (X ⊕ Fin s) 𝕜) : Matrix (X ⊕ Fin s) (X ⊕ Fin s) 𝕜)
  have hY : Yᴴ * (gradedGram X s N * Y) = gradedGram X s N := by
    rw [← Matrix.mul_assoc]
    simpa only [Y, Matrix.star_eq_conjTranspose] using
      mem_unitaryGroupOf_iff.mp (inv_mem y.property)
  rw [gradedBesselFrameVector_eq_toLp_col, gradedBesselFrameVector_eq_toLp_col,
    Matrix.toLpLin_apply, ← Matrix.col_mul_eq_mulVec_col, Matrix.inner_toLp_col_col, hY]

/-- The inverse columns of the Bessel frame are linearly independent. -/
theorem linearIndependent_gradedBesselFrameVector (y : G) :
    LinearIndependent 𝕜 (gradedBesselFrameVector y) := by
  let A : Matrix (X ⊕ Fin s) (X ⊕ Fin s) 𝕜 := ↑(y⁻¹ : GL (X ⊕ Fin s) 𝕜)
  have hA : LinearIndependent 𝕜 A.col :=
    Matrix.linearIndependent_col_iff_isUnit.mpr (y⁻¹ : GL (X ⊕ Fin s) 𝕜).isUnit
  let e := (WithLp.linearEquiv 2 𝕜 ((X ⊕ Fin s) → 𝕜)).symm
  exact ((hA.map' e.toLinearMap (LinearMap.ker_eq_bot.mpr e.injective)).comp _
    (gradedBesselFrameIndex X s).injective)

/-- Each column of the inverse frame is continuous in the isometry. -/
theorem continuous_gradedBesselFrameVector (i : Fin ((s + 1) / 2)) :
    Continuous (fun y : G ↦ gradedBesselFrameVector y i) := by
  have hval := unitaryGroupOf.continuous_val (A := gradedGram X s N)
  have hc := hval.comp (continuous_inv : Continuous (fun y : G ↦ y⁻¹))
  exact (PiLp.continuous_toLp 2 _).comp <| continuous_pi fun a ↦
    (continuous_apply _).comp ((continuous_apply a).comp hc)

/-- Each unnormalized Gram–Schmidt residual varies continuously with the isometry. -/
theorem continuous_gramSchmidt_gradedBesselFrameVector (i : Fin ((s + 1) / 2)) :
    Continuous (fun y : G ↦ gramSchmidt 𝕜 (gradedBesselFrameVector y) i) :=
  Continuous.gramSchmidt i (fun j _ ↦ continuous_gradedBesselFrameVector j)
    (fun y ↦ (linearIndependent_gradedBesselFrameVector y).linearIndepOn _)

/-- Left multiplication by an element `u ∈ gradedBesselGroup X s N` expresses each Bessel frame
vector of `y` as the corresponding frame vector of `u * y` plus a combination of earlier frame
vectors of `u * y`, with coefficients given by the frame block of `u`. -/
theorem gradedBesselFrameVector_eq_sum_of_mem_gradedBesselGroup (y : G)
    (u : gradedBesselGroup X s N) (j : Fin ((s + 1) / 2)) :
    gradedBesselFrameVector y j =
      ∑ i ∈ Iio j,
        ((u.val : GL (X ⊕ Fin s) 𝕜) : Matrix _ _ 𝕜)
          (gradedBesselFrameIndex X s i) (gradedBesselFrameIndex X s j) •
          gradedBesselFrameVector (u.val * y) i +
      gradedBesselFrameVector (u.val * y) j := by
  let A : Matrix (X ⊕ Fin s) (X ⊕ Fin s) 𝕜 := ↑(((u.val * y)⁻¹ : G) : GL (X ⊕ Fin s) 𝕜)
  let U : Matrix (X ⊕ Fin s) (X ⊕ Fin s) 𝕜 := ↑(u.val : GL (X ⊕ Fin s) 𝕜)
  let e := gradedBesselFrameIndex X s
  have hmul : A * U = ((y⁻¹ : GL (X ⊕ Fin s) 𝕜) : Matrix (X ⊕ Fin s) (X ⊕ Fin s) 𝕜) := by
    have : (u.val * y)⁻¹ * u.val = y⁻¹ := by group
    exact congrArg (fun g : G ↦ ((g : GL (X ⊕ Fin s) 𝕜) : Matrix (X ⊕ Fin s) (X ⊕ Fin s) 𝕜)) this
  have hzero (a : X ⊕ Fin s) (ha : a ∉ (Iio j).map e) : (U - 1) a (e j) = 0 :=
    gradedBesselGroup.sub_one_apply_gradedBesselFrameIndex_eq_zero u.property ha
  have hsub := Matrix.submatrix_mul_of_injective_right A (U - 1) id
    (fun i : Iio j ↦ e i.val) (fun _ : Unit ↦ e j)
    (e.injective.comp Subtype.val_injective) fun k _ hk ↦ by
      have hmem : k ∈ (Iio j).map e := by_contra fun h ↦ hk (hzero k h)
      obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hmem
      exact ⟨⟨i, hi⟩, rfl⟩
  ext a
  have hsum : (A * (U - 1)) a (e j) = ∑ i ∈ Iio j, U (e i) (e j) * A a (e i) := by
    have h := congrFun (congrFun hsub a) ()
    simp only [Matrix.submatrix_apply, id_eq] at h
    rw [h, Matrix.mul_apply, ← Finset.sum_coe_sort (Iio j) (fun i ↦ U (e i) (e j) * A a (e i))]
    refine sum_congr rfl fun i _ ↦ ?_
    have hne : e i.val ≠ e j := fun h' ↦ (mem_Iio.mp i.property).ne (e.injective h')
    simp only [Matrix.submatrix_apply, id_eq, Matrix.sub_apply, Matrix.one_apply_ne hne,
      sub_zero, mul_comm]
  rw [Matrix.mul_sub, mul_one, Matrix.sub_apply, hmul] at hsum
  have hrec : ((y⁻¹ : GL (X ⊕ Fin s) 𝕜) : Matrix (X ⊕ Fin s) (X ⊕ Fin s) 𝕜) a (e j) =
      (∑ i ∈ Iio j, U (e i) (e j) * A a (e i)) + A a (e j) := eq_add_of_sub_eq hsum
  simpa only [A, U, e, Subgroup.coe_inv, PiLp.add_apply, WithLp.ofLp_sum, Finset.sum_apply,
    PiLp.smul_apply, smul_eq_mul, gradedBesselFrameVector_apply] using hrec

/-- Left Bessel translation changes the frame only by adding combinations of earlier columns;
therefore all its unnormalized Gram–Schmidt residuals are unchanged. -/
@[simp] theorem gramSchmidt_gradedBesselFrameVector_mul_left (y : G)
    (h : gradedBesselGroup X s N) :
    gramSchmidt 𝕜 (gradedBesselFrameVector (h.val * y)) =
      gramSchmidt 𝕜 (gradedBesselFrameVector y) := by
  apply gramSchmidt_eq_iff_sub_mem_span_Iio.mpr
  intro i
  have hdiff := eq_sub_of_add_eq
    (gradedBesselFrameVector_eq_sum_of_mem_gradedBesselGroup (h.val * y) h⁻¹ i).symm
  simp only [Subgroup.coe_inv, inv_mul_cancel_left] at hdiff
  rw [← hdiff]
  exact Submodule.sum_mem _ fun j hj ↦ Submodule.smul_mem _ _
    (Submodule.subset_span (Set.mem_image_of_mem _ (mem_Iio.mp hj)))

private theorem inner_gramSchmidt_last_eq_zero_of_star_ne {ϱ : ℕ} (hNs : star N ≠ N)
    (y : unitaryGroupOf (gradedGram X (2 * ϱ + 1) N)) (a : Fin ϱ) :
    ⟪gramSchmidt 𝕜 (gradedBesselFrameVector y) ⟨a, by omega⟩,
      gradedBesselFrameVector y ⟨ϱ, by omega⟩⟫_𝕜 = 0 := by
  let z : X ⊕ Fin (2 * ϱ + 1) := .inr ⟨ϱ, by omega⟩
  have hreg : IsLeftRegular (star N - N) := fun _ _ ↦ mul_left_cancel₀ (sub_ne_zero.mpr hNs)
  have hv (j : Fin ((2 * ϱ + 1 + 1) / 2)) (hj : (j : ℕ) < ϱ) :
      ⟪gradedBesselFrameVector y j, gradedBesselFrameVector y ⟨ϱ, by omega⟩⟫_𝕜 = 0 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hk : k = z
    · subst hk
      have hne : gradedBesselFrameIndex X (2 * ϱ + 1) j ≠ z := by
        simp only [z, gradedBesselFrameIndex_apply, ne_eq, Sum.inr.injEq, Fin.ext_iff,
          Fin.val_castLE]
        omega
      have h0 := unitaryGroupOf_gradedGram_apply_mid_eq_zero hreg y⁻¹ hne
      have hval : (gradedBesselFrameVector y j).ofLp z = 0 := by
        simpa only [z, gradedBesselFrameVector_apply, ← Subgroup.coe_inv] using h0
      rw [Pi.star_apply, hval, star_zero, mul_zero]
    · have h0 := unitaryGroupOf_gradedGram_apply_col_mid_eq_zero hreg y⁻¹ hk
      simp only [gradedBesselFrameVector_apply, gradedBesselFrameIndex_apply, Fin.castLE_mk,
        ← Subgroup.coe_inv]
      rw [h0, zero_mul]
  refine inner_eq_zero_symm.mp ?_
  rw [TauCeti.inner_gramSchmidt_eq_inner_of_inner_eq_zero
    (fun j hj ↦ inner_eq_zero_symm.mpr (hv j (lt_trans hj a.isLt)))]
  exact inner_eq_zero_symm.mpr (hv ⟨a, by omega⟩ a.isLt)

/-- For an odd string of length `2 * ϱ + 1` with `N ≠ 0`, some element of the unipotent Bessel
group carries the Bessel frame of `y` to its unnormalized Gram–Schmidt residuals. -/
theorem exists_gradedBesselFrameVector_mul_eq_gramSchmidt {ϱ : ℕ} (hN : N ≠ 0)
    (y : unitaryGroupOf (gradedGram X (2 * ϱ + 1) N)) :
    ∃ u : gradedUnipotent X (2 * ϱ + 1) N,
      gradedBesselFrameVector (u.val * y) = gramSchmidt 𝕜 (gradedBesselFrameVector y) := by
  let v := gradedBesselFrameVector y
  let f := gramSchmidt 𝕜 v
  let M : Matrix (Fin (ϱ + 1)) (Fin (ϱ + 1)) 𝕜 :=
    Matrix.of fun i j ↦
      if i < j then ⟪f ⟨i, by omega⟩, v ⟨j, by omega⟩⟫_𝕜 / (‖f ⟨i, by omega⟩‖ : 𝕜) ^ 2
      else if i = j then 1 else 0
  have hM_tri : M.BlockUnitriangular id := Matrix.blockUnitriangular_iff.mpr
    ⟨fun _ _ h ↦ by simp only [id_eq] at h; simp [M, not_lt.mpr h.le, h.ne'],
      fun _ _ h ↦ by subst h; simp [M, Matrix.one_apply]⟩
  obtain ⟨u₀, hu₀, hsub⟩ : ∃ u₀ ∈ besselU ϱ (middleGram (κ := X) N),
      ((u₀ : GL (BesselIndex ϱ X) 𝕜) :
        Matrix (BesselIndex ϱ X) (BesselIndex ϱ X) 𝕜).submatrix besselFrame besselFrame = M := by
    by_cases hNs : star N = N
    · have hhalf : (2⁻¹ : 𝕜) + star (2⁻¹ : 𝕜) = 1 := by rw [star_inv₀, star_ofNat]; norm_num
      exact exists_mem_besselU_submatrix_besselFrame_eq (κ := X) (ϱ := ϱ) hhalf hN.isUnit hNs hM_tri
    · refine exists_mem_besselU_submatrix_besselFrame_eq_of_castSucc_last_eq_zero hM_tri fun a ↦ ?_
      simp [M, Fin.castSucc_lt_last, f, v, inner_gramSchmidt_last_eq_zero_of_star_ne hNs y a]
  let u : gradedUnipotent X (2 * ϱ + 1) N :=
    ⟨(splitGramGrading X ϱ N).unitaryGroupEquiv u₀,
      splitGramGrading_unitaryGroupEquiv_mem_gradedUnipotent_iff.mpr hu₀⟩
  have hentry (i j : Fin ((2 * ϱ + 1 + 1) / 2)) :
      ((u.val : GL (X ⊕ Fin (2 * ϱ + 1)) 𝕜) : Matrix _ _ 𝕜)
        (gradedBesselFrameIndex X (2 * ϱ + 1) i) (gradedBesselFrameIndex X (2 * ϱ + 1) j) =
      M ⟨i, by omega⟩ ⟨j, by omega⟩ := by
    simpa only [u, Matrix.Grading.coe_unitaryGroupEquiv, splitGramGrading_indexEquiv,
      Equiv.symm_symm, Matrix.submatrix_apply,
      gradedSplitEquiv_gradedBesselFrameIndex (X := X) (ϱ := ϱ) ⟨i, by omega⟩,
      gradedSplitEquiv_gradedBesselFrameIndex (X := X) (ϱ := ϱ) ⟨j, by omega⟩] using
      congrFun (congrFun hsub ⟨i, by omega⟩) ⟨j, by omega⟩
  refine ⟨u, funext fun j ↦ ?_⟩
  induction j using WellFoundedLT.induction with
  | ind j ih =>
    have hlhs := gradedBesselFrameVector_eq_sum_of_mem_gradedBesselGroup y
      ⟨u.val, gradedUnipotent_le_gradedBesselGroup u.property⟩ j
    have hrhs : v j = ∑ i ∈ Iio j, M ⟨i, by omega⟩ ⟨j, by omega⟩ • f i + f j := by
      have hgs := (add_comm (gramSchmidt 𝕜 v j) _).symm.trans (gramSchmidt_def'' 𝕜 v j).symm
      refine hgs.symm.trans (congrArg (· + f j) (sum_congr rfl fun i hi ↦ ?_))
      have hij : (⟨i, by omega⟩ : Fin (ϱ + 1)) < ⟨j, by omega⟩ :=
        Fin.mk_lt_mk.mpr (Fin.lt_def.mp (mem_Iio.mp hi))
      simp [M, hij, f]
    rw [sum_congr rfl fun i hi ↦ by rw [hentry i j, ih i (mem_Iio.mp hi)]] at hlhs
    exact add_left_cancel (hlhs.symm.trans hrhs)

end TauCeti
