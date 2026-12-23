/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Polynomial.GaugeShift.Basic
import TauCeti.LinearAlgebra.Dimension.Submodule
import TauCeti.LinearAlgebra.Matrix.Polynomial.Determinant
import TauCeti.LinearAlgebra.Matrix.Polynomial.RightFactor

/-!
# Interpolation for the inverse right-factor gauge shift

For a polynomial matrix `A` and simple zeros `z i` of its determinant, let `H i` be the
image of `A(z i)`. The section `x - t⁻¹ y` has prescribed value `x` at infinity. Its values
at `q * z i` must lie in `H i`. The intersection of these hyperplanes vanishes exactly when
each value at infinity determines a unique section of this form.

In that case the sections are the columns and linear combinations of columns of a unique
gauge `I - t⁻¹ B`. We construct the left factor of `A` by transposing the kernel-line
criterion and prove the inverse shift equation over the rational function field.
The gauge itself is the inverse of the transport from the old matrix to the new one.

## References

* A. Borodin, *Isomonodromy transformations of linear systems of difference equations*,
  Ann. of Math. **160** (2004), Introduction (3q)–(7q), §4 and Remark 4.14.
-/

public section

open Polynomial
open scoped Matrix
namespace Matrix
variable {K n : Type*} [Field K] [Fintype n] [DecidableEq n]

omit [DecidableEq n] in
private theorem interpolation_iff (C : Matrix n n K) (z : n → Kˣ) (x y : n → K) :
    (∀ i, (C *ᵥ (x - (z i : K)⁻¹ • y)) i = 0) ↔
      C *ᵥ y = fun i => (z i : K) * (C *ᵥ x) i := by
  rw [funext_iff]
  apply forall_congr'
  intro i
  rw [mulVec_sub, mulVec_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_eq_zero,
    eq_comm, inv_mul_eq_div, div_eq_iff (z i).ne_zero, mul_comm]

private theorem unique_iff (C : Matrix n n K) (z : n → Kˣ) :
    (∀ x : n → K, ∃! y : n → K, ∀ i, (C *ᵥ (x - (z i : K)⁻¹ • y)) i = 0) ↔ IsUnit C := by
  simp_rw [interpolation_iff]
  constructor
  · intro h
    apply mulVec_injective_iff_isUnit.mp
    intro x y he
    have hu := h (0 : n → K)
    simp only [mulVec_zero, Pi.zero_apply, mul_zero] at hu
    exact sub_eq_zero.mp (hu.unique (show C *ᵥ (x - y) = 0 by rw [mulVec_sub, he, sub_self])
      (show C *ᵥ 0 = 0 by rw [mulVec_zero]))
  · rintro ⟨V, rfl⟩ x
    refine ⟨V⁻¹.val *ᵥ (fun i => (z i : K) * (V.val *ᵥ x) i), ?_, ?_⟩
    · dsimp only
      rw [mulVec_mulVec, Units.mul_inv, one_mulVec]
    · intro y hy
      rw [← hy, mulVec_mulVec, Units.inv_mul, one_mulVec]

/-- Interpolation characterizes the conjugate of the diagonal matrix of the nodes. -/
theorem rightFactorGauge_mulVec_row_eq_zero_iff (V : GL n K) (z : n → Kˣ) (B : Matrix n n K) :
    (∀ i x, (V.val *ᵥ (rightFactorGauge (z i) B *ᵥ x)) i = 0) ↔
      B = V⁻¹.val * diagonal (fun i => (z i : K)) * V.val := by
  simp only [rightFactorGauge_def, sub_mulVec, one_mulVec, smul_mulVec]
  rw [forall_comm]
  simp_rw [interpolation_iff]
  constructor
  · intro h
    apply ext_of_mulVec_single
    intro i
    rw [← mulVec_mulVec, ← mulVec_mulVec]
    have he := h (Pi.single i 1)
    rw [show (diagonal (fun i => (z i : K))) *ᵥ V.val *ᵥ Pi.single i 1 =
        V.val *ᵥ B *ᵥ Pi.single i 1
      from funext (fun j => (mulVec_diagonal _ _ j).trans (congrFun he j).symm),
      mulVec_mulVec, Units.inv_mul, one_mulVec]
  · rintro rfl x
    rw [← mulVec_mulVec, ← mulVec_mulVec, mulVec_mulVec _ V.val, Units.mul_inv, one_mulVec]
    exact funext (mulVec_diagonal _ _)

/-- A left linear factor is detected by left kernel vectors at its prescribed roots. -/
theorem exists_charmatrix_conj_diagonal_mul_iff {K : Type*} [CommRing K]
    (A : Matrix n n K[X]) (V : GL n K) (z : n → K) :
    (∃ M, A = charmatrix (V⁻¹.val * diagonal z * V.val) * M) ↔
      ∀ i, V.val i ᵥ* A.map (eval (z i)) = 0 := by
  let W : GL n K := ⟨V.valᵀ, V⁻¹.valᵀ, by rw [← transpose_mul, Units.inv_mul, transpose_one],
    by rw [← transpose_mul, Units.mul_inv, transpose_one]⟩
  have he := exists_mul_charmatrix_conj_diagonal_iff Aᵀ W z
  have hb : W.val * diagonal z * W⁻¹.val = (V⁻¹.val * diagonal z * V.val)ᵀ := by
    rw [transpose_mul, transpose_mul, diagonal_transpose, ← mul_assoc]
    rfl
  rw [hb, charmatrix_transpose] at he
  simp only [transpose_map, mulVec_transpose] at he
  refine Iff.trans ?_ he
  constructor
  · rintro ⟨M, rfl⟩
    exact ⟨Mᵀ, transpose_mul _ _⟩
  · rintro ⟨M, hM⟩
    exact ⟨Mᵀ, by simpa using congrArg transpose hM⟩

/-- Left kernel rows produce a polynomial system and the rational inverse transport. -/
theorem exists_factorization_of_vecMul_eval_eq_zero (A : Matrix n n K[X]) (V : GL n K) (z : n → Kˣ)
    (q : Kˣ)
    (h : ∀ i, V.val i ᵥ* A.map (eval (z i : K)) = 0) :
    let B := V⁻¹.val * diagonal (fun i => (q : K) * (z i : K)) * V.val
    let R := rightFactorGaugeGL B
    ∃ M : Matrix n n K[X], A = charmatrix ((q : K)⁻¹ • B) * M ∧
      (M * charmatrix B).map (algebraMap K[X] (RatFunc K)) * R⁻¹.val =
        (R⁻¹.val.map (TauCeti.RatFunc.rescale q)) * A.map (algebraMap K[X] (RatFunc K)) := by
  intro B R
  obtain ⟨M, hM⟩ := (exists_charmatrix_conj_diagonal_mul_iff A V (fun i => (z i : K))).mpr h
  have he : A = charmatrix ((q : K)⁻¹ • B) * M := by
    have hh : B = (q : K) • (V⁻¹.val * diagonal (fun i => (z i : K)) * V.val) := by
      rw [← smul_mul_assoc, ← mul_smul_comm, ← diagonal_smul]
      rfl
    rw [hh, inv_smul_smul₀ q.ne_zero]
    exact hM
  refine ⟨M, he, ?_⟩
  let σ := TauCeti.RatFunc.rescale q
  have hh := map_rescale_rightFactorGaugeRatFunc_mul q M B
  rw [← he, ← coe_rightFactorGaugeGL] at hh
  have hi : R⁻¹.val.map σ * R.val.map σ = 1 := by
    rw [← Matrix.map_mul, Units.inv_mul, Matrix.map_one] <;> simp
  rw [← one_mul ((M * charmatrix B).map _), ← hi, mul_assoc (R⁻¹.val.map σ), hh,
    mul_assoc, mul_assoc, Units.mul_inv, mul_one]

private theorem isUnit_iff_iInf_eq_bot (C : Matrix n n K) (H : n → Submodule K (n → K))
    (hH : ∀ i x, x ∈ H i ↔ (C *ᵥ x) i = 0) : IsUnit C ↔ ⨅ i, H i = ⊥ := by
  rw [← mulVec_injective_iff_isUnit]
  change Function.Injective C.mulVecLin ↔ _
  rw [← LinearMap.ker_eq_bot]
  have he : LinearMap.ker C.mulVecLin = ⨅ i, H i := by
    ext x
    rw [LinearMap.mem_ker, Submodule.mem_iInf, funext_iff]
    simp only [hH, Pi.zero_apply, mulVecLin_apply]
  rw [he]

omit [DecidableEq n] in
/-- Interpolation for prescribed row kernels is unique for every value at infinity
exactly when the intersection of the kernels is trivial. -/
theorem existsUnique_sub_inv_smul_mem_iff (C : Matrix n n K) (z : n → Kˣ)
    (H : n → Submodule K (n → K))
    (hH : ∀ i x, x ∈ H i ↔ (C *ᵥ x) i = 0) :
    (∀ x : n → K, ∃! y : n → K, ∀ i, x - (z i : K)⁻¹ • y ∈ H i) ↔
      ⨅ i, H i = ⊥ := by
  classical
  simp_rw [hH]
  rw [unique_iff, isUnit_iff_iInf_eq_bot C H hH]

/-- The image at a node is the intersection of the row kernels for that node.
This includes repeated nodes and gives the full space away from all nodes. -/
theorem mem_range_rightFactorGauge_mulVec_iff (V : GL n K) (z : n → K) (u : Kˣ) (x : n → K) :
    x ∈ Set.range (rightFactorGauge (u : K) (V⁻¹.val * diagonal z * V.val)).mulVec ↔
      ∀ i, z i = u → (V.val *ᵥ x) i = 0 := by
  have he (y : n → K) (i : n) :
      (V.val *ᵥ rightFactorGauge (u : K) (V⁻¹.val * diagonal z * V.val) *ᵥ y) i =
        (1 - (u : K)⁻¹ * z i) * (V.val *ᵥ y) i := by
    rw [rightFactorGauge_def, sub_mulVec, one_mulVec, smul_mulVec, mulVec_sub,
      mulVec_smul, ← mulVec_mulVec, ← mulVec_mulVec, mulVec_mulVec _ V.val,
      Units.mul_inv, one_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mulVec_diagonal]
    ring
  constructor
  · rintro ⟨y, rfl⟩ i hi
    rw [he, hi, inv_mul_cancel₀ u.ne_zero, sub_self, zero_mul]
  · intro h
    let b := fun i => (V.val *ᵥ x) i / (1 - (u : K)⁻¹ * z i)
    refine ⟨V⁻¹.val *ᵥ b, mulVec_injective_iff_isUnit.mpr V.isUnit ?_⟩
    funext i
    rw [he, mulVec_mulVec b, Units.mul_inv, one_mulVec]
    by_cases hz : 1 - (u : K)⁻¹ * z i = 0
    · have hzi : z i = u := by
        have h1 := (sub_eq_zero.mp hz).symm
        rwa [inv_mul_eq_div, div_eq_one_iff_eq u.ne_zero] at h1
      rw [hz, zero_mul, h i hzi]
    · exact mul_div_cancel₀ _ hz

omit [DecidableEq n] in
private theorem row_frame (H : n → Submodule K (n → K))
    (hH : ∀ i, Module.finrank K ((n → K) ⧸ H i) = 1) :
    ∃ C : Matrix n n K, ∀ i x, x ∈ H i ↔ (C *ᵥ x) i = 0 := by
  classical
  let e (i : n) : ((n → K) ⧸ H i) ≃ₗ[K] K :=
    LinearEquiv.ofFinrankEq _ _ (by rw [hH, Module.finrank_self])
  let f := LinearMap.pi fun i => (e i).toLinearMap ∘ₗ (H i).mkQ
  refine ⟨LinearMap.toMatrix' f, fun i x => ?_⟩
  rw [← mulVecLin_apply, LinearMap.mulVecLin_toMatrix']
  change _ ↔ e i ((H i).mkQ x) = 0
  rw [map_eq_zero_iff _ (e i).injective, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]

private theorem image_rows (A : Matrix n n K[X]) (z : n → K)
    (hz : ∀ i, A.det.rootMultiplicity (z i) = 1) :
    ∃ C : Matrix n n K, ∀ i x,
      x ∈ LinearMap.range (A.map (eval (z i))).mulVecLin ↔ (C *ᵥ x) i = 0 := by
  apply row_frame
  intro i
  rw [LinearMap.finrank_quotient_range_eq_finrank_ker]
  exact finrank_ker_eval_eq_one_of_rootMultiplicity_eq_one (hz i)

/-- For simple determinant zeros, the obstruction to unique interpolation is exactly
the common image intersection. The interpolation nodes may be prescribed separately. -/
theorem existsUnique_sub_inv_smul_mem_range_iff (A : Matrix n n K[X]) (z : n → K)
    (u : n → Kˣ)
    (hz : ∀ i, A.det.rootMultiplicity (z i) = 1) :
    (∀ x : n → K, ∃! y : n → K, ∀ i, x - (u i : K)⁻¹ • y ∈
      LinearMap.range (A.map (eval (z i))).mulVecLin) ↔
      ⨅ i, LinearMap.range (A.map (eval (z i))).mulVecLin = ⊥ := by
  obtain ⟨C, hC⟩ := image_rows A z hz
  exact existsUnique_sub_inv_smul_mem_iff C u _ hC

private theorem image_frame (A : Matrix n n K[X]) (z : n → K)
    (hz : ∀ i, A.det.rootMultiplicity (z i) = 1)
    (h : ⨅ i, LinearMap.range (A.map (eval (z i))).mulVecLin = ⊥) :
    ∃ V : GL n K, ∀ i x,
      x ∈ LinearMap.range (A.map (eval (z i))).mulVecLin ↔ (V.val *ᵥ x) i = 0 := by
  obtain ⟨C, hC⟩ := image_rows A z hz
  exact ⟨((isUnit_iff_iInf_eq_bot C _ hC).mpr h).unit, hC⟩

/-- At simple determinant zeros with trivial image intersection the normalized gauge
interpolating the images at any prescribed nonzero nodes exists and is unique. -/
theorem existsUnique_rightFactorGauge_mulVec_mem_range (A : Matrix n n K[X]) (z : n → K)
    (u : n → Kˣ)
    (hz : ∀ i, A.det.rootMultiplicity (z i) = 1)
    (h : ⨅ i, LinearMap.range (A.map (eval (z i))).mulVecLin = ⊥) :
    ∃! B : Matrix n n K, ∀ i x, rightFactorGauge (u i : K) B *ᵥ x ∈
      LinearMap.range (A.map (eval (z i))).mulVecLin := by
  obtain ⟨V, hC⟩ := image_frame A z hz h
  simp_rw [hC, rightFactorGauge_mulVec_row_eq_zero_iff V u]
  exact existsUnique_eq

/-- Interpolation of the images implies polynomial factorization and horizontality
of the inverse gauge for the shifted system. -/
theorem exists_factorization_of_rightFactorGauge_mulVec_mem_range
    (A : Matrix n n K[X]) (z : n → Kˣ)
    (q : Kˣ)
    (hz : ∀ i, A.det.rootMultiplicity (z i : K) = 1)
    (h : ⨅ i, LinearMap.range (A.map (eval (z i : K))).mulVecLin = ⊥)
    (B : Matrix n n K)
    (hB : ∀ i x, rightFactorGauge ((q * z i : Kˣ) : K) B *ᵥ x ∈
      LinearMap.range (A.map (eval (z i : K))).mulVecLin) :
    let R := rightFactorGaugeGL B
    ∃ M : Matrix n n K[X], A = charmatrix ((q : K)⁻¹ • B) * M ∧
      (M * charmatrix B).map (algebraMap K[X] (RatFunc K)) * R⁻¹.val =
        (R⁻¹.val.map (TauCeti.RatFunc.rescale q)) * A.map (algebraMap K[X] (RatFunc K)) := by
  obtain ⟨V, hC⟩ := image_frame A (fun i => (z i : K)) hz h
  simp_rw [hC, rightFactorGauge_mulVec_row_eq_zero_iff V (fun i => q * z i)] at hB
  subst B
  apply exists_factorization_of_vecMul_eval_eq_zero A V z q
  intro i
  funext j
  rw [← dotProduct_single_one (V.val i ᵥ* _) j, ← dotProduct_mulVec]
  exact (hC i _).mp ⟨Pi.single j 1, rfl⟩

end Matrix
