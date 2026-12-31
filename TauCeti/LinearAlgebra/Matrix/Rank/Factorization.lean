/-
Copyright (c) 2026 Kitware, Inc. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jon Crall, Claude Fable 5
-/
module

public import Mathlib.LinearAlgebra.Matrix.Trace
public import TauCeti.LinearAlgebra.Matrix.Rank
import TauCeti.LinearAlgebra.Matrix.InnerInverse
import TauCeti.LinearAlgebra.Matrix.KernelExtension
import TauCeti.LinearAlgebra.Matrix.Range

/-!
# Exact-rank factorizations and rank-bounded fixing products

Suppose a matrix `M` admits two factorizations through an intermediate index type whose
cardinality equals the rank of `M`. The two left factors differ by multiplication by an
invertible matrix on the intermediate space, and the two right factors differ by the inverse.

The imported matrix rank results provide existence and rank bounds for factorizations;
this module proves uniqueness of an exact-rank factorization. It also shows that a matrix of
rank at most `r` is fixed by left multiplication by a product `U * W` of matrices through
`Fin r`.

## Main results

* `Matrix.exists_unit_eq_mul_of_rank_factorization`: two exact-rank factorizations
  differ by a unit on the intermediate space.
* `Matrix.exists_unit_eq_mul_of_rank_eq_card`: so do two factorizations of a square matrix of
  full rank through any finite intermediate type.
* `Matrix.existsUnique_mul_mul_of_rank_factorization`: a matrix obtained from `H = O * R`
  by both left and right multiplication has a unique representation `O * A * R`.
* `Matrix.exists_mul_mul_eq_self_of_rank_le`: a matrix `M` of rank at most `r` satisfies
  `U * W * M = M` for some `U` with `r` columns and `W` with `r` rows.
* `Matrix.mul_mul_eq_self_of_rank_submatrix_eq`: an inner inverse for a selection of rows
  of full rank relative to the original matrix also recovers all its rows.
* `Matrix.exists_mul_mul_mul_eq_self_of_rank_le`: an inner inverse through `Fin r`
  whenever the rank is at most `r`.
* `Matrix.exists_vecMulVec_of_rank_le_one`: a matrix of rank at most one is an outer product
  `vecMulVec v w`.
* `Matrix.mul_mul_eq_trace_mul_smul_of_rank_le_one`: a matrix `P` of rank at most one satisfies
  `P * E * P = (P * E).trace • P` for every conformable matrix `E`.

## Provenance

Adapted from `ForTauCeti/LinearAlgebra/Matrix/RankFactorization.lean` in
[Kitware's DKPS formalization](https://github.com/AIQ-Kitware/aiq-dkps-formalization),
originally developed by Jon Crall and Claude Fable 5 (Apache-2.0).
-/

public section

namespace Matrix

variable {𝕜 m n : Type*} [Field 𝕜] [Finite n]

section Uniqueness

/-- Two factorizations of the same matrix through any finite intermediate type `ι`,
when the rank equals `Fintype.card ι`, differ by an invertible change of basis.
The decidable equality instance supplies the identity matrix and square-matrix units. -/
theorem exists_unit_eq_mul_of_rank_factorization {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix m n 𝕜} (hM : M.rank = Fintype.card ι)
    {L L' : Matrix m ι 𝕜} {R R' : Matrix ι n 𝕜}
    (h : M = L * R) (h' : M = L' * R') :
    ∃ g : (Matrix ι ι 𝕜)ˣ,
      L' = L * (g : Matrix ι ι 𝕜) ∧
        R' = ((g⁻¹ : (Matrix ι ι 𝕜)ˣ) : Matrix ι ι 𝕜) * R := by
  classical
  have := Fintype.ofFinite n
  have hrange : LinearMap.range L'.mulVecLin = LinearMap.range L.mulVecLin := by
    rw [range_left_factor_eq hM h', range_left_factor_eq hM h]
  have hcols : ∀ j : ι, L'.col j ∈ LinearMap.range L.mulVecLin := by
    intro j
    rw [← hrange, Matrix.range_mulVecLin]
    exact Submodule.subset_span (Set.mem_range_self j)
  have hcols' : ∀ j : ι, L.col j ∈ LinearMap.range L'.mulVecLin := by
    intro j
    rw [hrange, Matrix.range_mulVecLin]
    exact Submodule.subset_span (Set.mem_range_self j)
  obtain ⟨G, hG⟩ := exists_mul_eq_of_range_le (L := L) (L' := L') hcols
  obtain ⟨G', hG'⟩ := exists_mul_eq_of_range_le (L := L') (L' := L) hcols'
  have hLinj : Function.Injective L.mulVec :=
    (rank_eq_card_iff_mulVec_injective L).mp (rank_left_factor_eq hM h)
  have hGG' : G * G' = 1 := by
    apply mul_left_cancel_of_mulVec_injective hLinj
    calc
      L * (G * G') = (L * G) * G' := (Matrix.mul_assoc L G G').symm
      _ = L := by rw [hG, hG']
      _ = L * 1 := (Matrix.mul_one L).symm
  have hG'G : G' * G = 1 := mul_eq_one_comm.mp hGG'
  refine ⟨⟨G, G', hGG', hG'G⟩, hG.symm, ?_⟩
  have hR : R = G * R' := by
    apply mul_left_cancel_of_mulVec_injective hLinj
    calc
      L * R = M := h.symm
      _ = L' * R' := h'
      _ = (L * G) * R' := by rw [hG]
      _ = L * (G * R') := Matrix.mul_assoc L G R'
  rw [hR, ← Matrix.mul_assoc]
  simp [hG'G]

/-- A factorization `M = L * R` through `ι` of a square matrix `M` of full rank completes to an
invertible matrix `W` on `ι`: through a fixed `e : n ⊕ Fin k ≃ ι`, the columns of `W` are those
of `R`, followed by a basis of the kernel of `L`. Then `R` is the first block of columns of `W`,
and `L * W` is `M` followed by zero columns. -/
private theorem exists_unit_of_rank_eq_card {n : Type*} [Fintype n] [DecidableEq n]
    {ι : Type*}
    [Fintype ι] [DecidableEq ι] {k : ℕ} (e : n ⊕ Fin k ≃ ι) {M : Matrix n n 𝕜}
    (hM : M.rank = Fintype.card n) {L : Matrix n ι 𝕜} {R : Matrix ι n 𝕜} (h : M = L * R) :
    ∃ W : (Matrix ι ι 𝕜)ˣ,
      R = (W : Matrix ι ι 𝕜) * (fromRows (1 : Matrix n n 𝕜) 0).submatrix e.symm id ∧
        L * (W : Matrix ι ι 𝕜) = (fromCols M 0).submatrix id e.symm := by
  classical
  -- The kernel of `L` has dimension `k`, since `L` has rank `card n`.
  have hL : L.rank = Fintype.card n :=
    le_antisymm L.rank_le_card_height (hM ▸ h ▸ rank_mul_le_left L R)
  have hker : Module.finrank 𝕜 (LinearMap.ker L.mulVecLin) = k := by
    rw [finrank_ker_mulVecLin, hL, ← Fintype.card_congr e, Fintype.card_sum, Fintype.card_fin]
    omega
  have hdet : (L * R).det ≠ 0 := by
    rw [← h, ← isUnit_iff_ne_zero, ← isUnit_iff_isUnit_det, ← mulVec_injective_iff_isUnit]
    exact (rank_eq_card_iff_mulVec_injective M).mp hM
  obtain ⟨s, N, hN⟩ := exists_isKernelExtension hdet le_top
  have hs : s = k := by rw [← hN.finrank_eq, top_inf_eq, hker]
  subst s
  obtain ⟨V, hV⟩ := hN.exists_mul_eq_one
  have hW : IsUnit ((fromCols R N).submatrix id e.symm) := by
    have hleft : V.submatrix e.symm id * (fromCols R N).submatrix id e.symm = 1 := by
      rw [← submatrix_mul _ _ _ _ _ Function.bijective_id, hV, submatrix_one_equiv]
    exact IsUnit.of_mul_eq_one_right _ hleft
  refine ⟨hW.unit, ?_, ?_⟩
  · rw [IsUnit.unit_spec, submatrix_mul_equiv, fromCols_mul_fromRows, Matrix.mul_one,
      Matrix.mul_zero, add_zero, submatrix_id_id]
  · have hsub := submatrix_mul_equiv L (fromCols R N) id (Equiv.refl ι) e.symm
    rw [Equiv.coe_refl, submatrix_id_id] at hsub
    rw [IsUnit.unit_spec, hsub, mul_fromCols, ← h, hN.mul_eq_zero]

/-- Two factorizations through any finite type `ι` of a square matrix `M` of full rank differ by
an invertible change of basis on `ι`. Unlike `Matrix.exists_unit_eq_mul_of_rank_factorization`,
the rank of `M` is the size of `M`, which may be smaller than `Fintype.card ι`. -/
theorem exists_unit_eq_mul_of_rank_eq_card {n : Type*} [Fintype n] {ι : Type*}
    [Fintype ι] [DecidableEq ι] {M : Matrix n n 𝕜} (hM : M.rank = Fintype.card n)
    {L L' : Matrix n ι 𝕜} {R R' : Matrix ι n 𝕜} (h : M = L * R) (h' : M = L' * R') :
    ∃ g : (Matrix ι ι 𝕜)ˣ,
      L' = L * (g : Matrix ι ι 𝕜) ∧ R' = ((g⁻¹ : (Matrix ι ι 𝕜)ˣ) : Matrix ι ι 𝕜) * R := by
  classical
  have hle : Fintype.card n ≤ Fintype.card ι := hM ▸ h ▸ (rank_mul_le_right L R).trans
    R.rank_le_card_height
  have e : n ⊕ Fin (Fintype.card ι - Fintype.card n) ≃ ι :=
    Fintype.equivOfCardEq (by rw [Fintype.card_sum, Fintype.card_fin]; omega)
  obtain ⟨W, hR, hL⟩ := exists_unit_of_rank_eq_card e hM h
  obtain ⟨W', hR', hL'⟩ := exists_unit_of_rank_eq_card e hM h'
  refine ⟨W * W'⁻¹, ?_, ?_⟩
  · simp [Units.val_mul, ← Matrix.mul_assoc, hL, ← hL']
  · simp [hR, Units.val_mul, ← Matrix.mul_assoc, ← hR']

omit [Finite n] in
/-- Suppose `H = O * R` is an exact-rank factorization. If `H'` can be obtained from `H`
by left multiplication by `F` and also by right multiplication by `D`, there is a unique
middle factor `A` with `O * A * R = H'`. It satisfies `F * O = O * A`. -/
theorem existsUnique_mul_mul_of_rank_factorization [Fintype m] [Fintype n]
    {r : Type*} [Fintype r]
    (O : Matrix m r 𝕜) (R : Matrix r n 𝕜) {H H' : Matrix m n 𝕜}
    {F : Matrix m m 𝕜} {D : Matrix n n 𝕜} (hF : F * H = H') (hD : H * D = H')
    (hr : H.rank = Fintype.card r) (hOR : O * R = H) :
    (∃! A : Matrix r r 𝕜, O * A * R = H') ∧
      ∀ A : Matrix r r 𝕜, O * A * R = H' → F * O = O * A := by
  classical
  have hOrank := rank_left_factor_eq hr hOR.symm
  have hO := (rank_eq_card_iff_mulVec_injective O).mp hOrank
  have hR : R.rank = Fintype.card r := by
    rw [← rank_mul_eq_right_of_rank_eq_card O R hOrank, hOR, hr]
  obtain ⟨L, hL⟩ := exists_mul_eq_one_of_linearIndependent_col (mulVec_injective_iff.mp hO)
  obtain ⟨S, hRS⟩ := mulVec_surjective_iff_exists_right_inverse.mp
    (mulVec_surjective_iff_rank_eq_card.mpr hR)
  have hshift (A : Matrix r r 𝕜) (hA : O * A * R = H') : F * O = O * A := by
    apply mul_left_injective_of_inv R S hRS
    calc
      F * O * R = F * (O * R) := Matrix.mul_assoc _ _ _
      _ = H' := by rw [hOR, hF]
      _ = O * A * R := hA.symm
  refine ⟨⟨L * (F * O), ?_, ?_⟩, hshift⟩
  · calc
      O * (L * (F * O)) * R = O * (L * H') := by simp only [Matrix.mul_assoc, hOR, hF]
      _ = O * (L * (O * (R * D))) := by rw [← hD, ← hOR, Matrix.mul_assoc O]
      _ = O * (R * D) := by rw [← Matrix.mul_assoc L, hL, Matrix.one_mul]
      _ = H' := by rw [← Matrix.mul_assoc, hOR, hD]
  · intro A hA
    rw [hshift A hA, ← Matrix.mul_assoc, hL, Matrix.one_mul]

end Uniqueness

section Projection

omit [Finite n] in
/-- A matrix `M` of rank at most `r` is fixed by left multiplication by `U * W` for some matrices
`U` with `r` columns and `W` with `r` rows. -/
theorem exists_mul_mul_eq_self_of_rank_le [Fintype m] (M : Matrix m n 𝕜) {r : ℕ}
    (h : M.rank ≤ r) :
    ∃ (U : Matrix m (Fin r) 𝕜) (W : Matrix (Fin r) m 𝕜), U * W * M = M := by
  classical
  let V := Submodule.span 𝕜 (Set.range M.col)
  obtain ⟨q, hq⟩ := V.exists_isCompl
  obtain ⟨J, hJ⟩ : ∃ J : V →ₗ[𝕜] Fin r → 𝕜, Function.Injective J :=
    finrank_le_iff_exists_linearMap.mp (by rwa [finrank_span_range_col, Module.finrank_fin_fun])
  obtain ⟨G, hG⟩ := J.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hJ)
  refine ⟨(V.subtype ∘ₗ G).toMatrix', (J ∘ₗ V.projectionOnto q hq).toMatrix',
    col_injective <| funext fun j ↦ ?_⟩
  have hx : M.col j ∈ V := Submodule.subset_span ⟨j, rfl⟩
  simp [col_mul_eq_mulVec_col, ← mulVec_mulVec, Submodule.projectionOnto_apply_left hq ⟨_, hx⟩,
    ← LinearMap.comp_apply G, hG]

/-- If selecting rows of `Y` gives a matrix `H` of the same rank, every inner inverse `Z`
of `H` satisfies `Y * Z * H = Y`. The full row index type need not be finite. -/
theorem mul_mul_eq_self_of_rank_submatrix_eq {p q : Type*} [Fintype m] [Fintype q]
    (Y : Matrix p m 𝕜) {f : q → p} {H : Matrix q m 𝕜} {Z : Matrix m q 𝕜}
    (h : Y.submatrix f id = H) (hr : H.rank = Y.rank) (hz : H * Z * H = H) :
    Y * Z * H = Y := by
  classical
  have hk : LinearMap.ker H.mulVecLin = LinearMap.ker Y.mulVecLin := by
    subst H
    exact ker_mulVecLin_submatrix_eq_of_rank_eq hr
  have hzero : Y * (1 - Z * H) = 0 :=
    mul_eq_zero_iff_range_mulVecLin_le_ker.mpr
      ((range_mulVecLin_one_sub_mul_of_mul_mul_eq_self hz).trans hk).le
  rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, sub_eq_zero] at hzero
  exact hzero.symm

/-- A matrix of rank at most `r` has an inner inverse that factors through `Fin r`. -/
theorem exists_mul_mul_mul_eq_self_of_rank_le {p : Type*} [Fintype m] [Fintype p]
    (H : Matrix p m 𝕜) {r : ℕ} (hr : H.rank ≤ r) :
    ∃ (S : Matrix m (Fin r) 𝕜) (L : Matrix (Fin r) p 𝕜), H * (S * L) * H = H := by
  obtain ⟨G, hG⟩ := H.exists_mul_mul_eq_self
  obtain ⟨U, L, hL⟩ := H.exists_mul_mul_eq_self_of_rank_le hr
  exact ⟨G * U, L, by rw [Matrix.mul_assoc H, Matrix.mul_assoc (G * U),
    Matrix.mul_assoc G, ← Matrix.mul_assoc U, hL, ← Matrix.mul_assoc, hG]⟩

/-- Over a field, every matrix of rank at most one is an outer product `vecMulVec v w`. -/
theorem exists_vecMulVec_of_rank_le_one {A : Matrix m n 𝕜} (hA : A.rank ≤ 1) :
    ∃ (v : m → 𝕜) (w : n → 𝕜), A = vecMulVec v w := by
  have := Fintype.ofFinite n
  have hfin : Module.finrank 𝕜 (LinearMap.range A.mulVecLin) ≤ 1 := by
    rwa [Matrix.finrank_range_mulVecLin]
  obtain ⟨v, hv⟩ := finrank_le_one_iff.mp hfin
  refine ⟨v.val, (forall_mulVec_mem_span_singleton_iff (A := A) (y := v.val)).mp fun x ↦ ?_⟩
  obtain ⟨c, hc⟩ := hv ⟨A *ᵥ x, x, Matrix.mulVecLin_apply A x⟩
  exact Submodule.mem_span_singleton.mpr ⟨c, congrArg Subtype.val hc⟩

omit [Finite n] in
/-- A matrix `P` of rank at most one over a field satisfies `P * E * P = (P * E).trace • P`
for every conformable matrix `E`. -/
theorem mul_mul_eq_trace_mul_smul_of_rank_le_one [Fintype m] [Fintype n]
    {P : Matrix m n 𝕜} (hP : P.rank ≤ 1) (E : Matrix n m 𝕜) :
    P * E * P = (P * E).trace • P := by
  obtain ⟨v, w, rfl⟩ := exists_vecMulVec_of_rank_le_one hP
  rw [vecMulVec_mul, vecMulVec_mul_vecMulVec, vecMulVec_smul', op_smul_eq_smul,
    smul_vecMulVec, trace_vecMulVec, dotProduct_comm]

end Projection

end Matrix
