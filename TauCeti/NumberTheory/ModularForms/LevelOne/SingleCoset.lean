/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.LevelOne.Eigenbasis

import TauCeti.Algebra.Module.Primitive.Matrix
import TauCeti.NumberTheory.HeckeRing.GL2.Gamma1.CoprimeMul

/-!
# The single double coset `SL(2, ℤ) diag(1, n) SL(2, ℤ)`

At level one the Hecke operator `Tₙ` on `S_k(SL(2, ℤ))` (`TauCeti.heckeTCuspLevelOne`) is the
slash sum over all integral matrices of determinant `n` modulo `SL(2, ℤ)`, represented by the
upper-triangular matrices of `FixedDetMatrices.reps n`. The operator `HeckeRing.GL2.heckeTCuspNat`
of level `Γ₁(1) = SL(2, ℤ)` is the slash sum over the single double coset
`SL(2, ℤ) diag(1, n) SL(2, ℤ)`. That double coset consists of the primitive matrices of
determinant `n`, so its right cosets are represented by `FixedDetMatrices.primitiveReps n`.

Write `T(1, n)` for the single-coset operator. When `n` is squarefree every integral matrix of
determinant `n` is primitive, so `Tₙ = T(1, n)`. At `n = p²` the only imprimitive representative is
the scalar matrix `p`, which slashes by `p^(k-2)`, so `T_{p²} = T(1, p²) + p^(k-2)`. Taking traces,
`tr T(1, p²) = tr T_{p²} - p^(k-2) dim S_k(SL(2, ℤ))`.

## Main results

* `HeckeRing.GL2.doubleCoset_natDiagGL_Gamma1_one_eq_iUnion`: `SL(2, ℤ) diag(1, n) SL(2, ℤ)` is
  the union of the right cosets `SL(2, ℤ) A` over `A ∈ primitiveReps n`, and
  `HeckeRing.GL2.op_toGL_smul_Gamma1_one_injective`: these cosets are distinct.
* `HeckeRing.GL2.heckeSlashSum_diagCosetGamma1_one`: the single-coset slash sum of a level-one
  form is its slash sum over `primitiveReps n`, and `TauCeti.coe_conj_heckeTCuspNat_one`: so is
  `T(1, n)` carried to `S_k(SL(2, ℤ))`.
* `TauCeti.heckeSlashLevelOne_of_squarefree` and `TauCeti.heckeSlashLevelOne_prime_sq`: the
  level-one slash sum at squarefree `n` is the slash sum over `primitiveReps n`, and at `p²` it is
  the slash sum over `primitiveReps (p²)` plus `p^(k-2)` times the function.
* `TauCeti.heckeTCuspLevelOne_of_squarefree`: `Tₙ = T(1, n)` on `S_k(SL(2, ℤ))` for squarefree `n`.
* `TauCeti.heckeTCuspLevelOne_prime_sq`: `T_{p²} = T(1, p²) + p^(k-2)` on `S_k(SL(2, ℤ))`.
* `TauCeti.trace_heckeTCuspNat_one_prime_sq`: the trace of `T(1, p²)`.
-/

public section

open Matrix UpperHalfPlane CongruenceSubgroup DoubleCoset FixedDetMatrices HeckeRing.GLn
open Matrix.SpecialLinearGroup (mapGL)
open scoped MatrixGroups ModularForm Pointwise

namespace HeckeRing.GL2

variable (n : ℕ) [NeZero n]

/-- For `γ ∈ SL(2, ℤ)`, the integral matrix `diag(1, n) γ` is primitive of determinant `n`, so it
lies in the right coset `SL(2, ℤ) A` of a primitive representative `A`. -/
private theorem exists_natDiagGL_mul_eq_mapGL_mul_toGL (γ : SL(2, ℤ)) :
    ∃ (A : primitiveReps (n : ℤ)) (σ : SL(2, ℤ)), natDiagGL 2 ![1, n] * mapGL ℚ γ =
      mapGL ℚ σ * toGL (Int.natCast_ne_zero.2 (NeZero.ne n)) A.val := by
  obtain ⟨X, hX⟩ : ∃ X : FixedDetMatrix (Fin 2) ℤ n, X.val = !![1, 0; 0, (n : ℤ)] * γ :=
    ⟨⟨_, by rw [det_mul, det_fin_two_of, Matrix.SpecialLinearGroup.det_coe]; ring⟩, rfl⟩
  have hprim : TauCeti.IsPrimitive X.val := by
    rw [hX, ← SpecialLinearGroup.coe_GL_coe_matrix, Units.isPrimitive_mul_units_iff]
    exact TauCeti.isPrimitive_def.mpr
      ⟨(entryAddMonoidHom ℤ (0 : Fin 2) (0 : Fin 2)).toIntLinearMap, by simp⟩
  have hdiag : natDiagGL 2 ![1, n] * mapGL ℚ γ =
      toGL (Int.natCast_ne_zero.2 (NeZero.ne n)) X := by
    ext : 1
    rw [Units.val_mul, coe_natDiagGL_one_eq_map (NeZero.pos n),
      SpecialLinearGroup.mapGL_coe_matrix, coe_toGL, hX]
    simpa using (Matrix.map_mul (f := Int.castRingHom ℚ) (L := !![1, 0; 0, (n : ℤ)])
      (M := (γ : Matrix (Fin 2) (Fin 2) ℤ))).symm
  obtain ⟨σ, hσ⟩ := exists_smul_mem_primitiveReps (Int.natCast_ne_zero.2 (NeZero.ne n)) hprim
  refine ⟨⟨σ • X, hσ⟩, σ⁻¹, ?_⟩
  rw [hdiag, FixedDetMatrices.toGL_smul, ← mul_assoc, ← map_mul, inv_mul_cancel, map_one,
    one_mul]

/-- **`SL(2, ℤ) diag(1, n) SL(2, ℤ)` is the union of the right cosets `SL(2, ℤ) A` of the
primitive representatives `A ∈ primitiveReps n`.** Every `diag(1, n) γ` is moved into
`primitiveReps n` by `SL(2, ℤ)` on the left, and conversely every primitive integral matrix of
determinant `n` lies in the double coset (`mem_doubleCoset_natDiagGL_Gamma1_of_primitive` at
level one). -/
theorem doubleCoset_natDiagGL_Gamma1_one_eq_iUnion :
    doubleCoset (natDiagGL 2 ![1, n]) ((Gamma1 1).map (mapGL ℚ)) ((Gamma1 1).map (mapGL ℚ)) =
      ⋃ A : primitiveReps (n : ℤ),
        MulOpposite.op (toGL (Int.natCast_ne_zero.2 (NeZero.ne n)) A.val) •
          ((Gamma1 1).map (mapGL ℚ) : Set (GL (Fin 2) ℚ)) := by
  refine DoubleCoset.doubleCoset_eq_iUnion_rightCosets_of_forall_exists _ _ _ _
    (fun g hg ↦ ?_) fun A ↦ ?_
  · obtain ⟨γ, -, rfl⟩ := Subgroup.mem_map.mp hg
    obtain ⟨A, σ, h⟩ := exists_natDiagGL_mul_eq_mapGL_mul_toGL n γ
    exact ⟨A, mapGL ℚ σ,
      Subgroup.mem_map_of_mem _ (Gamma_le_Gamma1 1 (Gamma_one_top ▸ Subgroup.mem_top σ)), h⟩
  · refine mem_doubleCoset_natDiagGL_Gamma1_of_primitive n (coe_toGL _ A.val)
      (Subsingleton.elim _ _) (Subsingleton.elim _ _) (by rw [det_toGL, Int.cast_natCast])
      fun p hp h ↦ hp.ne_one ?_
    obtain ⟨h00, h01, h10, h11⟩ := h
    refine (mem_primitiveReps.mp A.property).right.eq_one_of_natCast_dvd_entries fun i j ↦ ?_
    fin_cases i <;> fin_cases j
    exacts [h00, h01, h10, h11]

/-- **The right cosets `SL(2, ℤ) A` of distinct primitive representatives are distinct**: two
matrices of `reps n` in one `SL(2, ℤ)`-orbit are equal (`eq_of_smul_eq_of_mem_reps`). -/
theorem op_toGL_smul_Gamma1_one_injective :
    Function.Injective fun A : primitiveReps (n : ℤ) ↦
      MulOpposite.op (toGL (Int.natCast_ne_zero.2 (NeZero.ne n)) A.val) •
        ((Gamma1 1).map (mapGL ℚ) : Set (GL (Fin 2) ℚ)) := by
  intro A B h
  obtain ⟨γ, -, hγ⟩ := Subgroup.mem_map.mp ((rightCoset_eq_iff _).mp h)
  refine Subtype.ext (eq_of_smul_eq_of_mem_reps (g := γ) (mem_primitiveReps.mp A.property).left
    (mem_primitiveReps.mp B.property).left
    (toGL_injective (Int.natCast_ne_zero.2 (NeZero.ne n)) ?_))
  rw [FixedDetMatrices.toGL_smul, hγ, inv_mul_cancel_right]

variable (k : ℤ) {F : Type*} [FunLike F ℍ ℂ]
  [SlashInvariantFormClass F ((Gamma1 1).map (mapGL ℝ)) k]

/-- **The single-coset slash sum of a level-one form is its slash sum over the primitive
representatives of determinant `n`.** -/
theorem heckeSlashSum_diagCosetGamma1_one (f : F) :
    heckeSlashSum k (diagCosetGamma1 1 n) ⇑f =
      ∑ A ∈ primitiveReps (n : ℤ), ⇑f ∣[k] toGL (Int.natCast_ne_zero.2 (NeZero.ne n)) A := by
  rw [← Finset.sum_coe_sort]
  exact heckeSlashSum_coe_eq_sum_of_rightCosets k (diagCosetGamma1 1 n) _
    (by rw [doubleCoset_out_diagCosetGamma1_eq_doubleCoset_natDiagGL,
      doubleCoset_natDiagGL_Gamma1_one_eq_iUnion]) (op_toGL_smul_Gamma1_one_injective n) f

end HeckeRing.GL2

namespace TauCeti

open HeckeRing.GL2

variable (k : ℤ)

/-- **The single-coset operator of level `Γ₁(1)`, carried to `S_k(SL(2, ℤ))`**: under
`cuspFormGamma1OneEquiv`, `heckeTCuspNat k n` is the slash sum over the primitive representatives
of determinant `n`. -/
theorem coe_conj_heckeTCuspNat_one (n : ℕ) [NeZero n] (f : CuspForm 𝒮ℒ k) :
    ⇑((cuspFormGamma1OneEquiv k).conj (heckeTCuspNat (N := 1) k n) f) =
      ∑ A ∈ primitiveReps (n : ℤ), ⇑f ∣[k] toGL (Int.natCast_ne_zero.2 (NeZero.ne n)) A := by
  have h := heckeSlashSum_diagCosetGamma1_one n k ((cuspFormGamma1OneEquiv k).symm f)
  rw [CuspForm.coe_cuspFormGamma1OneEquiv_symm_apply] at h
  simp [LinearEquiv.conj_apply, h]

/-- **The level-one slash sum at squarefree `n`** is the slash sum over `primitiveReps n`: an
integral matrix of squarefree determinant is primitive
(`FixedDetMatrices.isPrimitive_of_squarefree`). -/
theorem heckeSlashLevelOne_of_squarefree (n : ℕ) [NeZero n] (hn : Squarefree n) (f : ℍ → ℂ) :
    heckeSlashLevelOne k n f =
      ∑ A ∈ primitiveReps (n : ℤ), f ∣[k] toGL (Int.natCast_ne_zero.2 (NeZero.ne n)) A := by
  have hreps : primitiveReps (n : ℤ) = (reps (n : ℤ)).toFinset := Finset.ext fun A ↦ by
    simpa [mem_primitiveReps] using fun _ ↦
      isPrimitive_of_squarefree (Int.squarefree_natCast.mpr hn) A
  rw [heckeSlashLevelOne_def, hreps,
    Finset.sum_set_coe (f := fun A ↦ f ∣[k] toGL (Int.natCast_ne_zero.2 (NeZero.ne n)) A)]

/-- **`Tₙ = T(1, n)` on `S_k(SL(2, ℤ))` for squarefree `n`**, where `T(1, n)` is the single-coset
operator `heckeTCuspNat k n` of level `Γ₁(1)`, carried to `S_k(SL(2, ℤ))` by
`cuspFormGamma1OneEquiv`. -/
theorem heckeTCuspLevelOne_of_squarefree (n : ℕ) [NeZero n] (hn : Squarefree n) :
    heckeTCuspLevelOne k n = (cuspFormGamma1OneEquiv k).conj (heckeTCuspNat (N := 1) k n) := by
  ext f : 1
  refine DFunLike.coe_injective ?_
  rw [coe_heckeTCuspLevelOne, coe_conj_heckeTCuspNat_one, heckeSlashLevelOne_of_squarefree k n hn]

variable (p : ℕ)

/-- The scalar matrix `p`, of determinant `p²`. -/
private def scalarRep : FixedDetMatrix (Fin 2) ℤ ((p ^ 2 : ℕ) : ℤ) :=
  FixedDetMatrix.diagonal p p (by push_cast; ring)

/-- The scalar matrix `p` lies in `reps (p²)`. -/
private theorem scalarRep_mem_reps (hp : 0 < p) : scalarRep p ∈ reps ((p ^ 2 : ℕ) : ℤ) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [scalarRep, hp]

/-- The scalar matrix `p` is not primitive: `p` divides each of its entries. -/
private theorem not_isPrimitive_scalarRep (hp : p ≠ 1) : ¬TauCeti.IsPrimitive (scalarRep p).val :=
  fun h ↦ hp <| h.eq_one_of_natCast_dvd_entries fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [scalarRep]

/-- The scalar matrix `p` is `diag(p, p)` in `GL(2, ℚ)`. -/
private theorem toGL_scalarRep [NeZero p] :
    toGL (Int.natCast_ne_zero.2 (NeZero.ne (p ^ 2))) (scalarRep p) = natDiagGL 2 ![p, p] := by
  ext i j
  rw [coe_toGL, natDiagGL_coe 2 ![p, p] fun i ↦ by fin_cases i <;> simp [NeZero.pos p]]
  fin_cases i <;> fin_cases j <;> simp [scalarRep]

variable [Fact p.Prime]

/-- **The scalar matrix `p` is the only imprimitive matrix of `reps (p²)`.** For
`(a b; 0 d) ∈ reps (p²)` the diagonal is `(1, p²)`, `(p, p)` or `(p², 1)`; only `(p, p)` leaves
room for a common factor, and then `p ∣ b` with `0 ≤ b < p` forces `b = 0`. -/
private theorem eq_scalarRep_of_not_isPrimitive {A : FixedDetMatrix (Fin 2) ℤ ((p ^ 2 : ℕ) : ℤ)}
    (hA : A ∈ reps ((p ^ 2 : ℕ) : ℤ)) (hprim : ¬TauCeti.IsPrimitive A.val) : A = scalarRep p := by
  have hp : p.Prime := Fact.out
  rw [isPrimitive_iff_coprime_entries ⟨A, hA⟩] at hprim
  obtain ⟨h10, h00, h01, h11⟩ := hA
  have had : A.val 0 0 * A.val 1 1 = p ^ 2 := by
    exact_mod_cast apply_zero_zero_mul_apply_one_one h10
  have hd : 0 < A.val 1 1 :=
    pos_of_mul_pos_right (by rw [had]; exact pow_pos (by exact_mod_cast hp.pos) 2) h00.le
  rw [abs_of_nonneg h01, abs_of_pos hd] at h11
  lift A.val 0 0 to ℕ using h00.le with a ha
  lift A.val 1 1 to ℕ using hd.le with d hd'
  lift A.val 0 1 to ℕ using h01 with b hb
  simp only [Int.natAbs_natCast] at hprim
  have had' : a * d = p ^ 2 := by exact_mod_cast had
  obtain ⟨i, hi, rfl⟩ := (Nat.dvd_prime_pow hp).mp (Dvd.intro _ had')
  interval_cases i
  · simp at hprim
  · have hdp : d = p := Nat.eq_of_mul_eq_mul_left hp.pos (by rw [← sq, ← had', pow_one])
    subst d
    rw [pow_one, Nat.gcd_self, Nat.Prime.coprime_iff_not_dvd hp, not_not] at hprim
    have hb0 : b = 0 := Nat.eq_zero_of_dvd_of_lt hprim (by exact_mod_cast h11)
    subst b
    ext i j
    fin_cases i <;> fin_cases j <;> simp [scalarRep, ← ha, ← hd', ← hb, h10]
  · have hd1 : d = 1 := Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos 2) (had'.trans (mul_one _).symm)
    subst d
    simp at hprim

/-- **The level-one slash sum at `p²`**: the representatives of determinant `p²` are the primitive
ones and the scalar matrix `p`, which slashes by `p^(k-2)`. -/
theorem heckeSlashLevelOne_prime_sq (f : ℍ → ℂ) :
    heckeSlashLevelOne k (p ^ 2) f =
      ∑ A ∈ primitiveReps ((p ^ 2 : ℕ) : ℤ),
          f ∣[k] toGL (Int.natCast_ne_zero.2 (NeZero.ne (p ^ 2))) A +
        (p : ℂ) ^ (k - 2) • f := by
  classical
  have hp : p.Prime := Fact.out
  have hfilter : {A ∈ (reps ((p ^ 2 : ℕ) : ℤ)).toFinset | ¬TauCeti.IsPrimitive A.val} =
      {scalarRep p} := by
    refine Finset.eq_singleton_iff_unique_mem.mpr ⟨?_, fun A hA ↦ ?_⟩
    · rw [Finset.mem_filter, Set.mem_toFinset]
      exact ⟨scalarRep_mem_reps p hp.pos, not_isPrimitive_scalarRep p hp.ne_one⟩
    · rw [Finset.mem_filter, Set.mem_toFinset] at hA
      exact eq_scalarRep_of_not_isPrimitive p hA.left hA.right
  rw [heckeSlashLevelOne_def,
    Finset.sum_set_coe (f := fun A ↦ f ∣[k] toGL (Int.natCast_ne_zero.2 (NeZero.ne (p ^ 2))) A),
    ← Finset.sum_filter_add_sum_filter_not _ fun A ↦ TauCeti.IsPrimitive A.val, hfilter,
    Finset.sum_singleton, toGL_scalarRep, ModularForm.rat_slash_natDiagGL_const]
  congr 1
  exact Finset.sum_congr (Finset.ext fun A ↦ by simp [mem_primitiveReps]) fun _ _ ↦ rfl

/-- **`T_{p²} = T(1, p²) + p^(k-2)` on `S_k(SL(2, ℤ))`**, where `T(1, p²)` is the single-coset
operator `heckeTCuspNat k (p²)` of level `Γ₁(1)`, carried to `S_k(SL(2, ℤ))` by
`cuspFormGamma1OneEquiv`. The scalar matrix `p` is the only representative of determinant `p²`
outside the double coset of `diag(1, p²)`. -/
theorem heckeTCuspLevelOne_prime_sq :
    heckeTCuspLevelOne k (p ^ 2) =
      (cuspFormGamma1OneEquiv k).conj (heckeTCuspNat (N := 1) k (p ^ 2)) +
        (p : ℂ) ^ (k - 2) • 1 := by
  ext f : 1
  refine DFunLike.coe_injective ?_
  rw [coe_heckeTCuspLevelOne, heckeSlashLevelOne_prime_sq, LinearMap.add_apply, FunLike.coe_add,
    coe_conj_heckeTCuspNat_one, LinearMap.smul_apply, one_apply_eq_self, FunLike.coe_smul]

/-- **The trace of the single-coset operator `T(1, p²)` at level one** is
`tr T_{p²} - p^(k-2) dim S_k(SL(2, ℤ))`. -/
theorem trace_heckeTCuspNat_one_prime_sq :
    LinearMap.trace ℂ _ (heckeTCuspNat (N := 1) k (p ^ 2)) =
      LinearMap.trace ℂ _ (heckeTCuspLevelOne k (p ^ 2)) -
        (p : ℂ) ^ (k - 2) * Module.finrank ℂ (CuspForm 𝒮ℒ k) := by
  rw [heckeTCuspLevelOne_prime_sq, map_add, LinearMap.trace_conj', map_smul, LinearMap.trace_one,
    smul_eq_mul, add_sub_cancel_right]

/-- **The scalar-coset correction at `n = 4`, `k = 12` is `2¹⁰ = 1024`**: on `S₁₂(SL(2, ℤ))` the
composite `T₄` is the single-coset operator `T(1, 4)` plus `1024`. -/
example : heckeTCuspLevelOne 12 4 =
    (cuspFormGamma1OneEquiv 12).conj (heckeTCuspNat (N := 1) 12 4) + (1024 : ℂ) • 1 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h := heckeTCuspLevelOne_prime_sq 12 2
  norm_num at h
  exact h

end TauCeti

end
