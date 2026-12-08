/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Height.ProjectiveTuple
public import TauCeti.NumberTheory.Height.Twisted.Determinant

import TauCeti.Analysis.InnerProductSpace.Gram.Hadamard
import TauCeti.LinearAlgebra.Matrix.AbsoluteValue
import TauCeti.LinearAlgebra.Matrix.Determinant.Basic

/-!
# The determinant-tuple height of a finite set of forms

The height of a finite set of linear forms is the absolute projective height of the tuple of
maximal minors of their coefficient rows. The tuple is indexed by ordered choices of distinct
rows, so its definition makes no choice of ordering on the set. At each place, a change of row
order only multiplies the corresponding minor by a sign.

For an adelic system with rows in the finite set, the product of its chosen local determinants
is bounded by the determinant-tuple height. The latter uses the largest absolute value among
all minors at each place. The product of the affine heights of all rows, multiplied by the
archimedean Hadamard constant, gives an upper bound.

## References

* J.-H. Evertse and R. G. Ferretti, *A further improvement of the quantitative Subspace
  Theorem*, Ann. of Math. 177 (2013), §2.2, (2.12) and Lemma 5.1.
-/

public noncomputable section

open Finset Function Matrix NumberField TauCeti.GlobalNumberFields

namespace TauCeti

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι]

section CharZero

variable [CharZero K]

/-- The height of a finite set of forms is the absolute projective height of the tuple of
determinants obtained by selecting distinct rows from the set. It is one when all such
determinants vanish or there are too few rows. -/
def formSystemHeight (F : Finset (ι → K)) : ℝ :=
  absoluteProjectiveTupleHeight (fun e : ι ↪ F ↦ (Matrix.of fun i ↦ (e i : ι → K)).det)

theorem formSystemHeight_def (F : Finset (ι → K)) :
    formSystemHeight F =
      absoluteProjectiveTupleHeight (fun e : ι ↪ F ↦ (Matrix.of fun i ↦ (e i : ι → K)).det) :=
  (rfl)

/-- The determinant-tuple height of a finite set of forms is at least one. -/
theorem one_le_formSystemHeight (F : Finset (ι → K)) : 1 ≤ formSystemHeight F :=
  one_le_absoluteProjectiveTupleHeight _

/-- Relabeling the variables preserves the determinant-tuple height. -/
@[simp]
theorem formSystemHeight_reindex {κ : Type*} [Fintype κ] [DecidableEq κ] (e : ι ≃ κ)
    (F : Finset (ι → K)) :
    formSystemHeight (F.map (Equiv.piCongrLeft' (fun _ : ι ↦ K) e).toEmbedding) =
      formSystemHeight F := by
  let r := Equiv.piCongrLeft' (fun _ : ι ↦ K) e
  let E := Equiv.embeddingCongr e (F.equivMap r.toEmbedding)
  rw [formSystemHeight_def, formSystemHeight_def, ← absoluteProjectiveTupleHeight_comp_equiv E]
  congr 1
  funext a
  exact det_submatrix_equiv_self e.symm (Matrix.of fun i ↦ (a i : ι → K))

/-- Mapping the coefficients along an embedding of characteristic-zero fields preserves the
determinant-tuple height. -/
@[simp]
theorem formSystemHeight_map {E : Type*} [Field E] [CharZero E] (f : K →+* E)
    (F : Finset (ι → K)) :
    formSystemHeight (F.map (Embedding.piCongrRight fun _ ↦ ⟨f, f.injective⟩)) =
      formSystemHeight F := by
  let e := Equiv.embeddingCongr (Equiv.refl ι)
    (F.equivMap (Embedding.piCongrRight fun _ ↦ ⟨f, f.injective⟩))
  rw [formSystemHeight_def, formSystemHeight_def, ← absoluteProjectiveTupleHeight_comp_equiv e,
    ← absoluteProjectiveTupleHeight_comp f]
  congr 1
  funext a
  exact (f.map_det (Matrix.of fun i ↦ (a i : ι → K))).symm

end CharZero

section NumberField

variable [NumberField K]

/-- The absolute height is the product of the largest degree-normalized absolute value
of a minor at each place. When there is a nonzero minor this product has finite support. -/
theorem formSystemHeight_eq_finprod (F : Finset (ι → K)) :
    formSystemHeight F =
      ∏ᶠ v : Place K, ⨆ e : ι ↪ F, normAbs v (Matrix.of fun i ↦ (e i : ι → K)).det := by
  rw [formSystemHeight_def, absoluteProjectiveTupleHeight_eq]
  exact mulHeight_rpow_inv_finrank_eq_finprod_iSup_normAbs _

/-- The local determinant of any matrix whose rows belong to the set is bounded by the
local sup norm of the determinant tuple. Repeated rows contribute a zero determinant. -/
theorem normAbs_det_le_iSup_of_rows_mem {F : Finset (ι → K)} (v : Place K)
    (A : Matrix ι ι K) (hA : ∀ i, A i ∈ F) :
    normAbs v A.det ≤ ⨆ e : ι ↪ F, normAbs v (Matrix.of fun i ↦ (e i : ι → K)).det := by
  by_cases hi : Injective A
  · let e : ι ↪ F := ⟨fun i ↦ ⟨A i, hA i⟩, fun _ _ hij ↦ hi (congrArg Subtype.val hij)⟩
    exact Finite.le_ciSup_of_le e le_rfl
  · have hdet : A.det = 0 := det_of_comp_eq_zero_of_not_injective id hi
    rw [hdet, map_zero]
    exact Real.iSup_nonneg fun _ ↦ normAbs_nonneg _ _

/-- The determinant product of a local form system is bounded by the determinant-tuple height
of any finite set containing all of its rows. -/
theorem deltaL_le_formSystemHeight {F : Finset (ι → K)} {L : Place K → Matrix ι ι K}
    (hL : ∀ v i, L v i ∈ F) :
    deltaL L ≤ formSystemHeight F := by
  have h (v : Place K) := normAbs_det_le_iSup_of_rows_mem v (L v) (hL v)
  rw [deltaL_def]
  by_cases hs : HasFiniteMulSupport fun v ↦ normAbs v (L v).det
  · by_cases hF : ∃ e : ι ↪ F, (Matrix.of fun i ↦ (e i : ι → K)).det ≠ 0
    · rw [formSystemHeight_eq_finprod]
      exact finprod_le_finprod₀ hs (fun _ ↦ normAbs_nonneg _ _)
        (hasFiniteMulSupport_iSup_normAbs (Function.ne_iff.mpr hF)) h
    · push Not at hF
      have hz (v : Place K) : normAbs v (L v).det = 0 := by
        refine le_antisymm ((h v).trans (Real.iSup_nonpos fun e ↦ ?_)) (normAbs_nonneg _ _)
        rw [hF e, map_zero]
      simp_rw [hz]
      exact finprod_zero_le_one.trans (one_le_formSystemHeight _)
  · rw [finprod_of_not_hasFiniteMulSupport hs]
    exact one_le_formSystemHeight _

omit [NumberField K] in
/-- The archimedean contribution to the determinant bound is one factor of
`√#ι` for each row of the coefficient matrix. -/
private theorem infinitePlace_apply_det_le (v : InfinitePlace K) (A : Matrix ι ι K) :
    v A.det ≤ Real.sqrt (Fintype.card ι) ^ Fintype.card ι *
      ∏ i, ⨆ o : Option ι, v (o.elim 1 (A i)) := by
  rw [← v.norm_embedding_eq, v.embedding.map_det, RingHom.mapMatrix_apply]
  refine (norm_det_le_prod_norm_toLp _).trans ?_
  have hprod : (∏ _i : ι, Real.sqrt (Fintype.card ι)) =
      Real.sqrt (Fintype.card ι) ^ Fintype.card ι := by simp
  rw [← hprod, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦ ?_
  simp only [PiLp.norm_eq_of_L2, Matrix.map_apply, InfinitePlace.norm_embedding_eq]
  rw [← Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _)
    (Real.iSup_nonneg fun o : Option ι ↦ apply_nonneg v (o.elim 1 (A i))))]
  apply Real.sqrt_le_sqrt
  calc
    _ ≤ ∑ _j : ι, (⨆ o : Option ι, v (o.elim 1 (A i))) ^ 2 :=
      Finset.sum_le_sum fun j _ ↦
        pow_le_pow_left₀ (apply_nonneg v _) (Finite.le_ciSup_of_le (some j) le_rfl) 2
    _ = _ := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
      simp [nsmul_eq_mul]

/-- At a finite place the ultrametric determinant bound has constant one. At an infinite
place the archimedean bound is raised to the multiplicity of that place. -/
private theorem normalizedAbsValue_det_le_prod (v : Place K) (A : Matrix ι ι K) :
    normalizedAbsValue v A.det ≤
      (v.elim (fun _ ↦ (1 : ℝ)) fun w ↦
        (Real.sqrt (Fintype.card ι) ^ Fintype.card ι) ^ w.mult) *
      ∏ i, ⨆ o : Option ι, normalizedAbsValue v (o.elim 1 (A i)) := by
  cases v with
  | inl v =>
    simp only [normalizedAbsValue_inl, Sum.elim_inl, one_mul]
    exact A.abv_det_le_prod_of_le (HeightOneSpectrum.isNonarchimedean_adicAbv K v)
      fun i j ↦ Finite.le_ciSup_of_le (some j) le_rfl
  | inr w =>
    simp only [Sum.elim_inr, normalizedAbsValue_inr]
    simp_rw [← Real.iSup_pow_of_ne_zero (fun _ ↦ apply_nonneg w _) InfinitePlace.mult_ne_zero]
    rw [Finset.prod_pow, ← mul_pow]
    exact pow_le_pow_left₀ (apply_nonneg w _) (infinitePlace_apply_det_le w A) _

/-- Before degree normalization, the product of the local determinant bounds contributes
the field-degree power of the archimedean constant. -/
private theorem formSystem_mulHeight_le_prod_affineHeight (F : Finset (ι → K)) :
    Height.mulHeight (fun e : ι ↪ F ↦ (Matrix.of fun i ↦ (e i : ι → K)).det) ≤
      (Real.sqrt (Fintype.card ι) ^ Fintype.card ι) ^ Module.finrank ℚ K *
        ∏ f : F, Height.mulHeightAff (f : ι → K) := by
  classical
  by_cases hd : (fun e : ι ↪ F ↦ (Matrix.of fun i ↦ (e i : ι → K)).det) = 0
  · rw [hd, Height.mulHeight_zero]
    have hC : 1 ≤ Real.sqrt (Fintype.card ι) ^ Fintype.card ι := by
      obtain h | h := eq_or_ne (Fintype.card ι) 0
      · simp [h]
      exact one_le_pow₀ (Real.one_le_sqrt.mpr (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h))
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hC)
      (Finset.one_le_prod₀ fun _ _ ↦ Height.one_le_mulHeightAff _)
  let d : (ι ↪ F) → K := fun e ↦ (Matrix.of fun i ↦ (e i : ι → K)).det
  let g (v : Place K) (f : F) := ⨆ o : Option ι, normalizedAbsValue v (o.elim 1 (f : ι → K))
  let b (v : Place K) := v.elim (fun _ ↦ (1 : ℝ))
    (fun w ↦ (Real.sqrt (Fintype.card ι) ^ Fintype.card ι) ^ w.mult)
  have hfactor : ∏ᶠ v, b v =
      (Real.sqrt (Fintype.card ι) ^ Fintype.card ι) ^ Module.finrank ℚ K := by
    rw [finprod_sum_type _ (by exact hasFiniteMulSupport_one) (Set.toFinite _)]
    simp only [b, Sum.elim_inl, Sum.elim_inr, finprod_one, one_mul, finprod_eq_prod_of_fintype,
      Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq]
  have h₁ (v : Place K) (f : F) : 1 ≤ g v f :=
    Height.one_le_iSup_option_elim (normalizedAbsValue v) _
  have hrow (f : F) : (fun o : Option ι ↦ o.elim 1 (f : ι → K)) ≠ 0 :=
    fun h ↦ one_ne_zero (congrFun h none)
  have hg (f : F) : HasFiniteMulSupport (fun v ↦ g v f) :=
    hasFiniteMulSupport_iSup_normalizedAbsValue (hrow f)
  have hb : HasFiniteMulSupport b :=
    (Set.finite_range (Sum.inr : InfinitePlace K → Place K)).subset (by
      rintro (v | v) hv
      · exact (hv rfl).elim
      · exact Set.mem_range_self v)
  have hbound (v : Place K) : (⨆ e, normalizedAbsValue v (d e)) ≤ b v * ∏ f, g v f := by
    have hb₀ : 0 ≤ b v := by
      cases v with
      | inl _ => exact zero_le_one
      | inr _ => exact pow_nonneg (by positivity) _
    refine Real.iSup_le (fun e ↦ (normalizedAbsValue_det_le_prod v _).trans ?_)
      (mul_nonneg hb₀ (Finset.prod_nonneg fun f _ ↦ zero_le_one.trans (h₁ v f)))
    exact mul_le_mul_of_nonneg_left (Finset.prod_le_prod_of_injOn₀ e e.injective.injOn
      (Finset.subset_univ _) (fun _ _ ↦ le_rfl)
      (fun i _ ↦ zero_le_one.trans (h₁ v (e i))) (fun f _ _ ↦ h₁ v f)) hb₀
  rw [mulHeight_eq_finprod_iSup_normalizedAbsValue hd, ← hfactor]
  simp_rw [Height.mulHeightAff_def, mulHeight_eq_finprod_iSup_normalizedAbsValue (hrow _)]
  have hprod := HasFiniteMulSupport.prod hg univ
  rw [prod_finprod_comm univ _ (fun f _ ↦ hg f), ← finprod_mul_distrib hb hprod]
  exact finprod_le_finprod₀ (hasFiniteMulSupport_iSup_normalizedAbsValue hd)
    (fun v ↦ Real.iSup_nonneg fun e ↦ normalizedAbsValue_nonneg v (d e))
    (hb.mul hprod) hbound

/-- The height of the maximal minors of a finite set of forms is bounded by the product of
the absolute affine row heights times `(√#ι)^#ι`. The appended coordinate one in each row
height allows the minors to use different subsets of the rows. -/
theorem formSystemHeight_le_prod_affineHeight (F : Finset (ι → K)) :
    formSystemHeight F ≤ Real.sqrt (Fintype.card ι) ^ Fintype.card ι *
      ∏ f : F, Height.mulHeightAff (f : ι → K) ^ (Module.finrank ℚ K : ℝ)⁻¹ := by
  have hD : Module.finrank ℚ K ≠ 0 := Module.finrank_pos.ne'
  rw [formSystemHeight_def, absoluteProjectiveTupleHeight_eq]
  have h := Real.rpow_le_rpow (Height.mulHeight_pos _).le
    (formSystem_mulHeight_le_prod_affineHeight F)
    (by positivity : 0 ≤ (Module.finrank ℚ K : ℝ)⁻¹)
  rw [Real.mul_rpow (by positivity) (Finset.prod_nonneg fun _ _ ↦ (Height.mulHeightAff_pos _).le),
    Real.pow_rpow_inv_natCast (by positivity) hD,
    ← Real.finsetProd_rpow _ _ (fun _ _ ↦ (Height.mulHeightAff_pos _).le)] at h
  exact h

end NumberField

end TauCeti
