/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.ConditionNumber
public import TauCeti.Analysis.Matrix.SingularValues
public import TauCeti.Geometry.Group.Anosov
public import TauCeti.Geometry.Group.WordMetric.Quasiconvex.Basic

/-!
# Finite-index converse for `k`-Anosov representations

## Main results

* `TauCeti.Group.Generators.singularValueGap_mul_ge_sub_log_conditionNumber`: a product-gap
  estimate `gap_k (a * b) ≥ gap_k b - log κ(a)`.
-/

public section

noncomputable section

open Matrix Matrix.GeneralLinearGroup
open scoped Matrix.Norms.L2Operator

namespace Group.Generators

variable {𝕜 n Γ ι κ : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n] [Group Γ]

/-- Left multiplication by a matrix `A` scales singular values by at most the operator norm
`‖A‖`. -/
private theorem singularValues_mul_le (A B : Matrix n n 𝕜) (i : ℕ) :
    (toEuclideanLin (A * B)).singularValues i ≤
      ‖A‖ * (toEuclideanLin B).singularValues i := by
  have hcomp : toEuclideanLin (A * B) =
      (toEuclideanLin A).comp (toEuclideanLin B) := by
    simp only [Matrix.toEuclideanLin, toLpLin_mul_same]
  rw [hcomp]
  refine LinearMap.singularValues_comp_le (toEuclideanLin A) (toEuclideanLin B) ?_ i
  intro y
  calc ‖(toEuclideanLin A) y‖
      ≤ ‖(toEuclideanLin A).toContinuousLinearMap‖ * ‖y‖ :=
        (toEuclideanLin A).toContinuousLinearMap.le_opNorm y
    _ = ‖A‖ * ‖y‖ := by rw [Matrix.norm_toContinuousLinearMap_toEuclideanLin]

/-- The inverse of an invertible matrix `A` has operator norm the reciprocal of the least singular
value of `A`. -/
private theorem norm_inv_eq_inv_min_singularValue (A : Matrix n n 𝕜) :
    ‖A⁻¹‖ = ((toEuclideanLin A).singularValues (Fintype.card n - 1))⁻¹ := by
  rw [Matrix.l2_opNorm_inv_eq_inv_minimalStretch, LinearMap.minimalStretch_def,
    finrank_euclideanSpace]

/-- Left multiplication by an invertible matrix `A` scales singular values by at least the least
singular value of `A`. -/
private theorem min_singularValues_mul_le (A B : Matrix n n 𝕜) (hA : IsUnit A.det) (i : ℕ) :
    (toEuclideanLin A).singularValues (Fintype.card n - 1) *
        (toEuclideanLin B).singularValues i ≤
      (toEuclideanLin (A * B)).singularValues i := by
  have hAB : A⁻¹ * (A * B) = B := by
    rw [← Matrix.mul_assoc, nonsing_inv_mul A hA, Matrix.one_mul]
  let m := (toEuclideanLin A).singularValues (Fintype.card n - 1)
  by_cases hcard : Fintype.card n = 0
  · have hm0 : (toEuclideanLin A).singularValues (Fintype.card n - 1) = 0 := by
      rw [hcard]
      exact LinearMap.singularValues_of_finrank_le (i := 0) _ (by simp [hcard])
    rw [hm0, zero_mul]
    exact (toEuclideanLin (A * B)).singularValues_nonneg i
  have hmpos : 0 < m := by
    have hi : Fintype.card n - 1 < Fintype.card n :=
      Nat.sub_lt (Nat.pos_of_ne_zero hcard) Nat.one_pos
    exact singularValues_toEuclideanLin_pos (IsUnit.ne_zero hA) hi
  have hC : ∀ y : EuclideanSpace 𝕜 n,
      ‖(toEuclideanLin A⁻¹) y‖ ≤ m⁻¹ * ‖y‖ := by
    intro y
    calc ‖(toEuclideanLin A⁻¹) y‖
        ≤ ‖(toEuclideanLin A⁻¹).toContinuousLinearMap‖ * ‖y‖ :=
          (toEuclideanLin A⁻¹).toContinuousLinearMap.le_opNorm y
      _ = ‖A⁻¹‖ * ‖y‖ := by rw [Matrix.norm_toContinuousLinearMap_toEuclideanLin]
      _ = m⁻¹ * ‖y‖ := by rw [norm_inv_eq_inv_min_singularValue A]
  have h := LinearMap.singularValues_comp_le (toEuclideanLin A⁻¹)
    (toEuclideanLin (A * B)) hC i
  have hcomp : (toEuclideanLin A⁻¹).comp (toEuclideanLin (A * B)) = toEuclideanLin B := by
    have := congrArg (Matrix.toEuclideanLin (m := n) (n := n) (𝕜 := 𝕜)) hAB
    simpa only [Matrix.toEuclideanLin, toLpLin_mul_same] using this
  rw [hcomp] at h
  calc m * (toEuclideanLin B).singularValues i
      ≤ m * (m⁻¹ * (toEuclideanLin (A * B)).singularValues i) :=
        mul_le_mul_of_nonneg_left h hmpos.le
    _ = (toEuclideanLin (A * B)).singularValues i := by
        rw [← mul_assoc, mul_inv_cancel₀ hmpos.ne', one_mul]

private theorem log_gap_mul_ge (A B : Matrix n n 𝕜) (hA : IsUnit A.det)
    (hB : IsUnit B.det) {k : ℕ} (hk0 : 0 < k) (hkn : k < Fintype.card n) :
    Real.log ((toEuclideanLin (A * B)).singularValues (k - 1)) -
        Real.log ((toEuclideanLin (A * B)).singularValues k) ≥
      Real.log ((toEuclideanLin B).singularValues (k - 1)) -
          Real.log ((toEuclideanLin B).singularValues k) -
        (Real.log ((toEuclideanLin A).singularValues 0) -
          Real.log ((toEuclideanLin A).singularValues (Fintype.card n - 1))) := by
  have hABdet : IsUnit (A * B).det := by
    rw [Matrix.det_mul]
    exact hA.mul hB
  have hA0 : 0 < (toEuclideanLin A).singularValues (Fintype.card n - 1) :=
    singularValues_toEuclideanLin_pos (IsUnit.ne_zero hA) (by omega)
  have hB0 : 0 < (toEuclideanLin B).singularValues k :=
    singularValues_toEuclideanLin_pos (IsUnit.ne_zero hB) hkn
  have hB1 : 0 < (toEuclideanLin B).singularValues (k - 1) :=
    singularValues_toEuclideanLin_pos (IsUnit.ne_zero hB) ((Nat.sub_le k 1).trans_lt hkn)
  have hAB0 : 0 < (toEuclideanLin (A * B)).singularValues k :=
    singularValues_toEuclideanLin_pos (IsUnit.ne_zero hABdet) hkn
  have hAB1 : 0 < (toEuclideanLin (A * B)).singularValues (k - 1) :=
    singularValues_toEuclideanLin_pos (IsUnit.ne_zero hABdet) ((Nat.sub_le k 1).trans_lt hkn)
  have hle : (toEuclideanLin (A * B)).singularValues (k - 1) ≥
      (toEuclideanLin A).singularValues (Fintype.card n - 1) *
        (toEuclideanLin B).singularValues (k - 1) :=
    min_singularValues_mul_le A B hA (k - 1)
  have hle' : (toEuclideanLin (A * B)).singularValues k ≤
      (toEuclideanLin A).singularValues 0 * (toEuclideanLin B).singularValues k := by
    have h := singularValues_mul_le A B k
    rwa [Matrix.l2_opNorm_eq_singularValues_zero A] at h
  have h1 : Real.log ((toEuclideanLin A).singularValues (Fintype.card n - 1)) ≤
      Real.log ((toEuclideanLin (A * B)).singularValues (k - 1)) -
        Real.log ((toEuclideanLin B).singularValues (k - 1)) := by
    rw [← Real.log_div hAB1.ne' hB1.ne']
    apply Real.log_le_log hA0
    exact (le_div_iff₀ hB1).2 hle
  have h2 : Real.log ((toEuclideanLin (A * B)).singularValues k) -
      Real.log ((toEuclideanLin B).singularValues k) ≤
      Real.log ((toEuclideanLin A).singularValues 0) := by
    rw [← Real.log_div hAB0.ne' hB0.ne']
    apply Real.log_le_log (div_pos hAB0 hB0)
    exact (div_le_iff₀ hB0).2 hle'
  linarith

/-- A product-gap estimate: multiplying on the right by `b` can decrease the `k`-th gap only by
the logarithm of the condition number of the left factor. -/
theorem singularValueGap_mul_ge_sub_log_conditionNumber
    (a b : GL n 𝕜) {k : ℕ} (hk0 : 0 < k) (hkn : k < Fintype.card n) :
    singularValueGap k (a * b) ≥
      singularValueGap k b - Real.log (TauCeti.conditionNumber (a : Matrix n n 𝕜)) := by
  let A : Matrix n n 𝕜 := (a : Matrix n n 𝕜)
  let B : Matrix n n 𝕜 := (b : Matrix n n 𝕜)
  have hA : IsUnit A.det := (isUnit_iff_isUnit_det A).mp (by simp [A])
  have hB : IsUnit B.det := (isUnit_iff_isUnit_det B).mp (by simp [B])
  have hA0 : 0 < (toEuclideanLin A).singularValues (Fintype.card n - 1) :=
    singularValues_toEuclideanLin_pos (IsUnit.ne_zero hA) (by omega)
  have hA0' : 0 < (toEuclideanLin A).singularValues 0 :=
    singularValues_toEuclideanLin_pos (by simpa [A] using a.det_ne_zero) (by omega)
  rw [singularValueGap_eq_log_sub_log hkn, singularValueGap_eq_log_sub_log hkn]
  rw [show ((a * b : GL n 𝕜) : Matrix n n 𝕜) = A * B by simp [A, B],
    show ((b : GL n 𝕜) : Matrix n n 𝕜) = B by rfl]
  have hcond : TauCeti.conditionNumber A =
      (toEuclideanLin A).singularValues 0 /
        (toEuclideanLin A).singularValues (Fintype.card n - 1) :=
    Matrix.conditionNumber_eq_singularValues_div A
  rw [show ((a : GL n 𝕜) : Matrix n n 𝕜) = A by rfl, hcond,
    Real.log_div hA0'.ne' hA0.ne']
  simpa [A, B] using log_gap_mul_ge A B hA hB hk0 hkn

/-- Every representation of a finite group is `k`-Anosov. -/
private theorem isKAnosov_of_finite [Finite Γ] (S : Group.Generators Γ ι)
    (ρ : Γ →* GL n 𝕜) (k : ℕ) : S.IsKAnosov k ρ := by
  have hfin : (Set.range fun γ : Γ ↦ S.wordLength γ).Finite := by
    simpa only [Set.image_univ] using
      (Set.finite_univ (α := Γ)).image (fun γ : Γ ↦ S.wordLength γ)
  obtain ⟨M, hM⟩ := hfin.bddAbove
  refine isKAnosov_iff.2 ⟨1, one_pos, (M : ℝ), Nat.cast_nonneg M, fun γ ↦ ?_⟩
  have hle : (S.wordLength γ : ℝ) ≤ (M : ℝ) := by
    exact_mod_cast hM (show S.wordLength γ ∈ Set.range (fun γ : Γ ↦ S.wordLength γ) from
      ⟨γ, rfl⟩)
  have hgap : 0 ≤ singularValueGap k (ρ γ) := singularValueGap_nonneg k (ρ γ)
  linarith

/-- **Restriction to a finite-index subgroup** (reproved locally so that this file does not import
the unmerged `FiniteIndex` module). -/
private theorem comp_subtype_of_finiteIndex_forward [Finite ι] [Finite κ]
    (S : Group.Generators Γ ι) (H : Subgroup Γ) [H.FiniteIndex]
    (T : Group.Generators H κ) (ρ : Γ →* GL n 𝕜) (k : ℕ)
    (h : S.IsKAnosov k ρ) : T.IsKAnosov k (ρ.comp H.subtype) := by
  let K : ℝ := ↑(⨆ q : Γ ⧸ H, S.wordLength q.out)
  have hH : S.IsQuasiconvex H K := S.isQuasiconvex_of_finiteIndex
  let N : ℕ := ⌈2 * K + 1⌉₊
  have hset : ({h : H | S.wordLength (h : Γ) ≤ N} : Set H).Finite := by
    have hpre : (H.subtype ⁻¹' {g : Γ | S.wordLength g ≤ N}).Finite :=
      (S.finite_setOf_wordLength_le N).preimage (fun a _ b _ hab ↦ Subtype.ext hab)
    simpa only [Set.preimage, Set.mem_ofPred_eq, Subgroup.coe_subtype] using hpre
  let s : Finset H := hset.toFinset
  let M : ℕ := s.sup fun x : H ↦ T.wordLength x
  have hmem_s : ∀ i : {h : H | (S.wordLength (h : Γ) : ℝ) ≤ 2 * K + 1}, (i : H) ∈ s := by
    intro i
    rw [hset.mem_toFinset]
    exact Nat.cast_le.mp (i.property.trans (Nat.le_ceil (2 * K + 1)))
  have hM_bound : ∀ i : {h : H | (S.wordLength (h : Γ) : ℝ) ≤ 2 * K + 1},
      T.wordLength (hH.generators.val i) ≤ M := by
    intro i
    rw [hH.generators_val]
    exact Finset.le_sup (f := fun x : H ↦ T.wordLength x) (hmem_s i)
  have hT_bound (h' : H) : T.wordLength h' ≤ (M + 1) * hH.generators.wordLength h' := by
    refine hH.generators.wordLength_map_le_mul T (MonoidHom.id H) (M := M + 1) (fun i ↦ ?_) h'
    exact (hM_bound i).trans (Nat.le_succ M)
  have hG_bound (h' : H) :
      (hH.generators.wordLength h' : ℝ) ≤ (S.wordLength (h' : Γ) : ℝ) := by
    exact_mod_cast hH.wordLength_le_wordLength_coe h'
  obtain ⟨c, hc, C, hC, hle⟩ := isKAnosov_iff.1 h
  refine isKAnosov_iff.2 ⟨c / (M + 1 : ℝ), div_pos hc (by positivity), C, hC, fun h' ↦ ?_⟩
  have hT : (T.wordLength h' : ℝ) ≤ (M + 1 : ℝ) * (S.wordLength (h' : Γ) : ℝ) := by
    have h1 : (T.wordLength h' : ℝ) ≤ (M + 1 : ℝ) * hH.generators.wordLength h' := by
      exact_mod_cast hT_bound h'
    nlinarith [h1, hG_bound h']
  have hdiv : (T.wordLength h' : ℝ) / (M + 1 : ℝ) ≤ (S.wordLength (h' : Γ) : ℝ) := by
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < (M + 1 : ℝ))]
    nlinarith
  have hlin : c / (M + 1 : ℝ) * (T.wordLength h' : ℝ) - C ≤
      c * (S.wordLength (h' : Γ) : ℝ) - C := by
    have hmul : c / (M + 1 : ℝ) * (T.wordLength h' : ℝ) =
        c * ((T.wordLength h' : ℝ) / (M + 1 : ℝ)) := by ring
    rw [hmul]
    nlinarith [hc]
  have hgap := hle (h' : Γ)
  have hcomp : ρ.comp H.subtype h' = ρ (h' : Γ) := rfl
  rw [hcomp]
  exact hlin.trans hgap

/-- A coset representative decomposition `γ = q.out * h` with `h ∈ H`. -/
private theorem exists_coset_rep (H : Subgroup Γ) [H.FiniteIndex] (γ : Γ) :
    ∃ (q : Γ ⧸ H) (h : H), (q.out : Γ) * (h : Γ) = γ := by
  let q : Γ ⧸ H := QuotientGroup.mk γ
  obtain ⟨h0, hq⟩ := QuotientGroup.mk_out_eq_mul H γ
  refine ⟨q, h0⁻¹, ?_⟩
  change Quotient.out (QuotientGroup.mk γ) * (h0⁻¹ : Γ) = γ
  rw [hq]
  simp [mul_assoc]

/-- The per-element gap bound from the finite-index converse, for nondegenerate `k`. -/
private theorem nondeg_gap_le [Finite ι] [Finite κ]
    (S : Group.Generators Γ ι) (H : Subgroup Γ) [H.FiniteIndex]
    (T : Group.Generators H κ) (ρ : Γ →* GL n 𝕜) {k : ℕ}
    (hk0 : 0 < k) (hkn : k < Fintype.card n)
    (c C : ℝ) (hc : 0 < c)
    (hleT : ∀ h : H, c * (T.wordLength h : ℝ) - C ≤ singularValueGap k (ρ (h : Γ)))
    (L : ℕ) (D : ℝ) (B : ℕ) (hBpos : (0 : ℝ) < (B : ℝ))
    (hLbound : ∀ q : Γ ⧸ H, S.wordLength q.out ≤ L)
    (hDbound : ∀ q : Γ ⧸ H,
      Real.log (TauCeti.conditionNumber ((ρ q.out : GL n 𝕜) : Matrix n n 𝕜)) ≤ D)
    (hTS : ∀ h : H, S.wordLength (h : Γ) ≤ B * T.wordLength h)
    (γ : Γ) :
    c * ((S.wordLength γ : ℝ) - (L : ℝ)) / (B : ℝ) - C - D ≤
      singularValueGap k (ρ γ) := by
  obtain ⟨q, h, hγ⟩ := exists_coset_rep H γ
  have hTS_h : (S.wordLength (h : Γ) : ℝ) ≤ (B : ℝ) * (T.wordLength h : ℝ) := by
    exact_mod_cast hTS h
  have hSγ : S.wordLength γ ≤ S.wordLength q.out + S.wordLength (h : Γ) := by
    rw [← hγ]
    exact S.wordLength_mul_le _ _
  have hSbound : (S.wordLength γ : ℝ) - (L : ℝ) ≤ (S.wordLength (h : Γ) : ℝ) := by
    have hSγR : (S.wordLength γ : ℝ) ≤
        (S.wordLength q.out : ℝ) + (S.wordLength (h : Γ) : ℝ) := by exact_mod_cast hSγ
    have hLqR : (S.wordLength q.out : ℝ) ≤ (L : ℝ) := by exact_mod_cast hLbound q
    linarith
  have hTlen_lower : ((S.wordLength γ : ℝ) - (L : ℝ)) / (B : ℝ) ≤ (T.wordLength h : ℝ) := by
    have h1 : (S.wordLength (h : Γ) : ℝ) / (B : ℝ) ≤ (T.wordLength h : ℝ) := by
      rw [div_le_iff₀ hBpos]
      simpa [mul_comm] using hTS_h
    exact (div_le_div_of_nonneg_right hSbound hBpos.le).trans h1
  have hgap_h := hleT h
  have hgap_prod := singularValueGap_mul_ge_sub_log_conditionNumber (ρ q.out) (ρ h) hk0 hkn
  have hγeq : ρ q.out * ρ h = ρ γ := by rw [← map_mul, hγ]
  rw [hγeq] at hgap_prod
  have hlog := hDbound q
  have hlin : c * ((S.wordLength γ : ℝ) - (L : ℝ)) / (B : ℝ) ≤ c * (T.wordLength h : ℝ) := by
    have := mul_le_mul_of_nonneg_left hTlen_lower hc.le
    calc c * ((S.wordLength γ : ℝ) - (L : ℝ)) / (B : ℝ)
        = c * (((S.wordLength γ : ℝ) - (L : ℝ)) / (B : ℝ)) := by ring
      _ ≤ c * (T.wordLength h : ℝ) := this
  linarith

/-- The converse direction of finite-index invariance for nondegenerate `k`. -/
private theorem of_comp_subtype_of_finiteIndex_of_nondeg [Finite ι] [Finite κ]
    (S : Group.Generators Γ ι) (H : Subgroup Γ) [H.FiniteIndex]
    (T : Group.Generators H κ) (ρ : Γ →* GL n 𝕜) {k : ℕ}
    (hk0 : 0 < k) (hkn : k < Fintype.card n)
    (hT : T.IsKAnosov k (ρ.comp H.subtype)) : S.IsKAnosov k ρ := by
  obtain ⟨c, hc, C, _hC, hleT⟩ := isKAnosov_iff.1 hT
  let L : ℕ := ⨆ q : Γ ⧸ H, S.wordLength q.out
  let D : ℝ := max 0 (⨆ q : Γ ⧸ H,
    Real.log (TauCeti.conditionNumber ((ρ q.out : GL n 𝕜) : Matrix n n 𝕜)))
  let M : ℕ := ⨆ i, S.wordLength (T.val i)
  let B : ℕ := M + 1
  have hBpos : (0 : ℝ) < (B : ℝ) := by positivity
  have hLbound : ∀ q : Γ ⧸ H, S.wordLength q.out ≤ L := fun q ↦
    Finite.le_ciSup (fun q : Γ ⧸ H ↦ S.wordLength q.out) q
  have hDbound : ∀ q : Γ ⧸ H,
      Real.log (TauCeti.conditionNumber ((ρ q.out : GL n 𝕜) : Matrix n n 𝕜)) ≤ D := by
    intro q
    refine (Finite.le_ciSup (fun q : Γ ⧸ H ↦
      Real.log (TauCeti.conditionNumber ((ρ q.out : GL n 𝕜) : Matrix n n 𝕜))) q).trans ?_
    exact le_max_right _ _
  have hMbound : ∀ i, S.wordLength (T.val i) ≤ M := fun i ↦
    Finite.le_ciSup (fun i ↦ S.wordLength (T.val i)) i
  have hTS : ∀ h : H, S.wordLength (h : Γ) ≤ B * T.wordLength h := by
    intro h
    have h' := T.wordLength_map_le_mul S H.subtype (M := B)
      (fun i ↦ (hMbound i).trans (by simp [B])) h
    simpa [Subgroup.coe_subtype, B] using h'
  refine isKAnosov_iff.2 ⟨c / (B : ℝ), div_pos hc hBpos,
    C + c * (L : ℝ) / (B : ℝ) + D, ?_, fun γ ↦ ?_⟩
  · have hD0 : 0 ≤ D := le_max_left _ _
    have : 0 ≤ c * (L : ℝ) / (B : ℝ) := by positivity
    linarith
  · have h := nondeg_gap_le S H T ρ hk0 hkn c C hc ?_ L D B hBpos hLbound hDbound hTS γ
    · have hEq : c / (B : ℝ) * (S.wordLength γ : ℝ) -
          (C + c * (L : ℝ) / (B : ℝ) + D) =
          c * ((S.wordLength γ : ℝ) - (L : ℝ)) / (B : ℝ) - C - D := by ring
      rw [hEq]
      exact h
    · intro h'
      simpa [MonoidHom.comp_apply, Subgroup.coe_subtype] using hleT h'

/-- The converse direction of finite-index invariance for degenerate `k`. -/
private theorem of_comp_subtype_of_finiteIndex_of_degenerate [Finite ι] [Finite κ]
    (S : Group.Generators Γ ι) (H : Subgroup Γ) [H.FiniteIndex]
    (T : Group.Generators H κ) (ρ : Γ →* GL n 𝕜) {k : ℕ}
    (hk : k = 0 ∨ Fintype.card n ≤ k)
    (hT : T.IsKAnosov k (ρ.comp H.subtype)) : S.IsKAnosov k ρ := by
  obtain ⟨c, hc, C, _hC, hleT⟩ := isKAnosov_iff.1 hT
  have hzero : ∀ g : GL n 𝕜, singularValueGap k g = 0 := by
    intro g
    rcases hk with rfl | hk
    · simp
    · exact singularValueGap_of_card_le hk g
  have hTbound : ∀ h : H, T.wordLength h ≤ Nat.ceil (C / c) := by
    intro h
    have hh := hleT h
    rw [hzero ((ρ.comp H.subtype) h)] at hh
    have hle' : (T.wordLength h : ℝ) ≤ C / c := by
      rw [le_div_iff₀ hc]
      linarith
    exact Nat.cast_le.mp (hle'.trans (Nat.le_ceil (C / c)))
  let L : ℕ := ⨆ q : Γ ⧸ H, S.wordLength q.out
  let M : ℕ := ⨆ i, S.wordLength (T.val i)
  let B : ℕ := M + 1
  let N : ℕ := Nat.ceil (C / c)
  have hLbound : ∀ q : Γ ⧸ H, S.wordLength q.out ≤ L := fun q ↦
    Finite.le_ciSup (fun q : Γ ⧸ H ↦ S.wordLength q.out) q
  have hMbound : ∀ i, S.wordLength (T.val i) ≤ M := fun i ↦
    Finite.le_ciSup (fun i ↦ S.wordLength (T.val i)) i
  have hTS : ∀ h : H, S.wordLength (h : Γ) ≤ B * T.wordLength h := by
    intro h
    have h' := T.wordLength_map_le_mul S H.subtype (M := B)
      (fun i ↦ (hMbound i).trans (by simp [B])) h
    simpa [Subgroup.coe_subtype, B] using h'
  refine isKAnosov_iff.2 ⟨1, one_pos, ((L + B * N : ℕ) : ℝ), Nat.cast_nonneg _, fun γ ↦ ?_⟩
  obtain ⟨q, h, hγ⟩ := exists_coset_rep H γ
  have hSγ : S.wordLength γ ≤ S.wordLength q.out + S.wordLength (h : Γ) := by
    rw [← hγ]
    exact S.wordLength_mul_le _ _
  have hSlen_le : S.wordLength γ ≤ L + B * N := by
    have hSγ' : S.wordLength γ ≤ L + S.wordLength (h : Γ) := by
      have hLq := hLbound q
      omega
    calc S.wordLength γ ≤ L + S.wordLength (h : Γ) := hSγ'
      _ ≤ L + B * T.wordLength h := Nat.add_le_add_left (hTS h) L
      _ ≤ L + B * N := Nat.add_le_add_left (Nat.mul_le_mul_left B (hTbound h)) L
  rw [hzero (ρ γ)]
  have hcast : (S.wordLength γ : ℝ) ≤ ((L + B * N : ℕ) : ℝ) := by exact_mod_cast hSlen_le
  linarith

/-- **Finite-index converse**: if `ρ` restricted to a finite-index subgroup `H` is `k`-Anosov
for a finite generating family of `H`, then `ρ` is `k`-Anosov for `S`. -/
theorem IsKAnosov.of_comp_subtype_of_finiteIndex [Finite ι] [Finite κ]
    (S : Group.Generators Γ ι) (H : Subgroup Γ) [H.FiniteIndex]
    (T : Group.Generators H κ) (ρ : Γ →* GL n 𝕜) (k : ℕ)
    (hT : T.IsKAnosov k (ρ.comp H.subtype)) : S.IsKAnosov k ρ := by
  by_cases hk : 0 < k ∧ k < Fintype.card n
  · exact of_comp_subtype_of_finiteIndex_of_nondeg S H T ρ hk.1 hk.2 hT
  · have hdeg : k = 0 ∨ Fintype.card n ≤ k := by
      by_cases hk0 : k = 0
      · exact Or.inl hk0
      · right
        by_contra hcard
        exact hk ⟨Nat.pos_of_ne_zero hk0, Nat.lt_of_not_ge hcard⟩
    exact of_comp_subtype_of_finiteIndex_of_degenerate S H T ρ hdeg hT

/-- **Finite-index invariance for `k`-Anosov representations**: for a finite-index subgroup `H` and
finite generating families `S` of `Γ` and `T` of `H`, `ρ` is `k`-Anosov iff `ρ|_H` is `k`-Anosov
for `T`. -/
theorem IsKAnosov.comp_subtype_of_finiteIndex_iff [Finite ι] [Finite κ]
    (S : Group.Generators Γ ι) (H : Subgroup Γ) [H.FiniteIndex]
    (T : Group.Generators H κ) (ρ : Γ →* GL n 𝕜) (k : ℕ) :
    S.IsKAnosov k ρ ↔ T.IsKAnosov k (ρ.comp H.subtype) :=
  ⟨comp_subtype_of_finiteIndex_forward S H T ρ k,
    fun h ↦ IsKAnosov.of_comp_subtype_of_finiteIndex S H T ρ k h⟩

end Group.Generators

end

end
