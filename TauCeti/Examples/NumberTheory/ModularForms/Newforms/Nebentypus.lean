/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.Newforms.Dimension
public import TauCeti.NumberTheory.ModularForms.Newforms.Nebentypus
public import TauCeti.NumberTheory.ModularForms.Newforms.OrthogonalBasis
import TauCeti.Examples.Analysis.Complex.ModularForms.CongruenceSubgroups.Dimension
import TauCeti.NumberTheory.ModularForms.SturmBound

/-!
# Checks for the old and new parts of `S₂(N, 1)` at levels `11` and `22`

The old part of `S_k(N, χ)` is spanned by the level raises `V_d S_k(M, χ_M)` from the proper
divisor levels `M` of `N` (`TauCeti.cuspFormsOld_inf_cuspFormCharSpace_eq_iSup`), and `S_k(N, χ)`
is the direct sum of its old and new parts
(`TauCeti.sup_cuspFormsOld_cuspFormsNew_inf_cuspFormCharSpace`). With the dimensions
`dim S₂(Γ₀(11)) = 1` and `dim S₂(Γ₀(22)) = 2` of the genus formula, in weight two and trivial
nebentypus:

* At level `11` the only proper divisor level is `1`, where `S₂(1) = 0`, so the old part of
  `S₂(11, 1)` is zero (`cuspFormsOld_inf_cuspFormCharSpace_eleven`) and its new part has
  dimension `1` (`newDimension_eleven`). Allowing `M = N` would add `V₁ S₂(11, 1)`, and the sum
  would be all of `S₂(11, 1)`, of dimension `1` (`finrank_iSup_levelRaise_eleven`).
* At level `22`, the newform `f` of level `11` gives the old forms `f(z)` and `f(2z)`, with leading
  terms `q` and `q²` (`trunc_qExpansion_levelRaise_one_eleven`,
  `trunc_qExpansion_levelRaise_two_eleven`). They are independent
  (`linearIndependent_levelRaise_eleven`) and span the old part of `S₂(22, 1)`
  (`exists_span_levelRaise_eq_cuspFormsOld_inf_cuspFormCharSpace_twentyTwo`), which has
  dimension `2` (`finrank_cuspFormsOld_inf_cuspFormCharSpace_twentyTwo`), so its new part has
  dimension `0` (`newDimension_twentyTwo`).

## References

* Fred Diamond and Jerry Shurman, *A First Course in Modular Forms*, Graduate Texts in
  Mathematics 228, Springer, 2005, §5.6 and Theorem 5.8.3.
-/

public section

open Module CongruenceSubgroup Matrix.SpecialLinearGroup HeckeRing.GL2 UpperHalfPlane
open scoped MatrixGroups

namespace TauCeti.Examples.Nebentypus

/-- `dim S_k(N, χ) = dim S_k(N, χ)ᵒˡᵈ + dim S_k(N, χ)ⁿᵉʷ`. -/
private theorem finrank_cuspFormCharSpace_eq_add {N : ℕ} [NeZero N] (k : ℤ)
    (χ : (ZMod N)ˣ →* ℂˣ) :
    finrank ℂ (cuspFormCharSpace k χ) =
      finrank ℂ ↥(cuspFormsOld N k ⊓ cuspFormCharSpace k χ) +
        finrank ℂ ↥(cuspFormsNew N k ⊓ cuspFormCharSpace k χ) := by
  have h := Submodule.finrank_sup_add_finrank_inf_eq
    (cuspFormsOld N k ⊓ cuspFormCharSpace k χ) (cuspFormsNew N k ⊓ cuspFormCharSpace k χ)
  rwa [sup_cuspFormsOld_cuspFormsNew_inf_cuspFormCharSpace,
    (disjoint_cuspFormsOld_cuspFormsNew_inf_cuspFormCharSpace N k χ).eq_bot, finrank_bot,
    add_zero] at h

/-- **`S₂(1) = 0`**: a cusp form of weight two and level one vanishes. -/
theorem eq_zero_of_cuspForm_Gamma1_one (g : CuspForm ((Gamma1 1).map (mapGL ℝ)) 2) : g = 0 :=
  CuspForm.eq_zero_of_mul_index_lt_twelve (by simp [Gamma1_index]) g

/-! ### Level `11` -/

/-- **There are no old forms of weight two and trivial nebentypus at level `11`**: the only
proper divisor level is `1`, and `S₂(1) = 0`. -/
theorem cuspFormsOld_inf_cuspFormCharSpace_eleven :
    cuspFormsOld 11 2 ⊓ cuspFormCharSpace 2 (1 : (ZMod 11)ˣ →* ℂˣ) = ⊥ := by
  refine le_bot_iff.mp (cuspFormsOld_inf_cuspFormCharSpace_le fun M d _ h hM _ _ g _ ↦ ?_)
  obtain rfl : M = 1 :=
    ((Nat.dvd_prime (by decide)).1 ((Dvd.intro_left d rfl).trans h)).resolve_right hM
  rw [eq_zero_of_cuspForm_Gamma1_one g, CuspForm.levelRaise_zero]
  exact zero_mem _

/-- **The new part of `S₂(11, 1)` has dimension `1`**: it is all of `S₂(11, 1) ≅ S₂(Γ₀(11))`. -/
theorem newDimension_eleven : newDimension 11 = 1 := by
  have h := finrank_cuspFormCharSpace_eq_add 2 (1 : (ZMod 11)ˣ →* ℂˣ)
  rw [(cuspFormCharSpaceOneEquiv 11 2).finrank_eq,
    Examples.Dimension.finrank_cuspForm_Gamma0_eleven_two,
    cuspFormsOld_inf_cuspFormCharSpace_eleven, finrank_bot, zero_add] at h
  rw [newDimension_def, ← h]

/-- **Allowing `M = N` would give old dimension `1`**: the sum of the level raises
`V_d S₂(M, ψ)` over all `d * M ∣ 11`, the term `M = N = 11` included, is all of `S₂(11, 1)`, of
dimension `1`, since its term `V₁ S₂(11, 1)` already has dimension `1`. -/
theorem finrank_iSup_levelRaise_eleven :
    finrank ℂ ↥(⨆ (M : ℕ) (d : ℕ) (h : d * M ∣ 11) (ψ : (ZMod M)ˣ →* ℂˣ)
      (_ : (1 : (ZMod 11)ˣ →* ℂˣ) = ψ.comp (ZMod.unitsMap ((Dvd.intro_left d rfl).trans h))),
        haveI : NeZero d := NeZero.of_dvd (dvd_of_mul_right_dvd h)
        (cuspFormCharSpace 2 ψ).map
          (CuspForm.levelRaiseₗ (k := 2) d (Gamma1_map_le_conjAct_scaleGL_of_dvd h))) = 1 := by
  have hchar : finrank ℂ (cuspFormCharSpace 2 (1 : (ZMod 11)ˣ →* ℂˣ)) = 1 := by
    rw [(cuspFormCharSpaceOneEquiv 11 2).finrank_eq,
      Examples.Dimension.finrank_cuspForm_Gamma0_eleven_two]
  refine le_antisymm ?_ ?_
  · refine le_of_le_of_eq ?_ hchar
    apply Submodule.finrank_mono
    refine iSup_le fun M ↦ iSup_le fun d ↦ iSup_le fun h ↦ iSup_le fun ψ ↦ iSup_le fun hψ ↦ ?_
    have : NeZero d := NeZero.of_dvd (dvd_of_mul_right_dvd h)
    rintro _ ⟨g, hg, rfl⟩
    rw [CuspForm.levelRaiseₗ_apply, hψ]
    exact CuspForm.levelRaise_mem_cuspFormCharSpace_of_dvd h ψ hg
  · have h₁ : 1 * 11 ∣ 11 := (one_mul 11).dvd
    calc 1 = finrank ℂ ((cuspFormCharSpace 2 (1 : (ZMod 11)ˣ →* ℂˣ)).map
          (CuspForm.levelRaiseₗ (k := 2) 1 (Gamma1_map_le_conjAct_scaleGL_of_dvd h₁))) := by
          rw [CuspForm.finrank_map_levelRaiseₗ, hchar]
      _ ≤ _ := by
          apply Submodule.finrank_mono
          exact le_iSup_of_le 11 <| le_iSup_of_le 1 <| le_iSup_of_le h₁ <| le_iSup_of_le 1 <|
            le_iSup_of_le (MonoidHom.one_comp _).symm le_rfl

/-- **There is exactly one newform of weight two and trivial nebentypus at level `11`**: these
newforms are a basis of the new part of `S₂(11, 1)`, which has dimension `1`. -/
theorem card_newform_eleven : Nat.card {f : Newform 11 2 // f.χ = 1} = 1 := by
  rw [← Newform.finrank_cuspFormsNew_comap_cuspFormCharSpace,
    (Submodule.equivMapOfInjective _ (cuspFormCharSpace 2 _).injective_subtype _).finrank_eq,
    Submodule.map_comap_subtype, inf_comm, ← newDimension_def, newDimension_eleven]

/-! ### Level `22` -/

section TwentyTwo

variable (f : Newform 11 2)

/-- **`f(z)` has leading term `q`** at level `22`, for a newform `f` of level `11`. -/
theorem trunc_qExpansion_levelRaise_one_eleven :
    PowerSeries.trunc 2 (qExpansion 1 (CuspForm.levelRaise 1
      (Gamma1_map_le_conjAct_scaleGL_of_dvd (show 1 * 11 ∣ 22 by norm_num)) f.toCuspForm)) =
      Polynomial.X := by
  ext n
  rw [PowerSeries.coeff_trunc, CuspForm.qExpansion_levelRaise_coeff
    (one_mem_strictPeriods_Gamma1_map 11)]
  rcases n with _ | _ | n <;> simp [Polynomial.coeff_X, Newform.qExpansion_coeff_zero]

/-- **`f(2z)` has leading term `q²`** at level `22`, for a newform `f` of level `11`. -/
theorem trunc_qExpansion_levelRaise_two_eleven :
    PowerSeries.trunc 3 (qExpansion 1 (CuspForm.levelRaise 2
      (Gamma1_map_le_conjAct_scaleGL_of_dvd (show 2 * 11 ∣ 22 by norm_num)) f.toCuspForm)) =
      Polynomial.X ^ 2 := by
  ext n
  rw [PowerSeries.coeff_trunc, CuspForm.qExpansion_levelRaise_coeff
    (one_mem_strictPeriods_Gamma1_map 11)]
  rcases n with _ | _ | _ | n <;> simp [Polynomial.coeff_X_pow, Newform.qExpansion_coeff_zero]

/-- **`f(z)` and `f(2z)` are linearly independent** at level `22`, for a newform `f` of level
`11`: a multiple of `f(z) = q + ⋯` has no `q²` term without a `q` term. -/
theorem linearIndependent_levelRaise_eleven :
    LinearIndependent ℂ ![CuspForm.levelRaise 1
      (Gamma1_map_le_conjAct_scaleGL_of_dvd (show 1 * 11 ∣ 22 by norm_num)) f.toCuspForm,
      CuspForm.levelRaise 2
        (Gamma1_map_le_conjAct_scaleGL_of_dvd (show 2 * 11 ∣ 22 by norm_num)) f.toCuspForm] := by
  refine (LinearIndependent.pair_iff' fun h0 ↦ f.ne_zero (CuspForm.levelRaise_injective _
    (h0.trans (CuspForm.levelRaise_zero _).symm))).2 fun a ha ↦ ?_
  have hcoeff (n : ℕ) :=
    congrArg (fun F : CuspForm ((Gamma1 22).map (mapGL ℝ)) 2 ↦ (qExpansion 1 F).coeff n) ha
  have h₁ := hcoeff 1
  have h₂ := hcoeff 2
  rw [FunLike.coe_smul, ModularForm.qExpansion_smul one_pos (one_mem_strictPeriods_Gamma1_map 22),
    PowerSeries.coeff_smul, smul_eq_mul,
    CuspForm.qExpansion_levelRaise_coeff (one_mem_strictPeriods_Gamma1_map 11),
    CuspForm.qExpansion_levelRaise_coeff (one_mem_strictPeriods_Gamma1_map 11)] at h₁ h₂
  norm_num at h₁ h₂
  simp [h₁] at h₂

end TwentyTwo

/-- **The old part of `S₂(22, 1)` is spanned by `f(z)` and `f(2z)`**, for the newform `f` of
level `11` and trivial nebentypus: both are old, they are independent, and the old part lies in
`S₂(22, 1) ≅ S₂(Γ₀(22))`, of dimension `2`. -/
theorem exists_span_levelRaise_eq_cuspFormsOld_inf_cuspFormCharSpace_twentyTwo :
    ∃ f : Newform 11 2, f.χ = 1 ∧ Submodule.span ℂ (Set.range ![CuspForm.levelRaise 1
      (Gamma1_map_le_conjAct_scaleGL_of_dvd (show 1 * 11 ∣ 22 by norm_num)) f.toCuspForm,
      CuspForm.levelRaise 2
        (Gamma1_map_le_conjAct_scaleGL_of_dvd (show 2 * 11 ∣ 22 by norm_num)) f.toCuspForm]) =
      cuspFormsOld 22 2 ⊓ cuspFormCharSpace 2 (1 : (ZMod 22)ˣ →* ℂˣ) := by
  obtain ⟨⟨f, hf⟩⟩ : Nonempty {f : Newform 11 2 // f.χ = 1} :=
    (Nat.card_pos_iff.1 (card_newform_eleven ▸ one_pos)).1
  have hχ : (1 : (ZMod 22)ˣ →* ℂˣ) = f.χ.comp (ZMod.unitsMap (by norm_num : 11 ∣ 22)) := by
    rw [hf, MonoidHom.one_comp]
  refine ⟨f, hf, Submodule.eq_of_le_of_finrank_le
    (Submodule.span_le.2 (Set.range_subset_iff.2 fun i ↦ ?_)) ?_⟩
  · fin_cases i
    · exact levelRaise_mem_cuspFormsOld_inf_cuspFormCharSpace (show 1 * 11 ∣ 22 by norm_num)
        (by norm_num) hχ f.mem_charSpace
    · exact levelRaise_mem_cuspFormsOld_inf_cuspFormCharSpace (show 2 * 11 ∣ 22 by norm_num)
        (by norm_num) hχ f.mem_charSpace
  · rw [finrank_span_eq_card (linearIndependent_levelRaise_eleven f), Fintype.card_fin]
    calc _ ≤ finrank ℂ (cuspFormCharSpace 2 (1 : (ZMod 22)ˣ →* ℂˣ)) :=
          Submodule.finrank_mono inf_le_right
      _ = 2 := by
        rw [(cuspFormCharSpaceOneEquiv 22 2).finrank_eq,
          Examples.Dimension.finrank_cuspForm_Gamma0_twentyTwo_two]

/-- **The old part of `S₂(22, 1)` has dimension `2`**: it is spanned by the independent forms
`f(z)` and `f(2z)`. -/
theorem finrank_cuspFormsOld_inf_cuspFormCharSpace_twentyTwo :
    finrank ℂ ↥(cuspFormsOld 22 2 ⊓ cuspFormCharSpace 2 (1 : (ZMod 22)ˣ →* ℂˣ)) = 2 := by
  obtain ⟨f, -, hspan⟩ := exists_span_levelRaise_eq_cuspFormsOld_inf_cuspFormCharSpace_twentyTwo
  rw [← hspan]
  exact (finrank_span_eq_card (linearIndependent_levelRaise_eleven f)).trans (Fintype.card_fin _)

/-- **The new part of `S₂(22, 1)` is zero**: its old part already has the dimension `2` of
`S₂(22, 1) ≅ S₂(Γ₀(22))`. -/
theorem newDimension_twentyTwo : newDimension 22 = 0 := by
  have h := finrank_cuspFormCharSpace_eq_add 2 (1 : (ZMod 22)ˣ →* ℂˣ)
  rw [(cuspFormCharSpaceOneEquiv 22 2).finrank_eq,
    Examples.Dimension.finrank_cuspForm_Gamma0_twentyTwo_two,
    finrank_cuspFormsOld_inf_cuspFormCharSpace_twentyTwo] at h
  rw [newDimension_def]
  omega

end TauCeti.Examples.Nebentypus
