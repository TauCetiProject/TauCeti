/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jincheng Guu
-/

import TauCeti.NumberTheory.ModularForms.LevelOne.Hecke
import TauCeti.NumberTheory.ModularForms.LevelOne.WeaklyHolomorphic
import TauCeti.NumberTheory.ModularForms.WeakForm
import TauCeti.Data.Nat.Factorization.PrimePowerProd.DivisorTable
import TauCeti.Algebra.LinearRecurrence.OrderTwo

/-!
# Laurent expansions of level-one Hecke operators on weak modular forms

This file extends the existing level-one operator `heckeSlashLevelOne` to native weak modular
forms. It proves preservation of weak modularity, computes every integer-indexed Laurent
coefficient (including the constant term), and controls the pole order at infinity.

It also proves the Hecke product formula, coprime multiplicativity, prime and prime-power
recursions, and commutativity on the full weak-form space. In weight zero it records integrality
of the normalized Laurent coefficients and the polynomial-in-`j` classification with the
explicit degree bound supplied by the pole estimate.
-/

open Asymptotics Filter Function Matrix Polynomial UpperHalfPlane FixedDetMatrices HeckeRing.GL2
  HeckeRing.GLn
open Matrix.SpecialLinearGroup (mapGL)
open scoped MatrixGroups ModularForm Manifold Topology
open scoped IsMulCommutative

namespace TauCeti

private lemma exists_isBigO_exp_slash_toGL_of_mem_reps {k : ℤ} {n : ℕ} [NeZero n]
    {f : ℍ → ℂ} (hf : ∃ C : ℝ, f =O[atImInfty] fun τ ↦ Real.exp (C * τ.im))
    (A : FixedDetMatrices.reps (n : ℤ)) :
    ∃ C : ℝ, (f ∣[k] toGL (Int.natCast_ne_zero.2 (NeZero.ne n)) A.val) =O[atImInfty]
      (fun τ ↦ Real.exp (C * τ.im)) := by
  obtain ⟨C, hC⟩ := hf
  let g := toGLReal (Int.natCast_ne_zero.2 (NeZero.ne n)) A.val
  have hg₁₀ : g 1 0 = 0 := by
    simpa [g, toGLReal_apply] using A.property.1
  have hgdet : 0 < (g.det : ℝ) := by
    change 0 < ((toGLReal (Int.natCast_ne_zero.2 (NeZero.ne n)) A.val).det : ℝ)
    rw [det_toGLReal]
    exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have hcomp := hC.comp_tendsto (tendsto_smul_atImInfty hg₁₀)
  let D : ℝ := |(g.det : ℝ)| / Complex.normSq (g 1 1)
  have him (τ : ℍ) : (g • τ).im = D * τ.im := by
    rw [UpperHalfPlane.im_smul_eq_div_normSq]
    simp [UpperHalfPlane.denom, hg₁₀, D]
    ring
  have hcomp' : (fun τ ↦ f (g • τ)) =O[atImInfty]
      fun τ ↦ Real.exp ((C * D) * τ.im) := by
    refine hcomp.congr_right fun τ ↦ ?_
    change Real.exp (C * (g • τ).im) = _
    rw [him]
    congr 1
    ring
  refine ⟨C * D, ?_⟩
  change (f ∣[k] g) =O[atImInfty] fun τ ↦ Real.exp (C * D * τ.im)
  rw [ModularForm.slash_def_of_det_pos k hgdet]
  have hdenom (τ : ℍ) : denom g τ = (g 1 1 : ℂ) := by
    simp [UpperHalfPlane.denom, hg₁₀]
  refine (hcomp'.const_mul_left
    (|(g.det : ℝ)| ^ (k - 1) * (g 1 1 : ℂ) ^ (-k))).congr_left fun τ ↦ ?_
  rw [hdenom]
  ring

private lemma exists_isBigO_exp_fintype_sum {ι : Type*} [Fintype ι] (F : ι → ℍ → ℂ)
    (hF : ∀ i, ∃ C : ℝ, F i =O[atImInfty] fun τ ↦ Real.exp (C * τ.im)) :
    ∃ C : ℝ, (∑ i, F i) =O[atImInfty] fun τ ↦ Real.exp (C * τ.im) := by
  classical
  choose C hC using hF
  refine ⟨∑ i, |C i|, ?_⟩
  have hsum : (fun τ ↦ ∑ i ∈ Finset.univ, F i τ) =O[atImInfty]
      fun τ ↦ Real.exp ((∑ i, |C i|) * τ.im) := by
    refine IsBigO.fun_sum fun i _hi ↦ ?_
    have hle : C i ≤ ∑ j, |C j| := (le_abs_self (C i)).trans <|
      Finset.single_le_sum (fun j _ ↦ abs_nonneg (C j)) (Finset.mem_univ i)
    exact UpperHalfPlane.isBigO_exp_mul_im_of_le hle (hC i)
  exact hsum.congr_left fun τ ↦ by simp only [Finset.sum_apply]

private lemma heckeSlashLevelOne_slash_eq_SL {k : ℤ} {n : ℕ} [NeZero n] {f : ℍ → ℂ}
    (hf : IsWeakForm ⊤ k f) (g : SL(2, ℤ)) :
    heckeSlashLevelOne k n f ∣[k] g = heckeSlashLevelOne k n f := by
  have hinv : ∀ γ ∈ 𝒮ℒ, f ∣[k] γ = f := by
    rintro _ ⟨γ, rfl⟩
    simpa only [ModularForm.SL_slash, Matrix.SpecialLinearGroup.coe_GL_eq_mapGL] using
      hf.slash_eq γ (Subgroup.mem_top γ)
  simpa only [ModularForm.SL_slash, Matrix.SpecialLinearGroup.coe_GL_eq_mapGL] using
    heckeSlashLevelOne_slash_eq k n hinv (γ := mapGL ℝ g) ⟨g, rfl⟩

private lemma exists_isBigO_exp_heckeSlashLevelOne_base {k : ℤ} {n : ℕ} [NeZero n]
    {f : ℍ → ℂ} (hf : IsWeakForm ⊤ k f) :
    ∃ C : ℝ, heckeSlashLevelOne k n f =O[atImInfty] fun τ ↦ Real.exp (C * τ.im) := by
  classical
  rw [heckeSlashLevelOne_def]
  have hfbase : ∃ C : ℝ, f =O[atImInfty] fun τ ↦ Real.exp (C * τ.im) := by
    simpa only [SlashAction.slash_one] using hf.exists_isBigO_exp (1 : SL(2, ℤ))
  apply exists_isBigO_exp_fintype_sum
  intro A
  exact exists_isBigO_exp_slash_toGL_of_mem_reps (k := k) (n := n) (f := f)
    hfbase A

private lemma exists_isBigO_exp_heckeSlashLevelOne {k : ℤ} {n : ℕ} [NeZero n]
    {f : ℍ → ℂ} (hf : IsWeakForm ⊤ k f) (g : SL(2, ℤ)) :
    ∃ C : ℝ, (heckeSlashLevelOne k n f ∣[k] g) =O[atImInfty]
      fun τ ↦ Real.exp (C * τ.im) := by
  obtain ⟨C, hC⟩ := exists_isBigO_exp_heckeSlashLevelOne_base (k := k) (n := n) (f := f) hf
  exact ⟨C, hC.congr_left fun τ ↦
    (congrFun (heckeSlashLevelOne_slash_eq_SL (k := k) (n := n) (f := f) hf g) τ).symm⟩

/-- The level-one Hecke slash sum preserves genuine weak modular forms. -/
theorem IsWeakForm.heckeSlashLevelOne {k : ℤ} {n : ℕ} [NeZero n] {f : ℍ → ℂ}
    (hf : IsWeakForm ⊤ k f) : IsWeakForm ⊤ k (heckeSlashLevelOne k n f) :=
  ⟨mdifferentiable_heckeSlashLevelOne k n hf.mdifferentiable,
    fun g _ ↦ heckeSlashLevelOne_slash_eq_SL (k := k) (n := n) (f := f) hf g,
    exists_isBigO_exp_heckeSlashLevelOne (k := k) (n := n) (f := f) hf⟩

private lemma hasSum_laurentQExpansion_of_mdifferentiable {h : ℝ} {f : ℍ → ℂ}
    (hh : 0 < h) (hfper : Periodic (f ∘ ofComplex) h) (hfhol : MDiff f)
    (hf : MeromorphicAt (cuspFunction h f) 0) (τ : ℍ) :
    HasSum (fun n : ℤ ↦ (UpperHalfPlane.laurentQExpansion h f).coeff n *
      Periodic.qParam h τ ^ n) (f τ) := by
  obtain ⟨p, hp⟩ : ∃ p : ℕ,
      ((-p : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt (cuspFunction h f) 0 := by
    cases meromorphicOrderAt (cuspFunction h f) 0 using WithTop.recTopCoe with
    | top => exact ⟨0, le_top⟩
    | coe m => exact ⟨(-m).toNat, WithTop.coe_le_coe.mpr (by omega)⟩
  set g : ℍ → ℂ := fun z ↦ Periodic.qParam h z ^ p * f z
  have hgper : Periodic (g ∘ ofComplex) h :=
    UpperHalfPlane.periodic_qParam_pow_mul_comp_ofComplex hfper p
  have hghol : MDiff g :=
    ((Periodic.differentiable_qParam.mdifferentiable.comp mdifferentiable_coe).pow p).mul hfhol
  have hgan := UpperHalfPlane.analyticAt_cuspFunction_qParam_pow_mul hf hp
  have hgbdd : IsBoundedAtImInfty g := by
    refine ((hgan.continuousAt.tendsto.comp (qParam_tendsto_atImInfty hh)).isBigO_one ℝ).congr_left
      fun z ↦ ?_
    exact eq_cuspFunction z hh.ne' hgper
  have hsum := UpperHalfPlane.hasSum_qExpansion hh hgper hghol hgbdd τ
  have hq : Periodic.qParam h τ ≠ 0 := Periodic.qParam_ne_zero τ
  have hsum' : HasSum (fun m : ℕ ↦ (UpperHalfPlane.laurentQExpansion h f).coeff
      ((m : ℤ) - p) * Periodic.qParam h τ ^ ((m : ℤ) - p)) (f τ) := by
    convert hsum.mul_left (Periodic.qParam h τ ^ p)⁻¹ using 1
    · funext m
      rw [UpperHalfPlane.laurentQExpansion_coeff_natCast_sub hh hf hp,
        UpperHalfPlane.qExpansion_coeff, zpow_sub₀ hq]
      simp only [smul_eq_mul, zpow_natCast]
      field_simp
    · simp only [g]
      field_simp
  have hinj : Injective fun m : ℕ ↦ (m : ℤ) - p := fun a b hab ↦ by simpa using hab
  refine (hinj.hasSum_iff fun m hm ↦ ?_).mp hsum'
  have hm' : m < -p := by
    by_contra! H
    exact hm ⟨(m + p).toNat, by simp only; omega⟩
  rw [UpperHalfPlane.laurentQExpansion_coeff_eq_zero_of_lt_neg hp hm', zero_mul]

/-- Genuine level-one weak forms are determined by all of their Laurent coefficients at infinity. -/
theorem IsWeakForm.eq_of_laurentQExpansion_coeff_eq {k : ℤ} {f g : ℍ → ℂ}
    (hf : IsWeakForm ⊤ k f) (hg : IsWeakForm ⊤ k g)
    (hcoeff : ∀ r : ℤ, (UpperHalfPlane.laurentQExpansion 1 f).coeff r =
      (UpperHalfPlane.laurentQExpansion 1 g).coeff r) : f = g := by
  have hf1 : IsWeakForm (CongruenceSubgroup.Gamma 1) k f := hf.mono le_top
  have hg1 : IsWeakForm (CongruenceSubgroup.Gamma 1) k g := hg.mono le_top
  have hfper : Periodic (f ∘ ofComplex) (1 : ℝ) := by simpa using hf1.periodic_level
  have hgper : Periodic (g ∘ ofComplex) (1 : ℝ) := by simpa using hg1.periodic_level
  have hfmero : MeromorphicAt (cuspFunction (1 : ℝ) f) 0 := by
    simpa using hf1.meromorphicAt_cuspFunction_level
  have hgmero : MeromorphicAt (cuspFunction (1 : ℝ) g) 0 := by
    simpa using hg1.meromorphicAt_cuspFunction_level
  funext z
  apply HasSum.unique
    (hasSum_laurentQExpansion_of_mdifferentiable one_pos hfper hf.mdifferentiable hfmero z)
  exact (hasSum_laurentQExpansion_of_mdifferentiable one_pos hgper hg.mdifferentiable
    hgmero z).congr_fun fun r ↦ by
      rw [hcoeff r]

private lemma laurentQExpansion_coeff_unique_of_bound {h : ℝ} {f : ℍ → ℂ}
    (hh : 0 < h) (hf : MeromorphicAt (cuspFunction h f) 0) (p : ℕ)
    (hp : ((-p : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt (cuspFunction h f) 0)
    {c : ℤ → ℂ} (hc : ∀ j < -(p : ℤ), c j = 0)
    (hsum : ∀ z : ℍ, HasSum (fun j : ℤ ↦ c j * Periodic.qParam h z ^ j) (f z)) (j : ℤ) :
    c j = (UpperHalfPlane.laurentQExpansion h f).coeff j := by
  by_cases hj : j < -(p : ℤ)
  · rw [hc j hj, UpperHalfPlane.laurentQExpansion_coeff_eq_zero_of_lt_neg hp hj]
  · let n := (j + p).toNat
    have hn : (n : ℤ) - p = j := by
      simp only [n]
      omega
    rw [← hn, UpperHalfPlane.laurentQExpansion_coeff_natCast_sub hh hf hp]
    refine UpperHalfPlane.qExpansion_coeff_unique (c := fun m ↦ c ((m : ℤ) - p)) hh
      (UpperHalfPlane.analyticAt_cuspFunction_qParam_pow_mul hf hp) ?_ n
    intro z
    have hsum' := hsum z
    have hreindexed := (hasSum_int_iff_natCast_sub fun m hm ↦ by
      rw [hc m hm, zero_mul]).mp hsum'
    exact (hasSum_mul_zpow_natCast_sub_iff (Periodic.qParam_ne_zero z) p).mp hreindexed

private lemma laurentQExpansion_coeff_unique_of_support {h : ℝ} {f : ℍ → ℂ}
    (hh : 0 < h) (hf : MeromorphicAt (cuspFunction h f) 0) {c : ℤ → ℂ} (p : ℕ)
    (hc : ∀ j < -(p : ℤ), c j = 0)
    (hsum : ∀ z : ℍ, HasSum (fun j : ℤ ↦ c j * Periodic.qParam h z ^ j) (f z)) (j : ℤ) :
    c j = (UpperHalfPlane.laurentQExpansion h f).coeff j := by
  obtain ⟨q, hq⟩ : ∃ q : ℕ,
      ((-q : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt (cuspFunction h f) 0 := by
    cases meromorphicOrderAt (cuspFunction h f) 0 using WithTop.recTopCoe with
    | top => exact ⟨0, le_top⟩
    | coe m => exact ⟨(-m).toNat, WithTop.coe_le_coe.mpr (by omega)⟩
  let r := max p q
  apply laurentQExpansion_coeff_unique_of_bound hh hf r
  · exact hq.trans' (WithTop.coe_le_coe.mpr (by simp [r]))
  · intro m hm
    apply hc m
    omega
  · exact hsum

private lemma exists_laurentQExpansion_coeff_eq_zero_of_lt {h : ℝ} {f : ℍ → ℂ} :
    ∃ p : ℕ, ∀ j < -(p : ℤ), (UpperHalfPlane.laurentQExpansion h f).coeff j = 0 := by
  obtain ⟨p, hp⟩ : ∃ p : ℕ,
      ((-p : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt (cuspFunction h f) 0 := by
    cases meromorphicOrderAt (cuspFunction h f) 0 using WithTop.recTopCoe with
    | top => exact ⟨0, le_top⟩
    | coe m => exact ⟨(-m).toNat, WithTop.coe_le_coe.mpr (by omega)⟩
  exact ⟨p, fun j hj ↦ UpperHalfPlane.laurentQExpansion_coeff_eq_zero_of_lt_neg hp hj⟩

private lemma sum_qParam_zpow_eq_ite {p : ℕ} (hp : 0 < p) (a q : ℂ) (m : ℤ) :
    (∑ c : Fin p, (p : ℂ)⁻¹ * (a * (q ^ m * Periodic.qParam p (c : ℂ) ^ m))) =
      if (p : ℤ) ∣ m then a * q ^ m else 0 := by
  have hfac : ∀ c : Fin p, (p : ℂ)⁻¹ * (a * (q ^ m * Periodic.qParam p (c : ℂ) ^ m)) =
      ((p : ℂ)⁻¹ * (a * q ^ m)) * Periodic.qParam p (c : ℂ) ^ m := fun c ↦ by ring
  rw [Finset.sum_congr rfl fun c _ ↦ hfac c, ← Finset.mul_sum,
    Fin.sum_univ_eq_sum_range (fun c ↦ Periodic.qParam p (c : ℂ) ^ m),
    TauCeti.Periodic.sum_qParam_natCast_zpow (p := p) m]
  split_ifs
  · field_simp
  · ring

private lemma hasSum_ite_dvd_int_reindex {p : ℕ} (hp : 0 < p) {a : ℤ → ℂ} {q s : ℂ}
    (hsum : HasSum (fun m ↦ if (p : ℤ) ∣ m then a m * q ^ m else 0) s) :
    HasSum (fun j : ℤ ↦ a (p * j) * (q ^ p) ^ j) s := by
  have hinj : Injective fun j : ℤ ↦ (p : ℤ) * j := fun _ _ h ↦
    mul_left_cancel₀ (Int.natCast_ne_zero.mpr hp.ne') h
  have hzero : ∀ x ∉ Set.range fun j : ℤ ↦ (p : ℤ) * j,
      (if (p : ℤ) ∣ x then a x * q ^ x else 0) = 0 := by
    intro x hx
    have hnd : ¬(p : ℤ) ∣ x := fun ⟨j, hj⟩ ↦ hx ⟨j, hj.symm⟩
    simp [hnd]
  refine ((hinj.hasSum_iff hzero).mpr hsum).congr_fun fun j ↦ ?_
  rw [Function.comp_apply, ite_eq_left (Dvd.intro j rfl), ← zpow_natCast,
    ← _root_.zpow_mul]

private lemma hasSum_laurentQExpansion_slash_upperTriRep {k : ℤ} {p : ℕ}
    {f : ℍ → ℂ} (hfper : Periodic (f ∘ ofComplex) 1) (hfhol : MDiff f)
    (hf : MeromorphicAt (cuspFunction 1 f) 0) (c : Fin p) (τ : ℍ) :
    HasSum (fun m : ℤ ↦ (p : ℂ)⁻¹ * ((UpperHalfPlane.laurentQExpansion 1 f).coeff m *
      (Periodic.qParam p τ ^ m * Periodic.qParam p (c : ℂ) ^ m)))
      ((f ∣[k] upperTriRep p c) τ) := by
  rw [slash_upperTriRep_apply]
  refine HasSum.mul_left _ ?_
  simpa only [qParam_one_upperTriRep_smul, mul_zpow] using
    hasSum_laurentQExpansion_of_mdifferentiable one_pos hfper hfhol hf
      (Matrix.GeneralLinearGroup.map (algebraMap ℚ ℝ) (upperTriRep p c) • τ)

private lemma hasSum_laurentQExpansion_heckeSlashUpperTri_ite {k : ℤ} {p : ℕ} (hp : 0 < p)
    {f : ℍ → ℂ} (hfper : Periodic (f ∘ ofComplex) 1) (hfhol : MDiff f)
    (hf : MeromorphicAt (cuspFunction 1 f) 0) (τ : ℍ) :
    HasSum (fun m : ℤ ↦ if (p : ℤ) ∣ m then
      (UpperHalfPlane.laurentQExpansion 1 f).coeff m * Periodic.qParam p τ ^ m else 0)
      (heckeSlashUpperTri k p f τ) := by
  have hsum := hasSum_sum (s := (Finset.univ : Finset (Fin p))) fun c _ ↦
    hasSum_laurentQExpansion_slash_upperTriRep (k := k) hfper hfhol hf c τ
  have hcollapse := fun m : ℤ ↦ sum_qParam_zpow_eq_ite hp
    ((UpperHalfPlane.laurentQExpansion 1 f).coeff m) (Periodic.qParam p τ) m
  rw [funext hcollapse] at hsum
  rw [heckeSlashUpperTri_apply]
  exact hsum

private lemma hasSum_laurentQExpansion_heckeSlashUpperTri {k : ℤ} {p : ℕ} (hp : 0 < p)
    {f : ℍ → ℂ} (hfper : Periodic (f ∘ ofComplex) 1) (hfhol : MDiff f)
    (hf : MeromorphicAt (cuspFunction 1 f) 0) (τ : ℍ) :
    HasSum (fun j : ℤ ↦ (UpperHalfPlane.laurentQExpansion 1 f).coeff (p * j) *
      Periodic.qParam 1 τ ^ j) (heckeSlashUpperTri k p f τ) := by
  have hbase0 := TauCeti.Periodic.qParam_nat_mul_pow (h := (1 : ℝ)) hp.ne' (τ : ℂ)
  have hbase : Periodic.qParam (p : ℝ) (τ : ℂ) ^ p =
      Periodic.qParam (1 : ℝ) (τ : ℂ) := by
    simpa only [mul_one] using hbase0
  simpa only [hbase] using hasSum_ite_dvd_int_reindex hp
    (hasSum_laurentQExpansion_heckeSlashUpperTri_ite hp hfper hfhol hf τ)

private lemma hasSum_int_expand {d : ℕ} (hd : 0 < d) {a : ℤ → ℂ} {q s : ℂ}
    (hsum : HasSum (fun j : ℤ ↦ a j * (q ^ d) ^ j) s) :
    HasSum (fun m : ℤ ↦ (if (d : ℤ) ∣ m then a (m / d) else 0) * q ^ m) s := by
  have hinj : Injective fun j : ℤ ↦ (d : ℤ) * j := fun _ _ h ↦
    mul_left_cancel₀ (Int.natCast_ne_zero.mpr hd.ne') h
  refine (hinj.hasSum_iff fun m hm ↦ ?_).mp (hsum.congr_fun fun j ↦ ?_)
  · have hnd : ¬(d : ℤ) ∣ m := fun ⟨j, hj⟩ ↦ hm ⟨j, hj.symm⟩
    simp [hnd]
  · rw [Function.comp_apply, ite_eq_left (Dvd.intro j rfl)]
    rw [Int.mul_ediv_cancel_left _ (Int.natCast_ne_zero.mpr hd.ne'), ← zpow_natCast,
      ← _root_.zpow_mul]

private lemma hasSum_slash_natDiagGL_d_one_of_hasSum {k : ℤ} {d : ℕ} [NeZero d]
    {a : ℤ → ℂ} {f : ℍ → ℂ}
    (hsum : ∀ z : ℍ, HasSum (fun j : ℤ ↦ a j * Periodic.qParam 1 z ^ j) (f z)) (τ : ℍ) :
    HasSum (fun m : ℤ ↦ (if (d : ℤ) ∣ m then (d : ℂ) ^ (k - 1) * a (m / d) else 0) *
      Periodic.qParam 1 τ ^ m)
      ((f ∣[k] (natDiagGL 2 ![d, 1] : GL (Fin 2) ℚ)) τ) := by
  have hd : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  rw [slash_natDiagGL_d_one_apply]
  have hs := (hsum (scaleGL d • τ)).mul_left ((d : ℂ) ^ (k - 1))
  have hs' : HasSum (fun j : ℤ ↦ ((d : ℂ) ^ (k - 1) * a j) *
      (Periodic.qParam 1 τ ^ d) ^ j) ((d : ℂ) ^ (k - 1) * f (scaleGL d • τ)) := by
    convert hs using 1 with j
    rw [qParam_scaleGL_smul (d := d) 1 τ]
    ring_nf
  simpa only [ite_mul, zero_mul, mul_assoc] using hasSum_int_expand hd hs'

private lemma hasSum_laurentQExpansion_scaleGL {k : ℤ} {d : ℕ} [NeZero d]
    {f : ℍ → ℂ} (hfper : Periodic (f ∘ ofComplex) 1) (hfhol : MDiff f)
    (hf : MeromorphicAt (cuspFunction 1 f) 0) (τ : ℍ) :
    HasSum (fun m : ℤ ↦ (if (d : ℤ) ∣ m then (d : ℂ) ^ (k - 1) *
      (UpperHalfPlane.laurentQExpansion 1 f).coeff (m / d) else 0) *
      Periodic.qParam 1 τ ^ m)
      ((d : ℂ) ^ (k - 1) * f (scaleGL d • τ)) := by
  have hd : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  have hs := (hasSum_laurentQExpansion_of_mdifferentiable one_pos hfper hfhol hf
    (scaleGL d • τ)).mul_left ((d : ℂ) ^ (k - 1))
  have hs' : HasSum (fun j : ℤ ↦ ((d : ℂ) ^ (k - 1) *
      (UpperHalfPlane.laurentQExpansion 1 f).coeff j) *
      (Periodic.qParam 1 τ ^ d) ^ j) ((d : ℂ) ^ (k - 1) * f (scaleGL d • τ)) := by
    convert hs using 1 with j
    rw [qParam_scaleGL_smul (d := d) 1 τ]
    ring_nf
  simpa only [ite_mul, zero_mul, mul_assoc] using hasSum_int_expand hd hs'

private lemma hasSum_laurentQExpansion_slash_natDiagGL_d_one {k : ℤ} {d : ℕ} [NeZero d]
    {f : ℍ → ℂ} (hfper : Periodic (f ∘ ofComplex) 1) (hfhol : MDiff f)
    (hf : MeromorphicAt (cuspFunction 1 f) 0) (τ : ℍ) :
    HasSum (fun m : ℤ ↦ (if (d : ℤ) ∣ m then (d : ℂ) ^ (k - 1) *
      (UpperHalfPlane.laurentQExpansion 1 f).coeff (m / d) else 0) *
      Periodic.qParam 1 τ ^ m)
      ((f ∣[k] (natDiagGL 2 ![d, 1] : GL (Fin 2) ℚ)) τ) := by
  rw [slash_natDiagGL_d_one_apply]
  exact hasSum_laurentQExpansion_scaleGL hfper hfhol hf τ

private lemma hasSum_laurentQExpansion_heckeSlashLevelOne_antidiagonal {k : ℤ} {n : ℕ}
    [NeZero n] {f : ℍ → ℂ} (hf : IsWeakForm ⊤ k f) (τ : ℍ) :
    HasSum (fun m : ℤ ↦ (∑ p ∈ n.divisorsAntidiagonal, if (p.1 : ℤ) ∣ m then
      (p.1 : ℂ) ^ (k - 1) * (UpperHalfPlane.laurentQExpansion 1 f).coeff
        (p.2 * (m / p.1)) else 0) * Periodic.qParam 1 τ ^ m)
      (heckeSlashLevelOne k n f τ) := by
  have hf1 : IsWeakForm (CongruenceSubgroup.Gamma 1) k f := hf.mono le_top
  have hfper : Periodic (f ∘ ofComplex) (1 : ℝ) := by simpa using hf1.periodic_level
  have hfmero : MeromorphicAt (cuspFunction (1 : ℝ) f) 0 := by
    simpa using hf1.meromorphicAt_cuspFunction_level
  have h : ∀ p ∈ n.divisorsAntidiagonal, HasSum (fun m : ℤ ↦
      (if (p.1 : ℤ) ∣ m then (p.1 : ℂ) ^ (k - 1) *
        (UpperHalfPlane.laurentQExpansion 1 f).coeff (p.2 * (m / p.1)) else 0) *
        Periodic.qParam 1 τ ^ m)
      ((heckeSlashUpperTri k p.2 f ∣[k]
        (natDiagGL 2 ![p.1, 1] : GL (Fin 2) ℚ)) τ) := by
    intro p hp
    let _ : NeZero p.1 := ⟨Nat.left_ne_zero_of_mem_divisorsAntidiagonal hp⟩
    have hp2 : 0 < p.2 := Nat.pos_of_ne_zero
      (Nat.right_ne_zero_of_mem_divisorsAntidiagonal hp)
    exact hasSum_slash_natDiagGL_d_one_of_hasSum (k := k)
      (fun z ↦ hasSum_laurentQExpansion_heckeSlashUpperTri hp2 hfper hf.mdifferentiable
        hfmero z) τ
  rw [heckeSlashLevelOne_eq_sum_heckeSlashUpperTri_slash, Finset.sum_apply]
  refine (hasSum_sum h).congr_fun fun m ↦ ?_
  rw [Finset.sum_mul]

private lemma hecke_antidiagonal_coeff_eq_zero_of_lt {k : ℤ} {n p : ℕ}
    {a : ℤ → ℂ} (ha : ∀ j < -(p : ℤ), a j = 0) {m : ℤ} (hm : m < -((n * p : ℕ) : ℤ)) :
    (∑ x ∈ n.divisorsAntidiagonal, if (x.1 : ℤ) ∣ m then
      (x.1 : ℂ) ^ (k - 1) * a (x.2 * (m / x.1)) else 0) = 0 := by
  apply Finset.sum_eq_zero
  intro x hx
  split_ifs with hd
  · obtain ⟨q, rfl⟩ := hd
    have hxprod : x.1 * x.2 = n := (Nat.mem_divisorsAntidiagonal.mp hx).1
    have hx1 : (0 : ℤ) < x.1 := by
      exact_mod_cast Nat.pos_of_ne_zero (Nat.left_ne_zero_of_mem_divisorsAntidiagonal hx)
    have hx2 : (0 : ℤ) < x.2 := by
      exact_mod_cast Nat.pos_of_ne_zero (Nat.right_ne_zero_of_mem_divisorsAntidiagonal hx)
    rw [Int.mul_ediv_cancel_left _ hx1.ne']
    rw [ha]
    · simp
    · have hxprodZ : (x.1 : ℤ) * x.2 = n := by exact_mod_cast hxprod
      have hmul : (x.1 : ℤ) * q < (x.1 : ℤ) * (-((x.2 : ℤ) * p)) := by
        calc
          (x.1 : ℤ) * q < -((n : ℤ) * p) := by simpa using hm
          _ = (x.1 : ℤ) * (-((x.2 : ℤ) * p)) := by rw [← hxprodZ]; ring
      have hq : q < -((x.2 : ℤ) * p) := lt_of_mul_lt_mul_left hmul hx1.le
      have hp0 : (0 : ℤ) ≤ p := Int.natCast_nonneg p
      have hx2one : (1 : ℤ) ≤ x.2 := by omega
      have hp_le : (p : ℤ) ≤ (x.2 : ℤ) * p := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hx2one hp0
      have hqp : q < -(p : ℤ) := hq.trans_le (neg_le_neg hp_le)
      have hq0 : q ≤ 0 := (hqp.trans_le (neg_nonpos.mpr hp0)).le
      have hle : (x.2 : ℤ) * q ≤ q := by
        simpa only [one_mul] using mul_le_mul_of_nonpos_right hx2one hq0
      exact hle.trans_lt hqp
  · rfl

private lemma sum_divisorsAntidiagonal_ite_dvd_int {n : ℕ} (hn : n ≠ 0) (m : ℤ)
    (F : ℕ → ℤ → ℂ) :
    (∑ p ∈ n.divisorsAntidiagonal,
      if (p.1 : ℤ) ∣ m then F p.1 (p.2 * (m / p.1)) else 0) =
      ∑ d ∈ (m.natAbs.gcd n).divisors,
        F d (m.sign * ((m.natAbs * n / d ^ 2 : ℕ) : ℤ)) := by
  cases m with
  | ofNat m =>
      by_cases hm : m = 0
      · subst m
        simpa using Nat.sum_divisorsAntidiagonal_ite_dvd hn 0
          (fun a j ↦ F a j)
      · simpa [Int.natCast_dvd, Int.natAbs_natCast,
          Int.sign_natCast_of_ne_zero hm] using
          Nat.sum_divisorsAntidiagonal_ite_dvd hn m (fun a j ↦ F a j)
  | negSucc m =>
      have hm : m + 1 ≠ 0 := by omega
      rw [show Int.negSucc m = -((m + 1 : ℕ) : ℤ) by omega]
      simp only [Int.dvd_neg, Int.natCast_dvd_natCast, Int.natAbs_neg,
        Int.natAbs_natCast, Int.sign_neg, Int.sign_natCast_of_ne_zero hm, neg_one_mul]
      rw [← Nat.sum_divisorsAntidiagonal_ite_dvd hn (m + 1)
        (fun a j ↦ F a (-(j : ℤ)))]
      apply Finset.sum_congr rfl
      intro p _hp
      split_ifs with hd
      · have hdz : (p.1 : ℤ) ∣ ((m + 1 : ℕ) : ℤ) := Int.natCast_dvd_natCast.mpr hd
        rw [Int.neg_ediv_of_dvd hdz]
        rw [mul_neg]
        simp only [Int.natCast_mul, Int.natCast_ediv]
      · rfl

/-- The Laurent coefficient of the level-one Hecke slash sum, in factor-pair form. -/
theorem IsWeakForm.laurentQExpansion_coeff_heckeSlashLevelOne_antidiagonal
    {k : ℤ} {n : ℕ} [NeZero n] {f : ℍ → ℂ} (hf : IsWeakForm ⊤ k f) (m : ℤ) :
    (UpperHalfPlane.laurentQExpansion 1 (_root_.TauCeti.heckeSlashLevelOne k n f)).coeff m =
      ∑ p ∈ n.divisorsAntidiagonal, if (p.1 : ℤ) ∣ m then
        (p.1 : ℂ) ^ (k - 1) * (UpperHalfPlane.laurentQExpansion 1 f).coeff
          (p.2 * (m / p.1)) else 0 := by
  have hout : IsWeakForm (CongruenceSubgroup.Gamma 1) k
      (_root_.TauCeti.heckeSlashLevelOne k n f) :=
    hf.heckeSlashLevelOne.mono le_top
  have hmero : MeromorphicAt
      (cuspFunction (1 : ℝ) (_root_.TauCeti.heckeSlashLevelOne k n f)) 0 := by
    simpa using hout.meromorphicAt_cuspFunction_level
  obtain ⟨p, hp⟩ := exists_laurentQExpansion_coeff_eq_zero_of_lt
    (h := (1 : ℝ)) (f := f)
  symm
  refine laurentQExpansion_coeff_unique_of_support (c := fun r ↦
    ∑ x ∈ n.divisorsAntidiagonal, if (x.1 : ℤ) ∣ r then
      (x.1 : ℂ) ^ (k - 1) * (UpperHalfPlane.laurentQExpansion 1 f).coeff
        (x.2 * (r / x.1)) else 0) one_pos hmero (n * p) ?_ ?_ m
  · intro j hj
    exact hecke_antidiagonal_coeff_eq_zero_of_lt (k := k) (n := n) (p := p)
      (a := fun r ↦ (UpperHalfPlane.laurentQExpansion 1 f).coeff r) hp hj
  · exact hasSum_laurentQExpansion_heckeSlashLevelOne_antidiagonal
      (k := k) (n := n) (f := f) hf

/-- The Laurent coefficient formula for the level-one Hecke slash sum, indexed by the
divisors of `gcd (|m|, n)`. This also covers the constant coefficient `m = 0`. -/
theorem IsWeakForm.laurentQExpansion_coeff_heckeSlashLevelOne
    {k : ℤ} {n : ℕ} [NeZero n] {f : ℍ → ℂ} (hf : IsWeakForm ⊤ k f) (m : ℤ) :
    (UpperHalfPlane.laurentQExpansion 1 (_root_.TauCeti.heckeSlashLevelOne k n f)).coeff m =
      ∑ d ∈ (m.natAbs.gcd n).divisors, (d : ℂ) ^ (k - 1) *
        (UpperHalfPlane.laurentQExpansion 1 f).coeff
          (m.sign * ((m.natAbs * n / d ^ 2 : ℕ) : ℤ)) := by
  rw [hf.laurentQExpansion_coeff_heckeSlashLevelOne_antidiagonal m]
  exact sum_divisorsAntidiagonal_ite_dvd_int (NeZero.ne n) m fun d j ↦
    (d : ℂ) ^ (k - 1) * (UpperHalfPlane.laurentQExpansion 1 f).coeff j

/-- The constant Laurent coefficient is the divisor sum over `n`; this is the `m = 0` edge
case of the full integer-index formula. -/
theorem IsWeakForm.laurentQExpansion_coeff_zero_heckeSlashLevelOne
    {k : ℤ} {n : ℕ} [NeZero n] {f : ℍ → ℂ} (hf : IsWeakForm ⊤ k f) :
    (UpperHalfPlane.laurentQExpansion 1 (_root_.TauCeti.heckeSlashLevelOne k n f)).coeff 0 =
      ∑ d ∈ n.divisors, (d : ℂ) ^ (k - 1) *
        (UpperHalfPlane.laurentQExpansion 1 f).coeff 0 := by
  simpa using hf.laurentQExpansion_coeff_heckeSlashLevelOne (n := n) 0

/-- The determinant-one Hecke slash sum is the identity on functions. -/
@[simp] theorem heckeSlashLevelOne_one (k : ℤ) (f : ℍ → ℂ) :
    _root_.TauCeti.heckeSlashLevelOne k 1 f = f := by
  rw [_root_.TauCeti.heckeSlashLevelOne_eq_sum_heckeSlashUpperTri_slash,
    Nat.divisorsAntidiagonal_one]
  simp

private theorem sum_divisorsAntidiagonal_mul_of_coprime {M : Type*} [AddCommMonoid M]
    {m n : ℕ} (hmn : m.Coprime n) (F : ℕ → ℕ → M) :
    (∑ z ∈ (m * n).divisorsAntidiagonal, F z.1 z.2) =
      ∑ x ∈ m.divisorsAntidiagonal, ∑ y ∈ n.divisorsAntidiagonal,
        F (x.1 * y.1) (x.2 * y.2) := by
  rw [Nat.sum_divisorsAntidiagonal, hmn.divisors_mul, Finset.sum_map]
  change (∑ p ∈ (m.divisors ×ˢ n.divisors).attach,
    F (p.val.1 * p.val.2) (m * n / (p.val.1 * p.val.2))) = _
  refine (Finset.sum_attach (m.divisors ×ˢ n.divisors)
    (fun p ↦ F (p.1 * p.2) (m * n / (p.1 * p.2)))).trans ?_
  rw [Finset.sum_product]
  change (∑ x ∈ m.divisors, ∑ y ∈ n.divisors,
    F (x * y) (m * n / (x * y))) = _
  rw [Nat.sum_divisorsAntidiagonal
    (f := fun a b ↦ ∑ y ∈ n.divisorsAntidiagonal, F (a * y.1) (b * y.2))]
  apply Finset.sum_congr rfl
  intro x hx
  rw [Nat.sum_divisorsAntidiagonal (f := fun a b ↦ F (x * a) (m / x * b))]
  apply Finset.sum_congr rfl
  intro y hy
  apply congrArg (F (x * y))
  have hxd := Nat.dvd_of_mem_divisors hx
  have hyd := Nat.dvd_of_mem_divisors hy
  have hnum : m * n = (x * y) * (m / x * (n / y)) := by
    calc
      m * n = (x * (m / x)) * (y * (n / y)) := by
        rw [Nat.mul_div_cancel' hxd, Nat.mul_div_cancel' hyd]
      _ = (x * y) * (m / x * (n / y)) := by ring
  rw [hnum, Nat.mul_div_cancel_left _
    (Nat.mul_pos (Nat.pos_of_mem_divisors hx) (Nat.pos_of_mem_divisors hy))]

private theorem heckeSlashUpperTri_finset_sum {ι : Type*} {k : ℤ} {p : ℕ} (s : Finset ι)
    (F : ι → ℍ → ℂ) :
    heckeSlashUpperTri k p (∑ i ∈ s, F i) =
      ∑ i ∈ s, heckeSlashUpperTri k p (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [ha, ih]

private theorem slash_scaleRep_slash_T {k : ℤ} {d : ℕ} [NeZero d] {f : ℍ → ℂ}
    (hT : f ∣[k] (mapGL ℚ ModularGroup.T : GL (Fin 2) ℚ) = f) :
    (f ∣[k] (scaleRep d : GL (Fin 2) ℚ)) ∣[k]
        (mapGL ℚ ModularGroup.T : GL (Fin 2) ℚ) =
      f ∣[k] (scaleRep d : GL (Fin 2) ℚ) := by
  have hTpow : f ∣[k] (mapGL ℚ (ModularGroup.T ^ d) : GL (Fin 2) ℚ) = f := by
    rw [ModularForm.rat_slash_mapGL, map_pow, ← zpow_natCast]
    exact slash_zpow_eq_self_of_slash_eq k f
      (by rwa [ModularForm.rat_slash_mapGL] at hT) d
  have hmat : scaleRep d * (mapGL ℚ ModularGroup.T : GL (Fin 2) ℚ) =
      mapGL ℚ (ModularGroup.T ^ d) * scaleRep d := by
    rw [show (mapGL ℚ ModularGroup.T : GL (Fin 2) ℚ) =
        mapGL ℚ (ModularGroup.T ^ (1 : ℕ)) by rw [pow_one],
      ModularGroup.mapGL_T_pow_eq_upperRightHom,
      ModularGroup.mapGL_T_pow_eq_upperRightHom]
    apply Units.ext
    rw [Units.val_mul, Units.val_mul, coe_scaleRep d (Nat.pos_of_neZero d)]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.GeneralLinearGroup.upperRightHom_apply]
  rw [← SlashAction.slash_mul, hmat, SlashAction.slash_mul, hTpow]

private theorem scaleRep_mul (a b : ℕ) [NeZero a] [NeZero b] :
    (scaleRep a : GL (Fin 2) ℚ) * scaleRep b = scaleRep (a * b) := by
  rw [scaleRep_def, scaleRep_def, scaleRep_def,
    natDiagGL_mul 2 ![a, 1] ![b, 1]
      (fun i ↦ by fin_cases i <;> simp [Nat.pos_of_neZero])
      (fun i ↦ by fin_cases i <;> simp [Nat.pos_of_neZero])]
  congr 1
  ext i
  fin_cases i <;> simp

private theorem heckeSlashUpperTri_slash_scaleRep_self {k : ℤ} {p : ℕ} [NeZero p]
    {f : ℍ → ℂ} (hT : f ∣[k] (mapGL ℚ ModularGroup.T : GL (Fin 2) ℚ) = f) :
    heckeSlashUpperTri k p (f ∣[k] (scaleRep p : GL (Fin 2) ℚ)) =
      (p : ℂ) ^ (k - 1) • f := by
  have hp : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
  have hTpow (q : ℕ) :
      f ∣[k] (mapGL ℚ (ModularGroup.T ^ q) : GL (Fin 2) ℚ) = f := by
    rw [ModularForm.rat_slash_mapGL, map_pow, ← zpow_natCast]
    exact slash_zpow_eq_self_of_slash_eq k f
      (by rwa [ModularForm.rat_slash_mapGL] at hT) q
  have hmat : upperTriRep p ⟨0, hp⟩ * scaleRep p =
      (natDiagGL 2 ![p, p] : GL (Fin 2) ℚ) := by
    apply Units.ext
    rw [Units.val_mul, coe_upperTriRep, coe_scaleRep p hp,
      natDiagGL_coe 2 ![p, p] (fun i ↦ by fin_cases i <;> exact hp)]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  rw [heckeSlashUpperTri_def]
  calc
    _ = ∑ _ : Fin p, (p : ℂ) ^ (k - 2) • f := by
      apply Finset.sum_congr rfl
      intro b _
      rw [← SlashAction.slash_mul,
        scaleRep_mul_upperTriRep p hp b (q := b) (r := 0) hp
          (by simpa only [Nat.add_zero] using Nat.mul_comm p (b : ℕ))]
      rw [SlashAction.slash_mul, hTpow, hmat,
        ModularForm.rat_slash_natDiagGL_const]
    _ = _ := by
      ext τ
      rw [Finset.sum_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      change p • ((p : ℂ) ^ (k - 2) * f τ) = (p : ℂ) ^ (k - 1) * f τ
      rw [nsmul_eq_mul]
      change (p : ℂ) * ((p : ℂ) ^ (k - 2) * f τ) = (p : ℂ) ^ (k - 1) * f τ
      rw [show k - 1 = 1 + (k - 2) by omega,
        zpow_add₀ (by exact_mod_cast (NeZero.ne p : p ≠ 0))]
      simp [mul_assoc]

private theorem heckeSlashUpperTri_slash_scaleRep_mul_self {k : ℤ} {p d : ℕ}
    [NeZero p] [NeZero d] {f : ℍ → ℂ}
    (hT : f ∣[k] (mapGL ℚ ModularGroup.T : GL (Fin 2) ℚ) = f) :
    heckeSlashUpperTri k p (f ∣[k] (scaleRep (d * p) : GL (Fin 2) ℚ)) =
      (p : ℂ) ^ (k - 1) • (f ∣[k] (scaleRep d : GL (Fin 2) ℚ)) := by
  rw [← scaleRep_mul d p, SlashAction.slash_mul]
  exact heckeSlashUpperTri_slash_scaleRep_self (slash_scaleRep_slash_T hT)

private theorem prime_exceptional_range_term {k : ℤ} {p q : ℕ} [NeZero p]
    (i : ℕ) {f : ℍ → ℂ}
    (hT : f ∣[k] (mapGL ℚ ModularGroup.T : GL (Fin 2) ℚ) = f) :
    heckeSlashUpperTri k p
        (heckeSlashUpperTri k q f ∣[k] (scaleRep (p ^ (i + 1)) : GL (Fin 2) ℚ)) =
      (p : ℂ) ^ (k - 1) •
        (heckeSlashUpperTri k q f ∣[k] (scaleRep (p ^ i) : GL (Fin 2) ℚ)) := by
  rw [pow_succ]
  exact heckeSlashUpperTri_slash_scaleRep_mul_self
    (heckeSlashUpperTri_slash_T k q f hT)

private theorem slash_scaleRep_pow_succ {k : ℤ} {p q : ℕ} [NeZero p]
    (i : ℕ) (f : ℍ → ℂ) :
    (heckeSlashUpperTri k q f ∣[k] (scaleRep (p ^ i) : GL (Fin 2) ℚ)) ∣[k]
        (scaleRep p : GL (Fin 2) ℚ) =
      heckeSlashUpperTri k q f ∣[k] (scaleRep (p ^ (i + 1)) : GL (Fin 2) ℚ) := by
  rw [← SlashAction.slash_mul, scaleRep_mul, pow_succ]

private theorem divisorsAntidiagonal_prime {p : ℕ} (hp : p.Prime) :
    p.divisorsAntidiagonal = {(1, p), (p, 1)} := by
  rw [show p = p ^ 1 by simp, Nat.divisorsAntidiagonal_prime_pow hp 1]
  ext x
  simp only [Finset.mem_map, Finset.HasAntidiagonal.mem_antidiagonal,
    Embedding.coe_prodMap, Embedding.coeFn_mk, Prod.exists, Prod.map_apply,
    Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨a, b, hab, rfl⟩
    have h : (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) := by omega
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  · rintro (rfl | rfl)
    · exact ⟨0, 1, by omega, by simp⟩
    · exact ⟨1, 0, by omega, by simp⟩

private theorem divisorsAntidiagonal_prime_sq {p : ℕ} (hp : p.Prime) :
    (p ^ 2).divisorsAntidiagonal = {(1, p ^ 2), (p, p), (p ^ 2, 1)} := by
  rw [Nat.divisorsAntidiagonal_prime_pow hp 2]
  ext x
  simp only [Finset.mem_map, Finset.HasAntidiagonal.mem_antidiagonal,
    Embedding.coe_prodMap, Embedding.coeFn_mk, Prod.exists, Prod.map_apply,
    Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨a, b, hab, rfl⟩
    have h : (a = 0 ∧ b = 2) ∨ (a = 1 ∧ b = 1) ∨ (a = 2 ∧ b = 0) := by omega
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  · rintro (rfl | rfl | rfl)
    · exact ⟨0, 2, by omega, by simp⟩
    · exact ⟨1, 1, by omega, by simp⟩
    · exact ⟨2, 0, by omega, by simp⟩

private theorem sum_divisorsAntidiagonal_prime_pow {M : Type*} [AddCommMonoid M]
    {p : ℕ} (hp : p.Prime) (r : ℕ) (F : ℕ → ℕ → M) :
    (∑ z ∈ (p ^ r).divisorsAntidiagonal, F z.1 z.2) =
      ∑ i ∈ Finset.range (r + 1), F (p ^ i) (p ^ (r - i)) := by
  rw [Nat.divisorsAntidiagonal_prime_pow hp r, Finset.sum_map]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp

private theorem heckeSlashLevelOne_prime_pow_eq_sum_range {k : ℤ} {p : ℕ}
    (hp : p.Prime) (r : ℕ) [NeZero (p ^ r)] (f : ℍ → ℂ) :
    _root_.TauCeti.heckeSlashLevelOne k (p ^ r) f =
      ∑ i ∈ Finset.range (r + 1),
        heckeSlashUpperTri k (p ^ (r - i)) f ∣[k]
          (scaleRep (p ^ i) : GL (Fin 2) ℚ) := by
  rw [_root_.TauCeti.heckeSlashLevelOne_eq_sum_heckeSlashUpperTri_slash]
  simp_rw [← scaleRep_def]
  exact sum_divisorsAntidiagonal_prime_pow hp r (fun a d ↦
    heckeSlashUpperTri k d f ∣[k] (scaleRep a : GL (Fin 2) ℚ))

/-- At coprime indices, the level-one Hecke slash sums multiply. -/
theorem IsWeakForm.heckeSlashLevelOne_mul_of_coprime {k : ℤ} {m n : ℕ}
    [NeZero m] [NeZero n] {f : ℍ → ℂ} (hf : IsWeakForm ⊤ k f) (hmn : m.Coprime n) :
    _root_.TauCeti.heckeSlashLevelOne k m
        (_root_.TauCeti.heckeSlashLevelOne k n f) =
      _root_.TauCeti.heckeSlashLevelOne k (m * n) f := by
  classical
  have hfT : f ∣[k] (mapGL ℚ ModularGroup.T : GL (Fin 2) ℚ) = f := by
    rw [ModularForm.rat_slash_mapGL]
    exact hf.slash_eq ModularGroup.T (Subgroup.mem_top _)
  rw [_root_.TauCeti.heckeSlashLevelOne_eq_sum_heckeSlashUpperTri_slash,
    _root_.TauCeti.heckeSlashLevelOne_eq_sum_heckeSlashUpperTri_slash,
    _root_.TauCeti.heckeSlashLevelOne_eq_sum_heckeSlashUpperTri_slash]
  simp_rw [heckeSlashUpperTri_finset_sum, SlashAction.sum_slash]
  calc
    _ = ∑ x ∈ m.divisorsAntidiagonal, ∑ y ∈ n.divisorsAntidiagonal,
        heckeSlashUpperTri k (x.2 * y.2) f ∣[k]
          (natDiagGL 2 ![x.1 * y.1, 1] : GL (Fin 2) ℚ) := by
      apply Finset.sum_congr rfl
      intro x hx
      apply Finset.sum_congr rfl
      intro y hy
      have hx2 : x.2 ∣ m :=
        Nat.dvd_of_mem_divisors (Nat.snd_mem_divisors_of_mem_antidiagonal hx)
      have hy1 : y.1 ∣ n :=
        Nat.dvd_of_mem_divisors (Nat.fst_mem_divisors_of_mem_antidiagonal hy)
      have hcop : y.1.Coprime x.2 :=
        (hmn.coprime_dvd_left hx2).coprime_dvd_right hy1 |>.symm
      have hUT : heckeSlashUpperTri k y.2 f ∣[k]
          (mapGL ℚ ModularGroup.T : GL (Fin 2) ℚ) = heckeSlashUpperTri k y.2 f :=
        heckeSlashUpperTri_slash_T k y.2 f hfT
      rw [← scaleRep_def y.1, ← scaleRep_def x.1]
      rw [heckeSlashUpperTri_slash_scaleRep_comm (k := k) (p := x.2) (d := y.1) hcop hUT,
        heckeSlashUpperTri_heckeSlashUpperTri, ← SlashAction.slash_mul]
      rw [scaleRep_def, scaleRep_def,
        natDiagGL_mul 2 ![y.1, 1] ![x.1, 1]
          (fun i ↦ by fin_cases i <;>
            simp [Nat.pos_of_mem_divisors (Nat.fst_mem_divisors_of_mem_antidiagonal hy)])
          (fun i ↦ by fin_cases i <;>
            simp [Nat.pos_of_mem_divisors (Nat.fst_mem_divisors_of_mem_antidiagonal hx)])]
      have hv : ![y.1, 1] * ![x.1, 1] = ![x.1 * y.1, 1] := by
        ext i
        fin_cases i <;> simp [mul_comm]
      rw [hv, Nat.mul_comm y.2 x.2]
    _ = _ := (sum_divisorsAntidiagonal_mul_of_coprime hmn
      (fun a d ↦ heckeSlashUpperTri k d f ∣[k]
        (natDiagGL 2 ![a, 1] : GL (Fin 2) ℚ))).symm

/-- The first prime recursion on the full weak space. -/
theorem IsWeakForm.heckeSlashLevelOne_prime_mul_self {k : ℤ} (p : ℕ) [Fact p.Prime]
    {f : ℍ → ℂ} (hf : IsWeakForm ⊤ k f) :
    _root_.TauCeti.heckeSlashLevelOne k p
        (_root_.TauCeti.heckeSlashLevelOne k p f) =
      _root_.TauCeti.heckeSlashLevelOne k (p ^ 2) f + (p : ℂ) ^ (k - 1) • f := by
  have hp : p.Prime := Fact.out
  have hfT : f ∣[k] (mapGL ℚ ModularGroup.T : GL (Fin 2) ℚ) = f := by
    rw [ModularForm.rat_slash_mapGL]
    exact hf.slash_eq ModularGroup.T (Subgroup.mem_top _)
  rw [_root_.TauCeti.heckeSlashLevelOne_eq_sum_heckeSlashUpperTri_slash,
    _root_.TauCeti.heckeSlashLevelOne_eq_sum_heckeSlashUpperTri_slash,
    _root_.TauCeti.heckeSlashLevelOne_eq_sum_heckeSlashUpperTri_slash,
    divisorsAntidiagonal_prime hp, divisorsAntidiagonal_prime_sq hp]
  simp_rw [heckeSlashUpperTri_finset_sum, SlashAction.sum_slash]
  simp only [Finset.mem_singleton, Prod.mk.injEq, hp.ne_one, and_false,
    not_false_eq_true, Finset.sum_insert, natDiagGL_one_one, SlashAction.slash_one,
    heckeSlashUpperTri_heckeSlashUpperTri, Finset.sum_singleton, heckeSlashUpperTri_one,
    mul_one, ← SlashAction.slash_mul]
  rw [← scaleRep_def p, heckeSlashUpperTri_slash_scaleRep_self hfT, scaleRep_def]
  rw [natDiagGL_mul 2 ![p, 1] ![p, 1]
    (fun i ↦ by fin_cases i <;> simp [hp.pos])
    (fun i ↦ by fin_cases i <;> simp [hp.pos])]
  have hv : ![p, 1] * ![p, 1] = ![p ^ 2, 1] := by
    ext i
    fin_cases i <;> simp [pow_two]
  rw [hv]
  have h₁ : (1, p ^ 2) ≠ (p, p) := by
    intro h
    exact hp.ne_one (congrArg Prod.fst h).symm
  have h₂ : (1, p ^ 2) ≠ (p ^ 2, 1) := by
    intro h
    have hfst := congrArg Prod.fst h
    nlinarith [hp.two_le]
  have h₃ : (p, p) ≠ (p ^ 2, 1) := by
    intro h
    exact hp.ne_one (congrArg Prod.snd h)
  rw [Finset.sum_insert (by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨h₁, h₂⟩),
    Finset.sum_insert (by simpa only [Finset.mem_singleton] using h₃),
    Finset.sum_singleton]
  simp only [heckeSlashUpperTri_one, pow_two]
  rw [show ![1, 1] = (fun _ : Fin 2 ↦ 1) by
    ext i
    fin_cases i <;> rfl]
  rw [natDiagGL_one 2, SlashAction.slash_one]
  exact add_right_comm (_ : ℍ → ℂ) _ _

/-- The prime-power recursion on the full level-one weak space. -/
theorem IsWeakForm.heckeSlashLevelOne_prime_mul_pow_succ {k : ℤ} (p r : ℕ)
    [Fact p.Prime] {f : ℍ → ℂ} (hf : IsWeakForm ⊤ k f) :
    _root_.TauCeti.heckeSlashLevelOne k p
        (_root_.TauCeti.heckeSlashLevelOne k (p ^ (r + 1)) f) =
      _root_.TauCeti.heckeSlashLevelOne k (p ^ (r + 2)) f +
        (p : ℂ) ^ (k - 1) •
          _root_.TauCeti.heckeSlashLevelOne k (p ^ r) f := by
  have hp : p.Prime := Fact.out
  have hfT : f ∣[k] (mapGL ℚ ModularGroup.T : GL (Fin 2) ℚ) = f := by
    rw [ModularForm.rat_slash_mapGL]
    exact hf.slash_eq ModularGroup.T (Subgroup.mem_top _)
  rw [heckeSlashLevelOne_prime_pow_eq_sum_range hp (r + 1)]
  rw [_root_.TauCeti.heckeSlashLevelOne_eq_sum_heckeSlashUpperTri_slash,
    divisorsAntidiagonal_prime hp]
  simp_rw [heckeSlashUpperTri_finset_sum, SlashAction.sum_slash]
  rw [heckeSlashLevelOne_prime_pow_eq_sum_range hp (r + 2),
    heckeSlashLevelOne_prime_pow_eq_sum_range hp r]
  simp only [Finset.mem_singleton, Prod.mk.injEq, hp.ne_one, and_false,
    not_false_eq_true, Finset.sum_insert, natDiagGL_one_one, SlashAction.slash_one,
    Finset.sum_singleton, heckeSlashUpperTri_one]
  have hfirst :
      (∑ x ∈ Finset.range (r + 1 + 1),
        heckeSlashUpperTri k p
          (heckeSlashUpperTri k (p ^ (r + 1 - x)) f ∣[k]
            (scaleRep (p ^ x) : GL (Fin 2) ℚ))) =
        heckeSlashUpperTri k (p ^ (r + 2)) f +
          (p : ℂ) ^ (k - 1) •
            ∑ i ∈ Finset.range (r + 1),
              heckeSlashUpperTri k (p ^ (r - i)) f ∣[k]
                (scaleRep (p ^ i) : GL (Fin 2) ℚ) := by
    have hzero : heckeSlashUpperTri k p
        (heckeSlashUpperTri k (p ^ (r + 1 - 0)) f ∣[k]
          (scaleRep (p ^ 0) : GL (Fin 2) ℚ)) =
        heckeSlashUpperTri k (p ^ (r + 2)) f := by
      simp [scaleRep_def, pow_succ, mul_comm]
    have htail :
        (∑ i ∈ Finset.range (r + 1),
          heckeSlashUpperTri k p
            (heckeSlashUpperTri k (p ^ (r + 1 - (i + 1))) f ∣[k]
              (scaleRep (p ^ (i + 1)) : GL (Fin 2) ℚ))) =
          (p : ℂ) ^ (k - 1) •
            ∑ i ∈ Finset.range (r + 1),
              heckeSlashUpperTri k (p ^ (r - i)) f ∣[k]
                (scaleRep (p ^ i) : GL (Fin 2) ℚ) := by
      rw [Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      have hsub : r + 1 - (i + 1) = r - i := by
        have := Finset.mem_range.mp hi
        omega
      rw [hsub]
      exact prime_exceptional_range_term i hfT
    rw [Finset.sum_range_succ', htail, hzero, add_comm]
  have hsecond :
      (∑ x ∈ Finset.range (r + 1 + 1),
        (heckeSlashUpperTri k (p ^ (r + 1 - x)) f ∣[k]
          (scaleRep (p ^ x) : GL (Fin 2) ℚ)) ∣[k]
            (natDiagGL 2 ![p, 1] : GL (Fin 2) ℚ)) =
        ∑ x ∈ Finset.range (r + 1 + 1),
          heckeSlashUpperTri k (p ^ (r + 2 - (x + 1))) f ∣[k]
            (scaleRep (p ^ (x + 1)) : GL (Fin 2) ℚ) := by
    apply Finset.sum_congr rfl
    intro i hi
    have hsub : r + 2 - (i + 1) = r + 1 - i := by
      have := Finset.mem_range.mp hi
      omega
    rw [hsub]
    simpa only [scaleRep_def] using
      (slash_scaleRep_pow_succ (k := k) (p := p) (q := p ^ (r + 1 - i)) i f)
  have hmain :
      (∑ i ∈ Finset.range (r + 2 + 1),
        heckeSlashUpperTri k (p ^ (r + 2 - i)) f ∣[k]
          (scaleRep (p ^ i) : GL (Fin 2) ℚ)) =
        (∑ i ∈ Finset.range (r + 1 + 1),
          heckeSlashUpperTri k (p ^ (r + 2 - (i + 1))) f ∣[k]
            (scaleRep (p ^ (i + 1)) : GL (Fin 2) ℚ)) +
          heckeSlashUpperTri k (p ^ (r + 2)) f := by
    rw [Finset.sum_range_succ']
    simp [scaleRep_def]
  rw [hfirst, hsecond, hmain]
  abel

private noncomputable def weakFormSpace (k : ℤ) : Submodule ℂ (ℍ → ℂ) where
  carrier := {f | IsWeakForm ⊤ k f}
  zero_mem' := isWeakForm_zero
  add_mem' hf hg := hf.add hg
  smul_mem' c _ hf := hf.smul c

private noncomputable def weakHeckeEnd (k : ℤ) (n : ℕ) [NeZero n] :
    Module.End ℂ (weakFormSpace k) where
  toFun f := ⟨_root_.TauCeti.heckeSlashLevelOne k n f, f.property.heckeSlashLevelOne⟩
  map_add' f g := Subtype.ext (_root_.TauCeti.heckeSlashLevelOne_add k n f g)
  map_smul' c f := Subtype.ext (_root_.TauCeti.heckeSlashLevelOne_smul k n c f)

private theorem weakHeckeEnd_prime_pow_recurrence {k : ℤ} (p r : ℕ) [Fact p.Prime] :
    weakHeckeEnd k (p ^ (r + 2)) =
      weakHeckeEnd k p * weakHeckeEnd k (p ^ (r + 1)) -
        ((p : ℂ) ^ (k - 1) • 1) * weakHeckeEnd k (p ^ r) := by
  apply LinearMap.ext
  rintro ⟨f, hf⟩
  apply Subtype.ext
  change _root_.TauCeti.heckeSlashLevelOne k (p ^ (r + 2)) f =
    _root_.TauCeti.heckeSlashLevelOne k p
      (_root_.TauCeti.heckeSlashLevelOne k (p ^ (r + 1)) f) -
      (p : ℂ) ^ (k - 1) • _root_.TauCeti.heckeSlashLevelOne k (p ^ r) f
  rw [eq_sub_iff_add_eq]
  exact (hf.heckeSlashLevelOne_prime_mul_pow_succ p r).symm

private theorem weakHeckeEnd_prime_pow_mul {k : ℤ} (p : ℕ) [Fact p.Prime]
    {r s : ℕ} (hrs : r ≤ s) :
    weakHeckeEnd k (p ^ r) * weakHeckeEnd k (p ^ s) =
      ∑ i ∈ Finset.range (r + 1),
        (((p : ℂ) ^ (k - 1) • (1 : Module.End ℂ (weakFormSpace k))) ^ i) *
          weakHeckeEnd k (p ^ (r + s - 2 * i)) := by
  refine TauCeti.linearRec₂_mul_eq_sum_pow_mul
    (R := Module.End ℂ (weakFormSpace k))
    (D := weakHeckeEnd k p)
    (S := (p : ℂ) ^ (k - 1) • 1)
    (d := fun t ↦ weakHeckeEnd k (p ^ t)) ?_ ?_ ?_ ?_ hrs
  · apply LinearMap.ext
    intro f
    apply Subtype.ext
    simp [weakHeckeEnd, heckeSlashLevelOne_one]
  · simp
  · exact Commute.smul_right (Commute.one_right _) _
  · exact fun r ↦ weakHeckeEnd_prime_pow_recurrence (k := k) p r

private theorem smul_one_pow_apply {k : ℤ} (c : ℂ) (i : ℕ) (f : weakFormSpace k) :
    ((c • (1 : Module.End ℂ (weakFormSpace k))) ^ i) f = c ^ i • f := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ, mul_apply_eq_comp, LinearMap.smul_apply, one_apply_eq_self,
      map_smul, ih, smul_smul, pow_succ]
    rw [mul_comm]

/-- The full product table at one prime on the level-one weak space. -/
theorem IsWeakForm.heckeSlashLevelOne_prime_pow_mul {k : ℤ} (p : ℕ) [Fact p.Prime]
    {r s : ℕ} {f : ℍ → ℂ} (hf : IsWeakForm ⊤ k f) (hrs : r ≤ s) :
    _root_.TauCeti.heckeSlashLevelOne k (p ^ r)
        (_root_.TauCeti.heckeSlashLevelOne k (p ^ s) f) =
      ∑ i ∈ Finset.range (r + 1), ((p : ℂ) ^ (k - 1)) ^ i •
        _root_.TauCeti.heckeSlashLevelOne k (p ^ (r + s - 2 * i)) f := by
  have h := congrArg (fun T : Module.End ℂ (weakFormSpace k) ↦ T ⟨f, hf⟩)
    (weakHeckeEnd_prime_pow_mul (k := k) p hrs)
  simpa [weakHeckeEnd, Finset.sum_apply, mul_apply_eq_comp, Function.comp_apply,
    smul_one_pow_apply] using
    congrArg Subtype.val h

private noncomputable def weakHeckePrimeEnd (k : ℤ) (p : {p : ℕ // p.Prime}) :
    Module.End ℂ (weakFormSpace k) := by
  letI : NeZero p.val := ⟨p.property.ne_zero⟩
  exact weakHeckeEnd k p.val

private theorem weakHeckePrimeEnd_commute (k : ℤ) (p q : {p : ℕ // p.Prime}) :
    Commute (weakHeckePrimeEnd k p) (weakHeckePrimeEnd k q) := by
  let _ : NeZero p.val := ⟨p.property.ne_zero⟩
  let _ : NeZero q.val := ⟨q.property.ne_zero⟩
  rw [Commute]
  apply LinearMap.ext
  rintro ⟨f, hf⟩
  apply Subtype.ext
  change _root_.TauCeti.heckeSlashLevelOne k p.val
      (_root_.TauCeti.heckeSlashLevelOne k q.val f) =
    _root_.TauCeti.heckeSlashLevelOne k q.val
      (_root_.TauCeti.heckeSlashLevelOne k p.val f)
  by_cases hpq : p.val = q.val
  · have : p = q := Subtype.ext hpq
    subst q
    rfl
  · have hcop : p.val.Coprime q.val :=
      (Nat.coprime_primes p.property q.property).mpr hpq
    calc
      _ = _root_.TauCeti.heckeSlashLevelOne k (p.val * q.val) f :=
        hf.heckeSlashLevelOne_mul_of_coprime hcop
      _ = _root_.TauCeti.heckeSlashLevelOne k (q.val * p.val) f := by
        congr 1
        exact Nat.mul_comm p.val q.val
      _ = _ := (hf.heckeSlashLevelOne_mul_of_coprime hcop.symm).symm

private noncomputable def weakHeckeGeneratorSet (k : ℤ) :
    Set (Module.End ℂ (weakFormSpace k)) :=
  Set.range (weakHeckePrimeEnd k) ∪
    Set.range fun c : ℂ ↦ c • (1 : Module.End ℂ (weakFormSpace k))

private theorem weakHeckeGeneratorSet_pairwise (k : ℤ) :
    (weakHeckeGeneratorSet k).Pairwise Commute := by
  rintro x (⟨p, rfl⟩ | ⟨c, rfl⟩) y (⟨q, rfl⟩ | ⟨d, rfl⟩) _
  · exact weakHeckePrimeEnd_commute k p q
  · exact Commute.smul_right (Commute.one_right _) _
  · exact Commute.smul_left (Commute.one_left _) _
  · exact (Commute.refl (1 : Module.End ℂ (weakFormSpace k))).smul_left c |>.smul_right d

private noncomputable def weakHeckeCommRing (k : ℤ) :
    Subring (Module.End ℂ (weakFormSpace k)) :=
  Subring.closure (weakHeckeGeneratorSet k)

private noncomputable instance (k : ℤ) : IsMulCommutative (weakHeckeCommRing k) :=
  Subring.isMulCommutative_closure (weakHeckeGeneratorSet_pairwise k)

private theorem weakHeckeCommRing_coe_sum {ι : Type*} (k : ℤ) (s : Finset ι)
    (F : ι → weakHeckeCommRing k) :
    ((∑ i ∈ s, F i : weakHeckeCommRing k) : Module.End ℂ (weakFormSpace k)) =
      ∑ i ∈ s, (F i : Module.End ℂ (weakFormSpace k)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [ha, ih]

private theorem weakHeckeCommRing_coe_nsmul (k : ℤ) (n : ℕ) (T : weakHeckeCommRing k) :
    ((n • T : weakHeckeCommRing k) : Module.End ℂ (weakFormSpace k)) =
      n • (T : Module.End ℂ (weakFormSpace k)) := by
  rfl

private theorem weakHeckeEnd_one (k : ℤ) :
    weakHeckeEnd k 1 = 1 := by
  apply LinearMap.ext
  intro f
  apply Subtype.ext
  simp [weakHeckeEnd, heckeSlashLevelOne_one]

private theorem weakHeckeEnd_prime_pow_mem (k : ℤ) {p : ℕ} [NeZero p]
    (hp : p.Prime) (r : ℕ) : weakHeckeEnd k (p ^ r) ∈ weakHeckeCommRing k := by
  let _ : Fact p.Prime := ⟨hp⟩
  induction r using Nat.twoStepInduction with
  | zero =>
      convert Subring.one_mem (weakHeckeCommRing k) using 1
      simpa only [pow_zero] using weakHeckeEnd_one k
  | one =>
      have hmem : weakHeckePrimeEnd k ⟨p, hp⟩ ∈ weakHeckeCommRing k :=
        Subring.subset_closure (Or.inl ⟨⟨p, hp⟩, rfl⟩)
      simpa [weakHeckePrimeEnd] using hmem
  | more r hr hr1 =>
      rw [weakHeckeEnd_prime_pow_recurrence (k := k) p r]
      apply Subring.sub_mem
      · have hmem : weakHeckePrimeEnd k ⟨p, hp⟩ ∈ weakHeckeCommRing k :=
          Subring.subset_closure (Or.inl ⟨⟨p, hp⟩, rfl⟩)
        have hprime : weakHeckeEnd k p ∈ weakHeckeCommRing k := by
          simpa [weakHeckePrimeEnd] using hmem
        exact Subring.mul_mem _ hprime hr1
      · apply Subring.mul_mem
        · apply Subring.subset_closure
          exact Or.inr ⟨(p : ℂ) ^ (k - 1), rfl⟩
        · exact hr

private noncomputable def weakHeckeBlock (k : ℤ) (p r : ℕ) :
    weakHeckeCommRing k :=
  if hp : p.Prime then by
    let _ : NeZero p := ⟨hp.ne_zero⟩
    exact ⟨weakHeckeEnd k (p ^ r), weakHeckeEnd_prime_pow_mem k hp r⟩
  else 1

@[simp]
private theorem weakHeckeBlock_coe_of_prime (k : ℤ) {p : ℕ} (hp : p.Prime) (r : ℕ) :
    let _ : NeZero p := ⟨hp.ne_zero⟩
    ((weakHeckeBlock k p r : weakHeckeCommRing k) :
      Module.End ℂ (weakFormSpace k)) = weakHeckeEnd k (p ^ r) := by
  let _ : NeZero p := ⟨hp.ne_zero⟩
  simp [weakHeckeBlock, hp]

private noncomputable def weakHeckeEndOfNe (k : ℤ) (n : ℕ) (hn : n ≠ 0) :
    Module.End ℂ (weakFormSpace k) :=
  @weakHeckeEnd k n ⟨hn⟩

private theorem weakHeckePrimePowerProd_coe (k : ℤ) (n : ℕ) (hn : n ≠ 0) :
    ((TauCeti.Nat.primePowerProd (weakHeckeBlock k) n : weakHeckeCommRing k) :
      Module.End ℂ (weakFormSpace k)) = weakHeckeEndOfNe k n hn := by
  induction n using Nat.recOnPrimePow with
  | zero => exact (hn rfl).elim
  | one => simpa [weakHeckeEndOfNe] using (weakHeckeEnd_one k).symm
  | prime_pow_mul a p r hp hpa hr ih =>
      let _ : NeZero p := ⟨hp.ne_zero⟩
      have ha : a ≠ 0 := by
        rintro rfl
        exact hpa (dvd_zero p)
      let _ : NeZero a := ⟨ha⟩
      have hcop : Nat.Coprime (p ^ r) a :=
        (hp.coprime_iff_not_dvd.mpr hpa).pow_left r
      rw [TauCeti.Nat.primePowerProd_mul_of_coprime (weakHeckeBlock k) hcop
        (fun _ _ _ _ _ ↦ Commute.all _ _)]
      rw [TauCeti.Nat.primePowerProd_prime_pow (weakHeckeBlock k) hp hr.ne']
      change (weakHeckeBlock k p r : Module.End ℂ (weakFormSpace k)) *
          (TauCeti.Nat.primePowerProd (weakHeckeBlock k) a : weakHeckeCommRing k) = _
      rw [weakHeckeBlock_coe_of_prime k hp r, ih ha]
      apply LinearMap.ext
      rintro ⟨f, hf⟩
      apply Subtype.ext
      exact hf.heckeSlashLevelOne_mul_of_coprime hcop

private noncomputable def weakHeckeScalarBlock (k : ℤ) (p r : ℕ) :
    weakHeckeCommRing k :=
  ⟨((p ^ r : ℕ) : ℂ) ^ (k - 2) • (1 : Module.End ℂ (weakFormSpace k)),
    Subring.subset_closure (Or.inr ⟨((p ^ r : ℕ) : ℂ) ^ (k - 2), rfl⟩)⟩

private theorem weakHeckeScalarPrimePowerProd_coe (k : ℤ) (n : ℕ) (hn : n ≠ 0) :
    ((TauCeti.Nat.primePowerProd (weakHeckeScalarBlock k) n : weakHeckeCommRing k) :
      Module.End ℂ (weakFormSpace k)) =
        (n : ℂ) ^ (k - 2) • (1 : Module.End ℂ (weakFormSpace k)) := by
  induction n using Nat.recOnPrimePow with
  | zero => exact (hn rfl).elim
  | one => simp
  | prime_pow_mul a p r hp hpa hr ih =>
      have ha : a ≠ 0 := by
        rintro rfl
        exact hpa (dvd_zero p)
      have hcop : Nat.Coprime (p ^ r) a :=
        (hp.coprime_iff_not_dvd.mpr hpa).pow_left r
      rw [TauCeti.Nat.primePowerProd_mul_of_coprime (weakHeckeScalarBlock k) hcop
        (fun _ _ _ _ _ ↦ Commute.all _ _)]
      rw [TauCeti.Nat.primePowerProd_prime_pow (weakHeckeScalarBlock k) hp hr.ne']
      change (weakHeckeScalarBlock k p r : Module.End ℂ (weakFormSpace k)) *
          (TauCeti.Nat.primePowerProd (weakHeckeScalarBlock k) a : weakHeckeCommRing k) = _
      rw [ih ha]
      apply LinearMap.ext
      intro f
      simp [weakHeckeScalarBlock, smul_smul, Nat.cast_mul, mul_zpow, mul_comm]

private theorem weakHecke_prime_power_table (k : ℤ) (p : ℕ) (hp : p.Prime)
    (r s : ℕ) (hrs : r ≤ s) :
    TauCeti.Nat.primePowerProd (weakHeckeBlock k) (p ^ r) *
        TauCeti.Nat.primePowerProd (weakHeckeBlock k) (p ^ s) =
      ∑ i ∈ Finset.range (r + 1), (p ^ i) •
        (TauCeti.Nat.primePowerProd (weakHeckeScalarBlock k) (p ^ i) *
          TauCeti.Nat.primePowerProd (weakHeckeBlock k) (p ^ (r + s - 2 * i))) := by
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : NeZero p := ⟨hp.ne_zero⟩
  apply Subtype.ext
  rw [Subring.coe_mul, weakHeckeCommRing_coe_sum]
  simp_rw [weakHeckeCommRing_coe_nsmul, Subring.coe_mul]
  rw [weakHeckePrimePowerProd_coe k (p ^ r) (pow_ne_zero _ hp.ne_zero),
    weakHeckePrimePowerProd_coe k (p ^ s) (pow_ne_zero _ hp.ne_zero)]
  change weakHeckeEnd k (p ^ r) * weakHeckeEnd k (p ^ s) = _
  rw [weakHeckeEnd_prime_pow_mul (k := k) p hrs]
  apply Finset.sum_congr rfl
  intro i _hi
  rw [weakHeckeScalarPrimePowerProd_coe k (p ^ i) (pow_ne_zero _ hp.ne_zero),
    weakHeckePrimePowerProd_coe k (p ^ (r + s - 2 * i)) (pow_ne_zero _ hp.ne_zero)]
  apply LinearMap.ext
  intro f
  have hpi : ((p ^ i : ℕ) : ℂ) ≠ 0 := by exact_mod_cast pow_ne_zero i hp.ne_zero
  have hscalar : ((p ^ i : ℕ) : ℂ) * ((p ^ i : ℕ) : ℂ) ^ (k - 2) =
      ((p : ℂ) ^ (k - 1)) ^ i := by
    calc
      _ = ((p ^ i : ℕ) : ℂ) ^ (1 + (k - 2)) := by
        rw [zpow_add₀ hpi, zpow_one]
      _ = ((p ^ i : ℕ) : ℂ) ^ (k - 1) := by
        congr 1
        omega
      _ = ((p : ℂ) ^ (k - 1)) ^ i := by
        simp only [Nat.cast_pow, ← zpow_natCast]
        rw [zpow_comm]
  rw [_root_.smul_pow]
  simp only [mul_apply_eq_comp, one_pow, one_apply_eq_self, LinearMap.smul_apply,
    weakHeckeEndOfNe]
  rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, hscalar]

private theorem weakHecke_div_sq_ne_zero {m n d : ℕ} (hm : m ≠ 0) (hn : n ≠ 0)
    (hd : d ∈ (Nat.gcd m n).divisors) : m * n / d ^ 2 ≠ 0 := by
  have hmn : 0 < m * n := Nat.mul_pos (Nat.pos_of_ne_zero hm) (Nat.pos_of_ne_zero hn)
  have hdvdg : d ∣ Nat.gcd m n := Nat.dvd_of_mem_divisors hd
  have hdvd : d ^ 2 ∣ m * n := by
    simpa [pow_two] using Nat.mul_dvd_mul (hdvdg.trans (Nat.gcd_dvd_left m n))
      (hdvdg.trans (Nat.gcd_dvd_right m n))
  exact (Nat.div_pos (Nat.le_of_dvd hmn hdvd)
    (pow_pos (Nat.pos_of_mem_divisors hd) 2)).ne'

private theorem weakHeckeEnd_mul (k : ℤ) {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) :
    weakHeckeEndOfNe k m hm * weakHeckeEndOfNe k n hn =
      ∑ d ∈ (Nat.gcd m n).divisors, (d : ℂ) ^ (k - 1) •
        ((TauCeti.Nat.primePowerProd (weakHeckeBlock k) (m * n / d ^ 2) :
          weakHeckeCommRing k) : Module.End ℂ (weakFormSpace k)) := by
  rw [← weakHeckePrimePowerProd_coe k m hm, ← weakHeckePrimePowerProd_coe k n hn]
  change ((TauCeti.Nat.primePowerProd (weakHeckeBlock k) m *
      TauCeti.Nat.primePowerProd (weakHeckeBlock k) n : weakHeckeCommRing k) :
        Module.End ℂ (weakFormSpace k)) = _
  rw [TauCeti.Nat.primePowerProd_mul_eq_sum_divisors_gcd
    (D := weakHeckeBlock k) (S := weakHeckeScalarBlock k)
    (weakHecke_prime_power_table k) hm hn, weakHeckeCommRing_coe_sum]
  apply Finset.sum_congr rfl
  intro d hd
  rw [weakHeckeCommRing_coe_nsmul, Subring.coe_mul,
    weakHeckeScalarPrimePowerProd_coe k d (Nat.ne_of_gt (Nat.pos_of_mem_divisors hd))]
  apply LinearMap.ext
  intro f
  have hdC : (d : ℂ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (Nat.pos_of_mem_divisors hd))
  have hscalar : (d : ℂ) * (d : ℂ) ^ (k - 2) = (d : ℂ) ^ (k - 1) := by
    calc
      _ = (d : ℂ) ^ (1 + (k - 2)) := by rw [zpow_add₀ hdC, zpow_one]
      _ = (d : ℂ) ^ (k - 1) := by
        congr 1
        omega
  simp only [mul_apply_eq_comp, one_apply_eq_self, LinearMap.smul_apply]
  rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, hscalar]

private theorem weakHeckeEnd_sum_apply {ι : Type*} (k : ℤ) (s : Finset ι)
    (F : ι → Module.End ℂ (weakFormSpace k)) (f : weakFormSpace k) :
    (((∑ i ∈ s, F i) f).val) = ∑ i ∈ s, (F i f).val := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      change (F a f).val + (((∑ i ∈ s, F i) f).val) =
        (F a f).val + ∑ i ∈ s, (F i f).val
      rw [ih]

/-- The level-one Hecke operators on weak forms satisfy the full divisor multiplication law. -/
theorem IsWeakForm.heckeSlashLevelOne_mul {k : ℤ} {m n : ℕ} [NeZero m] [NeZero n]
    {f : ℍ → ℂ} (hf : IsWeakForm ⊤ k f) :
    _root_.TauCeti.heckeSlashLevelOne k m
        (_root_.TauCeti.heckeSlashLevelOne k n f) =
      (Nat.gcd m n).divisors.attach.sum fun d ↦ (d.val : ℂ) ^ (k - 1) •
        @_root_.TauCeti.heckeSlashLevelOne k (m * n / d.val ^ 2)
          ⟨by
            have hmn : 0 < m * n := Nat.mul_pos (Nat.pos_of_ne_zero (NeZero.ne m))
              (Nat.pos_of_ne_zero (NeZero.ne n))
            have hdvdg : d.val ∣ Nat.gcd m n := Nat.dvd_of_mem_divisors d.property
            have hdvd : d.val ^ 2 ∣ m * n := by
              simpa [pow_two] using Nat.mul_dvd_mul
                (hdvdg.trans (Nat.gcd_dvd_left m n))
                (hdvdg.trans (Nat.gcd_dvd_right m n))
            exact (Nat.div_pos (Nat.le_of_dvd hmn hdvd)
              (pow_pos (Nat.pos_of_mem_divisors d.property) 2)).ne'⟩ f := by
  have h := congrArg (fun T : Module.End ℂ (weakFormSpace k) ↦ T ⟨f, hf⟩)
    (weakHeckeEnd_mul k (NeZero.ne m) (NeZero.ne n))
  have hval := congrArg Subtype.val h
  change _root_.TauCeti.heckeSlashLevelOne k m
      (_root_.TauCeti.heckeSlashLevelOne k n f) =
    ((∑ d ∈ (Nat.gcd m n).divisors, (d : ℂ) ^ (k - 1) •
      ((TauCeti.Nat.primePowerProd (weakHeckeBlock k) (m * n / d ^ 2) :
        weakHeckeCommRing k) : Module.End ℂ (weakFormSpace k))) ⟨f, hf⟩).val at hval
  have heval :
      ((∑ d ∈ (Nat.gcd m n).divisors, (d : ℂ) ^ (k - 1) •
        ((TauCeti.Nat.primePowerProd (weakHeckeBlock k) (m * n / d ^ 2) :
          weakHeckeCommRing k) : Module.End ℂ (weakFormSpace k))) ⟨f, hf⟩).val =
        ∑ d ∈ (Nat.gcd m n).divisors, (d : ℂ) ^ (k - 1) •
          (((TauCeti.Nat.primePowerProd (weakHeckeBlock k) (m * n / d ^ 2) :
            weakHeckeCommRing k) : Module.End ℂ (weakFormSpace k)) ⟨f, hf⟩).val := by
    exact weakHeckeEnd_sum_apply k (Nat.gcd m n).divisors
      (fun d ↦ (d : ℂ) ^ (k - 1) •
        ((TauCeti.Nat.primePowerProd (weakHeckeBlock k) (m * n / d ^ 2) :
          weakHeckeCommRing k) : Module.End ℂ (weakFormSpace k))) ⟨f, hf⟩
  calc
    _ = ∑ d ∈ (Nat.gcd m n).divisors, (d : ℂ) ^ (k - 1) •
        (((TauCeti.Nat.primePowerProd (weakHeckeBlock k) (m * n / d ^ 2) :
          weakHeckeCommRing k) : Module.End ℂ (weakFormSpace k)) ⟨f, hf⟩).val :=
      hval.trans heval
    _ = _ := by
      rw [← Finset.sum_attach]
      apply Finset.sum_congr rfl
      intro d _hd
      let _ : NeZero (m * n / d ^ 2) :=
        ⟨weakHecke_div_sq_ne_zero (NeZero.ne m) (NeZero.ne n) d.property⟩
      have hcoe := weakHeckePrimePowerProd_coe k (m * n / d ^ 2)
        (weakHecke_div_sq_ne_zero (NeZero.ne m) (NeZero.ne n) d.property)
      have happ := congrArg (fun T : Module.End ℂ (weakFormSpace k) ↦ (T ⟨f, hf⟩).val) hcoe
      change (((TauCeti.Nat.primePowerProd (weakHeckeBlock k) (m * n / d ^ 2) :
          weakHeckeCommRing k) : Module.End ℂ (weakFormSpace k)) ⟨f, hf⟩).val =
        _root_.TauCeti.heckeSlashLevelOne k (m * n / d ^ 2) f at happ
      exact congrArg ((d : ℂ) ^ (k - 1) • ·) happ

private theorem weakHeckeEnd_commute (k : ℤ) {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) :
    Commute (weakHeckeEndOfNe k m hm) (weakHeckeEndOfNe k n hn) := by
  rw [← weakHeckePrimePowerProd_coe k m hm, ← weakHeckePrimePowerProd_coe k n hn]
  rw [Commute]
  change (((TauCeti.Nat.primePowerProd (weakHeckeBlock k) m *
      TauCeti.Nat.primePowerProd (weakHeckeBlock k) n : weakHeckeCommRing k) :
        Module.End ℂ (weakFormSpace k))) =
    ((TauCeti.Nat.primePowerProd (weakHeckeBlock k) n *
      TauCeti.Nat.primePowerProd (weakHeckeBlock k) m : weakHeckeCommRing k) :
        Module.End ℂ (weakFormSpace k))
  rw [mul_comm]

/-- Level-one Hecke operators commute on weak forms. -/
theorem IsWeakForm.heckeSlashLevelOne_commute {k : ℤ} {m n : ℕ} [NeZero m] [NeZero n]
    {f : ℍ → ℂ} (hf : IsWeakForm ⊤ k f) :
    _root_.TauCeti.heckeSlashLevelOne k m
        (_root_.TauCeti.heckeSlashLevelOne k n f) =
      _root_.TauCeti.heckeSlashLevelOne k n
        (_root_.TauCeti.heckeSlashLevelOne k m f) := by
  have h := congrArg (fun T : Module.End ℂ (weakFormSpace k) ↦ (T ⟨f, hf⟩).val)
    (weakHeckeEnd_commute k (NeZero.ne m) (NeZero.ne n)).eq
  exact h

/-- In weight zero, multiplying the Hecke slash sum by its determinant preserves integral
Laurent coefficients. -/
theorem IsWeakForm.natCast_mul_laurentQExpansion_coeff_heckeSlashLevelOne_mem_int
    {n : ℕ} [NeZero n] {f : ℍ → ℂ} (hf : IsWeakForm ⊤ 0 f)
    (hZ : ∀ r : ℤ, (UpperHalfPlane.laurentQExpansion 1 f).coeff r ∈
      (Int.castRingHom ℂ).range) (m : ℤ) :
    (n : ℂ) *
      (UpperHalfPlane.laurentQExpansion 1 (_root_.TauCeti.heckeSlashLevelOne 0 n f)).coeff m ∈
        (Int.castRingHom ℂ).range := by
  let Z : Subring ℂ := (Int.castRingHom ℂ).range
  rw [hf.laurentQExpansion_coeff_heckeSlashLevelOne_antidiagonal m, Finset.mul_sum]
  apply Z.sum_mem
  intro p hp
  rw [mul_ite, mul_zero]
  split_ifs with hd
  · have hp1 : (p.1 : ℂ) ≠ 0 := by
      exact_mod_cast Nat.left_ne_zero_of_mem_divisorsAntidiagonal hp
    have hprod : p.1 * p.2 = n := (Nat.mem_divisorsAntidiagonal.mp hp).1
    have heq : (n : ℂ) * ((p.1 : ℂ) ^ ((0 : ℤ) - 1) *
        (UpperHalfPlane.laurentQExpansion 1 f).coeff (p.2 * (m / p.1))) =
        (p.2 : ℂ) * (UpperHalfPlane.laurentQExpansion 1 f).coeff
          (p.2 * (m / p.1)) := by
      rw [show (n : ℂ) = (p.1 : ℂ) * p.2 by exact_mod_cast hprod.symm,
        show (0 : ℤ) - 1 = -1 by omega, _root_.zpow_neg, zpow_one]
      field_simp
    rw [heq]
    exact Z.mul_mem ⟨(p.2 : ℤ), by simp⟩ (hZ _)
  · exact Z.zero_mem

/-- A pole of order at most `N` is sent by the determinant-`n` Hecke slash sum to a pole of
order at most `n * N`. -/
theorem IsWeakForm.meromorphicOrderAt_heckeSlashLevelOne_ge
    {k : ℤ} {n N : ℕ} [NeZero n] {f : ℍ → ℂ} (hf : IsWeakForm ⊤ k f)
    (hN : ((-N : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt (cuspFunction (1 : ℝ) f) 0) :
    ((-(n * N) : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt
      (cuspFunction (1 : ℝ) (_root_.TauCeti.heckeSlashLevelOne k n f)) 0 := by
  have hf1 : IsWeakForm (CongruenceSubgroup.Gamma 1) k f := hf.mono le_top
  have hfin : MeromorphicAt (cuspFunction (1 : ℝ) f) 0 := by
    simpa using hf1.meromorphicAt_cuspFunction_level
  have hout := (hf.heckeSlashLevelOne (k := k) (n := n)).mono
    (show CongruenceSubgroup.Gamma 1 ≤ ⊤ from le_top)
  have hmerout := hout.meromorphicAt_cuspFunction_level
  have hmerout' : MeromorphicAt
      (cuspFunction (1 : ℝ) (_root_.TauCeti.heckeSlashLevelOne k n f)) 0 := by
    simpa using hmerout
  have hcoeff : ∀ j < -(N : ℤ),
      (UpperHalfPlane.laurentQExpansion 1 f).coeff j = 0 := by
    intro j hj
    exact HahnSeries.le_orderTop_iff_forall.mp
      ((UpperHalfPlane.orderTop_laurentQExpansion hfin).symm ▸ hN) j
        (WithTop.coe_lt_coe.mpr hj)
  rw [← UpperHalfPlane.orderTop_laurentQExpansion hmerout',
    HahnSeries.le_orderTop_iff_forall]
  intro j hj
  rw [hf.laurentQExpansion_coeff_heckeSlashLevelOne_antidiagonal j]
  exact hecke_antidiagonal_coeff_eq_zero_of_lt (k := k) (n := n) (p := N)
    (a := fun r ↦ (UpperHalfPlane.laurentQExpansion 1 f).coeff r) hcoeff
      (WithTop.coe_lt_coe.mp hj)

/-- In weight zero, the Hecke slash sum of a polynomial modular function of degree at most `N`
is represented by a unique polynomial in `j` of degree at most `n * N`. -/
theorem IsWeakForm.existsUnique_natDegree_le_aeval_j_heckeSlashLevelOne
    {n N : ℕ} [NeZero n] {f : ℍ → ℂ} (hf : IsWeakForm ⊤ 0 f)
    (hN : ((-N : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt (cuspFunction (1 : ℝ) f) 0) :
    ∃! P : ℂ[X], P.natDegree ≤ n * N ∧ ∀ τ,
      Polynomial.aeval (_root_.TauCeti.ModularForm.j τ) P =
        _root_.TauCeti.heckeSlashLevelOne 0 n f τ := by
  let g := _root_.TauCeti.heckeSlashLevelOne 0 n f
  have hg : IsWeakForm ⊤ 0 g := hf.heckeSlashLevelOne
  have hg1 : IsWeakForm (CongruenceSubgroup.Gamma 1) 0 g := hg.mono le_top
  have hg1mer : MeromorphicAt (cuspFunction (1 : ℝ) g) 0 := by
    simpa using hg1.meromorphicAt_cuspFunction_level
  have hinv (γ : SL(2, ℤ)) (τ : ℍ) : g (γ • τ) = g τ := by
    simpa only [_root_.TauCeti.ModularForm.SL_slash_zero] using
      congrFun (hg.slash_eq γ (Subgroup.mem_top γ)) τ
  obtain ⟨P, hPdeg, hP⟩ := _root_.TauCeti.ModularForm.exists_natDegree_le_and_aeval_j_eq
    (R := ℂ) hg.mdifferentiable hinv hg1mer
      (hf.meromorphicOrderAt_heckeSlashLevelOne_ge hN) fun r _ ↦ ⟨_, rfl⟩
  refine ⟨P, ⟨hPdeg, hP⟩, ?_⟩
  intro Q hQ
  exact _root_.TauCeti.ModularForm.aeval_j_injective (R := ℂ)
    (RingHom.injective (algebraMap ℂ ℂ)) (funext fun τ ↦ (hQ.2 τ).trans (hP τ).symm)

end TauCeti
