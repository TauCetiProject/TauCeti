/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jincheng Guu
-/
module

public import TauCeti.NumberTheory.ModularForms.LevelOne.Hecke
public import TauCeti.NumberTheory.ModularForms.LevelOne.WeaklyHolomorphic
public import TauCeti.NumberTheory.ModularForms.WeakForm
public import TauCeti.Data.Nat.Factorization.PrimePowerProd.DivisorTable
public import TauCeti.Algebra.LinearRecurrence.OrderTwo

/-!
# Weak modularity and Laurent coefficients of level-one Hecke operators

This file extends the existing level-one operator `heckeSlashLevelOne` to native weak modular
forms. It proves preservation of weak modularity, computes every integer-indexed Laurent
coefficient (including the constant term), and provides the coefficient form used by the
operator algebra and pole-order applications in the downstream modules.
-/

public section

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
  rw [ModularForm.rat_slash, ← toGLReal_eq_map_toGL]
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

end TauCeti
