/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.OperatorIdeal.Family.TraceClass.ConditionalTrace
public import TauCeti.NoncommutativeGeometry.FredholmModule.Summable
public import TauCeti.RingTheory.CyclicCohomology.Cochain

/-!
# The degree-one Fredholm character

For a normalized Fredholm module whose commutators are trace class, the degree-one expression
`Tr (π(a₀) [F, π(a₁)])` is the first finite Chern character.  This file packages that expression as
a multilinear map, proves its cyclic antisymmetry, and proves that its Hochschild coboundary
vanishes.  The use of the conditional trace in the cyclicity proof records the normalized
`F² = 1` hypothesis and is the first case of the general finite-character construction.

Higher degrees require Schatten products and the corresponding conditional-trace estimates.  The
index identity for the character is developed after those higher characters.
-/

public section

noncomputable section

open TauCeti.OperatorIdealFamily
open ContinuousLinearMap
open scoped ENNReal

namespace TauCeti

variable {A H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable [NonUnitalSemiring A] [Module ℂ A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A]
  [Star A]

namespace FredholmModule

variable (M : FredholmModule A H)

omit [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] in
private theorem comm_mem_traceClass (hM : M.IsSummable 1) (a : A) :
    M.operator * M.rep a - M.rep a * M.operator ∈
      ((traceClass ℂ).operatorGauge H H).finiteSubmodule := by
  have h := (isSummable_iff M 1).1 hM a
  rw [OperatorGauge.mem_finiteSubmodule, schattenOperatorGauge_apply] at h
  rw [OperatorGauge.mem_finiteSubmodule, operatorGauge_apply, gauge_traceClass]
  simpa [schattenGauge_one] using h

omit [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] in
private theorem trace_mem_traceClass (hM : M.IsSummable 1) (a b : A) :
    M.rep a * (M.operator * M.rep b - M.rep b * M.operator) ∈
      ((traceClass ℂ).operatorGauge H H).finiteSubmodule := by
  exact mul_left_mem_finiteSubmodule _ (comm_mem_traceClass M hM b)

/-- The degree-one trace expression of a Fredholm module.  It is multilinear whenever the module is
trace-class summable, and it is zero by convention when that hypothesis is unavailable. -/
noncomputable def characterOne (M : FredholmModule A H) :
    MultilinearMap (RingHom.id ℂ) (fun _ : Fin 2 ↦ A) ℂ := by
  classical
  exact if hM : M.IsSummable 1 then
    MultilinearMap.mk' (fun a ↦ (M.rep (a 0) *
        (M.operator * M.rep (a 1) - M.rep (a 1) * M.operator)).trace)
      (fun a i x y ↦ by
        fin_cases i
        · have hx := trace_mem_traceClass M hM x (a 1)
          have hy := trace_mem_traceClass M hM y (a 1)
          simp only [Fin.zero_eta, Fin.isValue, Function.update_self, map_add, ne_eq, one_ne_zero,
            not_false_eq_true, Function.update_of_ne]
          rw [add_mul, ← trace_add hx hy]
        · have hx := trace_mem_traceClass M hM (a 0) x
          have hy := trace_mem_traceClass M hM (a 0) y
          simp only [Fin.mk_one, Fin.isValue, ne_eq, zero_ne_one, not_false_eq_true,
            Function.update_of_ne, Function.update_self, map_add]
          have h : M.rep (a 0) * (M.operator * (M.rep x + M.rep y) -
              (M.rep x + M.rep y) * M.operator) =
              M.rep (a 0) * (M.operator * M.rep x - M.rep x * M.operator) +
                M.rep (a 0) * (M.operator * M.rep y - M.rep y * M.operator) := by
            rw [mul_add, add_mul]
            noncomm_ring
          rw [h, trace_add hx hy])
      (fun a i c x ↦ by
        fin_cases i
        · simp only [Fin.zero_eta, Fin.isValue, ne_eq, one_ne_zero, not_false_eq_true,
            Function.update_of_ne, Function.update_self, map_smul, Algebra.smul_mul_assoc,
            RingHom.id_apply, smul_eq_mul]
          rw [trace_smul]
        · simp only [Fin.mk_one, Fin.isValue, ne_eq, zero_ne_one, not_false_eq_true,
            Function.update_of_ne, Function.update_self, map_smul, Algebra.mul_smul_comm,
            Algebra.smul_mul_assoc, RingHom.id_apply, smul_eq_mul]
          have h : M.rep (a 0) * (c • (M.operator * M.rep x) - c • (M.rep x * M.operator)) =
              c • (M.rep (a 0) * (M.operator * M.rep x - M.rep x * M.operator)) := by
            rw [← smul_sub, mul_smul_comm]
          rw [h, trace_smul])
  else 0

/-- On a trace-class summable module, `characterOne` is the expected trace formula. -/
theorem characterOne_apply (hM : M.IsSummable 1) (a : Fin 2 → A) :
    characterOne M a = (M.rep (a 0) *
      (M.operator * M.rep (a 1) - M.rep (a 1) * M.operator)).trace := by
  have _hscalar : IsScalarTower ℂ A A := inferInstance
  have _hcomm : SMulCommClass ℂ A A := inferInstance
  simp [characterOne, hM]

attribute [simp] characterOne_apply

private theorem characterOne_eq_conditionalTrace (hF : M.operator * M.operator = 1)
    (hM : M.IsSummable 1) (a : Fin 2 → A) :
    characterOne M a = M.operator.conditionalTrace
      (M.rep (a 0) * (M.operator * M.rep (a 1) - M.rep (a 1) * M.operator)) := by
  rw [characterOne_apply M hM a, conditionalTrace_eq_trace hF
    (trace_mem_traceClass M hM (a 0) (a 1))]

omit [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] in
private theorem commutator_anticommutes (hF : M.operator * M.operator = 1) (a : A) :
    M.operator * (M.operator * M.rep a - M.rep a * M.operator) =
      -(M.operator * M.rep a - M.rep a * M.operator) * M.operator :=
  mul_mul_sub_mul_eq_neg_of_mul_self_eq_one hF (M.rep a)

private theorem characterOne_swap (hF : M.operator * M.operator = 1) (hM : M.IsSummable 1)
    (x y : A) :
    characterOne M ![y, x] = -characterOne M ![x, y] := by
  rw [characterOne_eq_conditionalTrace M hF hM ![y, x],
    characterOne_eq_conditionalTrace M hF hM ![x, y]]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [conditionalTrace_mul_of_anticommute (commutator_anticommutes M hF x),
    conditionalTrace_mul_of_anticommute (commutator_anticommutes M hF y)]
  have hy := comm_mem_traceClass M hM y
  have hxy : M.operator * (M.operator * M.rep y - M.rep y * M.operator) ∈
      ((traceClass ℂ).operatorGauge H H).finiteSubmodule :=
    mul_left_mem_finiteSubmodule _ hy
  have hmove :
      ((M.operator * (M.operator * M.rep y - M.rep y * M.operator)) *
          (M.operator * M.rep x - M.rep x * M.operator)).trace =
        (((M.operator * M.rep x - M.rep x * M.operator) * M.operator) *
          (M.operator * M.rep y - M.rep y * M.operator)).trace := by
    calc
      ((M.operator * (M.operator * M.rep y - M.rep y * M.operator)) *
          (M.operator * M.rep x - M.rep x * M.operator)).trace =
          ((M.operator * M.rep x - M.rep x * M.operator) *
            (M.operator * (M.operator * M.rep y - M.rep y * M.operator))).trace := by
              simpa only [mul_def] using
                (trace_comp_comm (M.operator * M.rep x - M.rep x * M.operator) hxy).symm
      _ = (((M.operator * M.rep x - M.rep x * M.operator) * M.operator) *
          (M.operator * M.rep y - M.rep y * M.operator)).trace := by
            rw [mul_assoc]
  have hanti : (M.operator * M.rep x - M.rep x * M.operator) * M.operator =
      -(M.operator * (M.operator * M.rep x - M.rep x * M.operator)) := by
    have hc := commutator_anticommutes M hF x
    calc
      (M.operator * M.rep x - M.rep x * M.operator) * M.operator =
          -(-( (M.operator * M.rep x - M.rep x * M.operator) * M.operator)) := by simp
      _ = -(M.operator * (M.operator * M.rep x - M.rep x * M.operator)) := by
        congr 1
        exact hc.symm
  rw [← mul_assoc, hmove, hanti, neg_mul, trace_neg]
  simp only [mul_assoc]
  ring

/-- The degree-one trace character as a cyclic cochain. -/
noncomputable def cyclicCharacterOne (hF : M.operator * M.operator = 1) (hM : M.IsSummable 1) :
    cyclicCochains ℂ A ℂ 1 :=
  ⟨characterOne M, (mem_cyclicCochains_one_iff).2 (fun x y ↦ characterOne_swap M hF hM x y)⟩

@[simp] theorem cyclicCharacterOne_apply (hF : M.operator * M.operator = 1)
    (hM : M.IsSummable 1) (a : Fin 2 → A) :
    (cyclicCharacterOne M hF hM : MultilinearMap (RingHom.id ℂ) (fun _ : Fin 2 ↦ A) ℂ) a =
      characterOne M a := by simp [cyclicCharacterOne]

private theorem characterOne_b (hM : M.IsSummable 1) (a b c : A) :
    characterOne M ![a * b, c] - characterOne M ![a, b * c] + characterOne M ![c * a, b] = 0 := by
  rw [characterOne_apply M hM, characterOne_apply M hM, characterOne_apply M hM]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [map_mul, map_mul, map_mul]
  let Cb := M.operator * M.rep b - M.rep b * M.operator
  let Cc := M.operator * M.rep c - M.rep c * M.operator
  have hCb : Cb ∈ ((traceClass ℂ).operatorGauge H H).finiteSubmodule := by
    exact comm_mem_traceClass M hM b
  have hCc : Cc ∈ ((traceClass ℂ).operatorGauge H H).finiteSubmodule := by
    exact comm_mem_traceClass M hM c
  have hACb : M.rep a * Cb ∈ ((traceClass ℂ).operatorGauge H H).finiteSubmodule :=
    mul_left_mem_finiteSubmodule _ hCb
  have hAB : M.rep a * Cb * M.rep c ∈ ((traceClass ℂ).operatorGauge H H).finiteSubmodule :=
    mul_right_mem_finiteSubmodule hACb _
  have hcyc₀ : (M.rep a * Cb * M.rep c).trace =
      (M.rep c * (M.rep a * Cb)).trace := by
    simpa only [mul_def] using (trace_comp_comm (M.rep c) hACb).symm
  have hcyc : (M.rep a * Cb * M.rep c).trace = (M.rep c * M.rep a * Cb).trace := by
    simpa only [mul_assoc] using hcyc₀
  change (M.rep a * M.rep b * Cc).trace -
      (M.rep a * (M.operator * (M.rep b * M.rep c) -
        (M.rep b * M.rep c) * M.operator)).trace +
      (M.rep c * M.rep a * Cb).trace = 0
  have hbc : M.operator * (M.rep b * M.rep c) - (M.rep b * M.rep c) * M.operator =
      Cb * M.rep c + M.rep b * Cc := by
    dsimp [Cb, Cc]
    noncomm_ring
  rw [hbc, mul_add, ← mul_assoc, ← mul_assoc]
  have hY : M.rep a * M.rep b * Cc ∈ ((traceClass ℂ).operatorGauge H H).finiteSubmodule := by
    simpa only [mul_assoc] using mul_left_mem_finiteSubmodule (M.rep a * M.rep b) hCc
  rw [trace_add hAB hY, hcyc]
  abel_nf

/-- The degree-one cyclic character is a Hochschild cocycle. -/
theorem cyclicCharacterOne_cocycle (hF : M.operator * M.operator = 1) (hM : M.IsSummable 1) :
    cyclicHochschildCoboundary ℂ A ℂ 1 (cyclicCharacterOne M hF hM) = 0 := by
  ext a
  rw [coe_cyclicHochschildCoboundary_apply, hochschildCoboundary_apply]
  simp only [cyclicCharacterOne_apply, zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
    ZeroMemClass.coe_zero, zero_apply]
  change (∑ x : Fin 3, (-1 : ℂ) ^ (x : ℕ) * characterOne M (hochschildFace x a)) = 0
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
  have h0 : hochschildFace (0 : Fin 3) a = ![a 0 * a 1, a 2] := by
    rw [show (0 : Fin 3) = (0 : Fin 2).castSucc by rfl, hochschildFace_castSucc]
    funext i
    fin_cases i <;> simp [Fin.contractNth]
  have h1 : hochschildFace (1 : Fin 3) a = ![a 0, a 1 * a 2] := by
    rw [show (1 : Fin 3) = (1 : Fin 2).castSucc by rfl, hochschildFace_castSucc]
    funext i
    fin_cases i <;> simp [Fin.contractNth]
  have h2 : hochschildFace (Fin.last 2) a = ![a 2 * a 0, a 1] := by
    rw [hochschildFace_last]
    funext i
    fin_cases i <;> simp
  norm_num
  change characterOne M (hochschildFace (0 : Fin 3) a) +
      (-characterOne M (hochschildFace (1 : Fin 3) a) +
        characterOne M (hochschildFace (2 : Fin 3) a)) = 0
  have h2' : hochschildFace (2 : Fin 3) a = ![a 2 * a 0, a 1] := by
    simpa using h2
  rw [h0, h1, h2']
  have hb := characterOne_b M hM (a 0) (a 1) (a 2)
  abel_nf at hb ⊢
  exact hb

end FredholmModule

end TauCeti
