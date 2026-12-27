/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Data.Int.NegEDiv
public import TauCeti.NumberTheory.ModularForms.LevelOne.QExpansion
public import TauCeti.NumberTheory.ModularForms.LevelOne.WeakForm.Basic

/-!
# Signed pole bounds for level-one weak forms

Multiplication by `Δ ^ N`, for any integer `N`, identifies a cusp-order bound
`-N` with holomorphy at the cusp. In particular, a negative `N` imposes positive
vanishing order. The bounded space is defined at every integral weight.
-/

public noncomputable section

open Filter Topology UpperHalfPlane ModularForm ModularFormClass
open scoped MatrixGroups

namespace TauCeti.ModularForm

open TauCeti.UpperHalfPlane

/-- Multiplication by `Δ ^ N` produces a holomorphic modular form of weight `k + 12 * N`. -/
def HasPoleAtMost (k N : ℤ) (f : ℍ → ℂ) : Prop :=
  ∃ F : ModularForm
      (Subgroup.map (Matrix.SpecialLinearGroup.mapGL ℝ) (⊤ : Subgroup SL(2, ℤ)))
      (k + 12 * N), (F : ℍ → ℂ) = fun τ ↦ f τ * discriminant τ ^ N

/-- The pole-order predicate expressed as membership in the image of the clearing operation. -/
theorem hasPoleAtMost_iff {k N : ℤ} {f : ℍ → ℂ} :
    HasPoleAtMost k N f ↔ ∃ F : ModularForm
      (Subgroup.map (Matrix.SpecialLinearGroup.mapGL ℝ) (⊤ : Subgroup SL(2, ℤ)))
      (k + 12 * N), (F : ℍ → ℂ) = fun τ ↦ f τ * discriminant τ ^ N := (Iff.rfl)

/-- The finite-dimensional subspace of weak forms whose cusp pole has order at most `N`. -/
def boundedWeakFormSpace (k : ℤ) (N : ℤ) :
    Submodule ℂ (weakFormCarrier ⊤ k) where
  carrier := {f | HasPoleAtMost k N (f : ℍ → ℂ)}
  zero_mem' := by
    refine ⟨0, ?_⟩
    ext τ
    simp
  add_mem' {f g} hf hg := by
    obtain ⟨F, hF⟩ := hf
    obtain ⟨G, hG⟩ := hg
    refine ⟨F + G, funext fun τ ↦ ?_⟩
    simp only [add_apply, Submodule.coe_add, Pi.add_apply,
      congrFun hF τ, congrFun hG τ]
    ring
  smul_mem' c f hf := by
    obtain ⟨F, hF⟩ := hf
    refine ⟨c • F, funext fun τ ↦ ?_⟩
    simp only [smul_apply, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul,
      congrFun hF τ]
    ring

/-- Membership in the bounded weak-form space is the prescribed pole bound. -/
@[simp] theorem mem_boundedWeakFormSpace {k : ℤ} {N : ℤ} {f : weakFormCarrier ⊤ k} :
    f ∈ boundedWeakFormSpace k N ↔ HasPoleAtMost k N (f : ℍ → ℂ) := Iff.rfl

/-- Multiplication by `Δ ^ N` cancels a preceding factor of `Δ ^ (-N)`. -/
theorem mul_discriminant_zpow_neg_mul_zpow (x : ℂ) (N : ℤ) (τ : ℍ) :
    x * discriminant τ ^ (-N) * discriminant τ ^ N = x := by
  rw [mul_assoc, zpow_neg_mul_zpow_self N (discriminant_ne_zero τ), mul_one]

private theorem eq_mul_discriminant_zpow_neg_of_eq_mul_zpow {N : ℤ} {f g : ℍ → ℂ}
    (h : g = fun τ ↦ f τ * discriminant τ ^ N) :
    f = fun τ ↦ g τ * discriminant τ ^ (-N) := by
  funext τ
  apply mul_right_cancel₀ (zpow_ne_zero N (discriminant_ne_zero τ))
  simpa only [mul_discriminant_zpow_neg_mul_zpow] using (congrFun h τ).symm

/-- A function with a signed pole bound is a level-one weak form. -/
theorem HasPoleAtMost.isWeakForm {k N : ℤ} {f : ℍ → ℂ} (hf : HasPoleAtMost k N f) :
    IsWeakForm ⊤ k f := by
  obtain ⟨F, hF⟩ := hf
  cases N with
  | ofNat n =>
      refine isWeakForm_iff_exists_modularForm_coe_eq_mul_discriminant_pow.mpr ⟨n, F, ?_⟩
      funext τ
      rw [congrFun hF τ, Pi.mul_apply, Pi.pow_apply]
      have hz : discriminant τ ^ Int.ofNat n = discriminant τ ^ n := zpow_natCast _ _
      rw [hz]
  | negSucc n =>
      rw [eq_mul_discriminant_zpow_neg_of_eq_mul_zpow hF]
      convert (ModularFormClass.isWeakForm F).mul
        (isWeakForm_discriminant_zpow (-(Int.negSucc n))) using 1
      ring

private theorem meromorphicAt_cuspFunction_of_isWeakForm {k : ℤ} {f : ℍ → ℂ}
    (hf : IsWeakForm ⊤ k f) : MeromorphicAt (cuspFunction 1 f) 0 := by
  simpa only [SlashAction.slash_one, Subgroup.strictLevel_top, Nat.cast_one] using
    hf.meromorphicAt_cuspFunction_slash 1

/-- Clearing the pole by `Δ ^ N` implies the cusp-order lower bound `-N`. -/
theorem neg_le_meromorphicOrderAt_cuspFunction_of_hasPoleAtMost
    {k N : ℤ} {f : ℍ → ℂ} (hf : HasPoleAtMost k N f) :
    ((-N : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt (cuspFunction 1 f) 0 := by
  obtain ⟨F, hF⟩ := (hasPoleAtMost_iff.mp hf)
  have hperiod : 1 ∈
      (Subgroup.map (Matrix.SpecialLinearGroup.mapGL ℝ) (⊤ : Subgroup SL(2, ℤ))).strictPeriods := by
    simpa only [Subgroup.map_top] using one_mem_strictPeriods_SL
  have hFan := ModularFormClass.analyticAt_cuspFunction_zero F zero_lt_one hperiod
  have hshift :
      meromorphicOrderAt (cuspFunction 1 (fun τ ↦ f τ * discriminant τ ^ N)) 0 =
        meromorphicOrderAt (cuspFunction 1 f) 0 + N := by
    simpa only [Nat.cast_one, mul_one] using
      meromorphicOrderAt_cuspFunction_mul_discriminant_zpow
        (N := (1 : ℕ)) (f := f)
        (by simpa only [Nat.cast_one] using
          meromorphicAt_cuspFunction_of_isWeakForm hf.isWeakForm) N
  rw [show ((-N : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt (cuspFunction 1 f) 0 ↔
      0 ≤ meromorphicOrderAt (cuspFunction 1 f) 0 + N by
        simpa using (WithTop.coe_neg_ediv_le_iff_mul_add_nonneg
          (a := N) (b := 1) (c := meromorphicOrderAt (cuspFunction 1 f) 0) (by simp)),
    ← hshift, ← hF]
  exact hFan.meromorphicOrderAt_nonneg

/-- A weak form with cusp order at least `-N` becomes holomorphic after multiplication by
`Δ ^ N`. -/
theorem hasPoleAtMost_of_isWeakForm_of_neg_le_meromorphicOrderAt_cuspFunction
    {k N : ℤ} {f : ℍ → ℂ} (hf : IsWeakForm ⊤ k f)
    (hN : ((-N : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt (cuspFunction 1 f) 0) :
    HasPoleAtMost k N f := by
  let g : ℍ → ℂ := fun τ ↦ f τ * discriminant τ ^ N
  have hgweak : IsWeakForm ⊤ (k + 12 * N) g :=
    hf.mul (isWeakForm_discriminant_zpow N)
  have hgmer := meromorphicAt_cuspFunction_of_isWeakForm hgweak
  have hshift :
      meromorphicOrderAt (cuspFunction 1 (fun τ ↦ f τ * discriminant τ ^ N)) 0 =
        meromorphicOrderAt (cuspFunction 1 f) 0 + N := by
    simpa only [Nat.cast_one, mul_one] using
      meromorphicOrderAt_cuspFunction_mul_discriminant_zpow
        (N := (1 : ℕ)) (f := f)
        (by simpa only [Nat.cast_one] using meromorphicAt_cuspFunction_of_isWeakForm hf) N
  have hgorder : 0 ≤ meromorphicOrderAt (cuspFunction 1 g) 0 := by
    dsimp only [g]
    rw [hshift]
    have hbound :
        ((-N : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt (cuspFunction 1 f) 0 ↔
          0 ≤ meromorphicOrderAt (cuspFunction 1 f) 0 + N := by
      simpa using (WithTop.coe_neg_ediv_le_iff_mul_add_nonneg
        (a := N) (b := 1) (c := meromorphicOrderAt (cuspFunction 1 f) 0) (by simp))
    exact hbound.mp hN
  have hseries : 0 ≤ (laurentQExpansion 1 g).orderTop := by
    rwa [orderTop_laurentQExpansion hgmer]
  have hseries' : 0 ≤ (laurentQExpansion (⊤ : Subgroup SL(2, ℤ)).strictLevel
      (g ∣[(k + 12 * N)] (1 : SL(2, ℤ)))).orderTop := by
    simpa only [SlashAction.slash_one, Subgroup.strictLevel_top, Nat.cast_one] using hseries
  have htendsto : Tendsto g atImInfty (𝓝 ((laurentQExpansion 1 g).coeff 0)) := by
    simpa only [SlashAction.slash_one, Subgroup.strictLevel_top, Nat.cast_one] using
      hgweak.tendsto_slash_atImInfty 1 hseries'
  exact exists_modularForm_coe_eq_iff.mpr ⟨hgweak, fun γ ↦ by
    rw [hgweak.slash_eq γ (Subgroup.mem_top γ)]
    exact htendsto.isBigO_one ℝ⟩

/-- A signed pole bound is equivalent to weak modularity and the cusp-order lower bound. -/
theorem hasPoleAtMost_iff_isWeakForm_and_neg_le_meromorphicOrderAt_cuspFunction
    {k N : ℤ} {f : ℍ → ℂ} :
    HasPoleAtMost k N f ↔
      IsWeakForm ⊤ k f ∧ ((-N : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt (cuspFunction 1 f) 0 :=
  ⟨fun hf ↦ ⟨hf.isWeakForm, neg_le_meromorphicOrderAt_cuspFunction_of_hasPoleAtMost hf⟩,
    fun ⟨hf, hN⟩ ↦ hasPoleAtMost_of_isWeakForm_of_neg_le_meromorphicOrderAt_cuspFunction hf hN⟩

end TauCeti.ModularForm
