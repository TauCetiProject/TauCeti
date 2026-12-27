/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.NumberTheory.ModularForms.QExpansion.Laurent
public import TauCeti.RingTheory.LaurentSeries.Rescale
public import Mathlib.Data.Finsupp.Pointwise

/-!
# Inclusive principal parts of scalar Laurent q-expansions

The inclusive principal part records the finitely supported coefficients at exponents −n,
including n = 0, of the same function's Laurent expansion. On a complex linear space of
meromorphic cusp functions this is a linear map. Its kernel is exactly the functions with
an analytic cusp germ and zero cusp value; equal principal parts give such a difference.
No existence or uniqueness of a modular reconstruction is assumed or asserted.
-/

public noncomputable section
open Filter Function UpperHalfPlane Topology
namespace TauCeti.UpperHalfPlane

/-- The inclusive principal part records coefficient −n of the actual Laurent expansion. -/
def principalPart (h : ℝ) (f : ℍ → ℂ) : ℕ →₀ ℂ := by
  classical
  let K := (TauCeti.UpperHalfPlane.exists_neg_le_meromorphicOrderAt_cuspFunction h f).choose
  have hK := (TauCeti.UpperHalfPlane.exists_neg_le_meromorphicOrderAt_cuspFunction h f).choose_spec
  exact Finsupp.onFinset (Finset.range (K + 1))
    (fun n ↦ (TauCeti.UpperHalfPlane.laurentQExpansion h f).coeff (-(n : ℤ))) (by
      intro n hn
      apply Finset.mem_range.mpr
      by_contra hbound
      have hzero := TauCeti.UpperHalfPlane.laurentQExpansion_coeff_eq_zero_of_lt_neg
        (h := h) (f := f) (n := -(n : ℤ)) hK (by dsimp [K] at *; omega)
      exact hn hzero)

/-- Every principal coefficient is extracted from this same actual f, including n=0. -/
@[simp]
theorem principalPart_apply (h : ℝ) (f : ℍ → ℂ) (n : ℕ) :
    principalPart h f n =
      (TauCeti.UpperHalfPlane.laurentQExpansion h f).coeff (-(n : ℤ)) := by
  classical
  simp only [principalPart, Finsupp.onFinset_apply]

/-! ### Twists of principal parts -/

/-- The twist of principal parts by a unit `u`: the coefficient of `q⁻ⁿ` is multiplied by `u⁻ⁿ`.
It is the effect on principal parts of rescaling a Laurent series by `u`. -/
def principalTwist (u : ℂˣ) : Module.End ℂ (ℕ →₀ ℂ) :=
  Algebra.lsmul ℂ ℂ (ℕ →₀ ℂ) (fun n : ℕ ↦ ((u ^ (-(n : ℤ)) : ℂˣ) : ℂ))

@[simp]
theorem principalTwist_apply (u : ℂˣ) (p : ℕ →₀ ℂ) (n : ℕ) :
    principalTwist u p n = ((u ^ (-(n : ℤ)) : ℂˣ) : ℂ) * p n := by
  simp only [principalTwist, Algebra.lsmul_coe, Finsupp.coe_pointwise_smul, smul_eq_mul,
    Pi.mul_apply]

/-- Twisting by `1` is the identity. -/
@[simp]
theorem principalTwist_one : principalTwist 1 = 1 := by
  ext p n
  simp

/-- Applying two twists is twisting by their product. -/
theorem principalTwist_principalTwist (u v : ℂˣ) (p : ℕ →₀ ℂ) :
    principalTwist u (principalTwist v p) = principalTwist (u * v) p := by
  ext n
  simp only [principalTwist_apply, mul_zpow, Units.val_mul]
  ring

/-- Twists commute. -/
theorem principalTwist_comm (u v : ℂˣ) (p : ℕ →₀ ℂ) :
    principalTwist u (principalTwist v p) = principalTwist v (principalTwist u p) := by
  rw [principalTwist_principalTwist, principalTwist_principalTwist, mul_comm]

/-- If the Laurent expansion of `G` is that of `F` rescaled by `u`, the principal part of `G` is
the twist of that of `F` by `u`. -/
theorem principalPart_eq_principalTwist_of_laurentQExpansion_eq_rescale {h : ℝ} {F G : ℍ → ℂ}
    {u : ℂˣ}
    (hG : laurentQExpansion h G = TauCeti.LaurentSeries.rescale u (laurentQExpansion h F)) :
    principalPart h G = principalTwist u (principalPart h F) := by
  ext n
  rw [principalPart_apply, hG, TauCeti.LaurentSeries.coeff_rescale, principalTwist_apply,
    principalPart_apply]

/-- On a complex linear space of meromorphic cusp functions, actual principal parts are linear. -/
def principalMap (h : ℝ) (W : Submodule ℂ (ℍ → ℂ))
    (hW : ∀ f : W, MeromorphicAt (cuspFunction h f) 0) : W →ₗ[ℂ] (ℕ →₀ ℂ) where
  toFun f := principalPart h f
  map_add' f g := by
    ext n
    simp only [principalPart_apply, add_apply]
    rw [Submodule.coe_add,
      TauCeti.UpperHalfPlane.laurentQExpansion_add (hW f) (hW g), HahnSeries.coeff_add]
  map_smul' c f := by
    ext n
    simp only [principalPart_apply, smul_apply, RingHom.id_apply]
    rw [Submodule.coe_smul,
      TauCeti.UpperHalfPlane.laurentQExpansion_smul (hW f), HahnSeries.coeff_smul]

/-- The actual map retains the inclusive coefficient formula on the chosen function space. -/
@[simp]
theorem principalMap_apply (h : ℝ) (W : Submodule ℂ (ℍ → ℂ))
    (hW : ∀ f : W, MeromorphicAt (cuspFunction h f) 0) (f : W) (n : ℕ) :
    principalMap h W hW f n =
      (TauCeti.UpperHalfPlane.laurentQExpansion h f).coeff (-(n : ℤ)) :=
  principalPart_apply h f n

/-- The kernel consists exactly of functions with every nonpositive Laurent coefficient zero. -/
theorem mem_principalMap_ker_iff (h : ℝ) (W : Submodule ℂ (ℍ → ℂ))
    (hW : ∀ f : W, MeromorphicAt (cuspFunction h f) 0) (f : W) :
    f ∈ (principalMap h W hW).ker ↔
      ∀ m : ℤ, m ≤ 0 → (TauCeti.UpperHalfPlane.laurentQExpansion h f).coeff m = 0 := by
  rw [LinearMap.mem_ker]
  constructor
  · intro hp m hm
    let n := (-m).toNat
    have hn : -(n : ℤ) = m := by
      have hc : (n : ℤ) = -m := Int.toNat_of_nonneg (by omega)
      omega
    have heq := congrArg (fun p : ℕ →₀ ℂ ↦ p n) hp
    simpa only [principalMap_apply, zero_apply, hn] using heq
  · intro hz
    ext n
    rw [principalMap_apply, zero_apply]
    exact hz _ (by omega)

/-- Vanishing of all inclusive coefficients is analyticity with zero constant value. -/
theorem mem_principalMap_ker_iff_analytic_zero
    (h : ℝ) (W : Submodule ℂ (ℍ → ℂ))
    (hW : ∀ f : W, MeromorphicAt (cuspFunction h f) 0) (f : W) :
    f ∈ (principalMap h W hW).ker ↔
      AnalyticAt ℂ (cuspFunction h f) 0 ∧ cuspFunction h f 0 = 0 := by
  rw [mem_principalMap_ker_iff]
  constructor
  · intro hz
    have horder : 0 ≤ (TauCeti.UpperHalfPlane.laurentQExpansion h f).orderTop := by
      apply HahnSeries.le_orderTop_iff_forall.mpr
      intro m hm
      have hm' : m < 0 := by exact_mod_cast hm
      exact hz m hm'.le
    have han :=
      (TauCeti.UpperHalfPlane.analyticAt_cuspFunction_iff_orderTop_laurentQExpansion_nonneg
        (hW f)).mpr horder
    refine ⟨han, ?_⟩
    have hz0 := hz 0 le_rfl
    rwa [TauCeti.UpperHalfPlane.laurentQExpansion_coeff_zero_of_analyticAt han] at hz0
  · rintro ⟨han, hz0⟩ m hm
    rcases lt_or_eq_of_le hm with hm | hm
    · have horder :=
        (TauCeti.UpperHalfPlane.analyticAt_cuspFunction_iff_orderTop_laurentQExpansion_nonneg
          (hW f)).mp han
      apply HahnSeries.coeff_eq_zero_of_lt_orderTop
      exact lt_of_lt_of_le (by exact_mod_cast hm) horder
    · rw [hm, TauCeti.UpperHalfPlane.laurentQExpansion_coeff_zero_of_analyticAt han, hz0]

/-- Equal actual principal parts have precisely an analytic difference with zero cusp value. -/
theorem principalMap_eq_iff_analytic_sub_zero
    (h : ℝ) (W : Submodule ℂ (ℍ → ℂ))
    (hW : ∀ f : W, MeromorphicAt (cuspFunction h f) 0) (f g : W) :
    principalMap h W hW f = principalMap h W hW g ↔
      AnalyticAt ℂ (cuspFunction h (f - g)) 0 ∧ cuspFunction h (f - g) 0 = 0 := by
  rw [← sub_eq_zero, ← map_sub, ← LinearMap.mem_ker,
    mem_principalMap_ker_iff_analytic_zero]
  simp only [Submodule.coe_sub]

end TauCeti.UpperHalfPlane
