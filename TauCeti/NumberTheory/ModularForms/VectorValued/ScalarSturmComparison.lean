/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.ModularForms.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
public import TauCeti.NumberTheory.ModularForms.WeakForm
public import TauCeti.NumberTheory.ModularForms.QExpansion.Laurent
public import TauCeti.NumberTheory.ModularForms.SturmBound

/-!
# VectorValuedModularFunctions: target signatures

The roadmap is README.md; this file is not the roadmap and supplies its acceptance signatures.
The bounded unitary weight-zero statement uses native manifold and
isometric-representation carriers. The strict-width comparison starts from
an actual representation's scalar-slash automorphy law, component holomorphy
and all-cusp exponential growth. Independent kernel containment yields
native scalar weak forms on Γ(N); supplied all-cusp boundedness after Δ^m
clears their poles. Its Laurent cutoff is an integer B-mN, with B the native
finite-index Sturm bound and N the principal subgroup's strict width.
The roadmap's `hweight` hypothesis is omitted: the native Sturm theorem uses
`Int.toNat`, and the comparison proof holds without nonnegativity of the cleared weight.

The general augmented principal-part headline is not statable because no native
fixed-gauge cusp-coefficient carrier exists at the pins. QSeriesPartitionsAndMockModularForms
§§8.1, 8.4a must supply the integral holomorphic space and semisimple shifted
expansions, including their coefficient vector at actual exponent zero in
the translation-fixed eigenspace. Ordinary scalar Laurent coefficient zero
already exists; the missing carrier is the general representation-dependent
actual-exponent-zero datum, not scalar constant coefficients. Central/value-
span and invariant-form transport are separate README adapters.
-/

namespace TauCetiRoadmap.VectorValuedModularFunctions

open Matrix UpperHalfPlane Filter
open scoped MatrixGroups Manifold

public noncomputable section

open TauCeti
open ModularForm CongruenceSubgroup Asymptotics
open scoped ModularForm

/-- Actual vector-valued forms agree if an independently proved congruence
kernel, all-cusp Δ^m pole clearing and the strict-width Laurent cutoff hold.
The component weak-form hypotheses are derived, not assumed redundantly. -/
theorem compare_via_scalar_sturm
    {d : ℕ} {Γ : Subgroup SL(2, ℤ)} {N : ℕ} [NeZero N]
    (k : ℤ) (m : ℕ)
    (ρ : Γ →* GL (Fin d) ℂ) (hΓ : Gamma N ≤ Γ)
    (hker : ∀ γ : Γ, (γ : SL(2, ℤ)) ∈ Gamma N → ρ γ = 1)
    (F G : ℍ → Fin d → ℂ)
    (hFhol : ∀ j, MDiff (fun τ ↦ F τ j))
    (hGhol : ∀ j, MDiff (fun τ ↦ G τ j))
    (hFaut : ∀ (γ : Γ) (τ : ℍ) (j : Fin d),
      (((fun z ↦ F z j) ∣[k] (γ : SL(2, ℤ))) τ) =
        ((ρ γ).val *ᵥ F τ) j)
    (hGaut : ∀ (γ : Γ) (τ : ℍ) (j : Fin d),
      (((fun z ↦ G z j) ∣[k] (γ : SL(2, ℤ))) τ) =
        ((ρ γ).val *ᵥ G τ) j)
    (hFgrowth : ∀ (j : Fin d) (g : SL(2, ℤ)), ∃ C : ℝ,
      ((fun τ ↦ F τ j) ∣[k] g) =O[atImInfty]
        (fun τ : ℍ ↦ Real.exp (C * τ.im)))
    (hGgrowth : ∀ (j : Fin d) (g : SL(2, ℤ)), ∃ C : ℝ,
      ((fun τ ↦ G τ j) ∣[k] g) =O[atImInfty]
        (fun τ : ℍ ↦ Real.exp (C * τ.im)))
    (hpole : ∀ (j : Fin d) (g : SL(2, ℤ)), IsBoundedAtImInfty
      ((((fun τ ↦ F τ j - G τ j) * discriminant ^ m)
        ∣[k + 12 * (m : ℤ)] g)))
    (hcoeff : ∀ (j : Fin d) (ell : ℤ),
      -(m : ℤ) * (N : ℤ) ≤ ell →
      ell ≤ ((((k + 12 * (m : ℤ)) * (Gamma N).index).toNat / 12 : ℕ) : ℤ)
        - (m : ℤ) * (N : ℤ) →
      (TauCeti.UpperHalfPlane.laurentQExpansion (N : ℝ)
        (fun τ ↦ F τ j)).coeff ell =
      (TauCeti.UpperHalfPlane.laurentQExpansion (N : ℝ)
        (fun τ ↦ G τ j)).coeff ell) :
    F = G := by
  funext tau j
  have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  let f := fun z => F z j - G z j
  have hFw : IsWeakForm (Gamma N) k (fun z => F z j) := by
    refine ⟨hFhol j, ?_, hFgrowth j⟩
    intro gamma hgamma
    funext z
    let gammaG : Γ := ⟨gamma, hΓ hgamma⟩
    simpa [gammaG, hker gammaG hgamma] using hFaut gammaG z j
  have hGw : IsWeakForm (Gamma N) k (fun z => G z j) := by
    refine ⟨hGhol j, ?_, hGgrowth j⟩
    intro gamma hgamma
    funext z
    let gammaG : Γ := ⟨gamma, hΓ hgamma⟩
    simpa [gammaG, hker gammaG hgamma] using hGaut gammaG z j
  have hfw : IsWeakForm (Gamma N) k f := by
    change IsWeakForm (Gamma N) k ((fun z => F z j) - (fun z => G z j))
    exact hFw.sub hGw
  have hdw : IsWeakForm (Gamma N) 12 discriminant :=
    isWeakForm_discriminant.mono le_top
  have hhw : IsWeakForm (Gamma N) (k + 12 * (m : Int))
      (f * discriminant ^ m) := by
    convert hfw.mul (hdw.pow m) using 1
    ring
  obtain ⟨H, hH⟩ := exists_modularForm_coe_eq_iff.mpr
    ⟨hhw, by simpa [f] using hpole j⟩
  have hfmer := hfw.meromorphicAt_cuspFunction_level
  have hdmer := hdw.meromorphicAt_cuspFunction_level
  have hdpowmer := UpperHalfPlane.meromorphicAt_cuspFunction_pow hdmer m
  have hhmer := hhw.meromorphicAt_cuspFunction_level
  have hhan : AnalyticAt Complex (cuspFunction N (f * discriminant ^ m)) 0 := by
    rw [← hH]
    simpa only [CongruenceSubgroup.strictLevel_Gamma, SlashAction.slash_one] using
      (ModularFormClass.analyticAt_cuspFunction_slash H 1)
  let A := UpperHalfPlane.laurentQExpansion (N : Real) f
  let D := UpperHalfPlane.laurentQExpansion (N : Real) discriminant
  have hd1w : IsWeakForm (Gamma 1) 12 discriminant :=
    isWeakForm_discriminant.mono le_top
  have hd1per : Function.Periodic (discriminant ∘ ofComplex) (1 : Real) := by
    simpa using hd1w.periodic_level
  have hd1mer := hd1w.meromorphicAt_cuspFunction_level
  have hd1mer' : MeromorphicAt (cuspFunction (1 : ℝ) discriminant) 0 := by
    convert hd1mer using 1
    norm_num
  have hd1an : AnalyticAt Complex (cuspFunction (1 : Real) discriminant) 0 :=
    ModularFormClass.analyticAt_cuspFunction_zero CuspForm.discriminant one_pos
      one_mem_strictPeriods_SL
  have hD1 : (UpperHalfPlane.laurentQExpansion (1 : Real) discriminant).orderTop =
      ((1 : Int) : WithTop Int) := by
    rw [UpperHalfPlane.laurentQExpansion_of_analyticAt hd1an,
      PowerSeries.orderTop_coe, ModularForm.discriminant_qExpansion_order]
    rfl
  let dN : PNat := ⟨N, hN⟩
  have hchange :
      UpperHalfPlane.laurentQExpansion (N : Real) discriminant =
        LaurentSeries.expand Complex dN
          (UpperHalfPlane.laurentQExpansion (1 : Real) discriminant) := by
    simpa [dN] using
      (UpperHalfPlane.laurentQExpansion_pnat_mul (h := (1 : ℝ)) hd1per hd1mer' dN)
  have hD : D.orderTop = ((N : Int) : WithTop Int) := by
    dsimp [D]
    rw [hchange, LaurentSeries.orderTop_expand, hD1]
    simp [dN]
  have hDpow : (D ^ m).orderTop =
      (((m : Int) * (N : Int)) : WithTop Int) := by
    rw [HahnSeries.orderTop_pow, hD]
    norm_cast
  have hseries :
      UpperHalfPlane.laurentQExpansion (N : Real) (f * discriminant ^ m) =
        A * D ^ m := by
    dsimp [A, D]
    rw [UpperHalfPlane.laurentQExpansion_mul hfmer hdpowmer,
      UpperHalfPlane.laurentQExpansion_pow hdmer m]
  have hsnonneg :
      0 <= (UpperHalfPlane.laurentQExpansion (N : Real)
        (f * discriminant ^ m)).orderTop :=
    (UpperHalfPlane.analyticAt_cuspFunction_iff_orderTop_laurentQExpansion_nonneg
      hhmer).mp hhan
  rw [hseries, HahnSeries.orderTop_mul, hDpow] at hsnonneg
  have hAlower :
      (((-((m : Int) * (N : Int))) : Int) : WithTop Int) <= A.orderTop := by
    cases hAo : A.orderTop using WithTop.recTopCoe with
    | top => exact le_top
    | coe a =>
      rw [hAo] at hsnonneg
      norm_cast at hsnonneg ⊢
      omega
  let B : Nat := ((k + 12 * (m : Int)) * (Gamma N).index).toNat / 12
  let cutoff : Int := (B : Int) - (m : Int) * (N : Int)
  have hAcut : ((cutoff + 1 : Int) : WithTop Int) <= A.orderTop := by
    rw [HahnSeries.le_orderTop_iff_forall]
    intro ell hell
    norm_cast at hell
    by_cases hlow : ell < -((m : Int) * (N : Int))
    · exact HahnSeries.coeff_eq_zero_of_lt_orderTop
        ((WithTop.coe_lt_coe.mpr hlow).trans_le hAlower)
    · dsimp [A]
      change (UpperHalfPlane.laurentQExpansion (N : Real)
        ((fun z => F z j) - (fun z => G z j))).coeff ell = 0
      have hclow : -(m : Int) * (N : Int) <= ell := by
        rw [neg_mul]
        exact le_of_not_gt hlow
      have hcup : ell <= (B : Int) - (m : Int) * (N : Int) := by
        dsimp [cutoff] at hell
        omega
      have hc := hcoeff j ell hclow (by simpa [B] using hcup)
      rw [UpperHalfPlane.laurentQExpansion_sub
        hFw.meromorphicAt_cuspFunction_level
        hGw.meromorphicAt_cuspFunction_level,
        HahnSeries.coeff_sub, hc, sub_self]
  have hprodBound :
      (((B + 1 : Nat) : Int) : WithTop Int) <= (A * D ^ m).orderTop := by
    rw [HahnSeries.orderTop_mul, hDpow]
    cases hAo : A.orderTop using WithTop.recTopCoe with
    | top => simp
    | coe a =>
      rw [hAo] at hAcut
      norm_cast at hAcut ⊢
      dsimp [cutoff] at hAcut
      omega
  have hlaurentBound :
      (((B + 1 : Nat) : Int) : WithTop Int) <=
        (UpperHalfPlane.laurentQExpansion (N : Real)
          (f * discriminant ^ m)).orderTop := by
    rwa [hseries]
  have hqcoeff :
      forall i : Nat, i <= B ->
        (qExpansion (N : Real) (f * discriminant ^ m)).coeff i = 0 := by
    intro i hi
    have hiord :
        ((i : Int) : WithTop Int) <
          (UpperHalfPlane.laurentQExpansion (N : Real)
            (f * discriminant ^ m)).orderTop :=
      (WithTop.coe_lt_coe.mpr (by omega)).trans_le hlaurentBound
    have hz := HahnSeries.coeff_eq_zero_of_lt_orderTop hiord
    simpa [UpperHalfPlane.laurentQExpansion_of_analyticAt hhan] using hz
  have hqorder :
      ((B : Nat) : ENat) <
        (qExpansion (N : Real) (f * discriminant ^ m)).order := by
    have hn := PowerSeries.nat_le_order
      (qExpansion (N : Real) (f * discriminant ^ m)) (B + 1)
      (fun i hi => hqcoeff i (Nat.le_of_lt_succ hi))
    have hsucc : ((B : Nat) : ENat) < ((B + 1 : Nat) : ENat) := by
      exact_mod_cast Nat.lt_succ_self B
    exact hsucc.trans_le hn
  have hHzero : H = 0 := by
    apply ModularForm.sturm_bound_finiteIndex_SL2Z H
    simpa [B, CongruenceSubgroup.strictWidthInfty_Gamma, hH] using hqorder
  have hmulzero : f tau * discriminant tau ^ m = 0 := by
    have ht := congrFun hH tau
    rw [hHzero] at ht
    simpa using ht.symm
  have hfzero : f tau = 0 :=
    (mul_eq_zero.mp hmulzero).resolve_right
      (pow_ne_zero m (discriminant_ne_zero tau))
  exact sub_eq_zero.mp hfzero

end

end TauCetiRoadmap.VectorValuedModularFunctions
