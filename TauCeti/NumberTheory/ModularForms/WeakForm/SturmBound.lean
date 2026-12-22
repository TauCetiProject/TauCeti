/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.LevelOne.QExpansion
public import TauCeti.NumberTheory.ModularForms.SturmBound
public import TauCeti.NumberTheory.ModularForms.WeakForm.Basic
public import Mathlib.Algebra.Order.Floor.Div

/-!
# A Sturm test for weak forms on `Γ(N)`

Let `f` be a weak form of weight `k` on `Γ(N)` such that `f Δᵐ` is bounded at every cusp, so that
`f Δᵐ` is a modular form of weight `K = k + 12 m` on `Γ(N)`, and let
`B = ⌊max 0 (K [SL₂(ℤ) : Γ(N)]) / 12⌋` be its Sturm bound in the parameter
`q_N = exp (2 π i τ / N)`, the strict width of `Γ(N)` at `i∞`; so `B = 0` when `K < 0`. In `q_N`
the discriminant has order `N`
(`TauCeti.ModularForm.orderTop_laurentQExpansion_discriminant_pow`), so `Δᵐ` has order `m N`.
Since `f Δᵐ` has no pole at `i∞`, the Laurent expansion of `f` in `q_N` has no coefficient below
`-m N`. If its coefficients of index `ℓ` with `-m N ≤ ℓ ≤ B - m N` all vanish, then `f Δᵐ`
vanishes to order greater than `B`, so it is zero by the Sturm bound
`ModularForm.sturm_bound_finiteIndex_SL2Z`, and so is `f` because `Δ` has no zeros on `ℍ`.
Boundedness of `f Δᵐ` at every cusp is needed, not only at `i∞`: a pole of `f` at another cusp
that `Δᵐ` does not clear would make `f Δᵐ` fail to be a modular form.

## Main declarations

* `TauCeti.IsWeakForm.eq_zero_of_sturm_bound`: a weak form on `Γ(N)` whose poles are cleared by
  `Δᵐ` at every cusp, and whose Laurent coefficients at `i∞` vanish from `-m N` up to `B - m N`,
  is zero.

## References

* J. Sturm, *On the congruence of modular forms*, Number theory (New York, 1984–1985), Lecture
  Notes in Math. 1240, Springer, 1987, 275–280.
-/

public section

open UpperHalfPlane ModularForm CongruenceSubgroup
open Function Filter Topology
open TauCeti.UpperHalfPlane
open scoped MatrixGroups

namespace TauCeti

variable {k : ℤ}

/-- **A Sturm test for weak forms on `Γ(N)`.** Let `f` be a weak form of weight `k` on `Γ(N)` such
that `f Δᵐ` is bounded at every cusp, and let `B = ⌊max 0 ((k + 12 m) [SL₂(ℤ) : Γ(N)]) / 12⌋` be
the Sturm bound in weight `k + 12 m` (so `B = 0` when `k + 12 m < 0`). If the Laurent
coefficients of `f` at `i∞` in `q_N = exp (2 π i τ / N)` vanish at every index `ℓ` with
`-m N ≤ ℓ ≤ B - m N`, then `f = 0`. The coefficients below `-m N` vanish automatically, since
`f Δᵐ` has no pole at `i∞`. -/
theorem IsWeakForm.eq_zero_of_sturm_bound {N : ℕ} [NeZero N] {f : ℍ → ℂ} (m : ℕ)
    (hf : IsWeakForm (Gamma N) k f)
    (hpole : ∀ g : SL(2, ℤ),
      IsBoundedAtImInfty ((f * discriminant ^ m) ∣[k + 12 * (m : ℤ)] g))
    (hcoeff : ∀ ℓ : ℤ, -(m : ℤ) * N ≤ ℓ →
      ℓ ≤ ((((k + 12 * (m : ℤ)) * (Gamma N).index).toNat / 12 : ℕ) : ℤ) - m * N →
      (laurentQExpansion N f).coeff ℓ = 0) :
    f = 0 := by
  set B := ((k + 12 * (m : ℤ)) * (Gamma N).index).toNat / 12
  have hΔm : IsWeakForm (Gamma N) (12 * m) (discriminant ^ m) := by
    have := (isWeakForm_discriminant.pow m).mono (le_top : Gamma N ≤ ⊤)
    rwa [mul_comm] at this
  -- `f Δᵐ` is a modular form of weight `k + 12 m` on `Γ(N)`
  obtain ⟨P, hP⟩ := exists_modularForm_coe_eq_iff.mpr ⟨hf.mul hΔm, hpole⟩
  have hPan : AnalyticAt ℂ (cuspFunction N P) 0 := by
    simpa [strictLevel_Gamma] using
      ModularFormClass.analyticAt_cuspFunction_slash (Γ := Gamma N) P 1
  have hL : laurentQExpansion N P =
      laurentQExpansion N f * laurentQExpansion N (discriminant ^ m) := by
    rw [hP, laurentQExpansion_mul hf.meromorphicAt_cuspFunction_level
      hΔm.meromorphicAt_cuspFunction_level]
  have hord : (laurentQExpansion N (discriminant ^ m)).orderTop = ((m * N : ℕ) : ℤ) := by simp
  -- the Laurent expansion of `f` has order greater than `B - m N`
  have hlt : (((B : ℤ) - m * N : ℤ) : WithTop ℤ) < (laurentQExpansion N f).orderTop := by
    by_contra! hle
    obtain ⟨o, ho⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_le_ne_top WithTop.coe_ne_top hle)
    have h0 := (analyticAt_cuspFunction_iff_orderTop_laurentQExpansion_nonneg
      hPan.meromorphicAt).mp hPan
    rw [hL, HahnSeries.orderTop_mul, ← ho, hord] at h0
    have h0' : (0 : ℤ) ≤ o + ((m * N : ℕ) : ℤ) := by exact_mod_cast h0
    refine HahnSeries.coeff_orderTop_ne ho.symm (hcoeff o (by push_cast at h0'; linarith) ?_)
    exact WithTop.coe_le_coe.mp (ho ▸ hle)
  -- so `f Δᵐ` vanishes to order greater than `B` at `i∞`
  have hPord : ((B : ℤ) : WithTop ℤ) < (laurentQExpansion N P).orderTop := by
    rw [hL, HahnSeries.orderTop_mul, hord]
    calc ((B : ℤ) : WithTop ℤ) = (((B : ℤ) - m * N : ℤ) : WithTop ℤ) + ((m * N : ℕ) : ℤ) := by
          -- `WithTop ℤ` is not a ring, so `ring` cannot cancel `m N` there: prove the
          -- cancellation in `ℤ` and transport it along the coercion with `exact_mod_cast`
          exact_mod_cast (show (B : ℤ) = (B - m * N) + ((m * N : ℕ) : ℤ) by push_cast; ring)
      _ < _ := WithTop.add_lt_add_right WithTop.coe_ne_top hlt
  have hP0 : P = 0 := by
    refine ModularForm.sturm_bound_finiteIndex_SL2Z P (lt_of_lt_of_le
      (by exact_mod_cast Nat.lt_succ_self B) (PowerSeries.nat_le_order _ _ fun i hi ↦ ?_))
    have hi' : ((i : ℤ) : WithTop ℤ) < (laurentQExpansion N P).orderTop :=
      lt_of_le_of_lt (by exact_mod_cast Nat.lt_succ_iff.mp hi) hPord
    have := HahnSeries.coeff_eq_zero_of_lt_orderTop hi'
    rwa [laurentQExpansion_of_analyticAt hPan, LaurentSeries.coeff_coe_powerSeries,
      ← strictWidthInfty_Gamma N] at this
  funext τ
  have hτ := congrFun hP τ
  rw [hP0] at hτ
  simpa [discriminant_ne_zero τ] using hτ.symm

/-- An explicit common exponent simultaneously clears a uniform pole bound and makes the
cleared scalar weight nonnegative. -/
def uniformClearingExponent (k : ℤ) (N pmax : ℕ) : ℕ :=
  max (pmax ⌈/⌉ N) ((-k).toNat ⌈/⌉ 12)

/-- The uniform exponent is the maximum of the pole and weight ceiling quotients. -/
theorem uniformClearingExponent_def (k : ℤ) (N pmax : ℕ) :
    uniformClearingExponent k N pmax = max (pmax ⌈/⌉ N) ((-k).toNat ⌈/⌉ 12) := (rfl)

/-- The explicit uniform exponent clears every pole of size at most `pmax` and makes the
discriminant-shifted weight nonnegative. -/
theorem uniformClearingExponent_spec (k : ℤ) (N pmax : ℕ) (hN : 0 < N) :
    pmax ≤ uniformClearingExponent k N pmax * N ∧
      0 ≤ k + 12 * (uniformClearingExponent k N pmax : ℤ) := by
  have hpceil : pmax ≤ N * (pmax ⌈/⌉ N) :=
    (ceilDiv_le_iff_le_mul hN).mp le_rfl
  have hkceil : (-k).toNat ≤ 12 * ((-k).toNat ⌈/⌉ 12) :=
    (ceilDiv_le_iff_le_mul (by omega)).mp le_rfl
  have hpmax : pmax ⌈/⌉ N ≤ uniformClearingExponent k N pmax :=
    le_max_left _ _
  have hkmax : (-k).toNat ⌈/⌉ 12 ≤ uniformClearingExponent k N pmax :=
    le_max_right _ _
  constructor
  · rw [mul_comm]
    exact hpceil.trans (Nat.mul_le_mul_left N hpmax)
  · by_cases hk : 0 ≤ k
    · positivity
    · have hkcast : ((-k).toNat : ℤ) = -k := by
        rw [Int.toNat_of_nonneg (by omega)]
      have hkmul : ((12 * ((-k).toNat ⌈/⌉ 12) : ℕ) : ℤ) ≤
          12 * (uniformClearingExponent k N pmax : ℤ) := by
        exact_mod_cast Nat.mul_le_mul_left 12 hkmax
      have hkceilInt : ((-k).toNat : ℤ) ≤
          ((12 * ((-k).toNat ⌈/⌉ 12) : ℕ) : ℤ) := by
        exact_mod_cast hkceil
      calc
        0 = k + ((-k).toNat : ℤ) := by rw [hkcast]; ring
        _ ≤ k + ((12 * ((-k).toNat ⌈/⌉ 12) : ℕ) : ℤ) :=
          add_le_add_right hkceilInt k
        _ ≤ k + 12 * (uniformClearingExponent k N pmax : ℤ) :=
          add_le_add_right hkmul k

/-- Explicit Laurent pole inequalities at every cusp imply boundedness after multiplying a
single weak form by the supplied power of the discriminant. -/
theorem IsWeakForm.isBoundedAtImInfty_discriminant_pow_mul_of_pole_bounds
    {N : ℕ} [NeZero N] {f : ℍ → ℂ} (hf : IsWeakForm (Gamma N) k f)
    (m : ℕ) (p : SL(2, ℤ) → ℕ)
    (hpole : ∀ γ, ((-(p γ : ℤ) : ℤ) : WithTop ℤ) ≤
      (laurentQExpansion (N : ℝ) (f ∣[k] γ)).orderTop)
    (hclear : ∀ γ, p γ ≤ m * N) :
    ∀ γ : SL(2, ℤ), IsBoundedAtImInfty
      ((f * discriminant ^ m : ℍ → ℂ) ∣[k + 12 * (m : ℤ)] γ) := by
  have hNpos : 0 < N := NeZero.pos N
  have hΔm := isWeakForm_discriminant.pow m
  have hweight : k + 12 * (m : ℤ) = k + (m : ℤ) * 12 := by ring
  have hΔ : IsWeakForm (Gamma N) 12 discriminant :=
    isWeakForm_discriminant.mono le_top
  intro γ
  rw [hweight, mul_slash_SL2, hΔm.slash_eq γ (Subgroup.mem_top γ)]
  have hper : Periodic ((f ∣[k] γ : ℍ → ℂ) ∘ ofComplex) (N : ℝ) := by
    simpa [strictLevel_Gamma] using periodic_slash_comp_ofComplex hf.slash_eq γ
  have hmer : MeromorphicAt (cuspFunction (N : ℝ) (f ∣[k] γ)) 0 := by
    simpa only [strictLevel_Gamma] using hf.meromorphicAt_cuspFunction_slash γ
  have hseries : laurentQExpansion (N : ℝ) ((f ∣[k] γ) * discriminant ^ m) =
      laurentQExpansion (N : ℝ) (f ∣[k] γ) *
        laurentQExpansion (N : ℝ) (discriminant ^ m) := by
    rw [laurentQExpansion_mul hmer (hΔ.pow m).meromorphicAt_cuspFunction_level]
  have hnonneg : 0 ≤ (laurentQExpansion (N : ℝ)
      ((f ∣[k] γ) * discriminant ^ m)).orderTop := by
    rw [hseries, HahnSeries.orderTop_mul,
      TauCeti.ModularForm.orderTop_laurentQExpansion_discriminant_pow]
    cases hA : (laurentQExpansion (N : ℝ) (f ∣[k] γ)).orderTop using WithTop.recTopCoe with
    | top => simp
    | coe a =>
        have hp := hpole γ
        have hc := hclear γ
        rw [hA] at hp
        have hpInt : -(p γ : ℤ) ≤ a := by exact_mod_cast hp
        have hcInt : (p γ : ℤ) ≤ (m : ℤ) * (N : ℤ) := by exact_mod_cast hc
        have hnonnegInt : 0 ≤ a + (m : ℤ) * (N : ℤ) := by
          linarith only [hpInt, hcInt]
        simpa only [WithTop.coe_zero, WithTop.coe_add, WithTop.coe_mul,
          WithTop.coe_natCast] using (WithTop.coe_le_coe.mpr hnonnegInt)
  have hprodper : Periodic
      (((f ∣[k] γ) * discriminant ^ m : ℍ → ℂ) ∘ ofComplex) (N : ℝ) := by
    intro z
    exact congrArg₂ (· * ·) (hper z) (congrArg (· ^ m) (hΔ.periodic_level z))
  have hprodmer : MeromorphicAt
      (cuspFunction (N : ℝ) ((f ∣[k] γ) * discriminant ^ m)) 0 :=
    meromorphicAt_cuspFunction_mul hmer (hΔ.pow m).meromorphicAt_cuspFunction_level
  exact Tendsto.isBigO_one ℝ (tendsto_laurentQExpansion_coeff_zero
    (by exact_mod_cast hNpos) hprodper hprodmer hnonneg)

end TauCeti
