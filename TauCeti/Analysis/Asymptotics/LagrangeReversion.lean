/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.RingTheory.PowerSeries.Substitution
public import TauCeti.Analysis.Asymptotics.Expansion.Basic

import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import TauCeti.Order.Filter.AtTopBot
import TauCeti.Analysis.Asymptotics.Expansion.PowerSeries
import TauCeti.RingTheory.PowerSeries.LagrangeBurmann
import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# Lagrange's reversion formula (DLMF 2.2.7–2.2.8)

Let `f(x) - x ∼ f₀ + f₁ x⁻¹ + f₂ x⁻² + ⋯` as `x → ∞`, and let `x(y)` solve `f(x(y)) = y` with
`x(y) → ∞`. Then `y - x(y) ∼ F₀ + F₁ y⁻¹ + F₂ y⁻² + ⋯` as `y → ∞`, where `F₀ = f₀` and, for
`s ≥ 1`, `s F_s` is the coefficient of `X^{s+1}` in `(1 + f₀ X + f₁ X² + ⋯)^s`, that is, the
coefficient of `x⁻¹` in the expansion of `f(x)^s`.

The proof writes `1 / f(x)` as an asymptotic power series `X (1 + X C)⁻¹` in `x⁻¹`, where
`C = ∑ fₙ Xⁿ`, inverts it with `Asymptotics.hasAsymptoticExpansion_pow_substInv` to expand
`1 / x(y)` in powers of `y⁻¹`, and substitutes this into `y - x(y) = f(x(y)) - x(y)`. The
coefficients of the composite are identified by the Lagrange inversion formula
`PowerSeries.natCast_mul_coeff_subst_eq_coeff_succ_one_add_X_mul_pow`.

## Main results

* `Asymptotics.reversionCoeff`: the coefficients `F_s` of DLMF 2.2.8, with
  `Asymptotics.reversionCoeff_zero`, `Asymptotics.reversionCoeff_one`,
  `Asymptotics.reversionCoeff_two`: `F₀ = f₀`, `F₁ = f₁`, `F₂ = f₂ + f₀ f₁`.
* `Asymptotics.coeff_subst_eq_reversionCoeff`: `F_s` is the coefficient of `X^s` in `C(T)`,
  where `T` is the compositional inverse of `X (1 + X C)⁻¹`.
* `Asymptotics.hasAsymptoticExpansion_reversion_of_tendsto`: Lagrange's reversion in a normed
  field of characteristic zero, along arbitrary filters at infinity.
* `Asymptotics.hasAsymptoticExpansion_reversion_of_isEquivalent`: the form on sets `S, S′`, with
  the inverse branch selected by `x(y) ∼ y`; it needs no monotonicity and covers complex inverse
  branches.
* `Asymptotics.hasAsymptoticExpansion_reversion`: the real form, for `f` monotone on `[a, ∞)`
  (DLMF 2.2.7–2.2.8).

## References

* [DLMF] *NIST Digital Library of Mathematical Functions*, §2.2, <https://dlmf.nist.gov/2.2>.
* F. W. J. Olver, *Asymptotics and Special Functions*, Academic Press, 1974, Chapter 1, §5.

The results are adapted from the lean-DLMF project (<https://github.com/bjbraams/lean-DLMF>),
files `DLMF/AsymptoticApproximations/Basics/Transcendental.lean` (`lagrange_reversion`,
`lagrange_reversion_of_isEquivalent`, `lagrangeReversionCoeff_le_two`) and
`DLMFMathlib/Analysis/Asymptotics/AsymptoticInversion.lean` (`mcMahon_inversion`).
-/

public section

open Filter Topology PowerSeries Set

namespace Asymptotics

variable {𝕜 : Type*}

section Coefficients

variable [Field 𝕜]

/-- The reversion coefficients of DLMF 2.2.8: `F₀ = f₀` and, for `s ≥ 1`, `s F_s` is the
coefficient of `X^{s+1}` in `(1 + f₀ X + f₁ X² + ⋯)^s`. -/
noncomputable def reversionCoeff (fc : ℕ → 𝕜) (s : ℕ) : 𝕜 :=
  if s = 0 then fc 0 else (s : 𝕜)⁻¹ * coeff (s + 1) ((1 + X * PowerSeries.mk fc) ^ s)

/-- The defining formula of `reversionCoeff`. -/
theorem reversionCoeff_def (fc : ℕ → 𝕜) (s : ℕ) :
    reversionCoeff fc s =
      if s = 0 then fc 0 else (s : 𝕜)⁻¹ * coeff (s + 1) ((1 + X * PowerSeries.mk fc) ^ s) :=
  (rfl)

/-- The constant reversion coefficient is `F₀ = f₀`. -/
@[simp]
theorem reversionCoeff_zero (fc : ℕ → 𝕜) : reversionCoeff fc 0 = fc 0 := (rfl)

/-- For `s ≠ 0`, `F_s` is `s⁻¹` times the coefficient of `X^{s+1}` in `(1 + X ∑ fₙ Xⁿ)^s`. -/
theorem reversionCoeff_of_ne_zero (fc : ℕ → 𝕜) {s : ℕ} (hs : s ≠ 0) :
    reversionCoeff fc s = (s : 𝕜)⁻¹ * coeff (s + 1) ((1 + X * PowerSeries.mk fc) ^ s) := by
  simp [reversionCoeff, hs]

/-- The first reversion coefficient is `F₁ = f₁`. -/
@[simp]
theorem reversionCoeff_one (fc : ℕ → 𝕜) : reversionCoeff fc 1 = fc 1 := by
  simp [reversionCoeff_of_ne_zero, coeff_succ_X_mul]

/-- The second reversion coefficient is `F₂ = f₂ + f₀ f₁`, in characteristic other than `2`. -/
@[simp]
theorem reversionCoeff_two [NeZero (2 : 𝕜)] (fc : ℕ → 𝕜) :
    reversionCoeff fc 2 = fc 2 + fc 0 * fc 1 := by
  -- Factor out X so coeff_succ_X_mul reduces the quadratic coefficient to a linear one.
  rw [reversionCoeff_of_ne_zero fc two_ne_zero,
    show (1 + X * PowerSeries.mk fc) ^ 2 =
      1 + X * (2 * PowerSeries.mk fc + X * (PowerSeries.mk fc * PowerSeries.mk fc)) by ring]
  rw [← map_ofNat C 2]
  simp [coeff_one, coeff_X, coeff_mul, Finset.Nat.sum_antidiagonal_succ]
  field_simp
  ring

/-- `F_s` is the coefficient of `X^s` in `C(T)`, where `C = ∑ fₙ Xⁿ` and `T` is the
compositional inverse of `X (1 + X C)⁻¹`, in the sense that `T (X (1 + X C)⁻¹) = X`. -/
theorem coeff_subst_eq_reversionCoeff [CharZero 𝕜] {fc : ℕ → 𝕜} {T : 𝕜⟦X⟧}
    (hT : PowerSeries.subst (X * (1 + X * PowerSeries.mk fc)⁻¹ : 𝕜⟦X⟧) T = X) (s : ℕ) :
    coeff s (PowerSeries.subst T (PowerSeries.mk fc)) = reversionCoeff fc s := by
  let Φ : 𝕜⟦X⟧ := 1 + X * PowerSeries.mk fc
  let P : 𝕜⟦X⟧ := X * Φ⁻¹
  change T.subst P = X at hT
  have hP0 : constantCoeff P = 0 := by simp [P]
  have hT0 : constantCoeff T = 0 := by
    simpa [constantCoeff_subst_of_constantCoeff_zero' hP0] using congrArg constantCoeff hT
  rcases eq_or_ne s 0 with rfl | hs
  · simp [coeff_zero_eq_constantCoeff_apply, constantCoeff_subst_of_constantCoeff_zero' hT0]
  · have hP1 : coeff 1 P ≠ 0 := by simp [P, Φ, coeff_succ_X_mul]
    have hPne : P ≠ 0 := fun h => hP1 (by simp [h])
    have hP : HasSubst P := .of_constantCoeff_zero' hP0
    have hT' : T = X * Φ.subst T := by
      apply substAlgHom_injective hP hPne
      rw [coe_substAlgHom, hT, subst_mul hP, subst_X hP,
        subst_comp_subst_apply (.of_constantCoeff_zero' hT0) hP, hT, X_subst]
      change X = X * Φ⁻¹ * Φ
      rw [mul_assoc, PowerSeries.inv_mul_cancel _ (by simp [Φ]), mul_one]
    have hs' : (s : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr hs
    rw [reversionCoeff_of_ne_zero fc hs,
      ← PowerSeries.natCast_mul_coeff_subst_eq_coeff_succ_one_add_X_mul_pow hT' s,
      inv_mul_cancel_left₀ hs']

end Coefficients

section Reversion

variable [NormedField 𝕜] [CharZero 𝕜]

/-- **Lagrange's reversion** (DLMF 2.2.7–2.2.8) in a normed field of characteristic zero. Let
`m` be a filter at infinity on which `f(x) - x ∼ ∑ fₙ x⁻ⁿ`, and let `x(y)` tend to `m` along a
filter `l` and solve `f(x(y)) = y` eventually. Then `y - x(y) ∼ ∑ F_s y⁻ˢ` along `l`, with
`F_s = reversionCoeff fc s`. -/
theorem hasAsymptoticExpansion_reversion_of_tendsto {m l : Filter 𝕜} {f x : 𝕜 → 𝕜}
    {fc : ℕ → 𝕜} (hm : m ≤ Bornology.cobounded 𝕜)
    (hf : HasAsymptoticExpansion m (fun n z => (z ^ n)⁻¹) fc fun z => f z - z)
    (hx : Tendsto x l m) (hxy : ∀ᶠ y in l, f (x y) = y) :
    HasAsymptoticExpansion l (fun n y => (y ^ n)⁻¹) (reversionCoeff fc) fun y => y - x y := by
  set Φ : 𝕜⟦X⟧ := 1 + X * PowerSeries.mk fc
  set P : 𝕜⟦X⟧ := X * Φ⁻¹
  have hP0 : constantCoeff P = 0 := by simp [P]
  have hP1 : coeff 1 P ≠ 0 := by simp [P, Φ, coeff_succ_X_mul]
  have hscale : (fun (n : ℕ) (z : 𝕜) => (z ^ n)⁻¹) = fun n z => z⁻¹ ^ n := by
    funext n z; exact (inv_pow z n).symm
  rw [hscale] at hf ⊢
  have hσ : Tendsto (fun z : 𝕜 => z⁻¹) m (𝓝 0) := tendsto_inv₀_cobounded.mono_left hm
  have hG : HasAsymptoticExpansion m (fun n z => z⁻¹ ^ n)
      (fun n => coeff n (PowerSeries.mk fc)) fun z => f z - z :=
    hf.congr_coeff fun n => (coeff_mk n fc).symm
  have hX : HasAsymptoticExpansion m (fun n z => z⁻¹ ^ n) (fun n => coeff n (X : 𝕜⟦X⟧))
      fun z => z⁻¹ := by
    simpa using hasAsymptoticExpansion_pow_eval hσ Polynomial.X
  -- `1 / f(z) = z⁻¹ (1 + z⁻¹ (f z - z))⁻¹ ∼ X (1 + X C)⁻¹`
  have hH : HasAsymptoticExpansion m (fun n z => z⁻¹ ^ n) (fun n => coeff n P)
      fun z => (f z)⁻¹ := by
    have h1 := hasAsymptoticExpansion_pow_mul hσ hX (hasAsymptoticExpansion_pow_inv hσ
      (by simp) (hasAsymptoticExpansion_pow_add (hasAsymptoticExpansion_pow_const 1)
        (hasAsymptoticExpansion_pow_mul hσ hX hG)))
    have hne : ∀ᶠ z in m, z ≠ 0 := (Bornology.eventually_ne_cobounded 0).filter_mono hm
    refine (h1.congr' (hne.mono fun z hz => ?_)).congr_coeff fun n => by simp [P, Φ]
    simp only [Pi.mul_apply, Pi.inv_apply, Pi.add_apply]
    field_simp [hz]
    ring
  have heq : ∀ᶠ y in l, (f (x y))⁻¹ = y⁻¹ := hxy.mono fun y hy => by rw [hy]
  have hs := hasAsymptoticExpansion_pow_substInv (w := fun y => y⁻¹) hσ hH hP0 hP1 hx heq
  have hw : Tendsto (fun y : 𝕜 => y⁻¹) l (𝓝 0) := by
    have h := (hH.comp_tendsto hx).tendsto_constantCoeff (hσ.comp hx)
    rw [hP0] at h
    exact h.congr' heq
  refine ((hasAsymptoticExpansion_pow_subst hw hx (constantCoeff_substInvOfIsUnit P _) hG hs).congr'
    (hxy.mono fun y hy => by dsimp only; rw [hy])).congr_coeff fun n =>
    coeff_subst_eq_reversionCoeff (subst_substInvOfIsUnit_left P hP0 hP1.isUnit) n

/-- **Lagrange's reversion on sets** (DLMF 2.2.7–2.2.8), in a normed field of characteristic
zero such as `ℂ`. If `f(x) - x ∼ ∑ fₙ x⁻ⁿ` as `x → ∞` in `S`, and `x(y) ∼ y` satisfies
`x(y) ∈ S` and `f(x(y)) = y` for large `y` in `S′`, then `y - x(y) ∼ ∑ F_s y⁻ˢ` as `y → ∞` in
`S′`. No monotonicity is needed: the inverse branch is selected by `x(y) ∼ y`. -/
theorem hasAsymptoticExpansion_reversion_of_isEquivalent {S S' : Set 𝕜} {f x : 𝕜 → 𝕜}
    {fc : ℕ → 𝕜}
    (hf : HasAsymptoticExpansion (Bornology.cobounded 𝕜 ⊓ 𝓟 S) (fun n z => (z ^ n)⁻¹) fc
      fun z => f z - z)
    (hx : x ~[Bornology.cobounded 𝕜 ⊓ 𝓟 S'] id)
    (hxy : ∀ᶠ y in Bornology.cobounded 𝕜 ⊓ 𝓟 S', x y ∈ S ∧ f (x y) = y) :
    HasAsymptoticExpansion (Bornology.cobounded 𝕜 ⊓ 𝓟 S') (fun n y => (y ^ n)⁻¹)
      (reversionCoeff fc) fun y => y - x y := by
  have hxc := tendsto_norm_atTop_iff_cobounded.mp
    (hx.isBigO_symm.trans_tendsto_norm_atTop
      (tendsto_norm_cobounded_atTop.mono_left inf_le_left))
  exact hasAsymptoticExpansion_reversion_of_tendsto inf_le_left hf
    (tendsto_inf.mpr ⟨hxc, tendsto_principal.mpr (hxy.mono fun _ h => h.1)⟩)
    (hxy.mono fun _ h => h.2)

end Reversion

/-- **Lagrange's reversion** (DLMF 2.2.7–2.2.8). Let `f` be monotone on `[a, ∞)` with
`f(x) - x ∼ f₀ + f₁ x⁻¹ + f₂ x⁻² + ⋯` as `x → +∞`, and let `x(y) > a` solve `f(x(y)) = y` for
every `y > f(a)`. Then `y - x(y) ∼ F₀ + F₁ y⁻¹ + F₂ y⁻² + ⋯` as `y → +∞`, where
`F_s = reversionCoeff fc s`. -/
theorem hasAsymptoticExpansion_reversion {f : ℝ → ℝ} {a : ℝ} {fc : ℕ → ℝ}
    (hmono : MonotoneOn f (Ici a))
    (hf : HasAsymptoticExpansion atTop (fun n x => (x ^ n)⁻¹) fc fun x => f x - x)
    {x : ℝ → ℝ} (hx : ∀ y, f a < y → x y ∈ Ioi a ∧ f (x y) = y) :
    HasAsymptoticExpansion atTop (fun n y => (y ^ n)⁻¹) (reversionCoeff fc) fun y => y - x y := by
  have hxt := hmono.tendsto_atTop_of_eventually_apply_eq
    ((eventually_gt_atTop (f a)).mono fun y hy => ⟨(hx y hy).1.le, (hx y hy).2⟩)
  exact hasAsymptoticExpansion_reversion_of_tendsto IsOrderBornology.atTop_le_cobounded hf hxt
    ((eventually_gt_atTop (f a)).mono fun y hy => (hx y hy).2)

end Asymptotics
