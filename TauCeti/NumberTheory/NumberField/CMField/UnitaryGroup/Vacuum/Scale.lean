/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Vacuum.Combination
import TauCeti.Analysis.Complex.Circle.BigOperators

/-!
# Vacuum scales and the values of the integral vacuum

Let `W` be Weil data for a CM type of a CM field `E` and `vac₁` the vacuum of the space of data of
rank one and signature `1`. A *vacuum scale* with constants `C` and `q₁` is a nonzero `c : ℂ` such
that every value `c * vac₁ (finVec x)`, `x` a finite adele, is an algebraic integer and each of
its conjugates under the automorphisms of `ℂ` has absolute value at most `exp (C * q₁ ^ 2)`.

At a finite point `finVec x` (archimedean part `0`, finite part `x`) the vacuum of rank `#n` is the
finite vacuum of `x`, which splits over the coordinates. So the value of the integral vacuum
`vac° = c ^ #n • vac` at `finVec x` is the product of the values `c * vac₁ (finVec x_i)`, and a
vacuum scale makes these values integral, with conjugates at most `exp (C * q₁ ^ 2) ^ #n`.

## Main definitions

* `TauCeti.WeilData.IsVacuumScale W C q₁ c`: `c` is a vacuum scale with constants `C` and `q₁`.

## Main results

* `TauCeti.WeilData.dataVacuum_finVec`: the value of the vacuum at `finVec x` is the finite vacuum
  of `x`.
* `TauCeti.WeilData.finiteVacuum_eq_prod`: the finite vacuum is the product of the finite vacua of
  rank one of the coordinates.
* `TauCeti.WeilData.integralVacuum_finVec`: the value of the integral vacuum at `finVec x` is
  `∏ i, c * vac₁ (finVec x_i)`.
* `TauCeti.WeilData.IsVacuumScale.isIntegral_integralVacuum_finVec`,
  `TauCeti.WeilData.IsVacuumScale.norm_integralVacuum_finVec_le`,
  `TauCeti.WeilData.IsVacuumScale.integralVacuum_finVec_zero_ne_zero`: for a vacuum scale, the
  values of the integral vacuum at the finite points are integral, have conjugates at most
  `exp (C * q₁ ^ 2) ^ #n`, and do not all vanish.

## Provenance

Adapted from `New.Parameters.IsVacuumScale`, `New.intVacuum`, `New.intVacuum_finVec_eq_prod`,
`New.norm_intVacuum_le_one`, `New.norm_gal_intVacuum_le`, `New.norm_ringEquiv_intVacuum_le` and
`New.exists_intVacuum_ne_zero` in `src/New/Derivatives/Vacuum/IntegralVacuum.lean` of grh-lean
(https://github.com/lsernau/grh-lean, commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
Apache 2.0, Copyright 2026 Anthropic, PBC). Adapted, not copied: there the vacuum scale is a fixed
choice with a fixed constant; here being a vacuum scale is a predicate on a parameter `c` with
explicit constants. Integrality at every prime under every embedding is stated as `IsIntegral ℤ`,
and conjugates are taken under all automorphisms of `ℂ` instead of those over the reflex field.
-/

public section

open NumberField IsDedekindDomain.FiniteAdeleRing
open scoped NumberField NumberField.AdeleRing

namespace TauCeti

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]

namespace WeilData

variable {Φ : CMType E} (W : WeilData Φ) {n : Type*} [Fintype n] [DecidableEq n]

/-- **Vacuum scales.** `c` is a vacuum scale with constants `C` and `q₁` if it is nonzero and,
for every finite adele `x`, the value `c * vac₁ (finVec x)` of the scaled vacuum of rank one and
signature `1` is an algebraic integer whose conjugates under all automorphisms of `ℂ` have
absolute value at most `exp (C * q₁ ^ 2)`. When the reflex field has a single infinite place, the
absolute values of the conjugates under all of `Aut ℂ` are those of the conjugates over the reflex
field (`RingEquiv.exists_algEquiv_complex_norm_eq`), so the bound is the bound on the conjugates
over the reflex field. That a vacuum scale exists at every level `q₁` with a constant `C` that does
not depend on the level is a separate statement. -/
structure IsVacuumScale (C q₁ : ℝ) (c : ℂ) : Prop where
  /-- A vacuum scale is nonzero. -/
  ne_zero : c ≠ 0
  /-- The scaled values of the vacuum of rank one at the finite points are algebraic integers. -/
  isIntegral (x : Unit → 𝔸ᶠ[E]) :
    IsIntegral ℤ (c * W.dataVacuum (1 : Unit → ℤˣ) (W.finVec x))
  /-- The conjugates of the scaled values of the vacuum of rank one at the finite points have
  absolute value at most `exp (C * q₁ ^ 2)`. -/
  norm_le (σ : ℂ ≃+* ℂ) (x : Unit → 𝔸ᶠ[E]) :
    ‖σ (c * W.dataVacuum (1 : Unit → ℤˣ) (W.finVec x))‖ ≤ Real.exp (C * q₁ ^ 2)

/-- At the finite point `finVec x` the vacuum of the space of data is the finite vacuum of `x`,
whatever the signature. -/
theorem dataVacuum_finVec (s : n → ℤˣ) (x : n → 𝔸ᶠ[E]) :
    W.dataVacuum s (W.finVec x) = W.finiteVacuum n x := by
  rw [dataVacuum_apply, finVec_eq_coordEquiv, adelicVacuum_coordEquiv, Fock.gaussian_apply]
  simp

omit [DecidableEq n] in
/-- The finite vacuum of rank `#n` is the product of the finite vacua of rank one of the
coordinates. -/
theorem finiteVacuum_eq_prod (x : n → 𝔸ᶠ[E]) :
    W.finiteVacuum n x = ∏ i, W.finiteVacuum Unit fun _ ↦ x i := by
  by_cases hx : x ∈ piIntegralAdeles (𝓞 E) E n
  · have hi (i : n) : (fun _ : Unit ↦ x i) ∈ piIntegralAdeles (𝓞 E) E Unit :=
      mem_piIntegralAdeles.2 fun _ ↦ mem_piIntegralAdeles.1 hx i
    have hsum (g : n → 𝔸ᶠ[E]) :
        W.selfDualAddChar (∑ i, g i) = ∏ i, W.selfDualAddChar (g i) := by
      exact map_prod W.selfDualAddChar.toMonoidHom (Multiplicative.ofAdd ∘ g) Finset.univ
    simp only [W.finiteVacuum_of_mem hx, W.finiteVacuum_of_mem (hi _), semichar_apply,
      Fintype.sum_unique, Finset.mul_sum, hsum, Circle.coe_prod]
  · obtain ⟨i, hi⟩ := not_forall.1 (mt mem_piIntegralAdeles.2 hx)
    rw [W.finiteVacuum_of_notMem hx, Finset.prod_eq_zero (Finset.mem_univ i)]
    exact W.finiteVacuum_of_notMem fun h ↦ hi (mem_piIntegralAdeles.1 h ())

/-- **The integral vacuum at a finite point** is the product over the coordinates `x i` of the
values `c * vac₁ (finVec x_i)` of the scaled vacuum of rank one. -/
theorem integralVacuum_finVec (c : ℂ) (s : n → ℤˣ) (x : n → 𝔸ᶠ[E]) :
    W.integralVacuum c s (W.finVec x) =
      ∏ i, c * W.dataVacuum (1 : Unit → ℤˣ) (W.finVec fun _ ↦ x i) := by
  simp only [integralVacuum_def, ReproducingModel.smul_apply, dataVacuum_finVec,
    W.finiteVacuum_eq_prod x, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]

/-- The integral vacuum takes the value `c ^ #n` at `0`. -/
theorem integralVacuum_finVec_zero (c : ℂ) (s : n → ℤˣ) :
    W.integralVacuum c s (W.finVec 0) = c ^ Fintype.card n := by
  rw [integralVacuum_def, ReproducingModel.smul_apply, dataVacuum_finVec,
    W.finiteVacuum_of_mem (zero_mem _)]
  simp [semichar_apply]

namespace IsVacuumScale

variable {W} {C q₁ : ℝ} {c : ℂ}

/-- For a vacuum scale, the values of the integral vacuum at the finite points are algebraic
integers. -/
theorem isIntegral_integralVacuum_finVec (hc : W.IsVacuumScale C q₁ c) (s : n → ℤˣ)
    (x : n → 𝔸ᶠ[E]) : IsIntegral ℤ (W.integralVacuum c s (W.finVec x)) := by
  rw [integralVacuum_finVec]
  exact IsIntegral.prod _ fun i _ ↦ hc.isIntegral _

/-- For a vacuum scale, the conjugates of the values of the integral vacuum of rank `#n` at the
finite points have absolute value at most `exp (C * q₁ ^ 2) ^ #n`. -/
theorem norm_integralVacuum_finVec_le (hc : W.IsVacuumScale C q₁ c) (s : n → ℤˣ)
    (σ : ℂ ≃+* ℂ) (x : n → 𝔸ᶠ[E]) :
    ‖σ (W.integralVacuum c s (W.finVec x))‖ ≤ Real.exp (C * q₁ ^ 2) ^ Fintype.card n := by
  rw [integralVacuum_finVec, map_prod, norm_prod, ← Finset.card_univ, ← Finset.prod_const]
  gcongr with i
  exact hc.norm_le σ _

/-- For a vacuum scale, the value of the integral vacuum at `0` is nonzero. -/
theorem integralVacuum_finVec_zero_ne_zero (hc : W.IsVacuumScale C q₁ c) (s : n → ℤˣ) :
    W.integralVacuum c s (W.finVec 0) ≠ 0 := by
  rw [integralVacuum_finVec_zero]
  exact pow_ne_zero _ hc.ne_zero

end IsVacuumScale

end WeilData

end TauCeti
