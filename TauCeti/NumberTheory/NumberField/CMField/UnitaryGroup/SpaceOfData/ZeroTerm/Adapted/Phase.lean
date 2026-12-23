/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ZeroTerm.NamedData
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdaptedPoint.WeilData
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.NamedData.WeilAction
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ZeroTerm.Adapted.Vacuum

/-!
# Values at zero on nonnegative named data

Let `E` be a CM field with Weil data, containing a primitive fourth and a primitive seventh root of
unity. Let `D` be an isotropic splitting with zero core and `T` a family with the mixed law of `D`.
For a datum `Ψ·f` named by a Schwartz–Bruhat function `Ψ` at a set `S` of finite places, the value
`T_0 (ω(g) (Ψ·f))` is the integral of a translate of `Ψ` against a measure on a subspace, times a
vector that does not depend on `Ψ`. So for `Ψ ≥ 0` these values are nonnegative multiples of one
vector: they all have the same phase.

## Main result

* `TauCeti.IsotropicSplitting.IsMixedLaw.exists_apply_zero_dataWeilRep_schrodingerOp_eq_smul`: the
  values at `0` of `ω(g) (Ψ·f)` for `Ψ ≥ 0` are nonnegative multiples of one vector.

## Attribution

Adapted from
`New.SiegelWeil.exists_zeroTerm_omega_schrodingerOp_eq_smul` in
`src/Lib/SiegelWeil/Formula/LagrangianZeroTerms.lean` of
[leanprover-community/riemann-hypothesis](https://github.com/leanprover-community/riemann-hypothesis)
(commit `bc0e48a9c6`, Apache 2.0, descended from
[lsernau/grh-lean](https://github.com/lsernau/grh-lean), Copyright 2026 Anthropic, PBC).
-/

public section
noncomputable section

open Matrix MeasureTheory NumberField IsDedekindDomain
open IsDedekindDomain.FiniteAdeleRing IsDedekindDomain.HeightOneSpectrum
open NumberField.FiniteAdeleRing NumberField.IsCMField
open TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.HeckeCharacter
open scoped ComplexOrder NumberField NumberField.AdeleRing

namespace TauCeti.IsotropicSplitting

open WeilData ReproducingModel

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n n₀ p : Type*} [Fintype n]
  [DecidableEq n] [Fintype n₀] [DecidableEq n₀] [Fintype p] [DecidableEq p]
  {s : n → ℤˣ} {s₀ : n₀ → ℤˣ} {V : FramedHermitianSpace E s} {V₀ : FramedHermitianSpace E s₀}
  {D : IsotropicSplitting V.gram V₀.gram p} {Φ : CMType E} (W : WeilData Φ)
  {S : Set (HeightOneSpectrum (𝓞 E))} {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4)
  (h₇ : IsPrimitiveRoot ζ₇ 7)
  {T : ((p → InfiniteAdeleRing E) × (p → 𝔸ᶠ[E])) → W.spaceOfData s →L[ℂ] W.spaceOfData s₀}

/-- **Nonnegative functions give nonnegative multiples of one vector.** Let `D` have zero core, let
`T` be a family with the mixed law of `D`, and let `S` be disjoint from its conjugate. For fixed `g`
and `f` there is a vector `v` such that for every Schwartz–Bruhat function `Ψ ≥ 0` above `S` the
value `T_0 (ω(g) (Ψ·f))` is `r v` with a real `r ≥ 0`. -/
theorem IsMixedLaw.exists_apply_zero_dataWeilRep_schrodingerOp_eq_smul [IsEmpty n₀]
    (hT : D.IsMixedLaw W T)
    (hc : indicatorOne (K := E) S * star (indicatorOne (K := E) S) = 0)
    (g : adelicUnitaryGroup E s) (f : W.spaceOfData s) :
    ∃ v : W.spaceOfData s₀, ∀ (Ψ : (n → 𝔸ᶠ[E]) → ℂ) (hΨ : IsSchwartzBruhatAbove S Ψ), 0 ≤ Ψ →
      ∃ r : ℝ, 0 ≤ r ∧ T 0 (W.dataWeilRep s h₄ h₇ g (W.schrodingerOp s hc
        ⟨Ψ, W.mem_range_schrodingerCombination hc hΨ⟩ f)) = (r : ℂ) • v := by
  obtain ⟨-, -, -, -, -, -, g₀, hg₀, -⟩ := D.exists_isAdapted_of_isPrimitiveRoot W h₄ h₇ 1
  obtain ⟨h, rfl⟩ : ∃ h : adelicUnitaryGroup E s, g₀ * h = g := ⟨_, mul_inv_cancel_left g₀ g⟩
  -- `u` is the part of `ω(h) (Ψ·f)` that does not depend on `Ψ`
  let u : W.spaceOfData s := W.dataWeilRep s h₄ h₇ h (W.schrodingerOp s hc
    ⟨fun x ↦ (integralBox (K := E) (ι := n) S : Set (n → 𝔸ᶠ[E])).indicator (fun _ ↦ 1)
      (adelicUnitaryGroup.finitePart E s h • x), W.mem_range_schrodingerCombination hc
        ((isSchwartzBruhatAbove_integralBox S).comp_smul _)⟩ f)
  refine ⟨T 0 (W.dataWeilRep s h₄ h₇ g₀ (W.projOn s S u)), fun Ψ hΨ h_nonneg ↦ ?_⟩
  have h_law := hg₀.apply_dataWeilRep_schrodingerOp W S h₄ h₇ hT hc
    (hΨ.comp_smul (((adelicUnitaryGroup.finitePart E s h)⁻¹ : finiteAdelicUnitaryGroup E n) :
      GL n 𝔸ᶠ[E])) 0 u
  have h_zero : W.finVec (0 : p → 𝔸ᶠ[E]) = 0 := by simp [finVec_apply]
  rw [projectPlaces_zero, sub_zero, h_zero, map_zero, W.schrodingerOp_of_isEmpty (s := s₀) hc]
    at h_law
  -- the slice of a nonnegative function has a nonnegative value at the point
  set I : ℂ := D.sliceDatum g₀ 1 W S (fun x ↦ Ψ (((adelicUnitaryGroup.finitePart E s h)⁻¹ :
    finiteAdelicUnitaryGroup E n) • x)) 0 0 with hI_def
  have hI : 0 ≤ I := by
    rw [hI_def, sliceDatum_apply]
    refine integral_nonneg fun b ↦ ?_
    simpa using h_nonneg _
  refine ⟨‖I‖, norm_nonneg I, ?_⟩
  rw [← Complex.eq_coe_norm_of_nonneg hI, map_mul, mul_apply_eq_comp,
    W.dataWeilRep_schrodingerOp h₄ h₇ hc hΨ h f]
  exact h_law

end TauCeti.IsotropicSplitting
