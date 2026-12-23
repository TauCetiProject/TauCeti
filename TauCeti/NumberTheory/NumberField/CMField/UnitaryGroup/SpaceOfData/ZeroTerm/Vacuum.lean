/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ZeroTerm.Levi
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdaptedPoint.Iwasawa
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ZeroTerm.Adapted.Vacuum
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ZeroTerm.Fourier

/-!
# The zero term of a translate of the vacuum is not zero

Let `E` be a CM field with Weil data, containing a primitive fourth and a primitive seventh root of
unity, let `D` be an isotropic splitting of `V` over `V₀` and let `θ` be a nonzero form on the data
of `V` invariant under the rational vectors. By the Iwasawa decomposition every element `g` of the
adelic unitary group is an element of the parabolic subgroup times an adapted point. The first
factor acts on zero terms by invertible operators, and at an adapted point the zero term of the
vacuum is a nonzero multiple of the vacuum of `V₀`. So the zero term of `ω(g) vac` is not zero.

## Main result

* `TauCeti.IsotropicSplitting.zeroTerm_dataWeilRep_dataVacuum_ne_zero`: the statement above.

## Attribution

Adapted from `New.Space.Splitting.exists_slice_omega_vacElem_of_isEmpty` and
`New.SiegelWeil.norm_zeroTerm_vacElem_pos` in
`src/Lib/SiegelWeil/Formula/LagrangianZeroTerms.lean` of
[leanprover-community/riemann-hypothesis](https://github.com/leanprover-community/riemann-hypothesis)
(commit `bc0e48a9c6`, Apache 2.0, descended from
[lsernau/grh-lean](https://github.com/lsernau/grh-lean), Copyright 2026 Anthropic, PBC), where the
core is zero.
-/

public section
noncomputable section

open IsDedekindDomain Matrix NumberField MeasureTheory
open scoped NumberField NumberField.AdeleRing

namespace TauCeti.IsotropicSplitting

open WeilData ReproducingModel

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n n₀ p : Type*} [Fintype n]
  [DecidableEq n] [Fintype n₀] [DecidableEq n₀] [Fintype p] [DecidableEq p]
  {s : n → ℤˣ} {s₀ : n₀ → ℤˣ} {V : FramedHermitianSpace E s} {V₀ : FramedHermitianSpace E s₀}
  (D : IsotropicSplitting V.gram V₀.gram p) {Φ : CMType E} (W : WeilData Φ)
  (μ : Measure (((p → InfiniteAdeleRing E) × (p → 𝔸ᶠ[E])) ⧸
    (FramedHermitianSpace.standard E p).rationalVectors.range))
  [IsProbabilityMeasure μ] [μ.IsAddRightInvariant]
  {θ : W.spaceOfData s →L[ℂ] ℂ} {θ₀ : W.spaceOfData s₀ →L[ℂ] ℂ}
  (hθ : IsLatticeInvariant V.rationalVectors θ)
  {ν₀ : Measure (((n₀ → InfiniteAdeleRing E) × (n₀ → 𝔸ᶠ[E])) ⧸ V₀.rationalVectors.range)}
  [IsProbabilityMeasure ν₀] [ν₀.IsAddRightInvariant] {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4)
  (h₇ : IsPrimitiveRoot ζ₇ 7)
  (hθ₀ : IsThetaFunctional V₀.rationalVectors ν₀ θ₀)

include hθ hθ₀ in
/-- **The zero term of a translate of the vacuum is not zero**, for a nonzero form `θ` invariant
under the rational vectors of `V`. Here `θ₀` is a theta functional of `V₀` for a right-invariant
probability measure on the core quotient and `μ` is a right-invariant probability measure on
`𝔸^p / E^p`. -/
theorem zeroTerm_dataWeilRep_dataVacuum_ne_zero (h_ne : θ ≠ 0) (g : adelicUnitaryGroup E s) :
    D.zeroTerm W μ θ θ₀ (W.dataWeilRep s h₄ h₇ g (W.dataVacuum s)) ≠ 0 := by
  have hj : star ((Units.mk0 W.j W.j_ne_zero : Eˣ) : E) = -(Units.mk0 W.j W.j_ne_zero : Eˣ) :=
    W.star_j
  obtain ⟨c, z, a, g₀, h, hh, rfl⟩ :=
    D.exists_eq_adelicUnipotent_mul_adelicLevi_mul_isAdapted h₄ h₇ hj 1 g
  -- at the adapted point `h` the zero term of the vacuum is `r |vac(0)|² vac₀`
  have h_law := D.isMixedLaw_slice W μ hθ hθ₀
  obtain ⟨r, hr⟩ := hh.exists_apply_dataWeilRep_dataVacuum_of_isMixedLaw W h₄ h₇ h_law
  have hr0 : r ≠ 0 := h_law.ne_zero_of_apply_dataWeilRep_dataVacuum W h₄ h₇
    (by rw [slice_zero]; exact D.zeroTerm_ne_zero W μ hθ h₄ h₇ hθ₀ h_ne) hr
  have h_zero := hr 0
  rw [slice_zero, map_zero] at h_zero
  have h_vac : W.adelicVacuum p 0 = 1 := by
    rw [← W.dataVacuum_apply (1 : p → ℤˣ), dataVacuum_eq, vacuum_apply_zero]
  have h_inj : Function.Injective (W.dataWeilRep s₀ h₄ h₇ g₀) :=
    Function.LeftInverse.injective (g := W.dataWeilRep s₀ h₄ h₇ g₀⁻¹) fun f ↦ by
      rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one, one_apply_eq_self]
  rw [map_mul, mul_apply_eq_comp,
    D.zeroTerm_dataWeilRep_adelicUnipotent_mul_adelicLevi W μ hθ h₄ h₇ hθ₀ hj, h_zero]
  refine smul_ne_zero (inv_ne_zero (Units.ne_zero _)) ((map_ne_zero_iff _ h_inj).2 ?_)
  exact smul_ne_zero (mul_ne_zero hr0 (by simp [h_vac])) (W.dataVacuum_ne_zero s₀)

end TauCeti.IsotropicSplitting
