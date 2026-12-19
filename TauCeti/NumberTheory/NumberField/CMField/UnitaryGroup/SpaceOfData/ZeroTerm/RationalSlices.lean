/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ZeroTerm.Adapted.Vacuum

/-!
# Rational slices as an absolutely summable family

Let `E` contain primitive fourth and seventh roots of unity. For a family `T` satisfying
the mixed law, the rational slices of `f` are the values `T_ξ f` at the diagonal images
of `ξ ∈ E^p`. The Wiener estimate `IsMixedLaw.exists_tsum_enorm_rationalVectors_le`
makes `IsMixedLaw.rationalSlices` a bounded operator into `ℓ¹(E^p, 𝒮(V₀))`.
Its norm formula implies `IsMixedLaw.continuous_tsum_norm_rationalVectors`.
The theta expansion in `Adapted.Slice` factors through this operator.
-/

public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
open NumberField
open scoped NumberField NumberField.AdeleRing

namespace TauCeti

namespace IsotropicSplitting

open WeilData

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n n₀ p : Type*} [Fintype n]
  [DecidableEq n] [Fintype n₀] [DecidableEq n₀] [Fintype p] [DecidableEq p]
  {s : n → ℤˣ} {s₀ : n₀ → ℤˣ} {V : FramedHermitianSpace E s} {V₀ : FramedHermitianSpace E s₀}
  {D : IsotropicSplitting V.gram V₀.gram p} {Φ : CMType E} (W : WeilData Φ)
  {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4) (h₇ : IsPrimitiveRoot ζ₇ 7)
  {T : ((p → InfiniteAdeleRing E) × (p → 𝔸ᶠ[E])) → W.spaceOfData s →L[ℂ] W.spaceOfData s₀}

/-- The bounded operator into `ℓ¹(E^p, 𝒮(V₀))` taking a datum to its rational slices
for a mixed model over a field with primitive fourth and seventh roots of unity. -/
def IsMixedLaw.rationalSlices (hT : D.IsMixedLaw W T) :
    W.spaceOfData s →L[ℂ] lp (fun _ : p → E ↦ W.spaceOfData s₀) 1 :=
  let L : W.spaceOfData s →ₗ[ℂ] lp (fun _ : p → E ↦ W.spaceOfData s₀) 1 :=
    { toFun f := ⟨fun ξ ↦ T ((FramedHermitianSpace.standard E p).rationalVectors ξ) f, by
        apply memℓp_gen
        simpa using hT.summable_norm_rationalVectors W h₄ h₇ f⟩
      map_add' f g := by
        apply Subtype.ext
        funext ξ
        exact map_add (T _) f g
      map_smul' c f := by
        apply Subtype.ext
        funext ξ
        exact map_smul (T _) c f }
  ⟨L, by
    obtain ⟨M, hM⟩ := hT.exists_tsum_enorm_rationalVectors_le W h₄ h₇
    refine AddMonoidHomClass.continuous_of_bound L M ?_
    intro f
    have h := ENNReal.toReal_mono (by finiteness) (hM f)
    rw [ENNReal.tsum_toReal_eq (fun _ ↦ eNorm_ne_top)] at h
    simpa [lp.norm_eq_tsum_rpow (p := 1) (by simp), L] using h⟩

@[simp]
theorem IsMixedLaw.rationalSlices_apply (hT : D.IsMixedLaw W T) (f : W.spaceOfData s)
    (ξ : p → E) :
    hT.rationalSlices W h₄ h₇ f ξ =
      T ((FramedHermitianSpace.standard E p).rationalVectors ξ) f :=
  by rfl

/-- The ℓ¹ norm of the rational slices is the absolute sum in the Wiener estimate. -/
theorem IsMixedLaw.norm_rationalSlices (hT : D.IsMixedLaw W T) (f : W.spaceOfData s) :
    ‖hT.rationalSlices W h₄ h₇ f‖ = ∑' ξ : p → E,
      ‖T ((FramedHermitianSpace.standard E p).rationalVectors ξ) f‖ := by
  simp [lp.norm_eq_tsum_rpow (p := 1) (by simp)]

include h₄ h₇ in
/-- The sum of the norms of rational slices is continuous in the datum. -/
theorem IsMixedLaw.continuous_tsum_norm_rationalVectors (hT : D.IsMixedLaw W T) :
    Continuous fun f ↦ ∑' ξ : p → E,
      ‖T ((FramedHermitianSpace.standard E p).rationalVectors ξ) f‖ := by
  simpa only [hT.norm_rationalSlices W h₄ h₇] using
    (hT.rationalSlices W h₄ h₇).continuous.norm

end IsotropicSplitting

end TauCeti
