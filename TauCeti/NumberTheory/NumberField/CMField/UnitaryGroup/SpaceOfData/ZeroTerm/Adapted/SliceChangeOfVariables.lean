/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.Haar.DistribChar.Matrix
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ZeroTerm.Adapted.LocalDatum
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.Algebra.Group.AddChar.Basic
import TauCeti.Analysis.Complex.Circle.BigOperators

/-!
# Slices of functions read through `π`, in an integral frame of the frame variable

Let `E` be a CM field with Weil data `W`, `π : 𝔸_f → F` a ring homomorphism reading a set `A` of
finite places (`TauCeti.ReadsAt O A π`) into a commutative ring `F`, and `μ` an additive Haar
measure on `F` with `μ O = 1`. The value of the slice of `u ↦ Ψ (π ∘ u)` at a point is an integral
over the frame variable in `F^p` (`TauCeti.IsotropicSplitting.sliceDatum_comp_apply_eq_integral`).
This file changes variables in that integral by an integral frame `V ∈ GL_p(O)`, which preserves
`μ^p`: when `Ψ` factors in the coordinates `u` of the frame variable `V u`, the slice is a product
of one dimensional integrals over `O`. This is how the terms along a line are computed on plane
data, whose row datum factors in the integral frame of the splitting of the core and not in the
standard coordinates.

## Main results

* `TauCeti.IsotropicSplitting.sliceDatum_comp_apply_eq_prod_setIntegral_mul_of_mulVec`: the slice
  of a function read through `π`, in an integral frame of the frame variable.

## References

A step of the proof of `New.Exchange.exists_lineTerm_localDatum` in
`src/Lib/SiegelWeil/Tower/LineGaussSums.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean). There the datum is factored in the adapted
frame of one composite splitting `New.Exchange.lineTermSplitting`, so
`New.Exchange.slice_localDatum` applies directly; here the frame variable is changed by any
`V ∈ GL_p(O)`.
-/

public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing IsDedekindDomain.HeightOneSpectrum
open Matrix NumberField MeasureTheory
open scoped NumberField.AdeleRing

namespace TauCeti

namespace IsotropicSplitting

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n n₀ p : Type*} [Fintype n]
  [DecidableEq n] [Fintype n₀] [DecidableEq n₀] [Fintype p] [DecidableEq p]
  {s : n → ℤˣ} {s₀ : n₀ → ℤˣ} {V : FramedHermitianSpace E s} {V₀ : FramedHermitianSpace E s₀}
  {D : IsotropicSplitting V.gram V₀.gram p} {Φ : CMType E} (W : WeilData Φ)
  {g : adelicUnitaryGroup E s} {t : GL p (InfiniteAdeleRing E) × GL p 𝔸ᶠ[E]}
  {F : Type*} [CommRing F] [TopologicalSpace F] [MeasurableSpace F]
  [BorelSpace F] {O : Subring F} {A : Set (HeightOneSpectrum (𝓞 E))}
  {π : 𝔸ᶠ[E] →+* F} (μ : Measure F) [μ.IsAddHaarMeasure]

open scoped Classical in
/-- **The slice of a function read through `π`, in an integral frame of the frame variable.** Let
`π` read `A`, and `μ` be an additive Haar measure on `F` with `μ O = 1`. Suppose that the
continuous function `Ψ` on `Fⁿ` factors in the finite frames `F_f` of `D` seen from `g` and scaled
by `t`, read through `π`, at the points with first part `π ∘ x`, last part `π ∘ y` and frame
variable `V u` for some `V ∈ GL_p(O)`: `Ψ(F_f^π(π ∘ x, V u, π ∘ y)) = Π_i 1_O(u_i) f_i(u_i) · c`.
Then the slice of `w ↦ Ψ (π ∘ w)` at `x` takes the value
`Π_j ∫_O ψ_F(x'_j w) f_j(w) dμ(w) · c` at `y`, where `x'_j = Σ_i π(star x_i) V_{ij}` and `ψ_F`
is the character of `F` induced by `π`. -/
theorem sliceDatum_comp_apply_eq_prod_setIntegral_mul_of_mulVec (h : ReadsAt O A π)
    (hμ : μ O = 1) {Ψ : (n → F) → ℂ} (hΨ : Continuous Ψ) (V : GL p O) (f : p → F → ℂ)
    (x : p → 𝔸ᶠ[E]) (y : n₀ → 𝔸ᶠ[E]) (c : ℂ) (h_prod : ∀ u : p → F,
      Ψ ((D.adelicFramesAt g t).2.map π *ᵥ Sum.elim (Sum.elim (π ∘ x)
          ((GeneralLinearGroup.map O.subtype V : Matrix p p F) *ᵥ u)) (π ∘ y)) =
        (∏ i, if u i ∈ O then f i (u i) else 0) * c) :
    D.sliceDatum g t W A (fun w ↦ Ψ (π ∘ w)) x y =
      (∏ j, ∫ w in (O : Set F), (h.addChar W.selfDualAddChar
        ((∑ i, π (star (x i)) * (V i j : F)) * w) : ℂ) * f j w ∂μ) * c := by
  have := h.secondCountableTopology
  have := h.isTopologicalRing
  have : LocallyCompactSpace F := h.isCompact.locallyCompactSpace_of_mem_nhds_of_addGroup
    (h.isOpen.mem_nhds O.zero_mem)
  set M : Matrix p p F := (GeneralLinearGroup.map O.subtype V : Matrix p p F)
  set M' : Matrix p p F := (GeneralLinearGroup.map O.subtype V⁻¹ : Matrix p p F)
  have hM'M : M' * M = 1 := by
    rw [← Units.val_mul, ← map_mul, inv_mul_cancel, map_one, Units.val_one]
  have hMM' : M * M' = 1 := by
    rw [← Units.val_mul, ← map_mul, mul_inv_cancel, map_one, Units.val_one]
  -- `u ↦ M u` is a measurable equivalence preserving `μ^p`.
  let e : (p → F) ≃ᵐ (p → F) :=
    { toFun := (M *ᵥ ·)
      invFun := (M' *ᵥ ·)
      left_inv := fun u ↦ by simp only [mulVec_mulVec, hM'M, one_mulVec]
      right_inv := fun u ↦ by simp only [mulVec_mulVec, hMM', one_mulVec]
      measurable_toFun := (continuous_const.matrix_mulVec continuous_id).measurable
      measurable_invFun := (continuous_const.matrix_mulVec continuous_id).measurable }
  have he : MeasurePreserving e (Measure.pi fun _ : p ↦ μ) (Measure.pi fun _ : p ↦ μ) :=
    measurePreserving_map_subtype_mulVec h.isCompact h.isOpen _ V
  -- The character at `M u` is the product of the characters of the coordinates of `u`.
  have h_char (u : p → F) : (∏ i, (h.addChar W.selfDualAddChar (π (star (x i)) * (M *ᵥ u) i) : ℂ)) =
      ∏ j, (h.addChar W.selfDualAddChar ((∑ i, π (star (x i)) * (V i j : F)) * u j) : ℂ) := by
    rw [← Circle.coe_prod, ← Circle.coe_prod, ← AddChar.map_sum_eq_prod,
      ← AddChar.map_sum_eq_prod]
    congr 2
    simp only [mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul, M, mul_assoc]
    rw [Finset.sum_comm]
    simp [mul_comm]
  have h_factor (u : p → F) :
      (∏ i, (h.addChar W.selfDualAddChar (π (star (x i)) * (M *ᵥ u) i) : ℂ)) *
      Ψ ((D.adelicFramesAt g t).2.map π *ᵥ Sum.elim (Sum.elim (π ∘ x) (M *ᵥ u)) (π ∘ y)) =
        (∏ j, (O : Set F).indicator (fun a ↦
          (h.addChar W.selfDualAddChar ((∑ i, π (star (x i)) * (V i j : F)) * a) : ℂ) * f j a)
            (u j)) * c := by
    rw [h_char, h_prod]
    simp only [Set.indicator_apply, SetLike.mem_coe, mul_ite, mul_zero, ← mul_assoc,
      ← Finset.prod_mul_distrib]
  rw [sliceDatum_comp_apply_eq_integral W μ h hμ hΨ, ← he.integral_comp']
  simp only [e, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk, h_factor, integral_mul_const,
    integral_fintype_prod_eq_prod, integral_indicator h.isOpen.measurableSet]

end IsotropicSplitting

end TauCeti
