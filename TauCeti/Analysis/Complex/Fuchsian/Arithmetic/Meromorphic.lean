/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Fuchsian.Arithmetic.Basic
public import TauCeti.Analysis.Complex.Fuchsian.Compactification.Descend
public import TauCeti.Analysis.Complex.Fuchsian.Compactification.Meromorphic
public import TauCeti.Analysis.Complex.RiemannSurface.FunctionField
import TauCeti.Analysis.Complex.Fuchsian.Compactification.Extension

/-!
# Modular functions from invariant functions on the upper half-plane

Let `H` be a subgroup of `SL(2, ℤ)`. A holomorphic function `f` on the upper half-plane that is
invariant under `H` is a function on the open modular curve `H \ ℍ`. It extends
to a meromorphic function on the compactified modular curve `X_H` as soon as it has at most
exponential growth at every cusp. The cusps of `H` are orbits of points `γ • ∞` for
`γ ∈ SL(2, ℤ)`, and at the cusp of `γ • ∞` the function is read through `τ ↦ f (γ • τ)`, so the
condition is that each `τ ↦ f (γ • τ)` is `O(exp (c Im τ))` at `i∞` for some real `c`. Such a
bound forces at most a pole at the cusp, since `exp (c Im τ)` is a power of `|q_w|⁻¹` up to a
bounded factor, for `w` the width of the cusp.

This file packages the extension (`Subgroup.meromorphicFunctionOfInvariant`), so that a modular
function for `H` can be produced from its formula on the upper half-plane, its transformation law
under `H` and its growth at `i∞`.

## Main declarations

* `Subgroup.meromorphicAt_descend`: a meromorphic `H`-invariant function that is holomorphic near
  every cusp, of exponential growth there, descends to a meromorphic function on `X_H`.
* `Subgroup.meromorphicFunctionOfInvariant`: the meromorphic function on `X_H` defined by a
  holomorphic `H`-invariant function of exponential growth at every cusp.
* `Subgroup.meromorphicFunctionOfInvariant_ofQuotient_mk`: its value at the orbit of `τ` is
  `f τ`.
-/

public noncomputable section

open Filter UpperHalfPlane
open Subgroup.CompactifiedQuotient TauCeti.RiemannSurface
open scoped Manifold MatrixGroups

namespace TauCeti

variable {f : ℍ → ℂ}

variable (H : Subgroup SL(2, ℤ))

/-- **Descent of a meromorphic invariant function.** Let `f` be meromorphic on `ℍ` and invariant
under `H`, and suppose that for every `γ ∈ SL(2, ℤ)` the function `τ ↦ f (γ • τ)` is holomorphic
for `Im τ` large and `O(exp (c Im τ))` at `i∞` for some real `c`. Then the function on `X_H` that
`f` descends to is meromorphic. -/
theorem _root_.Subgroup.meromorphicAt_descend (hf : ∀ τ, RiemannSurface.MeromorphicAt f τ)
    (hinv : ∀ γ ∈ H, ∀ τ : ℍ, f (γ • τ) = f τ)
    (hhol : ∀ γ : SL(2, ℤ), ∀ᶠ τ in atImInfty, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f (γ • τ))
    (hgrowth : ∀ γ : SL(2, ℤ), ∃ c : ℝ,
      (fun τ : ℍ ↦ f (γ • τ)) =O[atImInfty] fun τ ↦ Real.exp (c * τ.im))
    (x : (H.map sl2zToPSL2R).CompactifiedQuotient) :
    RiemannSurface.MeromorphicAt (descend f) x := by
  refine Fuchsian.meromorphicAt_of_forall_isBigO
    (descend_ofQuotient_mk (H.forall_mem_map_sl2zToPSL2R_apply_smul_eq_iff.2 hinv))
    hf (fun C ↦ ?_) x
  -- at the cusp of `γ • ∞`, read `f` in a cusp datum with scaling `γ⁻¹`, as `τ ↦ f (γ • τ)`
  obtain ⟨⟨c₀, hc₀⟩, rfl⟩ := Subgroup.cuspOrbitMk_surjective C
  rw [Subgroup.mem_cuspPoints] at hc₀
  obtain ⟨γ, rfl⟩ : ∃ γ : SL(2, ℤ), sl2zToPSL2R γ • (OnePoint.infty : OnePoint ℝ) = c₀ := by
    obtain ⟨⟨_, p, rfl⟩, rfl⟩ := MulAction.mem_orbit_iff.1 <|
      ModularGroup.cuspPoint_mem_orbit_infty (hc₀.mono H.map_sl2zToPSL2R_le_range_psl2zToPSL2R)
    induction p using QuotientGroup.induction_on with | H γ => exact ⟨γ, by simp⟩
  obtain ⟨D, hD, hσ⟩ := hc₀.exists_cuspDatum (σ := (sl2zToPSL2R γ)⁻¹) (inv_smul_smul _ _)
  obtain ⟨c, hc⟩ := hgrowth γ
  obtain ⟨k, hk⟩ := UpperHalfPlane.exists_isBigO_exp_div D.width_pos hc
  refine ⟨D, k, Subtype.ext ?_, ?_, ?_⟩
  · rw [Subgroup.CuspDatum.cuspOrbit_val, Subgroup.cuspOrbitMk_val, hD]
  · simpa only [hσ, inv_inv, UpperHalfPlane.sl2zToPSL2R_smul] using hhol γ
  · simpa only [hσ, inv_inv, UpperHalfPlane.sl2zToPSL2R_smul] using hk

/-- **A modular function from its values on the upper half-plane.** For a subgroup `H` of
`SL(2, ℤ)`, a holomorphic `H`-invariant function `f` on `ℍ` such that `τ ↦ f (γ • τ)` is
`O(exp (c Im τ))` at `i∞` for every `γ ∈ SL(2, ℤ)` and some real `c` defines a meromorphic
function on the compactified modular curve `X_H` whose value at the orbit of `τ` is `f τ`
(`Subgroup.meromorphicFunctionOfInvariant_ofQuotient_mk`). -/
def _root_.Subgroup.meromorphicFunctionOfInvariant (f : ℍ → ℂ) (hf : MDiff f)
    (hinv : ∀ γ ∈ H, ∀ τ : ℍ, f (γ • τ) = f τ)
    (hgrowth : ∀ γ : SL(2, ℤ), ∃ c : ℝ,
      (fun τ : ℍ ↦ f (γ • τ)) =O[atImInfty] fun τ ↦ Real.exp (c * τ.im)) :
    MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient :=
  MeromorphicFunction.ofMeromorphic (H.meromorphicAt_descend
    (fun _ ↦ meromorphicAt_of_eventually_mdifferentiableAt (.of_forall hf)) hinv
    (fun _ ↦ .of_forall fun _ ↦ hf _) hgrowth)

/-- The value of `H.meromorphicFunctionOfInvariant f` at the orbit of `τ` is `f τ`. -/
@[simp]
theorem _root_.Subgroup.meromorphicFunctionOfInvariant_ofQuotient_mk (hf : MDiff f)
    (hinv : ∀ γ ∈ H, ∀ τ : ℍ, f (γ • τ) = f τ)
    (hgrowth : ∀ γ : SL(2, ℤ), ∃ c : ℝ,
      (fun τ : ℍ ↦ f (γ • τ)) =O[atImInfty] fun τ ↦ Real.exp (c * τ.im)) (τ : ℍ) :
    H.meromorphicFunctionOfInvariant f hf hinv hgrowth (ofQuotient (Quotient.mk _ τ)) = f τ := by
  have hinv' := H.forall_mem_map_sl2zToPSL2R_apply_smul_eq_iff.2 hinv
  rw [Subgroup.meromorphicFunctionOfInvariant,
    MeromorphicFunction.ofMeromorphic_apply_of_continuousAt _
      (continuousAt_descend hinv' (hf τ).continuousAt), descend_ofQuotient_mk hinv']

/-- The finite part of `H.meromorphicFunctionOfInvariant f` at the orbit of `τ` is `f τ`. -/
@[simp]
theorem _root_.Subgroup.finitePart_meromorphicFunctionOfInvariant_ofQuotient_mk (hf : MDiff f)
    (hinv : ∀ γ ∈ H, ∀ τ : ℍ, f (γ • τ) = f τ)
    (hgrowth : ∀ γ : SL(2, ℤ), ∃ c : ℝ,
      (fun τ : ℍ ↦ f (γ • τ)) =O[atImInfty] fun τ ↦ Real.exp (c * τ.im)) (τ : ℍ) :
    (H.meromorphicFunctionOfInvariant f hf hinv hgrowth).finitePart
      (ofQuotient (Quotient.mk _ τ)) = f τ :=
  MeromorphicFunction.finitePart_of_eq_coe
    (H.meromorphicFunctionOfInvariant_ofQuotient_mk hf hinv hgrowth τ)

end TauCeti
