/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.FunctionField.Basic
import TauCeti.Analysis.Complex.Fuchsian.Arithmetic.Basic
import TauCeti.Analysis.Complex.Fuchsian.Compactification.Descend
import TauCeti.Analysis.Complex.Fuchsian.Compactification.Extension

/-!
# Modular functions from invariant functions on the upper half-plane

Let `H` be a finite-index subgroup of `SL(2, ℤ)`. A holomorphic function `f` on the upper
half-plane that is invariant under `H` is a function on the open modular curve `H \ ℍ`. It extends
to a meromorphic function on the compactified modular curve `X_H` as soon as it has at most
exponential growth at every cusp. The cusps of `H` are the orbits of the points `γ • ∞` for
`γ ∈ SL(2, ℤ)`, and at the cusp of `γ • ∞` the function is read through `τ ↦ f (γ • τ)`, so the
condition is that each `τ ↦ f (γ • τ)` is `O(exp (c Im τ))` at `i∞` for some real `c`. Such a
bound forces at most a pole at the cusp, since `exp (c Im τ)` is a power of `|q_w|⁻¹` up to a
bounded factor, for `w` the width of the cusp.

This file packages the extension (`TauCeti.meromorphicFunctionOfInvariant`), so that a modular
function for `H` can be produced from its formula on the upper half-plane, its transformation law
under `H` and its growth at `i∞`. For the principal congruence subgroup `Γ(N)` this is
`TauCeti.meromorphicFunctionOfGammaInvariant`, and the action of `SL(2, ℤ)` on the result is
computed on the upper half-plane by `TauCeti.modularFunctionAction_apply_ofQuotient`.

## Main declarations

* `TauCeti.meromorphicFunctionOfInvariant`: the meromorphic function on `X_H` defined by a
  holomorphic `H`-invariant function of exponential growth at every cusp.
* `TauCeti.meromorphicFunctionOfInvariant_ofQuotient_mk`: its value at the orbit of `τ` is
  `f τ`.
* `TauCeti.meromorphicFunctionOfGammaInvariant`: the case `H = Γ(N)`.
-/

public noncomputable section

open Asymptotics CongruenceSubgroup Filter UpperHalfPlane
open Subgroup.CompactifiedQuotient TauCeti.RiemannSurface
open scoped Manifold MatrixGroups

namespace TauCeti

variable {f : ℍ → ℂ}

/-- An `H`-invariant function is invariant under the effective image of `H`. -/
private theorem apply_smul_of_mem_map {H : Subgroup SL(2, ℤ)}
    (hinv : ∀ γ ∈ H, ∀ τ : ℍ, f (γ • τ) = f τ) {g : PSL(2, ℝ)}
    (hg : g ∈ H.map sl2zToPSL2R) (τ : ℍ) : f (g • τ) = f τ := by
  obtain ⟨γ, hγ, rfl⟩ := hg
  rw [UpperHalfPlane.sl2zToPSL2R_smul, hinv γ hγ]

/-- A bound `O(exp (c Im τ))` is a bound `O(exp (2π k Im τ / w))` for an integer `k`, for every
`w > 0`. -/
private theorem exists_isBigO_exp_div {c w : ℝ} (hw : 0 < w) {g : ℍ → ℂ}
    (hg : g =O[atImInfty] fun τ ↦ Real.exp (c * τ.im)) :
    ∃ k : ℤ, g =O[atImInfty] fun τ ↦ Real.exp (2 * Real.pi * k * τ.im / w) := by
  refine ⟨⌈c * w / (2 * Real.pi)⌉, hg.trans (isBigO_of_le _ fun τ ↦ ?_)⟩
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_of_nonneg (Real.exp_pos _).le,
    Real.exp_le_exp]
  have hc : c ≤ 2 * Real.pi * ⌈c * w / (2 * Real.pi)⌉ / w := by
    rw [le_div_iff₀ hw, ← div_le_iff₀' (by positivity)]
    exact Int.le_ceil _
  calc c * τ.im ≤ 2 * Real.pi * ⌈c * w / (2 * Real.pi)⌉ / w * τ.im :=
        mul_le_mul_of_nonneg_right hc τ.im_pos.le
    _ = _ := by ring

variable (H : Subgroup SL(2, ℤ)) [H.FiniteIndex]

/-- The descent of `f` to `X_H` is meromorphic. At the cusp of `γ • ∞` it is read in a cusp datum
with scaling `γ⁻¹`, where it is `τ ↦ f (γ • τ)`. -/
private theorem meromorphicAt_descend (hf : MDiff f)
    (hinv : ∀ γ ∈ H, ∀ τ : ℍ, f (γ • τ) = f τ)
    (hgrowth : ∀ γ : SL(2, ℤ), ∃ c : ℝ,
      (fun τ : ℍ ↦ f (γ • τ)) =O[atImInfty] fun τ ↦ Real.exp (c * τ.im))
    (x : (H.map sl2zToPSL2R).CompactifiedQuotient) :
    RiemannSurface.MeromorphicAt (descend f) x := by
  refine Fuchsian.meromorphicAt_of_forall_isBigO
    (descend_ofQuotient_mk fun _ hg ↦ apply_smul_of_mem_map hinv hg)
    (fun τ ↦ meromorphicAt_of_eventually_mdifferentiableAt (.of_forall hf)) (fun C ↦ ?_) x
  obtain ⟨γ, rfl⟩ := H.cuspOrbitOfSL2Z_surjective C
  obtain ⟨D, hD, hσ⟩ := (H.isCuspPoint_map_sl2zToPSL2R_smul_infty γ).exists_cuspDatum
    (σ := (sl2zToPSL2R γ)⁻¹) (inv_smul_smul _ _)
  obtain ⟨c, hc⟩ := hgrowth γ
  obtain ⟨k, hk⟩ := exists_isBigO_exp_div D.width_pos hc
  refine ⟨D, k, Subtype.ext ?_, .of_forall fun τ ↦ hf _, ?_⟩
  · rw [Subgroup.CuspDatum.cuspOrbit_val, Subgroup.cuspOrbitOfSL2Z_val, hD]
  · simpa only [hσ, inv_inv, UpperHalfPlane.sl2zToPSL2R_smul] using hk

/-- **A modular function from its values on the upper half-plane.** For a finite-index subgroup
`H` of `SL(2, ℤ)`, a holomorphic `H`-invariant function `f` on `ℍ` such that `τ ↦ f (γ • τ)` is
`O(exp (c Im τ))` at `i∞` for every `γ ∈ SL(2, ℤ)` and some real `c` defines a meromorphic
function on the compactified modular curve `X_H` whose value at the orbit of `τ` is `f τ`
(`TauCeti.meromorphicFunctionOfInvariant_ofQuotient_mk`). -/
def meromorphicFunctionOfInvariant (f : ℍ → ℂ) (hf : MDiff f)
    (hinv : ∀ γ ∈ H, ∀ τ : ℍ, f (γ • τ) = f τ)
    (hgrowth : ∀ γ : SL(2, ℤ), ∃ c : ℝ,
      (fun τ : ℍ ↦ f (γ • τ)) =O[atImInfty] fun τ ↦ Real.exp (c * τ.im)) :
    MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient :=
  MeromorphicFunction.ofMeromorphic (meromorphicAt_descend H hf hinv hgrowth)

/-- The value of `TauCeti.meromorphicFunctionOfInvariant H f` at the orbit of `τ` is `f τ`. -/
@[simp]
theorem meromorphicFunctionOfInvariant_ofQuotient_mk (hf : MDiff f)
    (hinv : ∀ γ ∈ H, ∀ τ : ℍ, f (γ • τ) = f τ)
    (hgrowth : ∀ γ : SL(2, ℤ), ∃ c : ℝ,
      (fun τ : ℍ ↦ f (γ • τ)) =O[atImInfty] fun τ ↦ Real.exp (c * τ.im)) (τ : ℍ) :
    meromorphicFunctionOfInvariant H f hf hinv hgrowth (ofQuotient (Quotient.mk _ τ)) = f τ := by
  have hinv' : ∀ g ∈ H.map sl2zToPSL2R, ∀ τ : ℍ, f (g • τ) = f τ :=
    fun _ hg ↦ apply_smul_of_mem_map hinv hg
  rw [meromorphicFunctionOfInvariant, MeromorphicFunction.ofMeromorphic_apply_of_continuousAt _
    (continuousAt_descend hinv' (hf τ).continuousAt), descend_ofQuotient_mk hinv']

/-- The finite part of `TauCeti.meromorphicFunctionOfInvariant H f` at the orbit of `τ` is
`f τ`. -/
@[simp]
theorem finitePart_meromorphicFunctionOfInvariant_ofQuotient_mk (hf : MDiff f)
    (hinv : ∀ γ ∈ H, ∀ τ : ℍ, f (γ • τ) = f τ)
    (hgrowth : ∀ γ : SL(2, ℤ), ∃ c : ℝ,
      (fun τ : ℍ ↦ f (γ • τ)) =O[atImInfty] fun τ ↦ Real.exp (c * τ.im)) (τ : ℍ) :
    (meromorphicFunctionOfInvariant H f hf hinv hgrowth).finitePart
      (ofQuotient (Quotient.mk _ τ)) = f τ :=
  MeromorphicFunction.finitePart_of_eq_coe
    (meromorphicFunctionOfInvariant_ofQuotient_mk H hf hinv hgrowth τ)

/-! ### Level `N` -/

variable {N : ℕ} [NeZero N]

/-- **A modular function of level `N` from its values on the upper half-plane**: the case
`H = Γ(N)` of `TauCeti.meromorphicFunctionOfInvariant`. -/
def meromorphicFunctionOfGammaInvariant (f : ℍ → ℂ) (hf : MDiff f)
    (hinv : ∀ γ ∈ Gamma N, ∀ τ : ℍ, f (γ • τ) = f τ)
    (hgrowth : ∀ γ : SL(2, ℤ), ∃ c : ℝ,
      (fun τ : ℍ ↦ f (γ • τ)) =O[atImInfty] fun τ ↦ Real.exp (c * τ.im)) :
    MeromorphicFunction ((Gamma N).map sl2zToPSL2R).CompactifiedQuotient :=
  meromorphicFunctionOfInvariant (Gamma N) f hf hinv hgrowth

/-- The value of `TauCeti.meromorphicFunctionOfGammaInvariant f` at the orbit of `τ` is
`f τ`. -/
@[simp]
theorem meromorphicFunctionOfGammaInvariant_ofQuotient_mk (hf : MDiff f)
    (hinv : ∀ γ ∈ Gamma N, ∀ τ : ℍ, f (γ • τ) = f τ)
    (hgrowth : ∀ γ : SL(2, ℤ), ∃ c : ℝ,
      (fun τ : ℍ ↦ f (γ • τ)) =O[atImInfty] fun τ ↦ Real.exp (c * τ.im)) (τ : ℍ) :
    meromorphicFunctionOfGammaInvariant f hf hinv hgrowth (ofQuotient (Quotient.mk _ τ)) =
      f τ :=
  meromorphicFunctionOfInvariant_ofQuotient_mk _ hf hinv hgrowth τ

/-- The finite part of `TauCeti.meromorphicFunctionOfGammaInvariant f` at the orbit of `τ` is
`f τ`. -/
@[simp]
theorem finitePart_meromorphicFunctionOfGammaInvariant_ofQuotient_mk (hf : MDiff f)
    (hinv : ∀ γ ∈ Gamma N, ∀ τ : ℍ, f (γ • τ) = f τ)
    (hgrowth : ∀ γ : SL(2, ℤ), ∃ c : ℝ,
      (fun τ : ℍ ↦ f (γ • τ)) =O[atImInfty] fun τ ↦ Real.exp (c * τ.im)) (τ : ℍ) :
    (meromorphicFunctionOfGammaInvariant f hf hinv hgrowth).finitePart
      (ofQuotient (Quotient.mk _ τ)) = f τ :=
  finitePart_meromorphicFunctionOfInvariant_ofQuotient_mk _ hf hinv hgrowth τ

end TauCeti
