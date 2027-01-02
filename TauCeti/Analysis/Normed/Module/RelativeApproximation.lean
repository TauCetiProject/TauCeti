/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import TauCeti.Analysis.Normed.Group.RelativeApproximation

/-!
# Maps within relative error of a linear map on a finite-dimensional space

On a finite-dimensional normed space over a complete nontrivially normed field, an injective
linear map is antilipschitz. Hence, by the explicit bound `AntilipschitzWith.domRestrict_of_approx`
for antilipschitz additive maps, a map within relative error `δ < 1` of an injective linear map
on a set `p` is antilipschitz on `p` (`TauCeti.exists_antilipschitzWith_domRestrict_of_approx`).
This is the lower bi-Lipschitz bound on the pieces of the decomposition of a differentiable map
with injective derivative.

Such a relative error bound comes from Mathlib's `ApproximatesLinearOn`, whose error is measured
against `‖x - y‖`: if `A` is `c`-antilipschitz, then an error of `ε / c` relative to `‖x - y‖` is an
error of `ε` relative to `‖A (x - y)‖` (`ApproximatesLinearOn.norm_sub_sub_le_mul_norm_map_sub`).
-/

public section

open Set Function
open scoped NNReal

namespace TauCeti

/-- If `f` is approximated on `s` by a `c`-antilipschitz linear map `A` with error `ε / c`, then it
is within relative error `ε` of `A` on `s`. -/
theorem _root_.ApproximatesLinearOn.norm_sub_sub_le_mul_norm_map_sub {𝕜 U V : Type*}
    [NontriviallyNormedField 𝕜] [NormedAddCommGroup U] [NormedSpace 𝕜 U] [NormedAddCommGroup V]
    [NormedSpace 𝕜 V] {f : U → V} {A : U →L[𝕜] V} {s : Set U} {c ε : ℝ≥0}
    (hf : ApproximatesLinearOn f A s (ε / c)) (hA : AntilipschitzWith c A) :
    ∀ x ∈ s, ∀ y ∈ s, ‖f x - f y - A (x - y)‖ ≤ ε * ‖A (x - y)‖ := fun x hx y hy ↦
  calc ‖f x - f y - A (x - y)‖ ≤ (ε / c : ℝ≥0) * ‖x - y‖ := hf x hx y hy
    _ ≤ (ε / c : ℝ≥0) * (c * ‖A (x - y)‖) := by
        gcongr
        simpa using hA.le_mul_norm (map_zero A) (x - y)
    _ = (ε / c * c : ℝ≥0) * ‖A (x - y)‖ := by rw [NNReal.coe_mul, mul_assoc]
    _ ≤ ε * ‖A (x - y)‖ := by
        gcongr
        rcases eq_or_ne c 0 with rfl | hc
        · simp
        · rw [div_mul_cancel₀ _ hc]

/-- A map within relative error `δ < 1` of an injective linear map on `p` has a Lipschitz inverse
on `p`. -/
theorem exists_antilipschitzWith_domRestrict_of_approx {𝕜 U V 𝓕 : Type*}
    [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] [NormedAddCommGroup U] [NormedSpace 𝕜 U]
    [FiniteDimensional 𝕜 U] [NormedAddCommGroup V] [NormedSpace 𝕜 V] [FunLike 𝓕 U V]
    [LinearMapClass 𝓕 𝕜 U V] {f : U → V} {p : Set U} {A : 𝓕} {δ : ℝ}
    (hA : p.Nonempty → Injective A) (hδ : δ < 1)
    (happ : ∀ x ∈ p, ∀ y ∈ p, ‖f x - f y - A (x - y)‖ ≤ δ * ‖A (x - y)‖) :
    ∃ L : ℝ≥0, AntilipschitzWith L (p.domRestrict f) := by
  rcases p.eq_empty_or_nonempty with rfl | hp
  · exact ⟨1, fun x ↦ x.property.elim⟩
  obtain ⟨c, -, hAc⟩ := (A : U →ₗ[𝕜] V).injective_iff_antilipschitz.mp (hA hp)
  -- `hAc` is stated for the coercion of `A` to a linear map; transport it to `A` itself.
  rw [LinearMap.coe_ofClass] at hAc
  exact ⟨_, hAc.domRestrict_of_approx hδ happ⟩

end TauCeti
