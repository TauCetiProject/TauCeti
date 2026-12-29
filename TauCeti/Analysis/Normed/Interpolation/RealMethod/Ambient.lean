/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Interpolation.RealMethod.Basic

/-!
# Comparing real interpolation spaces of couples in different ambient spaces

Let `C = (X₀, X₁)` and `D = (Y₀, Y₁)` be compatible couples with ambient spaces `V` and `W`, and
suppose that each endpoint of `C` is continuously contained in the corresponding endpoint of `D`.
Then the real interpolation space `(X₀, X₁)_{θ,q}` is continuously contained in `(Y₀, Y₁)_{θ,q}`,
with constant at most `M₀ ^ (1 - θ) * M₁ ^ θ`, where `M₀` and `M₁` bound the inclusions of the
endpoints.

Here "contained" is understood in a third space `Z`, to which `V` and `W` are mapped by additive
maps `ι : V → Z` and `κ : W → Z`, the second one injective. For example `C` may consist of spaces of
functions inside `Lᵖ` and `D` of spaces of tempered distributions, or conversely, and `Z` is the
space of tempered distributions. The two couples may even have different scalar fields, as when a
couple of real Banach spaces is compared with a couple of complex ones. No map between the sum
spaces has to be constructed to apply the comparison.

## Main statements

* `TauCeti.CompatibleCouple.exists_sumSpaceEmbed_eq_and_kMethodENorm_le`: the comparison of the
  `K`-method norms.
* `TauCeti.CompatibleCouple.exists_mem_kMethod_and_sumSpaceEmbed_eq`: the comparison of the
  `K`-method spaces.

## References

* J. Bergh and J. Löfström, *Interpolation Spaces: An Introduction*, Grundlehren 223, Springer,
  1976, Theorem 3.1.2.
-/

public section

open scoped ENNReal

namespace TauCeti.CompatibleCouple

variable {𝕜 𝕜' X₀ X₁ V Y₀ Y₁ W Z : Type*} [NormedField 𝕜] [NormedField 𝕜']
  [NormedAddCommGroup X₀] [NormedSpace 𝕜 X₀] [NormedAddCommGroup X₁] [NormedSpace 𝕜 X₁]
  [AddCommGroup V] [Module 𝕜 V] [TopologicalSpace V] [ContinuousAdd V]
  [NormedAddCommGroup Y₀] [NormedSpace 𝕜' Y₀] [NormedAddCommGroup Y₁] [NormedSpace 𝕜' Y₁]
  [AddCommGroup W] [Module 𝕜' W] [TopologicalSpace W] [ContinuousAdd W] [AddCommGroup Z]
  {C : CompatibleCouple 𝕜 X₀ X₁ V} {D : CompatibleCouple 𝕜' Y₀ Y₁ W} {θ : ℝ} {q : ℝ≥0∞}
  (ι : V →+ Z) (κ : W →+ Z) (hκ : Function.Injective κ)

include hκ

/-- **Comparison of `K`-method norms.** If every `x` in an endpoint of the couple `C` is, in the
common space `Z`, an element of the corresponding endpoint of `D` of norm at most `Mᵢ ‖x‖`, then
every `u` in the sum space of `C` is an element of the sum space of `D`, whose `K`-method norm is at
most `M₀ ^ (1 - θ) * M₁ ^ θ` times that of `u`. -/
theorem exists_sumSpaceEmbed_eq_and_kMethodENorm_le {M₀ M₁ : ℝ} (hM₀ : 0 < M₀) (hM₁ : 0 < M₁)
    (h₀ : ∀ x, ∃ y, κ (D.embed₀ y) = ι (C.embed₀ x) ∧ ‖y‖ ≤ M₀ * ‖x‖)
    (h₁ : ∀ x, ∃ y, κ (D.embed₁ y) = ι (C.embed₁ x) ∧ ‖y‖ ≤ M₁ * ‖x‖) (u : C.SumSpace) :
    ∃ v : D.SumSpace, κ (D.sumSpaceEmbed v) = ι (C.sumSpaceEmbed u) ∧
      D.kMethodENorm θ q v ≤ ENNReal.ofReal (M₀ ^ (1 - θ) * M₁ ^ θ) * C.kMethodENorm θ q u := by
  choose A₀ hA₀ hAn₀ using h₀
  choose A₁ hA₁ hAn₁ using h₁
  have hex (w : C.SumSpace) : ∃ v : D.SumSpace, κ (D.sumSpaceEmbed v) = ι (C.sumSpaceEmbed w) := by
    obtain ⟨a, b, rfl⟩ := C.exists_fstToSum_add_sndToSum_eq w
    exact ⟨D.fstToSum (A₀ a) + D.sndToSum (A₁ b), by simp [hA₀, hA₁]⟩
  choose J hJ using hex
  have hinj {v w : D.SumSpace} (h : κ (D.sumSpaceEmbed v) = κ (D.sumSpaceEmbed w)) : v = w :=
    D.sumSpace_ext (hκ h)
  exact ⟨J u, hJ u, kMethodENorm_map_le (AddMonoidHom.mk' J fun v w ↦ hinj (by simp [hJ]))
    (T₀ := A₀) (T₁ := A₁) (fun x ↦ hinj (by simp [hJ, hA₀])) (fun x ↦ hinj (by simp [hJ, hA₁]))
    hM₀ hM₁ hAn₀ hAn₁ u⟩

/-- **Comparison of `K`-method spaces.** If the endpoints of the couple `C` are, in the common space
`Z`, continuously contained in the corresponding endpoints of `D`, then every element of
`(X₀, X₁)_{θ,q}` is an element of `(Y₀, Y₁)_{θ,q}`. -/
theorem exists_mem_kMethod_and_sumSpaceEmbed_eq
    (h₀ : ∃ M : ℝ, ∀ x, ∃ y, κ (D.embed₀ y) = ι (C.embed₀ x) ∧ ‖y‖ ≤ M * ‖x‖)
    (h₁ : ∃ M : ℝ, ∀ x, ∃ y, κ (D.embed₁ y) = ι (C.embed₁ x) ∧ ‖y‖ ≤ M * ‖x‖) {u : C.SumSpace}
    (hu : u ∈ C.kMethod θ q) :
    ∃ v ∈ D.kMethod θ q, κ (D.sumSpaceEmbed v) = ι (C.sumSpaceEmbed u) := by
  obtain ⟨M₀, h₀⟩ := h₀
  obtain ⟨M₁, h₁⟩ := h₁
  obtain ⟨v, hv, hvn⟩ := exists_sumSpaceEmbed_eq_and_kMethodENorm_le (θ := θ) (q := q) ι κ hκ
    (M₀ := max M₀ 1) (M₁ := max M₁ 1) (by positivity) (by positivity)
    (fun x ↦ (h₀ x).imp fun y hy ↦ ⟨hy.1, hy.2.trans (by gcongr; exact le_max_left _ _)⟩)
    (fun x ↦ (h₁ x).imp fun y hy ↦ ⟨hy.1, hy.2.trans (by gcongr; exact le_max_left _ _)⟩) u
  exact ⟨v, mem_kMethod_iff.2 (hvn.trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (mem_kMethod_iff.1 hu))), hv⟩

end TauCeti.CompatibleCouple
