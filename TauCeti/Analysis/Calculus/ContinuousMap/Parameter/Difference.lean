/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.ContinuousMap.Parameter
import TauCeti.Analysis.Calculus.ContDiff.Prod

/-!
# Superposition along graphs with the difference of two members of a family

Let `f_a(t, y)` be a family of maps, `C^n` jointly in the parameter `a` in an open set `O`, the
point `t` of an open set `U` and the point `y`. For a compact set `S ⊆ U`, a continuous map `w`
and a continuous linear map `e` from a space of increments `x` to the bounded continuous maps, the
difference `t ↦ f_a(t, w t + e x t) - f_{a₀}(t, w t + e x t)` over `S` of the member at `a` and a
fixed member at `a₀ ∈ O` is `C^n` in `(x, a)`, as a continuous map on `S`
(`ContinuousMap.contDiffAt_mkD_sub_comp_graph`).

This is how the part of a nonlinear equation that depends on a parameter is handled when the family
varies with the parameter only over the compact set `S`, as for Floer data with fixed cylindrical
ends: it is the difference with the equation at `a₀`, multiplied by the indicator of `S`.
-/

public section

open Set
open scoped ContDiff BoundedContinuousFunction

noncomputable section

namespace ContinuousMap

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [IsRCLikeNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- **Differences of members of a family along graphs.** Let `f` be `C^n` on `(O ×ˢ U) ×ˢ univ`
for open sets `O` and `U`, let `a₀ ∈ O`, let `S ⊆ U` be compact, let `w` be continuous on `S`, and
let `e` assign bounded continuous maps to the elements of `X`, linearly and continuously. Then the
map `(x, a) ↦ (t ↦ f_a(t, w t + e x t) - f_{a₀}(t, w t + e x t))` to `C(S, F)` is `C^n` at every
`(x, a)` with `a ∈ O`, and the values at such points are continuous functions of `t`. -/
theorem contDiffAt_mkD_sub_comp_graph (n : ℕ∞) {P E₀ X : Type*} [NormedAddCommGroup P]
    [NormedSpace 𝕜 P] [NormedAddCommGroup E₀] [NormedSpace 𝕜 E₀] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] {O : Set P} {U S : Set E₀} [CompactSpace S] (hO : IsOpen O) (hU : IsOpen U)
    (hSU : S ⊆ U) {f : P → E₀ → E → F}
    (hf : ContDiffOn 𝕜 (n : ℕ∞ω) (Function.uncurry (Function.uncurry f)) ((O ×ˢ U) ×ˢ univ))
    {a₀ : P} (ha₀ : a₀ ∈ O) {w : E₀ → E} (hw : ContinuousOn w S) (e : X →L[𝕜] (E₀ →ᵇ E))
    {r : X × P} (hr : r.2 ∈ O) :
    ContDiffAt 𝕜 (n : ℕ∞ω) (fun r : X × P ↦
        mkD (fun t : S ↦ f r.2 t (w t + e r.1 t) - f a₀ t (w t + e r.1 t)) 0) r ∧
      Continuous fun t : S ↦ f r.2 t (w t + e r.1 t) - f a₀ t (w t + e r.1 t) := by
  have hd : ContDiffOn 𝕜 (n : ℕ∞ω)
      (fun y : (P × E₀) × E ↦ f y.1.1 y.1.2 y.2 - f a₀ y.1.2 y.2) ((O ×ˢ U) ×ˢ univ) :=
    hf.sub ((hf.comp_prodMap_prodMk_right fun _ hz ↦ ⟨ha₀, hz⟩).comp_prodMap_snd O)
  have hmem (t : S) : ((r.2, (t : E₀)), w t + e r.1 t) ∈ (O ×ˢ U) ×ˢ (univ : Set E) :=
    ⟨⟨hr, hSU t.property⟩, mem_univ _⟩
  exact ⟨contDiffAt_mkD_comp_graph n ((hO.prod hU).prod isOpen_univ) hd hw e hmem 0,
    hd.continuousOn.comp_continuous ((continuous_const.prodMk continuous_subtypeVal).prodMk
      (hw.domRestrict.add ((e r.1).continuous.comp continuous_subtypeVal))) hmem⟩

end ContinuousMap
