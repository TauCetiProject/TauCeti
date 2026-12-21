/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Algebra.LieGroup
public import TauCeti.GroupTheory.Commutator.Product
import TauCeti.Geometry.Manifold.Algebra.Monoid

/-!
# Smoothness of the ordered commutator product

For a Lie group `G`, the ordered commutator product
`TauCeti.commutatorProduct g : (Fin g → G × G) → G`,
`(a₁, b₁, …, a_g, b_g) ↦ ⁅a₁, b₁⁆ ⋯ ⁅a_g, b_g⁆`, is smooth on the finite product manifold
`(G × G)^g`. This is the smooth counterpart of `TauCeti.continuous_commutatorProduct`. For a
closed surface of genus `g`, the fibres of this map over central elements are the spaces of
twisted holonomy representations of the punctured surface group.

## Main results

* `TauCeti.contMDiff_commutatorProduct`: the ordered commutator product is `C^n` on a `C^n` Lie
  group.
-/

public section

open scoped commutatorElement ContDiff Manifold

namespace TauCeti

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {n : ℕ∞ω}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I n G]

/-- The ordered commutator product `commutatorProduct g` on a `C^n` Lie group is `C^n` on the
product manifold `(G × G)^g`. -/
theorem contMDiff_commutatorProduct (g : ℕ) :
    ContMDiff (ModelWithCorners.pi fun _ : Fin g ↦ I.prod I) I n
      (commutatorProduct (G := G) g) := by
  simp_rw [funext (commutatorProduct_apply (G := G) (g := g)), List.ofFn_eq_map,
    commutatorElement_def]
  refine contMDiff_list_prod (List.finRange g) fun j _ ↦ ?_
  have hA : ContMDiff (ModelWithCorners.pi fun _ : Fin g ↦ I.prod I) I n
      fun x : Fin g → G × G ↦ (x j).1 := contMDiff_fst.comp contMDiff_apply
  have hB : ContMDiff (ModelWithCorners.pi fun _ : Fin g ↦ I.prod I) I n
      fun x : Fin g → G × G ↦ (x j).2 := contMDiff_snd.comp contMDiff_apply
  exact ((hA.mul hB).mul hA.inv).mul hB.inv

end TauCeti
