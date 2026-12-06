/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.MaurerCartan
public import TauCeti.Geometry.Lie.Tangent.Differential

/-!
# Naturality of the Maurer–Cartan form under homomorphisms

A homomorphism `φ : K →* G` of Lie groups, differentiable at the identity, intertwines the left
Maurer–Cartan forms (`TauCeti.leftMaurerCartanForm`) through its differential
`dφ : Lie(K) → Lie(G)` at the identity (`MonoidHom.groupLieAlgebraMap`):

`θ_G (dφ_g (v)) = dφ (θ_K (v))`,

that is `φ^* θ_G = dφ ∘ θ_K` (`MonoidHom.leftMaurerCartanForm_apply_mfderiv`). Translating
`dφ_g (v)` back to the identity of `G` by `φ(g)⁻¹` is the same as translating `v` back to the
identity of `K` by `g⁻¹` and then applying `φ`, since `φ(g)⁻¹ φ(h) = φ(g⁻¹ h)`. Composed with a
map `w : M → K`, this computes the pullback of `θ_G` along `φ ∘ w` from that of `θ_K` along `w`,
for instance for maps into a circle subgroup.

## Main results

* `MonoidHom.leftMaurerCartanForm_apply_mfderiv`: `θ_G (dφ_g (v)) = dφ (θ_K (v))`.

## References

* S. Kobayashi and K. Nomizu, *Foundations of Differential Geometry*, Vol. I, Interscience, 1963,
  Chapter I, §4 (the canonical one-form of a Lie group).
-/

public section

noncomputable section

open TauCeti
open scoped ContDiff Manifold

namespace MonoidHom

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [IsManifold I 1 G] [LieGroup I ∞ G]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {HK : Type*} [TopologicalSpace HK] {J : ModelWithCorners ℝ F HK}
  {K : Type*} [TopologicalSpace K] [ChartedSpace HK K] [Group K]
  [IsManifold J 1 K] [LieGroup J ∞ K]

/-- **Naturality of the Maurer–Cartan form.** A homomorphism `φ : K →* G` of Lie groups that is
differentiable at the identity pulls the left Maurer–Cartan form of `G` back to its differential
at the identity applied to the left Maurer–Cartan form of `K`: `θ_G (dφ_g (v)) = dφ (θ_K (v))`. -/
theorem leftMaurerCartanForm_apply_mfderiv (φ : K →* G) (hφ : MDifferentiableAt J I φ 1) (g : K)
    (v : TangentSpace J g) :
    (leftMaurerCartanForm I G).val (φ g) ![mfderiv J I φ g v] =
      φ.groupLieAlgebraMap J I ((leftMaurerCartanForm J K).val g ![v]) := by
  have hLG : MDifferentiableAt I I ((φ g)⁻¹ * ·) (φ g) :=
    ((contMDiff_mul_left («I» := I) (n := 1)) _).mdifferentiableAt one_ne_zero
  have hLK : MDifferentiableAt J J (g⁻¹ * ·) g :=
    ((contMDiff_mul_left («I» := J) (n := 1)) _).mdifferentiableAt one_ne_zero
  -- `φ = L_(φ g) ∘ φ ∘ L_(g⁻¹)`, so `φ` is differentiable at `g` as it is at `1`.
  have hφg : MDifferentiableAt J I φ g :=
    ((((contMDiff_mul_left («I» := I) (n := 1) (a := φ g)) (φ (g⁻¹ * g))).mdifferentiableAt
      one_ne_zero).comp g (hφ.comp_of_eq g hLK (inv_mul_cancel g))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun h ↦ by simp)
  -- Translating back to the identity commutes with `φ`: `φ(g)⁻¹ φ(h) = φ(g⁻¹ h)`.
  have htrans : ((φ g)⁻¹ * ·) ∘ φ = φ ∘ (g⁻¹ * ·) := by
    funext h
    simp
  have h₁ := mfderiv_comp_apply g hLG hφg v
  have h₂ := mfderiv_comp_apply_of_eq g hφ hLK (inv_mul_cancel g) v
  rw [leftMaurerCartanForm_apply, leftMaurerCartanForm_apply]
  -- The tangent spaces along the chain are type synonyms, so the chain rules are joined by
  -- transitivity rather than rewriting.
  exact h₁.symm.trans ((congrArg (fun f ↦ mfderiv J I f g v) htrans).trans
    (h₂.trans (groupLieAlgebraMap_apply φ J _).symm))

end MonoidHom
