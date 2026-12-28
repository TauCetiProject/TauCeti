/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Heegaard.AttachingCurve
public import TauCeti.LowDimTopology.Heegaard.CurveSystem.FirstHomology

/-!
# Curve homology in the first homology of a manifold with a Heegaard splitting

Let `M` be a `3`-manifold with a Heegaard splitting along the surface `Σ`, with attaching curves
`α₁, …, α_g` and `β₁, …, β_g` on `Σ` coming from identifications of the two sides with the standard
handlebody. Then `H₁(Σ; ℤ) ⧸ ⟨[αᵢ], [βⱼ]⟩ ≅ H₁(M; ℤ)`
(`TauCeti.HeegaardSplitting.attachingQuotientEquiv`). Let `H` be a region system drawn on `Σ` by
these curves. Composing with the map from `CurveHomology` to the quotient
(`TauCeti.HeegaardRegionSystem.Drawing.curveHomologyMap`), a `1`-cycle of `α ∪ β` goes to its class
in `M`:

  `CurveHomology → H₁(M; ℤ)`

(`TauCeti.HeegaardRegionSystem.Drawing.curveHomologyToManifold`). The class `ε(x, y)` of two
generators goes to the class in `M` of a loop running along the `α`-curves from `x` to `y` and along
the `β`-curves from `y` to `x`
(`TauCeti.HeegaardRegionSystem.Drawing.curveHomologyToManifold_epsilon`), which is Ozsváth and
Szabó's definition of `ε(x, y) ∈ H₁(M; ℤ)`. As for the map to the quotient, the boundaries of
domains are assumed to be null-homologous in `Σ`, and the map is injective when they are all the
null-homologous cycles of `α ∪ β` and every curve carries an intersection point
(`TauCeti.HeegaardRegionSystem.Drawing.curveHomologyToManifold_injective`).

## References

* P. Ozsváth and Z. Szabó, *Holomorphic disks and topological invariants for closed
  three-manifolds*, Ann. of Math. **159** (2004),
  [arXiv:math/0101206](https://arxiv.org/abs/math/0101206), §2.1 and §2.4 (Definition 2.11 of
  `ε(x, y)`).
-/

public section

noncomputable section

open CategoryTheory Module Set ContinuousMap TauCeti.HurewiczOne
open scoped Real

namespace TauCeti

namespace HeegaardRegionSystem.Drawing

/-- The circles `ℝ / 2πℤ` parametrizing the attaching curves have positive length. -/
local instance factTwoPiPos : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩

universe u v w

variable {Point : Type u} {Region : Type v} {Basepoint : Type w} {E : Type*} {M : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  {s : HeegaardSplitting M} {hE : finrank ℝ E = 3} {φ : s.left ≃ₜ handlebody s.genus}
  {ψ : s.right ≃ₜ handlebody s.genus}
  {H : HeegaardRegionSystem s.genus Point Region Basepoint}
  (d : H.Drawing (2 * π) ↥(s.left ∩ s.right))
  (hα : ∀ k, d.curves.alpha.curve k = s.leftAttachingCurve hE φ k)
  (hβ : ∀ k, d.curves.beta.curve k = s.rightAttachingCurve hE ψ k)

include hα in
/-- The class of the `α`-circle of a drawing by the attaching curves of a splitting is the class of
the attaching curve. -/
theorem alphaClass_eq_leftAttachingClass (k : Fin s.genus) :
    d.alphaClass k = s.leftAttachingClass hE φ k := by
  rw [alphaClass, CircleSystem.circuitClass_def, HeegaardSplitting.leftAttachingClass_def]
  exact congrArg (singularHomologyMap ℤ 1 · _) (ContinuousMap.ext fun θ ↦
    (CircleSystem.curveMap_apply _ _ k θ).trans (congrFun (hα k) θ))

include hβ in
/-- The class of the `β`-circle of a drawing by the attaching curves of a splitting is the class of
the attaching curve. -/
theorem betaClass_eq_rightAttachingClass (k : Fin s.genus) :
    d.betaClass k = s.rightAttachingClass hE ψ k := by
  rw [betaClass, CircleSystem.circuitClass_def, HeegaardSplitting.rightAttachingClass_def]
  exact congrArg (singularHomologyMap ℤ 1 · _) (ContinuousMap.ext fun θ ↦
    (CircleSystem.curveMap_apply _ _ k θ).trans (congrFun (hβ k) θ))

include hα hβ in
/-- **The classes that die in the manifold.** For a drawing on the Heegaard surface by the attaching
curves of the two handlebodies, a class of `H₁(Σ; ℤ)` vanishes in `H₁(M; ℤ)` exactly when it is a
combination of the classes of the circles. -/
theorem singularHomologyMap_subtypeVal_eq_zero_iff
    {c : ((singularChains ℤ).obj (TopCat.of ↥(s.left ∩ s.right))).homology 1} :
    singularHomologyMap ℤ 1 (subtypeVal (s.left ∩ s.right)) c = 0 ↔ c ∈ d.circuitSpan := by
  rw [circuitSpan, funext (d.alphaClass_eq_leftAttachingClass hα),
    funext (d.betaClass_eq_rightAttachingClass hβ), ← s.attachingQuotientEquiv_mk hE φ ψ,
    LinearEquiv.map_eq_zero_iff, Submodule.Quotient.mk_eq_zero]

variable (hD : ∀ D : Region → ℤ, d.arcClass ⟨_, H.domainBoundary_mem_arcCycles D⟩ = 0)

/-- **Curve homology in the first homology of the manifold.** For a diagram drawn on the Heegaard
surface of a splitting of `M` by the attaching curves of the two handlebodies, in which the
boundaries of domains are null-homologous, the homomorphism `CurveHomology → H₁(M; ℤ)` sending a
cycle of `α ∪ β` to its class in `M`. -/
def curveHomologyToManifold :
    H.CurveHomology →+ ((singularChains ℤ).obj (TopCat.of M)).homology 1 :=
  (d.circuitSpan.liftQ (singularHomologyMap ℤ 1 (subtypeVal (s.left ∩ s.right))) fun _ hc ↦
    (d.singularHomologyMap_subtypeVal_eq_zero_iff hα hβ).2 hc).toAddMonoidHom.comp
    (d.curveHomologyMap hD)

/-- The class of a cycle of `α ∪ β` goes to the image in `M` of the class it draws on the Heegaard
surface. -/
@[simp]
theorem curveHomologyToManifold_mk (c : H.arcCycles) :
    d.curveHomologyToManifold hα hβ hD (CurveHomology.mk H c) =
      singularHomologyMap ℤ 1 (subtypeVal (s.left ∩ s.right)) (d.arcClass c) := by
  rw [curveHomologyToManifold, AddMonoidHom.comp_apply, curveHomologyMap_mk]
  rfl

/-- **Curve homology embeds in the first homology of the manifold.** If moreover the boundaries of
domains are exactly the null-homologous cycles of `α ∪ β`, and every attaching curve meets the other
family, then `CurveHomology → H₁(M; ℤ)` is injective. -/
theorem curveHomologyToManifold_injective (hαs : Function.Surjective H.alpha)
    (hβs : Function.Surjective H.beta)
    (hker : ∀ c : H.arcCycles, d.arcClass c = 0 → c.val ∈ H.domainBoundary.range) :
    Function.Injective (d.curveHomologyToManifold hα hβ hD) := by
  rw [injective_iff_map_eq_zero]
  intro ξ hξ
  obtain ⟨c, rfl⟩ := CurveHomology.mk_surjective H ξ
  rw [curveHomologyToManifold_mk, d.singularHomologyMap_subtypeVal_eq_zero_iff hα hβ] at hξ
  refine d.curveHomologyMap_injective hD hαs hβs hker ?_
  rw [curveHomologyMap_mk, map_zero, Submodule.Quotient.mk_eq_zero]
  exact hξ

/-- **The class `ε(x, y)` in the first homology of the manifold.** The homomorphism
`CurveHomology → H₁(M; ℤ)` sends `ε(x, y)` to the class in `M` of a loop made of paths in the
`α`-curves from the points of `x` to those of `y` and paths in the `β`-curves from the points of `y`
to those of `x`, whichever paths are chosen. -/
theorem curveHomologyToManifold_epsilon (x y : H.Generator)
    {θ θ' η η' : Fin s.genus → AddCircle (2 * π)}
    (hθ : ∀ i, d.curves.alpha.curve i (θ i) = d.pointEquiv (H.point x i))
    (hθ' : ∀ i, d.curves.alpha.curve i (θ' i) = d.pointEquiv (H.point y i))
    (hη : ∀ j, d.curves.beta.curve j (η j) = d.pointEquiv (H.betaPoint y j))
    (hη' : ∀ j, d.curves.beta.curve j (η' j) = d.pointEquiv (H.betaPoint x j))
    (γ : ∀ i, Path (θ i) (θ' i)) (δ : ∀ j, Path (η j) (η' j)) :
    ∃ h : ∑ i, pathChain ℤ (X := TopCat.of ↥(s.left ∩ s.right))
          ((d.curves.alpha.curveMap d.continuous_alpha i).comp (γ i).toContinuousMap) +
        ∑ j, pathChain ℤ (X := TopCat.of ↥(s.left ∩ s.right))
          ((d.curves.beta.curveMap d.continuous_beta j).comp (δ j).toContinuousMap) ∈
        cycles₁ ℤ (TopCat.of ↥(s.left ∩ s.right)),
      d.curveHomologyToManifold hα hβ hD (H.epsilon x y) =
        singularHomologyMap ℤ 1 (subtypeVal (s.left ∩ s.right))
          (H₁AddEquivHomology ℤ _ (H₁.mk ⟨_, h⟩)) := by
  obtain ⟨h, he⟩ := d.curveHomologyMap_epsilon hD x y hθ hθ' hη hη' γ δ
  refine ⟨h, ?_⟩
  rw [curveHomologyToManifold, AddMonoidHom.comp_apply, he]
  rfl

end HeegaardRegionSystem.Drawing

end TauCeti
