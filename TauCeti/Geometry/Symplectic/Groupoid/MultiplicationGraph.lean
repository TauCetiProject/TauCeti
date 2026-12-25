/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Groupoid.Action

/-!
# The graph of multiplication of a symplectic groupoid

Let `Γ ⇉ M` be a Lie groupoid (`TauCeti.IsLieGroupoid I J C`, with objects `C` and total arrows
`Γ = Quiver.Total C`), with source `s` and target `t`, and let `Ω` be a two-form on `Γ`. The
**graph of multiplication** is the map `(g, h) ↦ (g, h, h ≫ g)` into `Γ × Γ × Γ`, defined on the
pairs of arrows with `s(g) = t(h)`. It is the graph (`TauCeti.GroupoidAction.graph`) of the action
of the groupoid on itself by left multiplication along `t`.

For a nondegenerate `Ω`, the form `Ω` is multiplicative exactly when the graph of multiplication is
a Lagrangian embedding for the form `Ω ⊕ Ω ⊕ (-Ω)`
(`TauCeti.SmoothTwoForm.isMultiplicative_iff_isLagrangianEmbedding_graph_comp`). In particular the
graph of multiplication of a symplectic groupoid is Lagrangian
(`TauCeti.SmoothTwoForm.IsSymplecticGroupoid.isLagrangianEmbedding_graph_comp`).

## References

* A. Coste, P. Dazord and A. Weinstein, *Groupoïdes symplectiques*, Publications du Département
  de Mathématiques de Lyon 2A (1987), 1–62, Chapter II.
* M. Crainic and R. L. Fernandes, *Integrability of Poisson brackets*, Journal of Differential
  Geometry 66 (2004), 71–137, Proposition 4.
-/

public section

noncomputable section

open CategoryTheory Module
open scoped Manifold ContDiff

namespace TauCeti

namespace SmoothTwoForm

variable {E H E' H' : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
  {C : Type*} [Category C] [IsGroupoid C]
  [TopologicalSpace C] [ChartedSpace H C] [IsManifold I ∞ C]
  [TopologicalSpace (Quiver.Total C)] [ChartedSpace H' (Quiver.Total C)]
  [IsManifold J ∞ (Quiver.Total C)] [IsLieGroupoid I J C]
  {Ω : SmoothTwoForm J (Quiver.Total C)}

/-- **A nondegenerate form is multiplicative exactly when the graph of multiplication is
Lagrangian.** For a nondegenerate two-form `Ω` on the arrows of a Lie groupoid, `Ω` is
multiplicative exactly when the graph `(g, h) ↦ (g, h, h ≫ g)` of the multiplication, on the pairs
of arrows with `s(g) = t(h)`, is a Lagrangian embedding into `Γ × Γ × Γ` with the form
`Ω ⊕ Ω ⊕ (-Ω)`. -/
theorem isMultiplicative_iff_isLagrangianEmbedding_graph_comp (hΩ : Ω.IsNondegenerate) :
    letI := IsLieGroupoid.actionDomainChartedSpace I J (IsLieGroupoid.contMDiff_target I J C)
    Ω.IsMultiplicative I ↔
      (hΩ.prod (hΩ.twistedProd hΩ)).IsLagrangianEmbedding
        𝓘(ℝ, Fin (finrank ℝ E' + finrank ℝ E' - finrank ℝ E) → ℝ)
        (fun q : {q : Quiver.Total C × Quiver.Total C // q.1.left = q.2.right} ↦
          (q.val.1, q.val.2, q.val.2.comp q.val.1 q.property.symm)) := by
  have ht := IsLieGroupoid.contMDiff_target I J C
  let := IsLieGroupoid.actionDomainChartedSpace I J ht
  have := IsLieGroupoid.isManifold_actionDomain I J ht
  -- The graph of multiplication is the graph of the left action of the groupoid on itself.
  have hgraph : (fun q : {q : Quiver.Total C × Quiver.Total C // q.1.left = q.2.right} ↦
      (q.val.1, q.val.2, q.val.2.comp q.val.1 q.property.symm)) =
      GroupoidAction.graph (p := (Quiver.Total.right : Quiver.Total C → C)) :=
    funext fun q ↦ by simp only [GroupoidAction.graph_apply, GroupoidAction.act_totalRight]
  rw [hgraph]
  refine ⟨fun h ↦ (isMultiplicativeAction_iff_isLagrangianEmbedding_graph h hΩ hΩ).1
    (isMultiplicativeAction_totalRight_iff.2 h), fun h ↦
    isMultiplicativeAction_totalRight_iff.1 ?_⟩
  -- Conversely, a Lagrangian graph is isotropic, which is multiplicativity.
  rw [isMultiplicativeAction_iff_mpullback_graph_eq_zero,
    ← IsNondegenerate.isIsotropicMap_iff_mpullback_eq_zero (hσ := hΩ.prod (hΩ.twistedProd hΩ))]
  exact h.isLagrangianMap.isIsotropicMap

/-- **The graph of multiplication of a symplectic groupoid is Lagrangian.** The graph
`(g, h) ↦ (g, h, h ≫ g)` of the multiplication, on the pairs of arrows with `s(g) = t(h)`, is a
Lagrangian embedding into `Γ × Γ × Γ` with the form `Ω ⊕ Ω ⊕ (-Ω)`. -/
theorem IsSymplecticGroupoid.isLagrangianEmbedding_graph_comp (h : Ω.IsSymplecticGroupoid I) :
    letI := IsLieGroupoid.actionDomainChartedSpace I J (IsLieGroupoid.contMDiff_target I J C)
    (h.isSymplectic.isNondegenerate.prod
      (h.isSymplectic.isNondegenerate.twistedProd
        h.isSymplectic.isNondegenerate)).IsLagrangianEmbedding
        𝓘(ℝ, Fin (finrank ℝ E' + finrank ℝ E' - finrank ℝ E) → ℝ)
        (fun q : {q : Quiver.Total C × Quiver.Total C // q.1.left = q.2.right} ↦
          (q.val.1, q.val.2, q.val.2.comp q.val.1 q.property.symm)) :=
  (isMultiplicative_iff_isLagrangianEmbedding_graph_comp h.isSymplectic.isNondegenerate).1
    h.isMultiplicative

end SmoothTwoForm

end TauCeti
