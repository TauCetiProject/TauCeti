/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Operator.QuadraticCorrection.Basic
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.FrameChange

/-!
# Charts of a Lyapunov–Schmidt reduction: uniqueness, overlaps and the total count

A gluing construction describes the solutions of a nonlinear equation near an approximate
solution in a *chart*. Over a parameter `p` in a set `U ⊆ P`, it writes a configuration as
`Ψ p y`, where `y` is a small correction in the range of a right inverse `Q p` of the
linearization `D p`, and it splits the equation into the *complementary equation*
`e p + D p y + N p y = 0`, with a quadratic remainder `N p`, and the finite-dimensional
*obstruction equation* `Φ p y = 0`. The **solutions seen by the chart**
(`TauCeti.chartSolutions`) are the configurations `Ψ p y` with `p ∈ U`, `y` in the range of `Q p`
of norm at most `r`, and `y` solving both equations.

When the radius `r` is in the uniqueness range of the quadratic correction, `C L r < 1`
(`TauCeti.eq_of_add_add_eq_zero`), the complementary coordinate of such a solution is the
correction `x p` constructed at the same parameter, and the obstruction equation becomes the zero
condition of the **reduced section** `F p = Φ p (x p)`. So the chart sees exactly the
configurations `Ψ p (x p)` over the zeros `p` of `F` in `U`
(`TauCeti.chartSolutions_eq_image`): the uniqueness ball identifies the complementary coordinate,
and the finite obstruction equation remains the zero condition. In particular the solutions seen
by the chart do not depend on the choice of the corrections in that ball.

**Overlaps.** Suppose that two charts see the same solutions, and that each records the parameter
of its solutions: a readout `πᵢ` of configurations with `πᵢ (Ψᵢ p (xᵢ p)) = p` at the zeros of
`Fᵢ`, as the zero divisor of a vortex records its centres. Then the change of parameters
`φ = π₂ ∘ Ψ₁ (·, x₁ ·)` maps the zeros of `F₁` in `U₁` bijectively onto the zeros of `F₂` in
`U₂`, and corresponding zeros describe the same solution
(`TauCeti.bijOn_of_chartSolutions_eq`, `TauCeti.apply_apply_eq_of_chartSolutions_subset`). If the
two reduced sections are related near the zeros by `F₂ (φ p) = T p (F₁ p)` for a change of frame
`T` of the obstruction space, the two charts count their solutions with local degrees differing by
the common orientation sign of `det φ' · det T`
(`TauCeti.HomologicalOrientation.localDegree_restrict_eq_sign_mul_of_chartSolutions_eq`), and with
the same local degree when the change preserves orientations
(`TauCeti.HomologicalOrientation.localDegree_restrict_eq_of_chartSolutions_eq`): different chart
images of one solution are neither omitted nor counted twice.

**The total count.** If finitely many charts with readouts see pairwise disjoint sets of solutions
whose union is a finite set `S`, and the local index of each zero is the value of a sign function
`σ` at its solution, then the local degrees of the charts add up to `∑_{z ∈ S} σ z`
(`TauCeti.HomologicalOrientation.sum_localDegree_restrict_eq_sum_of_chartSolutions`). This is the
form in which the oriented count of the solutions of the full equation is assembled from inverse
charts.

The configurations form an arbitrary type `Z`, for instance a quotient by a gauge group, so the
statements are compatible with gauge equivalence by construction: two configurations are the same
solution when they are equal in `Z`.

## Main definitions

* `TauCeti.chartSolutions`: the solutions seen by a chart of a Lyapunov–Schmidt reduction.

## Main results

* `TauCeti.chartSolutions_eq_image`: in the uniqueness ball, the solutions seen by a chart are the
  configurations at the zeros of its reduced section.
* `TauCeti.bijOn_of_chartSolutions_eq`: two charts with readouts that see the same solutions have
  corresponding zero sets.
* `TauCeti.HomologicalOrientation.localDegree_restrict_eq_sign_mul_of_chartSolutions_eq`,
  `TauCeti.HomologicalOrientation.localDegree_restrict_eq_of_chartSolutions_eq`: they give the
  same count, up to the orientation sign of the change of chart.
* `TauCeti.HomologicalOrientation.sum_localDegree_restrict_eq_sum_of_chartSolutions`: the total
  count of finitely many charts that see disjoint sets of solutions.

## References

* C. H. Taubes, *Gr ⇒ SW: From pseudo-holomorphic curves to Seiberg–Witten solutions*,
  J. Differential Geom. 51 (1999), 203–334.
* C. H. Taubes, *GR = SW: counting curves and connections*, J. Differential Geom. 52 (1999),
  453–609.
-/

public section

open Filter Metric Module Set Topology TopologicalSpace
open scoped NNReal

namespace TauCeti

/-! ### The solutions seen by a chart -/

section Chart

variable {P Z X V : Type*} {Y G : P → Type*} [∀ p, FunLike (G p) (Y p) X] [Zero V]

section Def

variable [Norm X] [∀ p, Add (Y p)] [∀ p, Zero (Y p)]

/-- The **solutions seen by a chart** of a Lyapunov–Schmidt reduction: the configurations `Ψ p y`
with `p ∈ U` and `y` in the range of `Q p`, of norm at most `r`, solving the complementary
equation `e p + D p y + N p y = 0` and the obstruction equation `Φ p y = 0`. -/
def chartSolutions (Q : ∀ p, G p) (D N : ∀ p, X → Y p) (e : ∀ p, Y p) (Φ : P → X → V)
    (Ψ : P → X → Z) (U : Set P) (r : ℝ) : Set Z :=
  {z | ∃ p ∈ U, ∃ y ∈ range (Q p), ‖y‖ ≤ r ∧ e p + D p y + N p y = 0 ∧ Φ p y = 0 ∧ Ψ p y = z}

@[simp]
theorem mem_chartSolutions {Q : ∀ p, G p} {D N : ∀ p, X → Y p} {e : ∀ p, Y p} {Φ : P → X → V}
    {Ψ : P → X → Z} {U : Set P} {r : ℝ} {z : Z} :
    z ∈ chartSolutions Q D N e Φ Ψ U r ↔
      ∃ p ∈ U, ∃ y ∈ range (Q p), ‖y‖ ≤ r ∧ e p + D p y + N p y = 0 ∧ Φ p y = 0 ∧ Ψ p y = z :=
  Iff.rfl

end Def

variable [NormedAddCommGroup X] [∀ p, SeminormedAddCommGroup (Y p)]
  [∀ p, AddMonoidHomClass (G p) (Y p) X] {Q : ∀ p, G p} {D N : ∀ p, X → Y p} {C L : ℝ≥0}
  {δ : ℝ} (hDQ : ∀ p y, D p (Q p y) = y) (hQ : ∀ p y, ‖Q p y‖ ≤ C * ‖y‖)
  (hN : ∀ p, ∀ x ∈ closedBall (0 : X) δ, ∀ y ∈ closedBall (0 : X) δ,
    ‖N p x - N p y‖ ≤ L / 2 * (‖x‖ + ‖y‖) * ‖x - y‖)

include hDQ hQ hN in
/-- **In the uniqueness ball, a chart sees the configurations at the zeros of its reduced
section.** Let `x p` be a solution of the complementary equation `e p + D p x + N p x = 0` in the
range of `Q p`, of norm at most `r ≤ δ`, for every `p ∈ U`, and let `F` agree on `U` with the
reduced section `p ↦ Φ p (x p)`. If `C L r < 1`, the solutions seen by the chart are the
configurations `Ψ p (x p)` over the zeros `p` of `F` in `U`: the complementary coordinate of a
solution is the correction at its parameter, and the obstruction equation becomes `F p = 0`. -/
theorem chartSolutions_eq_image {e : ∀ p, Y p} {Φ : P → X → V} {Ψ : P → X → Z} {U : Set P}
    {r : ℝ} {x : P → X} {F : P → V} (hrδ : r ≤ δ) (hr : C * L * r < 1)
    (hx : ∀ p ∈ U, x p ∈ range (Q p) ∧ ‖x p‖ ≤ r ∧ e p + D p (x p) + N p (x p) = 0)
    (hF : ∀ p ∈ U, F p = Φ p (x p)) :
    chartSolutions Q D N e Φ Ψ U r = (fun p ↦ Ψ p (x p)) '' (F ⁻¹' {0} ∩ U) := by
  ext z
  simp only [mem_chartSolutions, mem_image, mem_inter_iff, mem_preimage, mem_singleton_iff]
  constructor
  · rintro ⟨p, hp, y, hyQ, hyr, hye, hΦ, rfl⟩
    obtain ⟨hxQ, hxr, hxe⟩ := hx p hp
    -- The uniqueness ball identifies the complementary coordinate `y` with the correction `x p`.
    obtain rfl := eq_of_add_add_eq_zero (hDQ p) (hQ p) (hN p) hrδ hr hyr hxr hyQ hye hxQ hxe
    exact ⟨p, ⟨(hF p hp).trans hΦ, hp⟩, rfl⟩
  · rintro ⟨p, ⟨hFp, hp⟩, rfl⟩
    obtain ⟨hxQ, hxr, hxe⟩ := hx p hp
    exact ⟨p, hp, x p, hxQ, hxr, hxe, (hF p hp).symm.trans hFp, rfl⟩

end Chart

/-! ### Two charts that see the same solutions -/

section Overlap

variable {P₁ P₂ Z X₁ X₂ V₁ V₂ : Type*} {Y₁ G₁ : P₁ → Type*} {Y₂ G₂ : P₂ → Type*}
  [NormedAddCommGroup X₁] [∀ p, SeminormedAddCommGroup (Y₁ p)] [∀ p, FunLike (G₁ p) (Y₁ p) X₁]
  [∀ p, AddMonoidHomClass (G₁ p) (Y₁ p) X₁] [NormedAddCommGroup X₂]
  [∀ p, SeminormedAddCommGroup (Y₂ p)] [∀ p, FunLike (G₂ p) (Y₂ p) X₂]
  [∀ p, AddMonoidHomClass (G₂ p) (Y₂ p) X₂] [Zero V₁] [Zero V₂]
  {Q₁ : ∀ p, G₁ p} {D₁ N₁ : ∀ p, X₁ → Y₁ p} {e₁ : ∀ p, Y₁ p} {Φ₁ : P₁ → X₁ → V₁}
  {Ψ₁ : P₁ → X₁ → Z} {U₁ : Set P₁} {r₁ : ℝ} {x₁ : P₁ → X₁} {F₁ : P₁ → V₁}
  {Q₂ : ∀ p, G₂ p} {D₂ N₂ : ∀ p, X₂ → Y₂ p} {e₂ : ∀ p, Y₂ p} {Φ₂ : P₂ → X₂ → V₂}
  {Ψ₂ : P₂ → X₂ → Z} {U₂ : Set P₂} {r₂ : ℝ} {x₂ : P₂ → X₂} {F₂ : P₂ → V₂}
  {π₁ : Z → P₁} {π₂ : Z → P₂} {φ : P₁ → P₂}

/-- **Two charts that see the same solutions have corresponding zero sets.** For `i = 1, 2`, let
the corrections `xᵢ p` solve the complementary equations in the uniqueness balls of radius `rᵢ`,
`Cᵢ Lᵢ rᵢ < 1`, over `Uᵢ`, and let `Fᵢ` agree on `Uᵢ` with the reduced sections. Suppose that the
two charts see the same solutions, and that readouts `πᵢ` of configurations recover the parameters
of the solutions they see, `πᵢ (Ψᵢ p (xᵢ p)) = p` at the zeros of `Fᵢ` in `Uᵢ`. Then the change of
parameters `φ = π₂ ∘ Ψ₁ (·, x₁ ·)` maps the zeros of `F₁` in `U₁` bijectively onto the zeros of
`F₂` in `U₂`. -/
theorem bijOn_of_chartSolutions_eq {C₁ L₁ C₂ L₂ : ℝ≥0} {δ₁ δ₂ : ℝ}
    (hDQ₁ : ∀ p y, D₁ p (Q₁ p y) = y) (hQ₁ : ∀ p y, ‖Q₁ p y‖ ≤ C₁ * ‖y‖)
    (hN₁ : ∀ p, ∀ x ∈ closedBall (0 : X₁) δ₁, ∀ y ∈ closedBall (0 : X₁) δ₁,
      ‖N₁ p x - N₁ p y‖ ≤ L₁ / 2 * (‖x‖ + ‖y‖) * ‖x - y‖)
    (hDQ₂ : ∀ p y, D₂ p (Q₂ p y) = y) (hQ₂ : ∀ p y, ‖Q₂ p y‖ ≤ C₂ * ‖y‖)
    (hN₂ : ∀ p, ∀ x ∈ closedBall (0 : X₂) δ₂, ∀ y ∈ closedBall (0 : X₂) δ₂,
      ‖N₂ p x - N₂ p y‖ ≤ L₂ / 2 * (‖x‖ + ‖y‖) * ‖x - y‖)
    (hrδ₁ : r₁ ≤ δ₁) (hr₁ : C₁ * L₁ * r₁ < 1)
    (hx₁ : ∀ p ∈ U₁, x₁ p ∈ range (Q₁ p) ∧ ‖x₁ p‖ ≤ r₁ ∧ e₁ p + D₁ p (x₁ p) + N₁ p (x₁ p) = 0)
    (hF₁ : ∀ p ∈ U₁, F₁ p = Φ₁ p (x₁ p)) (hrδ₂ : r₂ ≤ δ₂) (hr₂ : C₂ * L₂ * r₂ < 1)
    (hx₂ : ∀ p ∈ U₂, x₂ p ∈ range (Q₂ p) ∧ ‖x₂ p‖ ≤ r₂ ∧ e₂ p + D₂ p (x₂ p) + N₂ p (x₂ p) = 0)
    (hF₂ : ∀ p ∈ U₂, F₂ p = Φ₂ p (x₂ p))
    (hsol : chartSolutions Q₁ D₁ N₁ e₁ Φ₁ Ψ₁ U₁ r₁ = chartSolutions Q₂ D₂ N₂ e₂ Φ₂ Ψ₂ U₂ r₂)
    (hπ₁ : LeftInvOn π₁ (fun p ↦ Ψ₁ p (x₁ p)) (F₁ ⁻¹' {0} ∩ U₁))
    (hπ₂ : LeftInvOn π₂ (fun q ↦ Ψ₂ q (x₂ q)) (F₂ ⁻¹' {0} ∩ U₂))
    (hφ : EqOn φ (fun p ↦ π₂ (Ψ₁ p (x₁ p))) (F₁ ⁻¹' {0} ∩ U₁)) :
    BijOn φ (F₁ ⁻¹' {0} ∩ U₁) (F₂ ⁻¹' {0} ∩ U₂) := by
  rw [chartSolutions_eq_image hDQ₁ hQ₁ hN₁ hrδ₁ hr₁ hx₁ hF₁,
    chartSolutions_eq_image hDQ₂ hQ₂ hN₂ hrδ₂ hr₂ hx₂ hF₂] at hsol
  -- Both charts parametrize the same set of solutions bijectively, and `π₂` inverts the second.
  have h₂ : BijOn π₂ ((fun p ↦ Ψ₁ p (x₁ p)) '' (F₁ ⁻¹' {0} ∩ U₁)) (F₂ ⁻¹' {0} ∩ U₂) :=
    hsol ▸ hπ₂.injOn.bijOn_image.symm ⟨hπ₂.rightInvOn_image, hπ₂⟩
  exact (h₂.comp hπ₁.injOn.bijOn_image).congr hφ.symm

omit [∀ p, AddMonoidHomClass (G₁ p) (Y₁ p) X₁] in
/-- **Corresponding zeros of two charts describe the same solution.** Let the correction `x₁ p`
solve the complementary equation of the first chart at every `p ∈ U₁`, in its ball of radius `r₁`,
and let the solutions seen by the first chart be seen by the second, whose corrections `x₂ q` are
taken in a uniqueness ball, `r₂ ≤ δ₂` and `C₂ L₂ r₂ < 1`. If a readout `π₂` recovers the
parameters of the solutions seen by the second chart and `φ = π₂ ∘ Ψ₁ (·, x₁ ·)` at the zeros of
`F₁`, then the configuration seen by the second chart at `φ p` is the configuration seen by the
first chart at `p`, for every zero `p` of `F₁` in `U₁`. -/
theorem apply_apply_eq_of_chartSolutions_subset {C₂ L₂ : ℝ≥0} {δ₂ : ℝ}
    (hDQ₂ : ∀ p y, D₂ p (Q₂ p y) = y) (hQ₂ : ∀ p y, ‖Q₂ p y‖ ≤ C₂ * ‖y‖)
    (hN₂ : ∀ p, ∀ x ∈ closedBall (0 : X₂) δ₂, ∀ y ∈ closedBall (0 : X₂) δ₂,
      ‖N₂ p x - N₂ p y‖ ≤ L₂ / 2 * (‖x‖ + ‖y‖) * ‖x - y‖)
    (hx₁ : ∀ p ∈ U₁, x₁ p ∈ range (Q₁ p) ∧ ‖x₁ p‖ ≤ r₁ ∧ e₁ p + D₁ p (x₁ p) + N₁ p (x₁ p) = 0)
    (hF₁ : ∀ p ∈ U₁, F₁ p = Φ₁ p (x₁ p)) (hrδ₂ : r₂ ≤ δ₂) (hr₂ : C₂ * L₂ * r₂ < 1)
    (hx₂ : ∀ p ∈ U₂, x₂ p ∈ range (Q₂ p) ∧ ‖x₂ p‖ ≤ r₂ ∧ e₂ p + D₂ p (x₂ p) + N₂ p (x₂ p) = 0)
    (hF₂ : ∀ p ∈ U₂, F₂ p = Φ₂ p (x₂ p))
    (hsol : chartSolutions Q₁ D₁ N₁ e₁ Φ₁ Ψ₁ U₁ r₁ ⊆ chartSolutions Q₂ D₂ N₂ e₂ Φ₂ Ψ₂ U₂ r₂)
    (hπ₂ : LeftInvOn π₂ (fun q ↦ Ψ₂ q (x₂ q)) (F₂ ⁻¹' {0} ∩ U₂))
    (hφ : EqOn φ (fun p ↦ π₂ (Ψ₁ p (x₁ p))) (F₁ ⁻¹' {0} ∩ U₁)) {p : P₁}
    (hp : p ∈ F₁ ⁻¹' {0} ∩ U₁) :
    Ψ₂ (φ p) (x₂ (φ p)) = Ψ₁ p (x₁ p) := by
  obtain ⟨hxQ, hxr, hxe⟩ := hx₁ p hp.2
  -- The first chart sees `Ψ₁ p (x₁ p)`, so the second sees it at a zero `q` of `F₂` in `U₂`.
  have hmem : Ψ₁ p (x₁ p) ∈ chartSolutions Q₂ D₂ N₂ e₂ Φ₂ Ψ₂ U₂ r₂ :=
    hsol ⟨p, hp.2, x₁ p, hxQ, hxr, hxe, (hF₁ p hp.2).symm.trans hp.1, rfl⟩
  rw [chartSolutions_eq_image hDQ₂ hQ₂ hN₂ hrδ₂ hr₂ hx₂ hF₂] at hmem
  obtain ⟨q, hq, hqp⟩ := hmem
  have hφp : φ p = π₂ (Ψ₁ p (x₁ p)) := hφ hp
  have hπq : π₂ (Ψ₂ q (x₂ q)) = q := hπ₂ hq
  dsimp only at hqp
  rw [hφp, ← hqp, hπq]

end Overlap

/-! ### The count of two charts and of finitely many charts -/

namespace HomologicalOrientation

section Count

variable {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {n : ℕ}
  (o : HomologicalOrientation E E n) (o' : HomologicalOrientation V V n) (hV : finrank ℝ V = n)
  (hE : finrank ℝ E = n)
  {Z X₁ X₂ : Type*} {Y₁ G₁ Y₂ G₂ : E → Type*}
  [NormedAddCommGroup X₁] [∀ p, SeminormedAddCommGroup (Y₁ p)] [∀ p, FunLike (G₁ p) (Y₁ p) X₁]
  [∀ p, AddMonoidHomClass (G₁ p) (Y₁ p) X₁] [NormedAddCommGroup X₂]
  [∀ p, SeminormedAddCommGroup (Y₂ p)] [∀ p, FunLike (G₂ p) (Y₂ p) X₂]
  [∀ p, AddMonoidHomClass (G₂ p) (Y₂ p) X₂]
  {Q₁ : ∀ p, G₁ p} {D₁ N₁ : ∀ p, X₁ → Y₁ p} {e₁ : ∀ p, Y₁ p} {Φ₁ : E → X₁ → V}
  {Ψ₁ : E → X₁ → Z} {U₁ : Opens E} {r₁ : ℝ} {x₁ : E → X₁} {F₁ : C(E, V)}
  {Q₂ : ∀ p, G₂ p} {D₂ N₂ : ∀ p, X₂ → Y₂ p} {e₂ : ∀ p, Y₂ p} {Φ₂ : E → X₂ → V}
  {Ψ₂ : E → X₂ → Z} {U₂ : Opens E} {r₂ : ℝ} {x₂ : E → X₂} {F₂ : C(E, V)}
  {π₁ π₂ : Z → E} {φ : C(E, E)} {φ' : E → E →L[ℝ] E} {T : E → V →L[ℝ] V}

include hV hE in
/-- **Two charts that see the same solutions give the same count, up to the orientation sign of
the change of chart.** In the situation of `TauCeti.bijOn_of_chartSolutions_eq`, with parameters in
a finite-dimensional space `E` and obstructions in a space `V` of the same dimension, suppose that
`F₁` has finitely many zeros in `U₁` and that near each of them `F₂ (φ p) = T p (F₁ p)` for a change
of frame `T` continuous there, with `φ` strictly differentiable with derivative `φ' p` and
`sign (det (φ' p) · det (T p)) = s ≠ 0`. Then the local degree of `F₂` on `U₂` at `0` is `s` times
that of `F₁` on `U₁`. -/
theorem localDegree_restrict_eq_sign_mul_of_chartSolutions_eq {C₁ L₁ C₂ L₂ : ℝ≥0} {δ₁ δ₂ : ℝ}
    {s : SignType}
    (hDQ₁ : ∀ p y, D₁ p (Q₁ p y) = y) (hQ₁ : ∀ p y, ‖Q₁ p y‖ ≤ C₁ * ‖y‖)
    (hN₁ : ∀ p, ∀ x ∈ closedBall (0 : X₁) δ₁, ∀ y ∈ closedBall (0 : X₁) δ₁,
      ‖N₁ p x - N₁ p y‖ ≤ L₁ / 2 * (‖x‖ + ‖y‖) * ‖x - y‖)
    (hDQ₂ : ∀ p y, D₂ p (Q₂ p y) = y) (hQ₂ : ∀ p y, ‖Q₂ p y‖ ≤ C₂ * ‖y‖)
    (hN₂ : ∀ p, ∀ x ∈ closedBall (0 : X₂) δ₂, ∀ y ∈ closedBall (0 : X₂) δ₂,
      ‖N₂ p x - N₂ p y‖ ≤ L₂ / 2 * (‖x‖ + ‖y‖) * ‖x - y‖)
    (hrδ₁ : r₁ ≤ δ₁) (hr₁ : C₁ * L₁ * r₁ < 1)
    (hx₁ : ∀ p ∈ U₁, x₁ p ∈ range (Q₁ p) ∧ ‖x₁ p‖ ≤ r₁ ∧ e₁ p + D₁ p (x₁ p) + N₁ p (x₁ p) = 0)
    (hF₁ : ∀ p ∈ U₁, F₁ p = Φ₁ p (x₁ p)) (hrδ₂ : r₂ ≤ δ₂) (hr₂ : C₂ * L₂ * r₂ < 1)
    (hx₂ : ∀ p ∈ U₂, x₂ p ∈ range (Q₂ p) ∧ ‖x₂ p‖ ≤ r₂ ∧ e₂ p + D₂ p (x₂ p) + N₂ p (x₂ p) = 0)
    (hF₂ : ∀ p ∈ U₂, F₂ p = Φ₂ p (x₂ p))
    (hsol : chartSolutions Q₁ D₁ N₁ e₁ Φ₁ Ψ₁ U₁ r₁ = chartSolutions Q₂ D₂ N₂ e₂ Φ₂ Ψ₂ U₂ r₂)
    (hπ₁ : LeftInvOn π₁ (fun p ↦ Ψ₁ p (x₁ p)) (F₁ ⁻¹' {0} ∩ U₁))
    (hπ₂ : LeftInvOn π₂ (fun q ↦ Ψ₂ q (x₂ q)) (F₂ ⁻¹' {0} ∩ U₂))
    (hφ : EqOn φ (fun p ↦ π₂ (Ψ₁ p (x₁ p))) (F₁ ⁻¹' {0} ∩ U₁)) (hZ : (F₁ ⁻¹' {0} ∩ U₁).Finite)
    (hφ' : ∀ p ∈ F₁ ⁻¹' {0} ∩ U₁, HasStrictFDerivAt φ (φ' p) p)
    (hrel : ∀ p ∈ F₁ ⁻¹' {0} ∩ U₁, ∀ᶠ p' in 𝓝 p, F₂ (φ p') = T p' (F₁ p'))
    (hT : ∀ p ∈ F₁ ⁻¹' {0} ∩ U₁, ContinuousAt T p) (hs : s ≠ 0)
    (hsign : ∀ p ∈ F₁ ⁻¹' {0} ∩ U₁, SignType.sign ((φ' p).det * (T p).det) = s) :
    (o.comap U₂.isOpenEmbedding').localDegree o' hE (F₂.restrict U₂) 0 =
      s * (o.comap U₁.isOpenEmbedding').localDegree o' hE (F₁.restrict U₁) 0 :=
  o.localDegree_restrict_eq_sign_mul_of_bijOn o' hV hE hZ
    (bijOn_of_chartSolutions_eq hDQ₁ hQ₁ hN₁ hDQ₂ hQ₂ hN₂ hrδ₁ hr₁ hx₁ hF₁ hrδ₂ hr₂ hx₂ hF₂ hsol
      hπ₁ hπ₂ hφ) hφ' hrel hT hs hsign

include hV hE in
/-- **Two charts that see the same solutions give the same count.** In the situation of
`TauCeti.HomologicalOrientation.localDegree_restrict_eq_sign_mul_of_chartSolutions_eq`, if the
change of chart preserves orientations at every zero, `det (φ' p) · det (T p) > 0`, then `F₁` on
`U₁` and `F₂` on `U₂` have the same local degree at `0`. -/
theorem localDegree_restrict_eq_of_chartSolutions_eq {C₁ L₁ C₂ L₂ : ℝ≥0} {δ₁ δ₂ : ℝ}
    (hDQ₁ : ∀ p y, D₁ p (Q₁ p y) = y) (hQ₁ : ∀ p y, ‖Q₁ p y‖ ≤ C₁ * ‖y‖)
    (hN₁ : ∀ p, ∀ x ∈ closedBall (0 : X₁) δ₁, ∀ y ∈ closedBall (0 : X₁) δ₁,
      ‖N₁ p x - N₁ p y‖ ≤ L₁ / 2 * (‖x‖ + ‖y‖) * ‖x - y‖)
    (hDQ₂ : ∀ p y, D₂ p (Q₂ p y) = y) (hQ₂ : ∀ p y, ‖Q₂ p y‖ ≤ C₂ * ‖y‖)
    (hN₂ : ∀ p, ∀ x ∈ closedBall (0 : X₂) δ₂, ∀ y ∈ closedBall (0 : X₂) δ₂,
      ‖N₂ p x - N₂ p y‖ ≤ L₂ / 2 * (‖x‖ + ‖y‖) * ‖x - y‖)
    (hrδ₁ : r₁ ≤ δ₁) (hr₁ : C₁ * L₁ * r₁ < 1)
    (hx₁ : ∀ p ∈ U₁, x₁ p ∈ range (Q₁ p) ∧ ‖x₁ p‖ ≤ r₁ ∧ e₁ p + D₁ p (x₁ p) + N₁ p (x₁ p) = 0)
    (hF₁ : ∀ p ∈ U₁, F₁ p = Φ₁ p (x₁ p)) (hrδ₂ : r₂ ≤ δ₂) (hr₂ : C₂ * L₂ * r₂ < 1)
    (hx₂ : ∀ p ∈ U₂, x₂ p ∈ range (Q₂ p) ∧ ‖x₂ p‖ ≤ r₂ ∧ e₂ p + D₂ p (x₂ p) + N₂ p (x₂ p) = 0)
    (hF₂ : ∀ p ∈ U₂, F₂ p = Φ₂ p (x₂ p))
    (hsol : chartSolutions Q₁ D₁ N₁ e₁ Φ₁ Ψ₁ U₁ r₁ = chartSolutions Q₂ D₂ N₂ e₂ Φ₂ Ψ₂ U₂ r₂)
    (hπ₁ : LeftInvOn π₁ (fun p ↦ Ψ₁ p (x₁ p)) (F₁ ⁻¹' {0} ∩ U₁))
    (hπ₂ : LeftInvOn π₂ (fun q ↦ Ψ₂ q (x₂ q)) (F₂ ⁻¹' {0} ∩ U₂))
    (hφ : EqOn φ (fun p ↦ π₂ (Ψ₁ p (x₁ p))) (F₁ ⁻¹' {0} ∩ U₁)) (hZ : (F₁ ⁻¹' {0} ∩ U₁).Finite)
    (hφ' : ∀ p ∈ F₁ ⁻¹' {0} ∩ U₁, HasStrictFDerivAt φ (φ' p) p)
    (hrel : ∀ p ∈ F₁ ⁻¹' {0} ∩ U₁, ∀ᶠ p' in 𝓝 p, F₂ (φ p') = T p' (F₁ p'))
    (hT : ∀ p ∈ F₁ ⁻¹' {0} ∩ U₁, ContinuousAt T p)
    (hpos : ∀ p ∈ F₁ ⁻¹' {0} ∩ U₁, 0 < (φ' p).det * (T p).det) :
    (o.comap U₂.isOpenEmbedding').localDegree o' hE (F₂.restrict U₂) 0 =
      (o.comap U₁.isOpenEmbedding').localDegree o' hE (F₁.restrict U₁) 0 :=
  o.localDegree_restrict_eq_of_bijOn o' hV hE hZ
    (bijOn_of_chartSolutions_eq hDQ₁ hQ₁ hN₁ hDQ₂ hQ₂ hN₂ hrδ₁ hr₁ hx₁ hF₁ hrδ₂ hr₂ hx₂ hF₂ hsol
      hπ₁ hπ₂ hφ) hφ' hrel hT hpos

end Count

section Total

variable {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {n : ℕ}
  (o : HomologicalOrientation E E n) (o' : HomologicalOrientation V V n) (hV : finrank ℝ V = n)
  (hE : finrank ℝ E = n)
  {ι Z : Type*} [Fintype ι] {X : ι → Type*} {Y G : ι → E → Type*} [∀ i, NormedAddCommGroup (X i)]
  [∀ i p, SeminormedAddCommGroup (Y i p)] [∀ i p, FunLike (G i p) (Y i p) (X i)]
  [∀ i p, AddMonoidHomClass (G i p) (Y i p) (X i)]
  {Q : ∀ i p, G i p} {D N : ∀ i p, X i → Y i p} {e : ∀ i p, Y i p} {Φ : ∀ i, E → X i → V}
  {Ψ : ∀ i, E → X i → Z} {U : ι → Opens E} {r : ι → ℝ} {x : ∀ i, E → X i} {F : ι → C(E, V)}
  {π : ι → Z → E} {S : Finset Z} {σ : Z → ℤ}

include hV hE in
/-- **The total count of finitely many charts.** Let finitely many charts `i` of Lyapunov–Schmidt
reductions, with corrections `x i p` in uniqueness balls of radius `r i ≤ δ i`,
`C i L i r i < 1`, and reduced sections `F i` with finitely many zeros in `U i`, see pairwise
disjoint sets of solutions whose union is the finite set `S`. Let each chart record the parameters
of its solutions by a readout `π i`, and let the local index of each zero be the value at its
solution of a sign function `σ`. Then the local degrees of the charts add up to
`∑_{z ∈ S} σ z`: no solution is omitted or counted twice. -/
theorem sum_localDegree_restrict_eq_sum_of_chartSolutions {C L : ι → ℝ≥0} {δ : ι → ℝ}
    (hDQ : ∀ i p y, D i p (Q i p y) = y) (hQ : ∀ i p y, ‖Q i p y‖ ≤ C i * ‖y‖)
    (hN : ∀ i p, ∀ x ∈ closedBall (0 : X i) (δ i), ∀ y ∈ closedBall (0 : X i) (δ i),
      ‖N i p x - N i p y‖ ≤ L i / 2 * (‖x‖ + ‖y‖) * ‖x - y‖)
    (hrδ : ∀ i, r i ≤ δ i) (hr : ∀ i, C i * L i * r i < 1)
    (hx : ∀ i, ∀ p ∈ U i,
      x i p ∈ range (Q i p) ∧ ‖x i p‖ ≤ r i ∧ e i p + D i p (x i p) + N i p (x i p) = 0)
    (hF : ∀ i, ∀ p ∈ U i, F i p = Φ i p (x i p)) (hZ : ∀ i, (F i ⁻¹' {0} ∩ U i).Finite)
    (hdisj : Pairwise fun i j ↦ Disjoint (chartSolutions (Q i) (D i) (N i) (e i) (Φ i) (Ψ i) (U i)
      (r i)) (chartSolutions (Q j) (D j) (N j) (e j) (Φ j) (Ψ j) (U j) (r j)))
    (hS : ⋃ i, chartSolutions (Q i) (D i) (N i) (e i) (Φ i) (Ψ i) (U i) (r i) = S)
    (hπ : ∀ i, LeftInvOn (π i) (fun p ↦ Ψ i p (x i p)) (F i ⁻¹' {0} ∩ U i))
    (hσ : ∀ i, ∀ p ∈ F i ⁻¹' {0} ∩ U i, o.localIndex o' (F i) p = σ (Ψ i p (x i p))) :
    ∑ i, (o.comap (U i).isOpenEmbedding').localDegree o' hE ((F i).restrict (U i)) 0 =
      ∑ z ∈ S, σ z := by
  have hsol (i : ι) := chartSolutions_eq_image (Ψ := Ψ i) (Φ := Φ i) (hDQ i) (hQ i) (hN i)
    (hrδ i) (hr i) (hx i) (hF i)
  simp only [hsol] at hdisj hS
  exact o.sum_localDegree_restrict_eq_sum o' hE hV hZ (fun i ↦ (hπ i).injOn) hdisj hS hσ

end Total

end HomologicalOrientation

end TauCeti
