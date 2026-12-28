/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Operator.QuadraticCorrection.Basic

/-!
# Charts of a Lyapunov–Schmidt reduction: uniqueness and overlaps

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
by the chart do not depend on the choice of the corrections in that ball, nor on its radius
(`TauCeti.chartSolutions_eq_of_le`).

**Refinement.** The solutions seen by a chart grow with the parameter set and the radius
(`TauCeti.chartSolutions_mono`), and over a union of parameter sets they are the union of the
solutions seen over each (`TauCeti.chartSolutions_iUnion`, `TauCeti.chartSolutions_union`).

**Overlaps.** Suppose that the first of two charts parametrizes its solutions injectively, and
that the second records the parameter of its solutions: a readout `π₂` of configurations with
`π₂ (Ψ₂ q (x₂ q)) = q` at the zeros of `F₂`, as the zero divisor of a vortex records its centres.
Then the change of parameters `φ = π₂ ∘ Ψ₁ (·, x₁ ·)` maps the zeros of `F₁` in `U₁` whose
solutions the second chart sees bijectively onto the zeros of `F₂` in `U₂` whose solutions the
first chart sees (`TauCeti.bijOn_sep_mem_chartSolutions`), with no assumption on the solutions that
only one of the charts sees. When the two charts see the same solutions, `φ` maps all the zeros of
`F₁` in `U₁` bijectively onto those of `F₂` in `U₂` (`TauCeti.bijOn_of_chartSolutions_eq`), and
corresponding zeros describe the same solution
(`TauCeti.apply_apply_eq_of_chartSolutions_subset`). The counts of solutions by local degrees built
on these laws are in `TauCeti.Analysis.Normed.Operator.QuadraticCorrection.Chart.Change`.

The configurations form an arbitrary type `Z`, for instance a quotient by a gauge group, so the
statements are compatible with gauge equivalence by construction: two configurations are the same
solution when they are equal in `Z`.

## Main definitions

* `TauCeti.chartSolutions`: the solutions seen by a chart of a Lyapunov–Schmidt reduction.

## Main results

* `TauCeti.chartSolutions_eq_image`: in the uniqueness ball, the solutions seen by a chart are the
  configurations at the zeros of its reduced section.
* `TauCeti.chartSolutions_eq_of_le`: inside the uniqueness ball the radius of a chart does not
  change the solutions it sees.
* `TauCeti.bijOn_sep_mem_chartSolutions`: two charts, the second with a readout, have
  corresponding zeros over the solutions that both see.
* `TauCeti.bijOn_of_chartSolutions_eq`: two charts that see the same solutions, the second with a
  readout, have corresponding zero sets.
* `TauCeti.apply_apply_eq_of_chartSolutions_subset`: corresponding zeros of two charts describe
  the same solution.

## References

* C. H. Taubes, *Gr ⇒ SW: From pseudo-holomorphic curves to Seiberg–Witten solutions*,
  J. Differential Geom. 51 (1999), 203–334.
* C. H. Taubes, *GR = SW: counting curves and connections*, J. Differential Geom. 52 (1999),
  453–609.
-/

public section

open Metric Set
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

variable {Q : ∀ p, G p} {D N : ∀ p, X → Y p} {e : ∀ p, Y p} {Φ : P → X → V} {Ψ : P → X → Z}

/-- The solutions seen by a chart grow with the parameter set and the radius. -/
@[gcongr]
theorem chartSolutions_mono {U U' : Set P} {r r' : ℝ} (hU : U ⊆ U') (hr : r ≤ r') :
    chartSolutions Q D N e Φ Ψ U r ⊆ chartSolutions Q D N e Φ Ψ U' r' := by
  intro z hz
  obtain ⟨p, hp, y, hyQ, hyr, hye, hΦ, rfl⟩ := mem_chartSolutions.1 hz
  exact mem_chartSolutions.2 ⟨p, hU hp, y, hyQ, hyr.trans hr, hye, hΦ, rfl⟩

@[simp]
theorem chartSolutions_empty {r : ℝ} : chartSolutions Q D N e Φ Ψ ∅ r = ∅ := by
  ext z
  simp

/-- Over a union of parameter sets a chart sees the union of the solutions it sees over each. -/
theorem chartSolutions_iUnion {ι : Sort*} {U : ι → Set P} {r : ℝ} :
    chartSolutions Q D N e Φ Ψ (⋃ i, U i) r = ⋃ i, chartSolutions Q D N e Φ Ψ (U i) r := by
  ext z
  simp only [mem_chartSolutions, mem_iUnion]
  constructor
  · rintro ⟨p, ⟨i, hp⟩, hy⟩
    exact ⟨i, p, hp, hy⟩
  · rintro ⟨i, p, hp, hy⟩
    exact ⟨p, ⟨i, hp⟩, hy⟩

/-- Over the union of two parameter sets a chart sees the union of the solutions it sees over
each. -/
theorem chartSolutions_union {U U' : Set P} {r : ℝ} :
    chartSolutions Q D N e Φ Ψ (U ∪ U') r =
      chartSolutions Q D N e Φ Ψ U r ∪ chartSolutions Q D N e Φ Ψ U' r := by
  rw [union_eq_iUnion, union_eq_iUnion, chartSolutions_iUnion]
  congr 1
  ext b
  cases b <;> rfl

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

include hDQ hQ hN in
/-- **Inside the uniqueness ball the radius of a chart does not matter.** If the correction `x p`
solves the complementary equation in the ball of radius `r` at every `p ∈ U`, and
`r ≤ r' ≤ δ` with `C L r' < 1`, the chart sees the same solutions with radius `r` and with
radius `r'`. -/
theorem chartSolutions_eq_of_le {e : ∀ p, Y p} {Φ : P → X → V} {Ψ : P → X → Z} {U : Set P}
    {r r' : ℝ} (hrr' : r ≤ r') (hr'δ : r' ≤ δ) (hr' : C * L * r' < 1) {x : P → X}
    (hx : ∀ p ∈ U, x p ∈ range (Q p) ∧ ‖x p‖ ≤ r ∧ e p + D p (x p) + N p (x p) = 0) :
    chartSolutions Q D N e Φ Ψ U r = chartSolutions Q D N e Φ Ψ U r' :=
  (chartSolutions_eq_image hDQ hQ hN (hrr'.trans hr'δ) (lt_of_le_of_lt (by gcongr) hr') hx
    (F := fun p ↦ Φ p (x p)) fun _ _ ↦ rfl).trans
    (chartSolutions_eq_image hDQ hQ hN hr'δ hr'
      (fun p hp ↦ ⟨(hx p hp).1, (hx p hp).2.1.trans hrr', (hx p hp).2.2⟩) fun _ _ ↦ rfl).symm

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
  {π₂ : Z → P₂} {φ : P₁ → P₂}

/-- **Two charts have corresponding zeros over the solutions they both see.** For `i = 1, 2`, let
the corrections `xᵢ p` solve the complementary equations in the uniqueness balls of radius `rᵢ`,
`Cᵢ Lᵢ rᵢ < 1`, over `Uᵢ`, and let `Fᵢ` agree on `Uᵢ` with the reduced sections. Suppose that
`p ↦ Ψ₁ p (x₁ p)` is injective on the zeros of `F₁` in `U₁`, and that a readout `π₂` of
configurations recovers the parameters of the solutions the second chart sees,
`π₂ (Ψ₂ q (x₂ q)) = q` at the zeros of `F₂` in `U₂`. Then the change of parameters
`φ = π₂ ∘ Ψ₁ (·, x₁ ·)` maps the zeros of `F₁` in `U₁` whose solutions the second chart sees
bijectively onto the zeros of `F₂` in `U₂` whose solutions the first chart sees. The two charts may
each see solutions that the other does not. -/
theorem bijOn_sep_mem_chartSolutions {C₁ L₁ C₂ L₂ : ℝ≥0} {δ₁ δ₂ : ℝ}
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
    (hinj₁ : InjOn (fun p ↦ Ψ₁ p (x₁ p)) (F₁ ⁻¹' {0} ∩ U₁))
    (hπ₂ : LeftInvOn π₂ (fun q ↦ Ψ₂ q (x₂ q)) (F₂ ⁻¹' {0} ∩ U₂))
    (hφ : EqOn φ (fun p ↦ π₂ (Ψ₁ p (x₁ p))) (F₁ ⁻¹' {0} ∩ U₁)) :
    BijOn φ {p ∈ F₁ ⁻¹' {0} ∩ U₁ | Ψ₁ p (x₁ p) ∈ chartSolutions Q₂ D₂ N₂ e₂ Φ₂ Ψ₂ U₂ r₂}
      {q ∈ F₂ ⁻¹' {0} ∩ U₂ | Ψ₂ q (x₂ q) ∈ chartSolutions Q₁ D₁ N₁ e₁ Φ₁ Ψ₁ U₁ r₁} := by
  rw [chartSolutions_eq_image hDQ₁ hQ₁ hN₁ hrδ₁ hr₁ hx₁ hF₁,
    chartSolutions_eq_image hDQ₂ hQ₂ hN₂ hrδ₂ hr₂ hx₂ hF₂]
  -- A zero `p` of `F₁` whose solution is that of a zero `q` of `F₂` is sent to `q` by `φ`.
  have hφq {p q} (hp : p ∈ F₁ ⁻¹' {0} ∩ U₁) (hq : q ∈ F₂ ⁻¹' {0} ∩ U₂)
      (hqp : Ψ₂ q (x₂ q) = Ψ₁ p (x₁ p)) : φ p = q := by
    rw [hφ hp]
    dsimp only
    rw [← hqp]
    exact hπ₂ hq
  refine ⟨fun p ⟨hp, q, hq, hqp⟩ ↦ ?_, fun p ⟨hp, q, hq, hqp⟩ p' ⟨hp', q', hq', hqp'⟩ h ↦ ?_,
    fun q ⟨hq, p, hp, hpq⟩ ↦ ⟨p, ⟨hp, q, hq, hpq.symm⟩, hφq hp hq hpq.symm⟩⟩
  · rw [hφq hp hq hqp]
    exact ⟨hq, p, hp, hqp.symm⟩
  · rw [hφq hp hq hqp, hφq hp' hq' hqp'] at h
    subst h
    exact hinj₁ hp hp' (hqp.symm.trans hqp')

/-- **Two charts that see the same solutions have corresponding zero sets.** For `i = 1, 2`, let
the corrections `xᵢ p` solve the complementary equations in the uniqueness balls of radius `rᵢ`,
`Cᵢ Lᵢ rᵢ < 1`, over `Uᵢ`, and let `Fᵢ` agree on `Uᵢ` with the reduced sections. Suppose that the
two charts see the same solutions, that `p ↦ Ψ₁ p (x₁ p)` is injective on the zeros of `F₁` in
`U₁`, and that a readout `π₂` of configurations recovers the parameters of the solutions the second
chart sees, `π₂ (Ψ₂ q (x₂ q)) = q` at the zeros of `F₂` in `U₂`. Then the change of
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
    (hinj₁ : InjOn (fun p ↦ Ψ₁ p (x₁ p)) (F₁ ⁻¹' {0} ∩ U₁))
    (hπ₂ : LeftInvOn π₂ (fun q ↦ Ψ₂ q (x₂ q)) (F₂ ⁻¹' {0} ∩ U₂))
    (hφ : EqOn φ (fun p ↦ π₂ (Ψ₁ p (x₁ p))) (F₁ ⁻¹' {0} ∩ U₁)) :
    BijOn φ (F₁ ⁻¹' {0} ∩ U₁) (F₂ ⁻¹' {0} ∩ U₂) := by
  have h := bijOn_sep_mem_chartSolutions hDQ₁ hQ₁ hN₁ hDQ₂ hQ₂ hN₂ hrδ₁ hr₁ hx₁ hF₁ hrδ₂ hr₂ hx₂
    hF₂ hinj₁ hπ₂ hφ
  -- Since the two charts see the same solutions, every zero of either sees one of the other.
  rwa [sep_eq_self_iff_mem_true.2 fun p hp ↦ by
      rw [← hsol, chartSolutions_eq_image hDQ₁ hQ₁ hN₁ hrδ₁ hr₁ hx₁ hF₁]
      exact mem_image_of_mem _ hp,
    sep_eq_self_iff_mem_true.2 fun q hq ↦ by
      rw [hsol, chartSolutions_eq_image hDQ₂ hQ₂ hN₂ hrδ₂ hr₂ hx₂ hF₂]
      exact mem_image_of_mem _ hq] at h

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


end TauCeti
