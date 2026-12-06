/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.GroupAction.Defs
public import TauCeti.Analysis.Normed.Operator.QuadraticCorrection.Chart.Basic

/-!
# Charts of a Lyapunov–Schmidt reduction: refinement and symmetry laws

A chart of a Lyapunov–Schmidt reduction sees the configurations `Ψ p y` with `p ∈ U`, `y` in the
range of `Q p` of norm at most `r`, and `y` solving the complementary equation
`e p + D p y + N p y = 0` and the obstruction equation `Φ p y = 0`
(`TauCeti.chartSolutions`). In the uniqueness ball these are the configurations `Ψ p (x p)` at
the zeros of the reduced section `F p = Φ p (x p)`, where `x p` is the correction constructed at
`p` (`TauCeti.chartSolutions_eq_image`). This file records how the solutions seen by a chart
behave when the chart is refined and when its data have a symmetry, which is what is needed to
assemble the oriented count of a gluing construction from charts without omitting a solution or
counting one twice.

**Refinement.** The solutions seen by a chart grow with the parameter set and the radius
(`TauCeti.chartSolutions_mono`), and over a union of parameter sets they are the union of the
solutions seen over each (`TauCeti.chartSolutions_iUnion`, `TauCeti.chartSolutions_union`). Inside
the uniqueness ball the radius does not matter: if the corrections lie in the ball of radius `r`
and `r ≤ r' ≤ δ` with `C L r' < 1`, the chart sees the same solutions with radius `r` and with
radius `r'` (`TauCeti.chartSolutions_eq_of_le`).

**Symmetry.** A *symmetry* of the chart moves the parameters by a map `g : P → P`, the corrections
at `p` by a map `A p` that does not increase norms and carries the range of `Q p` into that of
`Q (g p)`, and the configurations by a map `h : Z → Z`, so that `Ψ (g p) (A p y) = h (Ψ p y)`, and
it carries solutions of the complementary and the obstruction equations at `p` to solutions at
`g p`. The intended examples are translations and rotations of the plane acting on the divisors
of plane vortices, and gauge transformations acting on a slice.

* The symmetry carries the solutions seen over `U` to solutions seen over any set containing
  `g '' U` (`TauCeti.image_chartSolutions_subset`). No uniqueness is needed for this.
* In the uniqueness ball it commutes with the corrections: if `x p` is the correction at every
  `p ∈ U`, then `x (g p) = A p (x p)` whenever `p` and `g p` lie in `U`
  (`TauCeti.apply_apply_eq_apply_of_add_add_eq_zero`). If moreover
  `Φ (g p) (A p y) = T p (Φ p y)`, the reduced section is equivariant,
  `F (g p) = T p (F p)` (`TauCeti.apply_apply_eq_apply_of_reducedSection`), and if `g` maps `U`
  into itself it maps the zeros of `F` in `U` to zeros of `F` in `U`
  (`TauCeti.mapsTo_preimage_zero_inter`).
* **The stabilizer law.** If `g` fixes a parameter `p ∈ U`, then `A p` fixes the correction at
  `p` (`TauCeti.apply_eq_self_of_apply_eq_of_add_add_eq_zero`).
* **The gauge law.** If the symmetry acts trivially on configurations, `h = id`, as a gauge
  transformation does on gauge equivalence classes, and the chart parametrizes its solutions
  injectively, then `g` fixes every zero `p` of the reduced section in `U` with `g p ∈ U`
  (`TauCeti.apply_eq_self_of_injOn_of_add_add_eq_zero`): a chart that sees each solution once
  has no symmetry moving its zeros.

For a group `Γ` acting on the parameters and on the configurations, with symmetries `A γ` for
every `γ`, and a `Γ`-invariant parameter set `U`, the solutions seen by the chart form a
`Γ`-invariant set (`TauCeti.smul_chartSolutions`), the correction at `p` is fixed by the maps
`A γ p` of the stabilizer of `p` (`TauCeti.apply_eq_self_of_mem_stabilizer`), and the reduced
section is equivariant (`TauCeti.apply_smul_eq_apply_of_reducedSection`).

Two charts related by a change of parameters count their solutions with local degrees related by
the orientation sign of the change
(`TauCeti.HomologicalOrientation.localDegree_restrict_eq_sign_mul_of_chartSolutions_eq`); a
symmetry with `h = id` and `g '' U = U` is a change of parameters of a chart into itself, since the
chart then sees the same solutions over `U` and over `g '' U`.

## Main results

* `TauCeti.chartSolutions_eq_of_le`: inside the uniqueness ball the radius of a chart does not
  change the solutions it sees.
* `TauCeti.image_chartSolutions_subset`: a symmetry of a chart carries its solutions to solutions.
* `TauCeti.apply_apply_eq_apply_of_add_add_eq_zero`: the corrections are equivariant.
* `TauCeti.apply_eq_self_of_apply_eq_of_add_add_eq_zero`,
  `TauCeti.apply_eq_self_of_mem_stabilizer`: the stabilizer of a parameter fixes its correction.
* `TauCeti.apply_eq_self_of_injOn_of_add_add_eq_zero`: a symmetry acting trivially on the
  configurations of an injective chart fixes the zeros of its reduced section.
* `TauCeti.smul_chartSolutions`: the solutions seen by a chart with a group of symmetries form an
  invariant set.

## References

* C. H. Taubes, *Gr ⇒ SW: From pseudo-holomorphic curves to Seiberg–Witten solutions*,
  J. Differential Geom. 51 (1999), 203–334.
* C. H. Taubes, *GR = SW: counting curves and connections*, J. Differential Geom. 52 (1999),
  453–609.
-/

public section

open Metric Set
open scoped NNReal Pointwise

namespace TauCeti

variable {P Z X V : Type*} {Y G : P → Type*} [∀ p, FunLike (G p) (Y p) X] [Zero V]

/-! ### Refinement -/

section Refinement

variable [Norm X] [∀ p, Add (Y p)] [∀ p, Zero (Y p)] {Q : ∀ p, G p} {D N : ∀ p, X → Y p}
  {e : ∀ p, Y p} {Φ : P → X → V} {Ψ : P → X → Z}

/-- The solutions seen by a chart grow with the parameter set and the radius. -/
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

end Refinement

section Normed

variable [NormedAddCommGroup X] [∀ p, SeminormedAddCommGroup (Y p)]
  [∀ p, AddMonoidHomClass (G p) (Y p) X] {Q : ∀ p, G p} {D N : ∀ p, X → Y p} {e : ∀ p, Y p}
  {Φ : P → X → V} {Ψ : P → X → Z} {U : Set P} {C L : ℝ≥0} {δ : ℝ}
  (hDQ : ∀ p y, D p (Q p y) = y) (hQ : ∀ p y, ‖Q p y‖ ≤ C * ‖y‖)
  (hN : ∀ p, ∀ x ∈ closedBall (0 : X) δ, ∀ y ∈ closedBall (0 : X) δ,
    ‖N p x - N p y‖ ≤ L / 2 * (‖x‖ + ‖y‖) * ‖x - y‖)

include hDQ hQ hN in
/-- **Inside the uniqueness ball the radius of a chart does not matter.** If the correction `x p`
solves the complementary equation in the ball of radius `r` at every `p ∈ U`, and
`r ≤ r' ≤ δ` with `C L r' < 1`, the chart sees the same solutions with radius `r` and with
radius `r'`. -/
theorem chartSolutions_eq_of_le {r r' : ℝ} (hrr' : r ≤ r') (hr'δ : r' ≤ δ)
    (hr' : C * L * r' < 1) {x : P → X}
    (hx : ∀ p ∈ U, x p ∈ range (Q p) ∧ ‖x p‖ ≤ r ∧ e p + D p (x p) + N p (x p) = 0) :
    chartSolutions Q D N e Φ Ψ U r = chartSolutions Q D N e Φ Ψ U r' := by
  refine (chartSolutions_mono subset_rfl hrr').antisymm fun z hz ↦ ?_
  obtain ⟨p, hp, y, hyQ, hyr, hye, hΦ, rfl⟩ := mem_chartSolutions.1 hz
  obtain ⟨hxQ, hxr, hxe⟩ := hx p hp
  -- In the ball of radius `r'` the solution `y` is the correction `x p`, of norm at most `r`.
  obtain rfl := eq_of_add_add_eq_zero (hDQ p) (hQ p) (hN p) hr'δ hr' hyr (hxr.trans hrr') hyQ hye
    hxQ hxe
  exact mem_chartSolutions.2 ⟨p, hp, x p, hxQ, hxr, hxe, hΦ, rfl⟩

end Normed

/-! ### Symmetries of a chart -/

section SymmetryImage

variable [Norm X] [∀ p, Add (Y p)] [∀ p, Zero (Y p)] {Q : ∀ p, G p} {D N : ∀ p, X → Y p}
  {e : ∀ p, Y p} {Φ : P → X → V} {Ψ : P → X → Z} {U U' : Set P} {r : ℝ} {g : P → P}
  {A : P → X → X} {h : Z → Z}
  (hAQ : ∀ p, MapsTo (A p) (range (Q p)) (range (Q (g p)))) (hA : ∀ p y, ‖A p y‖ ≤ ‖y‖)
  (hS : ∀ p y, e p + D p y + N p y = 0 → e (g p) + D (g p) (A p y) + N (g p) (A p y) = 0)

include hAQ hA hS in
/-- **A symmetry of a chart carries its solutions to solutions.** Let `g` move the parameters,
`A p` the corrections at `p` and `h` the configurations, with `Ψ (g p) (A p y) = h (Ψ p y)`, such
that `A p` does not increase norms, carries the range of `Q p` into that of `Q (g p)`, and carries
solutions of the complementary and the obstruction equations at `p` to solutions at `g p`. If `g`
maps `U` into `U'`, then `h` maps the solutions seen over `U` to solutions seen over `U'`. -/
theorem image_chartSolutions_subset (hΦ : ∀ p y, Φ p y = 0 → Φ (g p) (A p y) = 0)
    (hΨ : ∀ p y, Ψ (g p) (A p y) = h (Ψ p y)) (hg : MapsTo g U U') :
    h '' chartSolutions Q D N e Φ Ψ U r ⊆ chartSolutions Q D N e Φ Ψ U' r := by
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨p, hp, y, hyQ, hyr, hye, hΦy, rfl⟩ := mem_chartSolutions.1 hz
  exact mem_chartSolutions.2
    ⟨g p, hg hp, A p y, hAQ p hyQ, (hA p y).trans hyr, hS p y hye, hΦ p y hΦy, hΨ p y⟩

end SymmetryImage

section GroupImage

variable {Γ : Type*} [Group Γ] [MulAction Γ P] [MulAction Γ Z] [Norm X] [∀ p, Add (Y p)]
  [∀ p, Zero (Y p)] {Q : ∀ p, G p} {D N : ∀ p, X → Y p} {e : ∀ p, Y p} {Φ : P → X → V}
  {Ψ : P → X → Z} {U : Set P} {r : ℝ} {A : Γ → P → X → X}
  (hAQ : ∀ γ p, MapsTo (A γ p) (range (Q p)) (range (Q (γ • p))))
  (hA : ∀ γ p y, ‖A γ p y‖ ≤ ‖y‖)
  (hS : ∀ γ p y, e p + D p y + N p y = 0 →
    e (γ • p) + D (γ • p) (A γ p y) + N (γ • p) (A γ p y) = 0)
  (hU : ∀ γ : Γ, MapsTo (γ • ·) U U)

include hAQ hA hS hU in
/-- **The solutions seen by a chart with a group of symmetries form an invariant set.** Let a
group `Γ` act on the parameters and on the configurations, and let every `γ` give a symmetry of
the chart, `Ψ (γ • p) (A γ p y) = γ • Ψ p y`, with `A γ p` as in
`TauCeti.image_chartSolutions_subset`. If `U` is `Γ`-invariant, so is the set of solutions seen
over `U`. -/
theorem smul_chartSolutions (hΦ : ∀ γ p y, Φ p y = 0 → Φ (γ • p) (A γ p y) = 0)
    (hΨ : ∀ γ p y, Ψ (γ • p) (A γ p y) = γ • Ψ p y) (γ : Γ) :
    γ • chartSolutions Q D N e Φ Ψ U r = chartSolutions Q D N e Φ Ψ U r := by
  have hsub : ∀ γ : Γ, γ • chartSolutions Q D N e Φ Ψ U r ⊆ chartSolutions Q D N e Φ Ψ U r :=
    fun γ ↦ by
      rw [← image_smul]
      exact image_chartSolutions_subset (hAQ γ) (hA γ) (hS γ) (hΦ γ) (hΨ γ) (hU γ)
  refine (hsub γ).antisymm fun z hz ↦ ?_
  rw [← smul_inv_smul γ z]
  exact smul_mem_smul_set (hsub γ⁻¹ (smul_mem_smul_set hz))

end GroupImage

section Symmetry

variable [NormedAddCommGroup X] [∀ p, SeminormedAddCommGroup (Y p)]
  [∀ p, AddMonoidHomClass (G p) (Y p) X] {Q : ∀ p, G p} {D N : ∀ p, X → Y p} {e : ∀ p, Y p}
  {Φ : P → X → V} {Ψ : P → X → Z} {U U' : Set P} {r : ℝ} {g : P → P} {A : P → X → X}
  {h : Z → Z}
  (hAQ : ∀ p, MapsTo (A p) (range (Q p)) (range (Q (g p)))) (hA : ∀ p y, ‖A p y‖ ≤ ‖y‖)
  (hS : ∀ p y, e p + D p y + N p y = 0 → e (g p) + D (g p) (A p y) + N (g p) (A p y) = 0)

variable {C L : ℝ≥0} {δ : ℝ}
  (hDQ : ∀ p y, D p (Q p y) = y) (hQ : ∀ p y, ‖Q p y‖ ≤ C * ‖y‖)
  (hN : ∀ p, ∀ x ∈ closedBall (0 : X) δ, ∀ y ∈ closedBall (0 : X) δ,
    ‖N p x - N p y‖ ≤ L / 2 * (‖x‖ + ‖y‖) * ‖x - y‖)
  {x : P → X} (hrδ : r ≤ δ) (hr : C * L * r < 1)
  (hx : ∀ p ∈ U, x p ∈ range (Q p) ∧ ‖x p‖ ≤ r ∧ e p + D p (x p) + N p (x p) = 0)

include hAQ hA hS hDQ hQ hN hrδ hr hx in
/-- **The corrections are equivariant.** In the uniqueness ball, `C L r < 1`, let `x p` be the
correction at every `p ∈ U`. If a symmetry of the chart maps `p ∈ U` to `g p ∈ U`, then
`x (g p) = A p (x p)`: the image of the correction at `p` is a solution at `g p` in the uniqueness
ball, so it is the correction there. -/
theorem apply_apply_eq_apply_of_add_add_eq_zero {p : P} (hp : p ∈ U) (hgp : g p ∈ U) :
    x (g p) = A p (x p) := by
  obtain ⟨hxQ, hxr, hxe⟩ := hx p hp
  obtain ⟨hgQ, hgr, hge⟩ := hx (g p) hgp
  exact eq_of_add_add_eq_zero (hDQ (g p)) (hQ (g p)) (hN (g p)) hrδ hr hgr ((hA p _).trans hxr)
    hgQ hge (hAQ p hxQ) (hS p _ hxe)

include hAQ hA hS hDQ hQ hN hrδ hr hx in
/-- **The stabilizer law.** In the uniqueness ball, if a symmetry of the chart fixes a parameter
`p ∈ U`, then `A p` fixes the correction at `p`. -/
theorem apply_eq_self_of_apply_eq_of_add_add_eq_zero {p : P} (hp : p ∈ U) (hgp : g p = p) :
    A p (x p) = x p := by
  have h := apply_apply_eq_apply_of_add_add_eq_zero hAQ hA hS hDQ hQ hN hrδ hr hx hp (by rwa [hgp])
  rw [hgp] at h
  exact h.symm

omit [Zero V] in
include hAQ hA hS hDQ hQ hN hrδ hr hx in
/-- **The reduced section is equivariant.** In the uniqueness ball, let `F` agree on `U` with the
reduced section `p ↦ Φ p (x p)`. If `Φ (g p) (A p y) = T p (Φ p y)` and a symmetry of the chart
maps `p ∈ U` to `g p ∈ U`, then `F (g p) = T p (F p)`. -/
theorem apply_apply_eq_apply_of_reducedSection {T : P → V → V} {F : P → V}
    (hΦT : ∀ p y, Φ (g p) (A p y) = T p (Φ p y)) (hF : ∀ p ∈ U, F p = Φ p (x p)) {p : P}
    (hp : p ∈ U) (hgp : g p ∈ U) : F (g p) = T p (F p) := by
  rw [hF _ hgp, apply_apply_eq_apply_of_add_add_eq_zero hAQ hA hS hDQ hQ hN hrδ hr hx hp hgp,
    hΦT, hF p hp]

include hAQ hA hS hDQ hQ hN hrδ hr hx in
/-- **A symmetry maps zeros of the reduced section to zeros.** In the uniqueness ball, let `F`
agree on `U` with the reduced section. If a symmetry of the chart maps `U` into itself and
carries zeros of the obstruction map at `p` to zeros at `g p`, it maps the zeros of `F` in `U` to
zeros of `F` in `U`. -/
theorem mapsTo_preimage_zero_inter {F : P → V} (hΦ : ∀ p y, Φ p y = 0 → Φ (g p) (A p y) = 0)
    (hF : ∀ p ∈ U, F p = Φ p (x p)) (hg : MapsTo g U U) :
    MapsTo g (F ⁻¹' {0} ∩ U) (F ⁻¹' {0} ∩ U) := by
  rintro p ⟨hFp, hp⟩
  refine ⟨?_, hg hp⟩
  rw [mem_preimage, mem_singleton_iff, hF _ (hg hp),
    apply_apply_eq_apply_of_add_add_eq_zero hAQ hA hS hDQ hQ hN hrδ hr hx hp (hg hp)]
  exact hΦ p _ ((hF p hp).symm.trans hFp)

include hAQ hA hS hDQ hQ hN hrδ hr hx in
/-- **The gauge law.** In the uniqueness ball, let `F` agree on `U` with the reduced section, and
let a symmetry of the chart carry zeros of the obstruction map to zeros and act trivially on
configurations, `Ψ (g p) (A p y) = Ψ p y`, as a gauge transformation does on gauge equivalence
classes. If the chart parametrizes its solutions injectively, `p ↦ Ψ p (x p)` being injective on
the zeros of `F` in `U`, then `g` fixes every zero `p` of `F` in `U` with `g p ∈ U`. -/
theorem apply_eq_self_of_injOn_of_add_add_eq_zero {F : P → V}
    (hΦ : ∀ p y, Φ p y = 0 → Φ (g p) (A p y) = 0) (hΨ : ∀ p y, Ψ (g p) (A p y) = Ψ p y)
    (hF : ∀ p ∈ U, F p = Φ p (x p)) (hinj : InjOn (fun p ↦ Ψ p (x p)) (F ⁻¹' {0} ∩ U)) {p : P}
    (hp : p ∈ F ⁻¹' {0} ∩ U) (hgp : g p ∈ U) : g p = p := by
  have hx' := apply_apply_eq_apply_of_add_add_eq_zero hAQ hA hS hDQ hQ hN hrδ hr hx hp.2 hgp
  refine hinj ⟨?_, hgp⟩ hp ?_
  · rw [mem_preimage, mem_singleton_iff, hF _ hgp, hx']
    exact hΦ p _ ((hF p hp.2).symm.trans hp.1)
  · dsimp only
    rw [hx', hΨ]

end Symmetry

/-! ### A group of symmetries -/

section Group

variable {Γ : Type*} [Group Γ] [MulAction Γ P] [MulAction Γ Z] [NormedAddCommGroup X]
  [∀ p, SeminormedAddCommGroup (Y p)] [∀ p, AddMonoidHomClass (G p) (Y p) X] {Q : ∀ p, G p}
  {D N : ∀ p, X → Y p} {e : ∀ p, Y p} {Φ : P → X → V} {Ψ : P → X → Z} {U : Set P} {r : ℝ}
  {A : Γ → P → X → X}
  (hAQ : ∀ γ p, MapsTo (A γ p) (range (Q p)) (range (Q (γ • p))))
  (hA : ∀ γ p y, ‖A γ p y‖ ≤ ‖y‖)
  (hS : ∀ γ p y, e p + D p y + N p y = 0 →
    e (γ • p) + D (γ • p) (A γ p y) + N (γ • p) (A γ p y) = 0)

variable {C L : ℝ≥0} {δ : ℝ}
  (hDQ : ∀ p y, D p (Q p y) = y) (hQ : ∀ p y, ‖Q p y‖ ≤ C * ‖y‖)
  (hN : ∀ p, ∀ x ∈ closedBall (0 : X) δ, ∀ y ∈ closedBall (0 : X) δ,
    ‖N p x - N p y‖ ≤ L / 2 * (‖x‖ + ‖y‖) * ‖x - y‖)
  {x : P → X} (hrδ : r ≤ δ) (hr : C * L * r < 1)
  (hx : ∀ p ∈ U, x p ∈ range (Q p) ∧ ‖x p‖ ≤ r ∧ e p + D p (x p) + N p (x p) = 0)

include hAQ hA hS hDQ hQ hN hrδ hr hx in
/-- **The stabilizer of a parameter fixes its correction.** In the uniqueness ball, with a group
`Γ` of symmetries of the chart, every `γ` in the stabilizer of `p ∈ U` fixes the correction at
`p`: `A γ p (x p) = x p`. -/
theorem apply_eq_self_of_mem_stabilizer {p : P} (hp : p ∈ U) {γ : Γ}
    (hγ : γ ∈ MulAction.stabilizer Γ p) : A γ p (x p) = x p :=
  apply_eq_self_of_apply_eq_of_add_add_eq_zero (hAQ γ) (hA γ) (hS γ) hDQ hQ hN hrδ hr hx hp
    (MulAction.mem_stabilizer_iff.1 hγ)

omit [Zero V] in
include hAQ hA hS hDQ hQ hN hrδ hr hx in
/-- **The reduced section is equivariant for a group of symmetries.** In the uniqueness ball,
with a group `Γ` of symmetries of the chart and `Φ (γ • p) (A γ p y) = T γ p (Φ p y)`, a map `F`
agreeing on `U` with the reduced section satisfies `F (γ • p) = T γ p (F p)` whenever `p` and
`γ • p` lie in `U`. -/
theorem apply_smul_eq_apply_of_reducedSection {T : Γ → P → V → V} {F : P → V}
    (hΦT : ∀ γ p y, Φ (γ • p) (A γ p y) = T γ p (Φ p y)) (hF : ∀ p ∈ U, F p = Φ p (x p)) (γ : Γ)
    {p : P} (hp : p ∈ U) (hγp : γ • p ∈ U) : F (γ • p) = T γ p (F p) :=
  apply_apply_eq_apply_of_reducedSection (hAQ γ) (hA γ) (hS γ) hDQ hQ hN hrδ hr hx (hΦT γ) hF hp
    hγp

end Group

end TauCeti
