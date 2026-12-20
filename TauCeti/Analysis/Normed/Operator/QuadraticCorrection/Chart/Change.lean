/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Operator.QuadraticCorrection.Chart.Basic
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.FrameChange

/-!
# Charts of a Lyapunov–Schmidt reduction: the count of overlapping charts and the total count

The solutions seen by a chart of a Lyapunov–Schmidt reduction (`TauCeti.chartSolutions`) are, in
the uniqueness ball, the configurations at the zeros of its reduced section, and two charts that
see the same solutions, the first parametrizing them injectively and the second with a readout,
have corresponding zero sets (`TauCeti.chartSolutions_eq_image`,
`TauCeti.bijOn_of_chartSolutions_eq`, in
`TauCeti.Analysis.Normed.Operator.QuadraticCorrection.Chart.Basic`). This file turns these laws into
statements about the oriented counts of solutions, the local degrees of the reduced sections.

**Overlaps.** If the two reduced sections of charts that see the same solutions are related near
the zeros by `F₂ (φ p) = T p (F₁ p)` for a change of frame `T` of the obstruction space, where
`φ = π₂ ∘ Ψ₁ (·, x₁ ·)` is the change of parameters, the two charts count their solutions with
local degrees differing by the common orientation sign of `det φ' · det T`
(`TauCeti.HomologicalOrientation.localDegree_restrict_eq_sign_mul_of_chartSolutions_eq`), and with
the same local degree when the change preserves orientations
(`TauCeti.HomologicalOrientation.localDegree_restrict_eq_of_chartSolutions_eq`): different chart
images of one solution are neither omitted nor counted twice.

**The total count.** If finitely many charts that parametrize their solutions injectively see
pairwise disjoint sets of solutions whose union is a finite set `S`, and the local index of each
zero is the value of a sign function `σ` at its solution, then the local degrees of the charts
add up to `∑_{z ∈ S} σ z`
(`TauCeti.HomologicalOrientation.sum_localDegree_restrict_eq_sum_of_chartSolutions`). This is the
form in which the oriented count of the solutions of the full equation is assembled from inverse
charts.

**Overlapping charts.** Inverse charts built around different approximate solutions may see the
same solution. Without disjointness, the local degrees of finitely many charts add up to the sum
over `S` of `σ`, each solution weighted by the number of charts that see it
(`TauCeti.HomologicalOrientation.sum_localDegree_restrict_eq_sum_ncard_mul_of_chartSolutions`), so
the plain sum counts a solution seen by two charts twice. Shrinking the parameter sets to open
subsets over which every solution is seen by exactly one chart removes the overcount: the local
degrees over the shrunk parameter sets add up to `∑_{z ∈ S} σ z`
(`TauCeti.HomologicalOrientation.exists_le_sum_localDegree_restrict_eq_sum_of_chartSolutions`).

## Main results

* `TauCeti.HomologicalOrientation.localDegree_restrict_eq_sign_mul_of_chartSolutions_eq`,
  `TauCeti.HomologicalOrientation.localDegree_restrict_eq_of_chartSolutions_eq`: two charts that
  see the same solutions give the same count, up to the orientation sign of the change of chart.
* `TauCeti.HomologicalOrientation.sum_localDegree_restrict_eq_sum_of_chartSolutions`: the total
  count of finitely many charts that see disjoint sets of solutions.
* `TauCeti.HomologicalOrientation.sum_localDegree_restrict_eq_sum_ncard_mul_of_chartSolutions`:
  the total count of finitely many overlapping charts, with multiplicities.
* `TauCeti.HomologicalOrientation.exists_le_sum_localDegree_restrict_eq_sum_of_chartSolutions`:
  overlapping charts shrink to charts that count every solution once.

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
  {π₂ : Z → E} {φ : C(E, E)} {φ' : E → E →L[ℝ] E} {T : E → V →L[ℝ] V}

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
    (hinj₁ : InjOn (fun p ↦ Ψ₁ p (x₁ p)) (F₁ ⁻¹' {0} ∩ U₁))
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
      hinj₁ hπ₂ hφ) hφ' hrel hT hs hsign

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
    (hinj₁ : InjOn (fun p ↦ Ψ₁ p (x₁ p)) (F₁ ⁻¹' {0} ∩ U₁))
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
      hinj₁ hπ₂ hφ) hφ' hrel hT hpos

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
  {S : Finset Z} {σ : Z → ℤ}

include hV hE in
/-- **The total count of finitely many charts.** Let finitely many charts `i` of Lyapunov–Schmidt
reductions, with corrections `x i p` in uniqueness balls of radius `r i ≤ δ i`,
`C i L i r i < 1`, and reduced sections `F i`, see pairwise disjoint sets of solutions whose union
is the finite set `S`. Let each chart parametrize its solutions injectively,
`p ↦ Ψ i p (x i p)` on the zeros of `F i` in `U i`, and let the local index of each zero be the
value at its solution of a sign function `σ`. Then the local degrees of
the charts add up to `∑_{z ∈ S} σ z`: no solution is omitted or counted twice. -/
theorem sum_localDegree_restrict_eq_sum_of_chartSolutions {C L : ι → ℝ≥0} {δ : ι → ℝ}
    (hDQ : ∀ i p y, D i p (Q i p y) = y) (hQ : ∀ i p y, ‖Q i p y‖ ≤ C i * ‖y‖)
    (hN : ∀ i p, ∀ x ∈ closedBall (0 : X i) (δ i), ∀ y ∈ closedBall (0 : X i) (δ i),
      ‖N i p x - N i p y‖ ≤ L i / 2 * (‖x‖ + ‖y‖) * ‖x - y‖)
    (hrδ : ∀ i, r i ≤ δ i) (hr : ∀ i, C i * L i * r i < 1)
    (hx : ∀ i, ∀ p ∈ U i,
      x i p ∈ range (Q i p) ∧ ‖x i p‖ ≤ r i ∧ e i p + D i p (x i p) + N i p (x i p) = 0)
    (hF : ∀ i, ∀ p ∈ U i, F i p = Φ i p (x i p))
    (hdisj : Pairwise fun i j ↦ Disjoint (chartSolutions (Q i) (D i) (N i) (e i) (Φ i) (Ψ i) (U i)
      (r i)) (chartSolutions (Q j) (D j) (N j) (e j) (Φ j) (Ψ j) (U j) (r j)))
    (hS : ⋃ i, chartSolutions (Q i) (D i) (N i) (e i) (Φ i) (Ψ i) (U i) (r i) = S)
    (hinj : ∀ i, InjOn (fun p ↦ Ψ i p (x i p)) (F i ⁻¹' {0} ∩ U i))
    (hσ : ∀ i, ∀ p ∈ F i ⁻¹' {0} ∩ U i, o.localIndex o' (F i) p = σ (Ψ i p (x i p))) :
    ∑ i, (o.comap (U i).isOpenEmbedding').localDegree o' hE ((F i).restrict (U i)) 0 =
      ∑ z ∈ S, σ z := by
  have hsol (i : ι) := chartSolutions_eq_image (Ψ := Ψ i) (Φ := Φ i) (hDQ i) (hQ i) (hN i)
    (hrδ i) (hr i) (hx i) (hF i)
  simp only [hsol] at hdisj hS
  exact o.sum_localDegree_restrict_eq_sum o' hE hV hinj hdisj hS hσ

include hV hE in
/-- **The total count of finitely many overlapping charts.** Let finitely many charts `i` of
Lyapunov–Schmidt reductions, with corrections `x i p` in uniqueness balls of radius `r i ≤ δ i`,
`C i L i r i < 1`, and reduced sections `F i`, see solutions in the finite set `S`, several charts
possibly the same solution. Let each chart parametrize its solutions injectively and let the local
index of each zero be the value at its solution of a sign function `σ`. Then the local degrees of
the charts add up to the sum over `S` of `σ`, each solution weighted by the number of charts that
see it: a solution seen by several charts is counted as often. -/
theorem sum_localDegree_restrict_eq_sum_ncard_mul_of_chartSolutions {C L : ι → ℝ≥0} {δ : ι → ℝ}
    (hDQ : ∀ i p y, D i p (Q i p y) = y) (hQ : ∀ i p y, ‖Q i p y‖ ≤ C i * ‖y‖)
    (hN : ∀ i p, ∀ x ∈ closedBall (0 : X i) (δ i), ∀ y ∈ closedBall (0 : X i) (δ i),
      ‖N i p x - N i p y‖ ≤ L i / 2 * (‖x‖ + ‖y‖) * ‖x - y‖)
    (hrδ : ∀ i, r i ≤ δ i) (hr : ∀ i, C i * L i * r i < 1)
    (hx : ∀ i, ∀ p ∈ U i,
      x i p ∈ range (Q i p) ∧ ‖x i p‖ ≤ r i ∧ e i p + D i p (x i p) + N i p (x i p) = 0)
    (hF : ∀ i, ∀ p ∈ U i, F i p = Φ i p (x i p))
    (hS : ⋃ i, chartSolutions (Q i) (D i) (N i) (e i) (Φ i) (Ψ i) (U i) (r i) ⊆ S)
    (hinj : ∀ i, InjOn (fun p ↦ Ψ i p (x i p)) (F i ⁻¹' {0} ∩ U i))
    (hσ : ∀ i, ∀ p ∈ F i ⁻¹' {0} ∩ U i, o.localIndex o' (F i) p = σ (Ψ i p (x i p))) :
    ∑ i, (o.comap (U i).isOpenEmbedding').localDegree o' hE ((F i).restrict (U i)) 0 =
      ∑ z ∈ S,
        ({i | z ∈ chartSolutions (Q i) (D i) (N i) (e i) (Φ i) (Ψ i) (U i) (r i)}.ncard : ℤ) *
          σ z := by
  have hsol (i : ι) := chartSolutions_eq_image (Ψ := Ψ i) (Φ := Φ i) (hDQ i) (hQ i) (hN i)
    (hrδ i) (hr i) (hx i) (hF i)
  simp only [hsol] at hS ⊢
  exact o.sum_localDegree_restrict_eq_sum_ncard_mul o' hE hV hinj hS hσ

include hV hE in
/-- **Choosing one chart for each solution.** In the situation of
`TauCeti.HomologicalOrientation.sum_localDegree_restrict_eq_sum_ncard_mul_of_chartSolutions`,
where several charts may see the same solution, the parameter sets can be shrunk to open sets
`W i ⊆ U i` over which the charts see pairwise disjoint sets of solutions, still together all of
`S`, and the local degrees on them add up to `∑_{z ∈ S} σ z`: each solution is counted once, by
one chart chosen for it. -/
theorem exists_le_sum_localDegree_restrict_eq_sum_of_chartSolutions {C L : ι → ℝ≥0}
    {δ : ι → ℝ} (hDQ : ∀ i p y, D i p (Q i p y) = y) (hQ : ∀ i p y, ‖Q i p y‖ ≤ C i * ‖y‖)
    (hN : ∀ i p, ∀ x ∈ closedBall (0 : X i) (δ i), ∀ y ∈ closedBall (0 : X i) (δ i),
      ‖N i p x - N i p y‖ ≤ L i / 2 * (‖x‖ + ‖y‖) * ‖x - y‖)
    (hrδ : ∀ i, r i ≤ δ i) (hr : ∀ i, C i * L i * r i < 1)
    (hx : ∀ i, ∀ p ∈ U i,
      x i p ∈ range (Q i p) ∧ ‖x i p‖ ≤ r i ∧ e i p + D i p (x i p) + N i p (x i p) = 0)
    (hF : ∀ i, ∀ p ∈ U i, F i p = Φ i p (x i p))
    (hS : ⋃ i, chartSolutions (Q i) (D i) (N i) (e i) (Φ i) (Ψ i) (U i) (r i) = S)
    (hinj : ∀ i, InjOn (fun p ↦ Ψ i p (x i p)) (F i ⁻¹' {0} ∩ U i))
    (hσ : ∀ i, ∀ p ∈ F i ⁻¹' {0} ∩ U i, o.localIndex o' (F i) p = σ (Ψ i p (x i p))) :
    ∃ W : ι → Opens E, (∀ i, W i ≤ U i) ∧
      (Pairwise fun i j ↦
        Disjoint (chartSolutions (Q i) (D i) (N i) (e i) (Φ i) (Ψ i) (W i) (r i))
          (chartSolutions (Q j) (D j) (N j) (e j) (Φ j) (Ψ j) (W j) (r j))) ∧
      ⋃ i, chartSolutions (Q i) (D i) (N i) (e i) (Φ i) (Ψ i) (W i) (r i) = S ∧
      ∑ i, (o.comap (W i).isOpenEmbedding').localDegree o' hE ((F i).restrict (W i)) 0 =
        ∑ z ∈ S, σ z := by
  have hsol (i : ι) := chartSolutions_eq_image (Ψ := Ψ i) (Φ := Φ i) (hDQ i) (hQ i) (hN i)
    (hrδ i) (hr i) (hx i) (hF i)
  simp only [hsol] at hS
  obtain ⟨W, hWU, hdisj, hcover, hsum⟩ :=
    o.exists_le_sum_localDegree_restrict_eq_sum o' hE hV hinj hS hσ
  -- Over the smaller parameter sets the charts still see the configurations at their zeros.
  have hsolW (i : ι) := chartSolutions_eq_image (Ψ := Ψ i) (Φ := Φ i) (U := W i) (hDQ i) (hQ i)
    (hN i) (hrδ i) (hr i) (fun p hp ↦ hx i p (hWU i hp)) fun p hp ↦ hF i p (hWU i hp)
  refine ⟨W, hWU, ?_, ?_, hsum⟩ <;> simp only [hsolW]
  exacts [hdisj, hcover]

end Total

end HomologicalOrientation

end TauCeti
