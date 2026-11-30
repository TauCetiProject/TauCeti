/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Ring.Basic
public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.MostFrobenii
public import TauCeti.Topology.Instances.Matrix
import Mathlib.Analysis.Normed.Ring.Lemmas
import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.MostFrobenii.Density

/-!
# Characteristic polynomial and trace limits along most Frobenii

Let `F` be a field and `G_F = Field.absoluteGaloisGroup F`. If `j : H → G_F` is an open map,
`c : H → α` is continuous into a pseudometric space, and `a : HeightOneSpectrum (𝓞 F) → α`
approximates `c` along `TauCeti.GaloisRep.mostFrobenii F`, then `y ↦ a y.place` tends to `c x`
along `mostFrobeniiAt F (j x)` (`tendsto_mostFrobeniiAt_of_approx`). Over a number field `F`,
`mostFrobeniiAt F (j x)` is proper (`instNeBotMostFrobeniiAt`), so in a metric space two
continuous maps approximating the same `a` agree at matching points (`eq_of_mostFrobenii_approx`).

Applying this to characteristic polynomial coefficients of continuous matrix maps
`ρ : H → Matrix n n K` over a seminormed or normed commutative ring `K` yields convergence of
attached Frobenius polynomial coefficients (`tendsto_charpoly_coeff_mostFrobeniiAt`) and equality
of characteristic polynomials and traces (`charpoly_eq_of_mostFrobenii`,
`trace_eq_of_mostFrobenii`).

## Main results

* `TauCeti.GaloisRep.tendsto_mostFrobeniiAt_of_approx`,
  `TauCeti.GaloisRep.eq_of_mostFrobenii_approx`
* `TauCeti.GaloisRep.tendsto_charpoly_coeff_mostFrobeniiAt`
* `TauCeti.GaloisRep.charpoly_eq_of_mostFrobenii`, `TauCeti.GaloisRep.trace_eq_of_mostFrobenii`

## Provenance

Adapted and generalized from `New.GaloisRep.Attached.tendsto_charpoly_coeff` and
`New.GaloisRep.Attached.trace_eq` in `grh/src/Lib/GaloisRep/Main/AttachedRepresentations.lean` of
`grh-lean` (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

open Filter Topology Metric NumberField IsDedekindDomain
open scoped Polynomial

namespace TauCeti.GaloisRep

variable {F : Type*} [Field F]

/-- If `j : H → G_F` is open, `c : H → α` is continuous into a pseudometric space, and
`a : HeightOneSpectrum (𝓞 F) → α` approximates `c` arbitrarily closely along `mostFrobenii F`,
then `y ↦ a y.place` tends to `c x` along `mostFrobeniiAt F (j x)`. -/
theorem tendsto_mostFrobeniiAt_of_approx {H α : Type*} [TopologicalSpace H] [PseudoMetricSpace α]
    {j : H → Field.absoluteGaloisGroup F} (hj : IsOpenMap j) {c : H → α} (hc : Continuous c)
    {a : HeightOneSpectrum (𝓞 F) → α}
    (h_approx : ∀ ε > 0, ∀ᶠ y : FrobeniusDatum F in mostFrobenii F,
      ∀ z : H, j z = y.frob → dist (c z) (a y.place) ≤ ε) (x : H) :
    Tendsto (fun y : FrobeniusDatum F ↦ a y.place) (mostFrobeniiAt F (j x)) (𝓝 (c x)) := by
  rw [mostFrobeniiAt_def]
  refine Metric.nhds_basis_closedBall.tendsto_right_iff.mpr fun ε hε ↦ ?_
  have hε2 : 0 < ε / 2 := half_pos hε
  have h_nhds : j '' {z : H | c z ∈ closedBall (c x) (ε / 2)} ∈ 𝓝 (j x) :=
    hj.image_mem_nhds (hc.continuousAt (closedBall_mem_nhds _ hε2))
  filter_upwards [mem_inf_of_left (h_approx (ε / 2) hε2),
    mem_inf_of_right (map_comap_le h_nhds)] with y h_close ⟨z, hz, hzy⟩
  rw [mem_closedBall, dist_comm]
  calc dist (c x) (a y.place) ≤ dist (c x) (c z) + dist (c z) (a y.place) := dist_triangle _ _ _
    _ ≤ ε / 2 + ε / 2 := by
      gcongr
      · rw [dist_comm]; exact mem_closedBall.mp hz
      · exact h_close z hzy
    _ = ε := add_halves ε

/-- Over a number field `F`, two continuous maps into a metric space that approximate the same
place-indexed family along `mostFrobenii F` through open maps to `G_F` agree wherever their images
in `G_F` coincide. -/
theorem eq_of_mostFrobenii_approx [NumberField F] {H H' α : Type*} [TopologicalSpace H]
    [TopologicalSpace H'] [MetricSpace α]
    {j : H → Field.absoluteGaloisGroup F} (hj : IsOpenMap j)
    {j' : H' → Field.absoluteGaloisGroup F} (hj' : IsOpenMap j')
    {c : H → α} (hc : Continuous c) {c' : H' → α} (hc' : Continuous c')
    {a : HeightOneSpectrum (𝓞 F) → α}
    (h : ∀ ε > 0, ∀ᶠ y : FrobeniusDatum F in mostFrobenii F,
      ∀ z : H, j z = y.frob → dist (c z) (a y.place) ≤ ε)
    (h' : ∀ ε > 0, ∀ᶠ y : FrobeniusDatum F in mostFrobenii F,
      ∀ z : H', j' z = y.frob → dist (c' z) (a y.place) ≤ ε)
    {x : H} {x' : H'} (hxx' : j x = j' x') : c x = c' x' :=
  tendsto_nhds_unique (tendsto_mostFrobeniiAt_of_approx hj hc h x)
    (hxx' ▸ tendsto_mostFrobeniiAt_of_approx hj' hc' h' x')

/-- If a continuous matrix-valued map `ρ : H → Matrix n n K` over a seminormed commutative ring
approximates a polynomial system `P` coefficientwise along `mostFrobenii F` through an open map
`j : H → G_F`, then `(P y.place).coeff i` tends to `(ρ x).charpoly.coeff i` along
`mostFrobeniiAt F (j x)`. -/
theorem tendsto_charpoly_coeff_mostFrobeniiAt {H K n : Type*} [TopologicalSpace H]
    [SeminormedCommRing K] [Fintype n] [DecidableEq n]
    {j : H → Field.absoluteGaloisGroup F} (hj : IsOpenMap j)
    {ρ : H → Matrix n n K} (hρ : Continuous ρ)
    {P : HeightOneSpectrum (𝓞 F) → K[X]}
    (h_approx : ∀ η > 0, ∀ᶠ y : FrobeniusDatum F in mostFrobenii F,
      ∀ z : H, j z = y.frob → ∀ i : ℕ, ‖((ρ z).charpoly - P y.place).coeff i‖ ≤ η)
    (x : H) (i : ℕ) :
    Tendsto (fun y : FrobeniusDatum F ↦ (P y.place).coeff i) (mostFrobeniiAt F (j x))
      (𝓝 ((ρ x).charpoly.coeff i)) := by
  refine tendsto_mostFrobeniiAt_of_approx hj ((Matrix.continuous_charpoly_coeff i).comp hρ)
    (a := fun w ↦ (P w).coeff i) (fun ε hε ↦ ?_) x
  filter_upwards [h_approx ε hε] with y hy z hzy
  rw [dist_eq_norm, Function.comp_apply, ← Polynomial.coeff_sub]
  exact hy z hzy i

/-- Over a number field `F`, two continuous matrix-valued maps over a normed commutative ring that
approximate the same polynomial system `P` along `mostFrobenii F` through open maps to `G_F` have
equal characteristic polynomials at matching elements. -/
theorem charpoly_eq_of_mostFrobenii [NumberField F] {H H' K n n' : Type*} [TopologicalSpace H]
    [TopologicalSpace H'] [NormedCommRing K]
    [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
    {j : H → Field.absoluteGaloisGroup F} (hj : IsOpenMap j)
    {j' : H' → Field.absoluteGaloisGroup F} (hj' : IsOpenMap j')
    {ρ : H → Matrix n n K} (hρ : Continuous ρ)
    {σ : H' → Matrix n' n' K} (hσ : Continuous σ)
    {P : HeightOneSpectrum (𝓞 F) → K[X]}
    (hρ_approx : ∀ η > 0, ∀ᶠ y : FrobeniusDatum F in mostFrobenii F,
      ∀ z : H, j z = y.frob → ∀ i : ℕ, ‖((ρ z).charpoly - P y.place).coeff i‖ ≤ η)
    (hσ_approx : ∀ η > 0, ∀ᶠ y : FrobeniusDatum F in mostFrobenii F,
      ∀ z : H', j' z = y.frob → ∀ i : ℕ, ‖((σ z).charpoly - P y.place).coeff i‖ ≤ η)
    {x : H} {x' : H'} (hxx' : j x = j' x') :
    (ρ x).charpoly = (σ x').charpoly :=
  AddMonoidAlgebra.ext <| Finsupp.ext fun i ↦
    tendsto_nhds_unique (tendsto_charpoly_coeff_mostFrobeniiAt hj hρ hρ_approx x i)
      (hxx' ▸ tendsto_charpoly_coeff_mostFrobeniiAt hj' hσ hσ_approx x' i)

/-- Over a number field `F`, two continuous matrix-valued maps over a normed commutative ring that
approximate the same polynomial system `P` along `mostFrobenii F` through open maps to `G_F` have
equal traces at matching elements. -/
theorem trace_eq_of_mostFrobenii [NumberField F] {H H' K n n' : Type*} [TopologicalSpace H]
    [TopologicalSpace H'] [NormedCommRing K]
    [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
    {j : H → Field.absoluteGaloisGroup F} (hj : IsOpenMap j)
    {j' : H' → Field.absoluteGaloisGroup F} (hj' : IsOpenMap j')
    {ρ : H → Matrix n n K} (hρ : Continuous ρ)
    {σ : H' → Matrix n' n' K} (hσ : Continuous σ)
    {P : HeightOneSpectrum (𝓞 F) → K[X]}
    (hρ_approx : ∀ η > 0, ∀ᶠ y : FrobeniusDatum F in mostFrobenii F,
      ∀ z : H, j z = y.frob → ∀ i : ℕ, ‖((ρ z).charpoly - P y.place).coeff i‖ ≤ η)
    (hσ_approx : ∀ η > 0, ∀ᶠ y : FrobeniusDatum F in mostFrobenii F,
      ∀ z : H', j' z = y.frob → ∀ i : ℕ, ‖((σ z).charpoly - P y.place).coeff i‖ ≤ η)
    {x : H} {x' : H'} (hxx' : j x = j' x') :
    (ρ x).trace = (σ x').trace := by
  by_cases hK : Subsingleton K
  · exact Subsingleton.elim _ _
  have _ : Nontrivial K := not_subsingleton_iff_nontrivial.mp hK
  have hcp := charpoly_eq_of_mostFrobenii hj hj' hρ hσ hρ_approx hσ_approx hxx'
  have hcard : Fintype.card n = Fintype.card n' := by
    rw [← Matrix.charpoly_natDegree_eq_dim (ρ x), hcp, Matrix.charpoly_natDegree_eq_dim (σ x')]
  by_cases hn : Nonempty n
  · have _ : Nonempty n' := Fintype.card_pos_iff.mp (hcard ▸ Fintype.card_pos)
    rw [Matrix.trace_eq_neg_charpoly_coeff, Matrix.trace_eq_neg_charpoly_coeff, hcp, hcard]
  · have _ : IsEmpty n := not_nonempty_iff.mp hn
    have _ : IsEmpty n' := Fintype.card_eq_zero_iff.mp (hcard ▸ Fintype.card_eq_zero)
    simp [Matrix.trace]

end TauCeti.GaloisRep
