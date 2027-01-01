/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.LatticeFieldTheory.GibbsMeasure
public import TauCeti.Probability.LatticeFieldTheory.ReflectionPositivity.Basic

import TauCeti.Combinatorics.SimpleGraph.LapMatrix.Weighted

/-!
# Reflection positivity of finite-volume Gibbs measures

Let `θ` be a reflection of a finite set `V` of sites and `s` a half of `V`: every site lies in `s`
or is reflected into `s`, and the sites of `s` reflected into `s` are fixed by `θ`. Let `J` be a
pair coupling that is invariant under `θ`, and suppose that a site strictly inside `s` is coupled
to a site outside `s` only if the two are exchanged by `θ`, with a nonnegative coupling. Then, for a
σ-finite single-site measure `ρ`, the finite-volume Gibbs measure `μ_{V,J,ρ}` is reflection positive
for `θ` and `s`.

The periodic nearest-neighbour coupling `J ≥ 0` on an even-sided torus `(ℤ/2Lℤ)^d` satisfies these
hypotheses both for the reflections in hyperplanes through vertices, where no site strictly inside
`s` has a neighbour outside `s`, and for the reflections in hyperplanes bisecting edges, where the
only such pairs are the bisected edges.

## Main declarations

* `TauCeti.LatticeFieldTheory.isReflectionPositive_gibbsMeasure`: reflection positivity of the
  finite-volume Gibbs measures with a σ-finite single-site measure.

## References

* J. Fröhlich, B. Simon, T. Spencer, *Infrared bounds, phase transitions and continuous symmetry
  breaking*, Comm. Math. Phys. 50 (1976), 79–95.
* R. Peled, Y. Spinka, *Lectures on the spin and loop O(n) models*, Propositions 2.14 and 2.15.
-/

public section

noncomputable section

open MeasureTheory Finset

namespace TauCeti.LatticeFieldTheory

variable {V : Type*} {J : Sym2 V → ℝ} {θ : V → V} {s : Set V}

/-! ### Splitting the Hamiltonian along a reflection -/

open Classical in
/-- The share of the pair `(x, y)` that is assigned to the half `s`: a pair inside `s` counts
fully, except that a pair of sites fixed by the reflection is shared equally with the other half. -/
private def innerWeight (θ : V → V) (s : Set V) (x y : V) : ℝ :=
  if x ∈ s ∧ y ∈ s then (if θ x ∈ s ∧ θ y ∈ s then 1 / 2 else 1) else 0

open Classical in
/-- The indicator of the pairs of a site strictly inside `s` and a site outside `s`. -/
private def crossWeight (θ : V → V) (s : Set V) (x y : V) : ℝ :=
  if (x ∈ s ∧ θ x ∉ s ∧ y ∉ s) ∨ (x ∉ s ∧ y ∈ s ∧ θ y ∉ s) then 1 else 0

open Classical in
/-- The spin at `x`, scaled by the square root of the coupling between `x` and its reflection, if
`x` lies strictly inside `s`, and `0` otherwise. -/
private def crossSpin (J : Sym2 V → ℝ) (θ : V → V) (s : Set V) (x : V) (φ : V → ℝ) : ℝ :=
  if x ∈ s ∧ θ x ∉ s then √(J s(x, θ x)) * φ x else 0

/-- The part of minus the Hamiltonian that is assigned to the half `s`. -/
private def innerEnergy [Fintype V] [DecidableEq V] (J : Sym2 V → ℝ) (θ : V → V) (s : Set V)
    (φ : V → ℝ) : ℝ :=
  (∑ x, ∑ y, innerWeight θ s x y * (⊤ : SimpleGraph V).weightMatrix J x y * (φ x * φ y)) / 2

/-- Every pair of sites is assigned to `s`, to its reflection, or to the interaction across. -/
private theorem innerWeight_add_innerWeight_add_crossWeight (hθ : Function.Involutive θ)
    (hs : ∀ x, x ∈ s ∨ θ x ∈ s) (x y : V) :
    innerWeight θ s x y + innerWeight θ s (θ x) (θ y) + crossWeight θ s x y = 1 := by
  have hx := hs x
  have hy := hs y
  have hx' : θ (θ x) ∈ s ↔ x ∈ s := by rw [hθ x]
  have hy' : θ (θ y) ∈ s ↔ y ∈ s := by rw [hθ y]
  simp only [innerWeight, crossWeight]
  -- Either the memberships contradict each other, or the claim is an identity between numerals.
  split_ifs <;> first | (exfalso; tauto) | norm_num

private theorem weightMatrix_top_map [DecidableEq V] (hθ : Function.Involutive θ)
    (hJ : ∀ x y, x ≠ y → J s(θ x, θ y) = J s(x, y)) (x y : V) :
    (⊤ : SimpleGraph V).weightMatrix J (θ x) (θ y) = (⊤ : SimpleGraph V).weightMatrix J x y := by
  simp only [SimpleGraph.weightMatrix_apply, SimpleGraph.top_adj, hθ.injective.ne_iff]
  exact ite_congr rfl (hJ x y) fun _ ↦ rfl

private theorem crossSpin_mul_crossSpin (hpos : ∀ x ∈ s, θ x ∉ s → 0 ≤ J s(x, θ x)) {x : V}
    (hx : x ∈ s) (hx' : θ x ∉ s) (φ : V → ℝ) :
    crossSpin J θ s x φ * crossSpin J θ s x (φ ∘ θ) = J s(x, θ x) * (φ x * φ (θ x)) := by
  have hc : x ∈ s ∧ θ x ∉ s := ⟨hx, hx'⟩
  simp only [crossSpin, ite_eq_left hc, Function.comp_apply]
  linear_combination (φ x * φ (θ x)) * Real.mul_self_sqrt (hpos x hx hx')

private theorem crossSpin_of_not {x : V} (hx : ¬(x ∈ s ∧ θ x ∉ s)) (φ : V → ℝ) :
    crossSpin J θ s x φ = 0 := by
  rw [crossSpin, ite_eq_right hx]

/-- Outside the pairs of a site and its reflection there is no coupling across. -/
private theorem crossWeight_mul_weightMatrix_of_ne [DecidableEq V] (hθ : Function.Involutive θ)
    (hs : ∀ x, x ∈ s ∨ θ x ∈ s)
    (hcross : ∀ x ∈ s, ∀ y ∈ s, θ x ∉ s → θ y ∉ s → x ≠ y → J s(x, θ y) = 0) {x y : V}
    (hy : y ≠ θ x) : crossWeight θ s x y * (⊤ : SimpleGraph V).weightMatrix J x y = 0 := by
  by_cases hc : (x ∈ s ∧ θ x ∉ s ∧ y ∉ s) ∨ (x ∉ s ∧ y ∈ s ∧ θ y ∉ s)
  · have h0 : J s(x, y) = 0 := by
      rcases hc with ⟨hx, hx', hys⟩ | ⟨hx, hys, hy'⟩
      · have hxy : x ≠ θ y := fun h ↦ hy (by rw [h, hθ y])
        have h0 := hcross x hx (θ y) ((hs y).resolve_left hys) hx' (by rwa [hθ y]) hxy
        rwa [hθ y] at h0
      · have h0 := hcross y hys (θ x) ((hs x).resolve_left hx) hy' (by rwa [hθ x]) hy
        rwa [hθ x, Sym2.eq_swap] at h0
    rw [SimpleGraph.weightMatrix_apply, h0, ite_self, mul_zero]
  · rw [crossWeight, ite_eq_right hc, zero_mul]

variable [Fintype V] [DecidableEq V]

/-- The interaction across the reflection couples a site only to its own reflection. -/
private theorem sum_crossWeight_mul (hθ : Function.Involutive θ) (hs : ∀ x, x ∈ s ∨ θ x ∈ s)
    (hcross : ∀ x ∈ s, ∀ y ∈ s, θ x ∉ s → θ y ∉ s → x ≠ y → J s(x, θ y) = 0)
    (hpos : ∀ x ∈ s, θ x ∉ s → 0 ≤ J s(x, θ x)) (φ : V → ℝ) (x : V) :
    ∑ y, crossWeight θ s x y * (⊤ : SimpleGraph V).weightMatrix J x y * (φ x * φ y) =
      crossSpin J θ s x φ * crossSpin J θ s x (φ ∘ θ) +
        crossSpin J θ s (θ x) φ * crossSpin J θ s (θ x) (φ ∘ θ) := by
  have hterm : ∀ y ∈ univ, y ≠ θ x →
      crossWeight θ s x y * (⊤ : SimpleGraph V).weightMatrix J x y * (φ x * φ y) = 0 :=
      fun y _ hy ↦ by
    rw [crossWeight_mul_weightMatrix_of_ne hθ hs hcross hy, zero_mul]
  by_cases hx : x ∈ s <;> by_cases hx' : θ x ∈ s
  · -- `x` is fixed by the reflection: there is nothing across.
    have hw (y : V) : crossWeight θ s x y = 0 := by
      rw [crossWeight]
      refine ite_eq_right ?_
      rintro (⟨-, h, -⟩ | ⟨h, -⟩)
      exacts [h hx', h hx]
    have h1 : ¬(x ∈ s ∧ θ x ∉ s) := fun h ↦ h.2 hx'
    have h2 : ¬(θ x ∈ s ∧ θ (θ x) ∉ s) := fun h ↦ h.2 (by rwa [hθ x])
    simp only [hw, crossSpin_of_not h1, crossSpin_of_not h2, zero_mul, sum_const_zero, add_zero]
  · -- `x` lies strictly inside `s`.
    have hne : ¬x = θ x := fun h ↦ hx' (by rw [← h]; exact hx)
    have hw : crossWeight θ s x (θ x) = 1 := by
      rw [crossWeight]
      exact ite_eq_left (.inl ⟨hx, hx', hx'⟩)
    have h2 : ¬(θ x ∈ s ∧ θ (θ x) ∉ s) := fun h ↦ hx' h.1
    rw [sum_eq_single_of_mem (θ x) (mem_univ _) hterm, crossSpin_mul_crossSpin hpos hx hx']
    simp only [crossSpin_of_not h2, hw, SimpleGraph.weightMatrix_apply,
      SimpleGraph.top_adj, ne_eq, hne, not_false_eq_true, ite_true]
    ring
  · -- `θ x` lies strictly inside `s`.
    have hθx : θ (θ x) ∉ s := by rwa [hθ x]
    have hne : ¬x = θ x := fun h ↦ hx (by rw [h]; exact hx')
    have hw : crossWeight θ s x (θ x) = 1 := by
      rw [crossWeight]
      exact ite_eq_left (.inr ⟨hx, hx', hθx⟩)
    have h1 : ¬(x ∈ s ∧ θ x ∉ s) := fun h ↦ hx h.1
    have hJx : J s(θ x, x) = J s(x, θ x) := congrArg J Sym2.eq_swap
    rw [sum_eq_single_of_mem (θ x) (mem_univ _) hterm, crossSpin_mul_crossSpin hpos hx' hθx]
    simp only [crossSpin_of_not h1, hw, SimpleGraph.weightMatrix_apply,
      SimpleGraph.top_adj, ne_eq, hne, not_false_eq_true, ite_true, hθ x, hJx]
    ring
  · exact absurd (hs x) (not_or.mpr ⟨hx, hx'⟩)

/-- Minus the Hamiltonian splits into an energy of the half `s`, its reflection, and an interaction
of the reflection positive form. -/
private theorem neg_hamiltonian_eq_innerEnergy_add (hθ : Function.Involutive θ)
    (hs : ∀ x, x ∈ s ∨ θ x ∈ s) (hJ : ∀ x y, x ≠ y → J s(θ x, θ y) = J s(x, y))
    (hcross : ∀ x ∈ s, ∀ y ∈ s, θ x ∉ s → θ y ∉ s → x ≠ y → J s(x, θ y) = 0)
    (hpos : ∀ x ∈ s, θ x ∉ s → 0 ≤ J s(x, θ x)) (φ : V → ℝ) :
    -hamiltonian J φ = innerEnergy J θ s φ + innerEnergy J θ s (φ ∘ θ) +
      ∑ x, crossSpin J θ s x φ * crossSpin J θ s x (φ ∘ θ) := by
  have hH : -hamiltonian J φ =
      (∑ x, ∑ y, (⊤ : SimpleGraph V).weightMatrix J x y * (φ x * φ y)) / 2 := by
    rw [hamiltonian_eq_sum_sum, neg_div, neg_neg]
    simp only [SimpleGraph.weightMatrix_apply, SimpleGraph.top_adj, ne_eq, ite_not, ite_mul,
      zero_mul]
  have hinter : ∑ x, ∑ y,
      crossWeight θ s x y * (⊤ : SimpleGraph V).weightMatrix J x y * (φ x * φ y) =
        2 * ∑ x, crossSpin J θ s x φ * crossSpin J θ s x (φ ∘ θ) := by
    simp only [sum_crossWeight_mul hθ hs hcross hpos φ]
    rw [sum_add_distrib,
      hθ.bijective.sum_comp fun x ↦ crossSpin J θ s x φ * crossSpin J θ s x (φ ∘ θ), two_mul]
  have hWθ := weightMatrix_top_map hθ hJ
  simp only [innerEnergy, Function.comp_apply]
  set W := (⊤ : SimpleGraph V).weightMatrix J
  -- The reflected energy, relabelled along the reflection.
  have hrefl : ∑ x, ∑ y, innerWeight θ s x y * W x y * (φ (θ x) * φ (θ y)) =
      ∑ x, ∑ y, innerWeight θ s (θ x) (θ y) * W x y * (φ x * φ y) := by
    rw [← hθ.bijective.sum_comp fun x ↦
      ∑ y, innerWeight θ s (θ x) (θ y) * W x y * (φ x * φ y)]
    refine sum_congr rfl fun x _ ↦ ?_
    rw [← hθ.bijective.sum_comp fun y ↦
      innerWeight θ s (θ (θ x)) (θ y) * W (θ x) y * (φ (θ x) * φ y)]
    refine sum_congr rfl fun y _ ↦ ?_
    rw [hθ x, hθ y, hWθ]
  have hsplit : ∑ x, ∑ y, W x y * (φ x * φ y) =
      ∑ x, ∑ y, innerWeight θ s x y * W x y * (φ x * φ y) +
        ∑ x, ∑ y, innerWeight θ s (θ x) (θ y) * W x y * (φ x * φ y) +
          ∑ x, ∑ y, crossWeight θ s x y * W x y * (φ x * φ y) := by
    simp only [← sum_add_distrib]
    refine sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ ?_
    linear_combination (-(W x y * (φ x * φ y))) *
      innerWeight_add_innerWeight_add_crossWeight hθ hs x y
  rw [hH, hsplit, hinter, ← hrefl]
  ring

private theorem measurable_innerEnergy (J : Sym2 V → ℝ) (θ : V → V) (s : Set V) :
    Measurable fun φ : V → ℝ ↦ innerEnergy J θ s φ := by
  simp only [innerEnergy]
  fun_prop

private theorem dependsOn_innerEnergy (J : Sym2 V → ℝ) (θ : V → V) (s : Set V) :
    DependsOn (fun φ : V → ℝ ↦ innerEnergy J θ s φ) s := by
  intro φ ψ h
  simp only [innerEnergy]
  refine congrArg (· / 2) (sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ ?_)
  by_cases hxy : x ∈ s ∧ y ∈ s
  · rw [h x hxy.1, h y hxy.2]
  · rw [innerWeight, ite_eq_right hxy, zero_mul, zero_mul, zero_mul]

/-! ### Gibbs measures -/

/-- **Reflection positivity of finite-volume Gibbs measures.** Let `θ` be an involution of the
sites and `s` a set of sites such that every site lies in `s` or is reflected into `s`, and every
site of `s` reflected into `s` is fixed. Let `J` be a pair coupling invariant under `θ` such that,
for sites `x` and `y` strictly inside `s`, the coupling between `x` and `θ y` vanishes for `x ≠ y`
and is nonnegative for `x = y`. Then, for a σ-finite single-site measure `ρ`, the Gibbs measure
`μ_{V,J,ρ}` is reflection positive.

Beyond σ-finiteness, no growth condition on `ρ` is needed: for an unstable triple the Gibbs measure
is `0` by convention. -/
theorem isReflectionPositive_gibbsMeasure {ρ : Measure ℝ} [SigmaFinite ρ]
    (hθ : Function.Involutive θ) (hs : ∀ x, x ∈ s ∨ θ x ∈ s)
    (hfix : ∀ x ∈ s, θ x ∈ s → θ x = x) (hJ : ∀ x y, x ≠ y → J s(θ x, θ y) = J s(x, y))
    (hcross : ∀ x ∈ s, ∀ y ∈ s, θ x ∉ s → θ y ∉ s → x ≠ y → J s(x, θ y) = 0)
    (hpos : ∀ x ∈ s, θ x ∉ s → 0 ≤ J s(x, θ x)) :
    IsReflectionPositive (gibbsMeasure J ρ) θ s := by
  have hH : (fun φ : V → ℝ ↦ -hamiltonian J φ) = fun φ ↦ innerEnergy J θ s φ +
      innerEnergy J θ s (φ ∘ θ) + ∑ x, crossSpin J θ s x φ * crossSpin J θ s x (φ ∘ θ) :=
    funext (neg_hamiltonian_eq_innerEnergy_add hθ hs hJ hcross hpos)
  rw [gibbsMeasure_def, hH]
  refine (isReflectionPositive_pi (ν := fun _ : V ↦ ρ) hθ hfix fun _ _ ↦ rfl).tilted
    (measurable_innerEnergy J θ s) (dependsOn_innerEnergy J θ s)
    (u := fun x φ ↦ crossSpin J θ s x φ) (fun x ↦ ?_) fun x φ ψ h ↦ ?_
  · by_cases hx : x ∈ s ∧ θ x ∉ s
    · simp only [crossSpin, ite_eq_left hx]
      exact (measurable_pi_apply x).const_mul _
    · simp only [crossSpin_of_not hx]
      exact measurable_const
  · by_cases hx : x ∈ s ∧ θ x ∉ s
    · simp only [crossSpin, ite_eq_left hx, h x hx.1]
    · simp only [crossSpin_of_not hx]

end TauCeti.LatticeFieldTheory
