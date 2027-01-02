/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.PerfectMatching.Weighted
public import TauCeti.Probability.LatticeFieldTheory.Ising.RandomCurrent.Representation

import TauCeti.Algebra.BigOperators.Finset.Fiber.Basic
import TauCeti.Probability.LatticeFieldTheory.Griffiths
import TauCeti.Probability.LatticeFieldTheory.Ising.RandomCurrent.Connectivity
import TauCeti.Probability.LatticeFieldTheory.Ising.RandomCurrent.Switching

/-!
# The Gaussian and Lebowitz inequalities for Ising spins

Let `J` be a ferromagnetic coupling on a finite set `V` of sites. The *Gaussian inequality* bounds
the correlation of Ising spins at sites `x_i`, which may repeat, by the value that Wick's formula
would give if the spins were jointly Gaussian with the same two-point function,
`⟨∏_i σ_{x_i}⟩ ≤ ∑_π ∏_{{i,j} ∈ π} ⟨σ_{x_i} σ_{x_j}⟩`,
where `π` runs over the perfect matchings of the indices. For four sites it is the *Lebowitz
inequality*, which says that the Ursell function `U₄` is not positive. For an odd number of sites
both sides are `0`.

**Proof.** The main step contracts one spin: for `x ∈ A`,
`⟨σ_A⟩ ≤ ∑_{y ∈ A, y ≠ x} ⟨σ_x σ_y⟩ ⟨σ_{A \ {x, y}}⟩`. Let `Z_A` be the sum of the weights of the
currents with sources `A`. If `Z_A = 0`, then `⟨σ_A⟩ = 0`, and the terms on the right are
nonnegative by Griffiths' first inequality. If `Z_A > 0`, there is a random current with sources
`A`, and by the switching lemma the term of `y` is `⟨σ_A⟩` times the probability that `x` is joined
to `y` in the sum of this current and an independent random current without sources. In a current
with sources `A` the site `x` is joined to another source, so these probabilities add up to at
least `1`. As `σ_v² = 1`, the same inequality holds for families with repeated sites. The Gaussian
inequality follows by contracting one index after another.

## Main declarations

* `integral_prod_gibbsMeasure_rademacherMeasure_le_sum_erase` and
  `integral_prod_comp_gibbsMeasure_rademacherMeasure_le_sum_erase`: contraction of one spin, for a
  set and for a family of sites.
* `integral_prod_comp_gibbsMeasure_rademacherMeasure_le_sum_perfectMatching`: the Gaussian
  inequality.
* `integral_mul_mul_mul_gibbsMeasure_rademacherMeasure_le`: the Lebowitz inequality.

## References

* M. Aizenman, H. Duminil-Copin, *Marginal triviality of the scaling limits of critical 4D Ising
  and φ⁴₄ models*, Ann. of Math. 194 (2021), (3.11).
-/

public section

noncomputable section

open MeasureTheory Finset TauCeti.Probability
open scoped ENNReal symmDiff

namespace TauCeti.LatticeFieldTheory

variable {V ι : Type*} [Fintype V] [DecidableEq V] {J : Sym2 V → ℝ}

/-- **Contraction of a spin.** For a ferromagnetic coupling and a site `x` of a set `A`,
`⟨σ_A⟩ ≤ ∑_{y ∈ A, y ≠ x} ⟨σ_x σ_y⟩ ⟨σ_{A \ {x, y}}⟩`. -/
theorem integral_prod_gibbsMeasure_rademacherMeasure_le_sum_erase
    (hJ : ∀ e : Edge V, 0 ≤ J e) {A : Finset V} {x : V} (hx : x ∈ A) :
    ∫ σ, ∏ v ∈ A, σ v ∂gibbsMeasure J rademacherMeasure ≤
      ∑ y ∈ A.erase x, (∫ σ, σ x * σ y ∂gibbsMeasure J rademacherMeasure) *
        ∫ σ, ∏ v ∈ (A.erase x).erase y, σ v ∂gibbsMeasure J rademacherMeasure := by
  have h₀ := integral_prod_gibbsMeasure_rademacherMeasure_nonneg hJ A
  rcases (sourcePartitionFunction_nonneg hJ A).eq_or_lt with hA | hA
  · rw [integral_prod_gibbsMeasure_rademacherMeasure, ← hA, zero_div]
    refine sum_nonneg fun y _ ↦ mul_nonneg ?_
      (integral_prod_gibbsMeasure_rademacherMeasure_nonneg hJ _)
    rw [integral_mul_gibbsMeasure_rademacherMeasure,
      ← integral_prod_gibbsMeasure_rademacherMeasure]
    exact integral_prod_gibbsMeasure_rademacherMeasure_nonneg hJ _
  have := isProbabilityMeasure_currentLaw hJ hA
  have := isProbabilityMeasure_currentLaw hJ (sourcePartitionFunction_empty_pos J)
  have hone := ENNReal.toReal_mono (ENNReal.sum_ne_top.2 fun _ _ ↦ measure_ne_top _ _)
    (measure_univ_le_sum_measure_subcurrentEvent (μ := (currentLaw J A).prod (currentLaw J ∅))
      (n := fun p ↦ p.1 + p.2)
      (Measure.quasiMeasurePreserving_fst.ae (ae_sources_eq_currentLaw J A))
      (ae_of_all _ fun _ ↦ le_self_add) hx)
  rw [measure_univ, ENNReal.toReal_one, ENNReal.toReal_sum fun _ _ ↦ measure_ne_top _ _] at hone
  simp only [← measureReal_def] at hone
  refine (le_mul_of_one_le_right h₀ hone).trans_eq ?_
  rw [mul_sum]
  refine sum_congr rfl fun y hy ↦ ?_
  have hAy : (A.erase x).erase y ∆ ({x} ∆ {y}) = A := by
    ext z
    simp only [mem_symmDiff, mem_erase, mem_singleton] at hy ⊢
    grind
  have h := integral_prod_mul_integral_prod_eq_mul_currentLaw hJ ((A.erase x).erase y) ({x} ∆ {y})
  rw [hAy] at h
  rw [← h, mul_comm, integral_mul_gibbsMeasure_rademacherMeasure,
    ← integral_prod_gibbsMeasure_rademacherMeasure]

/-- The terms of the contraction along a family of sites are nonnegative. -/
private theorem integral_mul_mul_integral_prod_comp_nonneg (hJ : ∀ e : Edge V, 0 ≤ J e)
    (u v : V) (s : Finset ι) (x : ι → V) :
    0 ≤ (∫ σ, σ u * σ v ∂gibbsMeasure J rademacherMeasure) *
      ∫ σ, ∏ i ∈ s, σ (x i) ∂gibbsMeasure J rademacherMeasure :=
  have hJ' (x y : V) (h : x ≠ y) : 0 ≤ J s(x, y) := hJ ⟨s(x, y), by simpa using h⟩
  mul_nonneg
    (by simpa using
      integral_prod_comp_gibbsMeasure_nonneg isAdmissible_rademacherMeasure hJ' univ ![u, v])
    (integral_prod_comp_gibbsMeasure_nonneg isAdmissible_rademacherMeasure hJ' s x)

/-- Contraction of a spin along a family of sites, if the site `x a` is not repeated. The sites
other than `x a` may be repeated. -/
private theorem integral_prod_comp_le_sum_erase_of_ne [DecidableEq ι]
    (hJ : ∀ e : Edge V, 0 ≤ J e) (x : ι → V) {s : Finset ι} {a : ι} (ha : a ∈ s)
    (hne : ∀ b ∈ s.erase a, x b ≠ x a) :
    ∫ σ, ∏ i ∈ s, σ (x i) ∂gibbsMeasure J rademacherMeasure ≤
      ∑ b ∈ s.erase a, (∫ σ, σ (x a) * σ (x b) ∂gibbsMeasure J rademacherMeasure) *
        ∫ σ, ∏ i ∈ (s.erase a).erase b, σ (x i) ∂gibbsMeasure J rademacherMeasure := by
  have hsq := ae_gibbsMeasure_rademacherMeasure_sq_eq_one J
  -- the sites of odd multiplicity
  set B : Finset V := {v ∈ (s.erase a).image x | Odd (#{i ∈ s.erase a | x i = v})}
  have hBs : B ⊆ (s.erase a).image x := filter_subset _ _
  have hB (σ : V → ℝ) (hσ : ∀ v, σ v ^ 2 = 1) : ∏ i ∈ s.erase a, σ (x i) = ∏ v ∈ B, σ v :=
    prod_comp_eq_prod_filter_odd fun i _ ↦ hσ (x i)
  have haB : x a ∉ B := fun h ↦ by
    obtain ⟨b, hb, hba⟩ := mem_image.1 (hBs h)
    exact hne b hb hba
  have hprod : ∫ σ, ∏ i ∈ s, σ (x i) ∂gibbsMeasure J rademacherMeasure =
      ∫ σ, ∏ v ∈ insert (x a) B, σ v ∂gibbsMeasure J rademacherMeasure := by
    refine integral_congr_ae (hsq.mono fun σ hσ ↦ ?_)
    dsimp only
    rw [← mul_prod_erase s _ ha, hB σ hσ, prod_insert haB]
  -- an index `f y` for each site `y` of `B`
  have : Nonempty ι := ⟨a⟩
  choose! f hf hfx using fun y (hy : y ∈ B) ↦ mem_image.1 (hBs hy)
  have hinj : Set.InjOn f B := fun y hy z hz h ↦ by rw [← hfx y hy, ← hfx z hz, h]
  rw [hprod]
  refine (integral_prod_gibbsMeasure_rademacherMeasure_le_sum_erase hJ
    (mem_insert_self _ _)).trans ?_
  rw [erase_insert haB]
  refine sum_le_sum_of_injOn f hinj (image_subset_iff.2 hf) (fun y hy ↦ le_of_eq ?_)
    fun b _ _ ↦ integral_mul_mul_integral_prod_comp_nonneg hJ _ _ _ x
  rw [hfx y hy]
  congr 1
  refine integral_congr_ae (hsq.mono fun σ hσ ↦ ?_)
  dsimp only
  refine mul_left_cancel₀ (fun h ↦ by simpa [h] using hσ y : σ y ≠ 0) ?_
  rw [mul_prod_erase B σ hy, ← hB σ hσ, ← mul_prod_erase _ _ (hf y hy), hfx y hy]

/-- **Contraction of a spin along a family of sites**, which may repeat. For a ferromagnetic
coupling, sites `x_i` and an index `a ∈ s`,
`⟨∏_{i ∈ s} σ_{x_i}⟩ ≤ ∑_{b ∈ s, b ≠ a} ⟨σ_{x_a} σ_{x_b}⟩ ⟨∏_{i ∈ s \ {a, b}} σ_{x_i}⟩`. -/
theorem integral_prod_comp_gibbsMeasure_rademacherMeasure_le_sum_erase [DecidableEq ι]
    (hJ : ∀ e : Edge V, 0 ≤ J e) (x : ι → V) {s : Finset ι} {a : ι} (ha : a ∈ s) :
    ∫ σ, ∏ i ∈ s, σ (x i) ∂gibbsMeasure J rademacherMeasure ≤
      ∑ b ∈ s.erase a, (∫ σ, σ (x a) * σ (x b) ∂gibbsMeasure J rademacherMeasure) *
        ∫ σ, ∏ i ∈ (s.erase a).erase b, σ (x i) ∂gibbsMeasure J rademacherMeasure := by
  by_cases! hne : ∀ b ∈ s.erase a, x b ≠ x a
  · exact integral_prod_comp_le_sum_erase_of_ne hJ x ha hne
  -- the term of a second index with the same site is the left side
  obtain ⟨b, hb, hba⟩ := hne
  have hsq := ae_gibbsMeasure_rademacherMeasure_sq_eq_one J
  have h₁ : ∫ σ, σ (x a) * σ (x b) ∂gibbsMeasure J rademacherMeasure = 1 := by
    rw [hba, integral_congr_ae (hsq.mono fun σ hσ ↦ (sq (σ (x a))).symm.trans (hσ (x a)))]
    simp
  refine le_trans (le_of_eq ?_) (single_le_sum
    (fun b _ ↦ integral_mul_mul_integral_prod_comp_nonneg hJ (x a) (x b) _ x) hb)
  rw [h₁, one_mul]
  refine integral_congr_ae (hsq.mono fun σ hσ ↦ ?_)
  dsimp only
  rw [← mul_prod_erase s _ ha, ← mul_prod_erase _ _ hb]
  simp [hba, ← mul_assoc, ← sq, hσ]

/-- **The Gaussian inequality for Ising spins.** For a ferromagnetic coupling and a finite family of
sites `x_i`, which may repeat, `⟨∏_i σ_{x_i}⟩` is at most the sum over the perfect matchings of the
indices of the products of the two-point functions `⟨σ_{x_i} σ_{x_j}⟩` along the matching. -/
theorem integral_prod_comp_gibbsMeasure_rademacherMeasure_le_sum_perfectMatching
    [Fintype ι] [DecidableEq ι] (hJ : ∀ e : Edge V, 0 ≤ J e) (x : ι → V) :
    ∫ σ, ∏ i, σ (x i) ∂gibbsMeasure J rademacherMeasure ≤
      ∑ D : PerfectMatching ι, ∏ e ∈ D.edgeFinset,
        Sym2.lift ⟨fun i j ↦ ∫ σ, σ (x i) * σ (x j) ∂gibbsMeasure J rademacherMeasure,
          fun i j ↦ by simp only [mul_comm]⟩ e := by
  refine PerfectMatching.le_sum_prod_edgeFinset (fun e ↦ ?_)
    (fun s ↦ ∫ σ, ∏ i ∈ s, σ (x i) ∂gibbsMeasure J rademacherMeasure) (by simp)
    fun s ⟨a, ha⟩ ↦
      ⟨a, ha, integral_prod_comp_gibbsMeasure_rademacherMeasure_le_sum_erase hJ x ha⟩
  induction e with
  | _ i j =>
    intro _
    simpa using integral_mul_mul_integral_prod_comp_nonneg hJ (x i) (x j) ∅ x

/-- **The Lebowitz inequality for Ising spins.** For a ferromagnetic coupling and any four sites,
`⟨σ_x σ_y σ_z σ_t⟩ ≤ ⟨σ_x σ_y⟩ ⟨σ_z σ_t⟩ + ⟨σ_x σ_z⟩ ⟨σ_y σ_t⟩ + ⟨σ_x σ_t⟩ ⟨σ_y σ_z⟩`. -/
theorem integral_mul_mul_mul_gibbsMeasure_rademacherMeasure_le
    (hJ : ∀ e : Edge V, 0 ≤ J e) (x y z t : V) :
    ∫ σ, σ x * σ y * σ z * σ t ∂gibbsMeasure J rademacherMeasure ≤
      (∫ σ, σ x * σ y ∂gibbsMeasure J rademacherMeasure) *
          (∫ σ, σ z * σ t ∂gibbsMeasure J rademacherMeasure) +
        (∫ σ, σ x * σ z ∂gibbsMeasure J rademacherMeasure) *
          (∫ σ, σ y * σ t ∂gibbsMeasure J rademacherMeasure) +
        (∫ σ, σ x * σ t ∂gibbsMeasure J rademacherMeasure) *
          ∫ σ, σ y * σ z ∂gibbsMeasure J rademacherMeasure := by
  have h := integral_prod_comp_gibbsMeasure_rademacherMeasure_le_sum_erase hJ ![x, y, z, t]
    (mem_univ (0 : Fin 4))
  have h₀ : (univ : Finset (Fin 4)).erase 0 = {1, 2, 3} := by decide
  have h₁ : ({1, 2, 3} : Finset (Fin 4)).erase 1 = {2, 3} := by decide
  have h₂ : ({1, 2, 3} : Finset (Fin 4)).erase 2 = {1, 3} := by decide
  have h₃ : ({1, 2, 3} : Finset (Fin 4)).erase 3 = {1, 2} := by decide
  simpa [h₀, h₁, h₂, h₃, Fin.prod_univ_four, add_assoc] using h

end TauCeti.LatticeFieldTheory
