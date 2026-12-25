/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Resolvent
import TauCeti.Analysis.Convex.Uniform.Basic
import TauCeti.Analysis.InnerProductSpace.KrasnoselskiiMann
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.WeakCompact
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded

/-!
# The Douglas–Rachford algorithm

Let `A` and `B` be maximal monotone sets in a real Hilbert space `E`, given as subsets of
`E × E`, such that `A + B` has a zero: some `x` and `u` with `(x, -u) ∈ A` and `(x, u) ∈ B`. For
`γ > 0` write `J_A = resolvent A γ` and `J_B = resolvent B γ`. The Douglas–Rachford algorithm with
relaxation parameters `θ n ∈ [0, 2]` is
`y (n + 1) = y n + θ n • (J_A (2 • J_B (y n) - y n) - J_B (y n))`.
When `∑ θ n * (2 - θ n)` diverges, the governing sequence `y` converges weakly to a point `ybar`
such that `J_B ybar` is a zero of `A + B`, the two shadow sequences `J_B (y n)` and
`J_A (2 • J_B (y n) - y n)` approach each other in norm, and `J_B (y n)` converges weakly to
`J_B ybar` (`Maximal.douglasRachford_weakTendsto`). The algorithm splits the problem of finding a
zero of `A + B` into steps that use the two resolvents separately; for subdifferentials of convex
functions they are proximal maps.

Weak convergence of `x` to `z` is convergence of `toWeakSpace ℝ E ∘ x` to `toWeakSpace ℝ E z` in
Mathlib's weak topology `WeakSpace ℝ E`.

The iteration is the Krasnosel'skii–Mann iteration, with parameters `θ n / 2`, of the composition
`R_A ∘ R_B` of the reflected resolvents `R = 2 • J - id`, which are nonexpansive because the
resolvents are firmly nonexpansive. A point `y` is fixed by `R_A ∘ R_B` exactly when
`J_A (R_B y) = J_B y`, and then `J_B y` is a zero of `A + B`; conversely a zero `x` with
`(x, -u) ∈ A`, `(x, u) ∈ B` gives the fixed point `x + γ • u`. The weak limit of the shadow
sequence is identified by the weak closedness of pairs of maximal monotone sets
(`Maximal.mem_and_mem_of_isMonotoneSet_of_tendsto`).

## References

* H. H. Bauschke and P. L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert
  Spaces*, 2nd ed., CMS Books in Mathematics, Springer, 2017, Proposition 26.1(iii) and
  Theorem 26.11, p. 473.
* P.-L. Lions and B. Mercier, Splitting algorithms for the sum of two nonlinear operators,
  *SIAM J. Numer. Anal.* 16 (1979), 964–979.
-/

public section

open Filter Set Topology
open scoped InnerProductSpace RealInnerProductSpace

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ΓA ΓB : Set (E × E)}
  {γ : ℝ}

/-- One Douglas–Rachford step is the step of size `t / 2` towards the image of the composition
`R_A ∘ R_B` of the reflected resolvents. -/
private theorem douglasRachford_step_eq (ΓA ΓB : Set (E × E)) (γ t : ℝ) (y : E) :
    y + t • (resolvent ΓA γ ((2 : ℝ) • resolvent ΓB γ y - y) - resolvent ΓB γ y) =
      y + (t / 2) • (((2 : ℝ) • resolvent ΓA γ ((2 : ℝ) • resolvent ΓB γ y - y) -
        ((2 : ℝ) • resolvent ΓB γ y - y)) - y) := by
  module

/-- A zero of `A + B`, a point `x` with `(x, -u) ∈ A` and `(x, u) ∈ B`, gives the fixed point
`x + γ • u` of the composition `R_A ∘ R_B` of the reflected resolvents. -/
private theorem reflection_comp_reflection_eq_self (hA : IsMonotoneSet (innerₗ E) ΓA)
    (hB : IsMonotoneSet (innerₗ E) ΓB) (hγ : 0 < γ) {x u : E} (hxA : (x, -u) ∈ ΓA)
    (hxB : (x, u) ∈ ΓB) :
    (2 : ℝ) • resolvent ΓA γ ((2 : ℝ) • resolvent ΓB γ (x + γ • u) - (x + γ • u)) -
      ((2 : ℝ) • resolvent ΓB γ (x + γ • u) - (x + γ • u)) = x + γ • u := by
  have hJB : resolvent ΓB γ (x + γ • u) = x := hB.resolvent_eq hγ (by
    rwa [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hγ.ne', one_smul])
  have hJA : resolvent ΓA γ ((2 : ℝ) • x - (x + γ • u)) = x := hA.resolvent_eq hγ (by
    rwa [show (2 : ℝ) • x - (x + γ • u) - x = γ • -u by module, smul_smul,
      inv_mul_cancel₀ hγ.ne', one_smul])
  rw [hJB, hJA]
  module

variable [CompleteSpace E]

/-- At a fixed point `ybar` of the composition `R_A ∘ R_B` of the reflected resolvents,
`J_B ybar` is a zero of `A + B`, witnessed by `u = γ⁻¹ • (ybar - J_B ybar)`. -/
private theorem mem_of_reflection_comp_reflection_eq_self
    (hA : Maximal (IsMonotoneSet (innerₗ E)) ΓA) (hB : Maximal (IsMonotoneSet (innerₗ E)) ΓB)
    (hγ : 0 < γ) {y : E}
    (hy : (2 : ℝ) • resolvent ΓA γ ((2 : ℝ) • resolvent ΓB γ y - y) -
      ((2 : ℝ) • resolvent ΓB γ y - y) = y) :
    ∃ u, (resolvent ΓB γ y, -u) ∈ ΓA ∧ (resolvent ΓB γ y, u) ∈ ΓB := by
  set x := resolvent ΓB γ y
  -- The fixed-point equation says `J_A (2 • x - y) = x`.
  have hJA : resolvent ΓA γ ((2 : ℝ) • x - y) = x := by
    have h : (2 : ℝ) • (resolvent ΓA γ ((2 : ℝ) • x - y) - x) = 0 := by
      rw [← sub_eq_zero.2 hy]
      module
    exact sub_eq_zero.1 ((smul_eq_zero.1 h).resolve_left two_ne_zero)
  refine ⟨γ⁻¹ • (y - x), ?_, resolvent_mem ((resolvent_spec hB hγ).1 y)⟩
  have h := resolvent_mem ((resolvent_spec hA hγ).1 ((2 : ℝ) • x - y))
  rwa [hJA, show (2 : ℝ) • x - y - x = -(y - x) by module, smul_neg] at h

/-- Along a subsequence on which the governing sequence converges weakly to `ybar` and the shadow
sequence `J_B (y n)` converges weakly to `x₀`, if the two shadows approach each other then
`x₀ = J_B ybar`. -/
private theorem resolvent_eq_of_tendsto_shadow (hA : Maximal (IsMonotoneSet (innerₗ E)) ΓA)
    (hB : Maximal (IsMonotoneSet (innerₗ E)) ΓB) (hγ : 0 < γ) {y : ℕ → E} {ybar x₀ : E}
    (hy : Tendsto (fun n ↦ toWeakSpace ℝ E (y n)) atTop (𝓝 (toWeakSpace ℝ E ybar)))
    (hx : Tendsto (fun n ↦ toWeakSpace ℝ E (resolvent ΓB γ (y n))) atTop
      (𝓝 (toWeakSpace ℝ E x₀)))
    (hres : Tendsto (fun n ↦ resolvent ΓB γ (y n) -
      resolvent ΓA γ ((2 : ℝ) • resolvent ΓB γ (y n) - y n)) atTop (𝓝 0)) :
    resolvent ΓB γ ybar = x₀ := by
  set x : ℕ → E := fun n ↦ resolvent ΓB γ (y n)
  set z : ℕ → E := fun n ↦ resolvent ΓA γ ((2 : ℝ) • x n - y n)
  -- `(x n, u n) ∈ B` and `(z n, v n) ∈ A` with `u n + v n = γ⁻¹ • (x n - z n) → 0`.
  have hxu (n : ℕ) : (x n, γ⁻¹ • (y n - x n)) ∈ ΓB := resolvent_mem ((resolvent_spec hB hγ).1 _)
  have hzv (n : ℕ) : (z n, γ⁻¹ • ((2 : ℝ) • x n - y n - z n)) ∈ ΓA :=
    resolvent_mem ((resolvent_spec hA hγ).1 _)
  have hu : Tendsto (fun n ↦ toWeakSpace ℝ E (γ⁻¹ • (y n - x n))) atTop
      (𝓝 (toWeakSpace ℝ E (γ⁻¹ • (ybar - x₀)))) := by
    simpa only [map_smul, map_sub] using (hy.sub hx).const_smul γ⁻¹
  have hzx : Tendsto (fun n ↦ z n - x n) atTop (𝓝 0) := by
    simpa only [neg_sub, neg_zero] using hres.neg
  have huv : Tendsto (fun n ↦ γ⁻¹ • (y n - x n) + γ⁻¹ • ((2 : ℝ) • x n - y n - z n)) atTop
      (𝓝 0) := by
    have h := hres.const_smul γ⁻¹
    rw [smul_zero] at h
    refine h.congr fun n ↦ ?_
    simp only [x, z]
    module
  have hmem := (hB.mem_and_mem_of_isMonotoneSet_of_tendsto hA hxu hzv hx hu hzx huv).1
  exact hB.prop.resolvent_eq hγ hmem

/-- **The Douglas–Rachford algorithm** (Bauschke–Combettes, Theorem 26.11(i)–(iii)). Let `A` and
`B` be maximal monotone sets in a real Hilbert space such that `A + B` has a zero, let `γ > 0`,
and let `θ n ∈ [0, 2]` with `∑ θ n * (2 - θ n)` divergent. Then the sequence
`y (n + 1) = y n + θ n • (J_A (2 • J_B (y n) - y n) - J_B (y n))`, with `J_A = resolvent A γ` and
`J_B = resolvent B γ`, converges weakly to some `ybar` such that `J_B ybar` is a zero of
`A + B`; the shadow sequences `J_B (y n)` and `J_A (2 • J_B (y n) - y n)` approach each other in
norm; and `J_B (y n)` converges weakly to `J_B ybar`. -/
theorem _root_.Maximal.douglasRachford_weakTendsto (hA : Maximal (IsMonotoneSet (innerₗ E)) ΓA)
    (hB : Maximal (IsMonotoneSet (innerₗ E)) ΓB) (hzer : ∃ x u, (x, -u) ∈ ΓA ∧ (x, u) ∈ ΓB)
    (hγ : 0 < γ) {θ : ℕ → ℝ} (hθ : ∀ n, θ n ∈ Icc (0 : ℝ) 2)
    (hdiv : ¬ Summable fun n ↦ θ n * (2 - θ n)) {y : ℕ → E}
    (hy : ∀ n, y (n + 1) = y n + θ n • (resolvent ΓA γ ((2 : ℝ) • resolvent ΓB γ (y n) - y n) -
      resolvent ΓB γ (y n))) :
    ∃ ybar, Tendsto (fun n ↦ toWeakSpace ℝ E (y n)) atTop (𝓝 (toWeakSpace ℝ E ybar)) ∧
      (∃ u, (resolvent ΓB γ ybar, -u) ∈ ΓA ∧ (resolvent ΓB γ ybar, u) ∈ ΓB) ∧
      Tendsto (fun n ↦ resolvent ΓB γ (y n) -
        resolvent ΓA γ ((2 : ℝ) • resolvent ΓB γ (y n) - y n)) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ toWeakSpace ℝ E (resolvent ΓB γ (y n))) atTop
        (𝓝 (toWeakSpace ℝ E (resolvent ΓB γ ybar))) := by
  -- The iteration is the Krasnosel'skii–Mann iteration of `T = R_A ∘ R_B` with parameters
  -- `θ n / 2`.
  set T : E → E := fun y ↦ (2 : ℝ) • resolvent ΓA γ ((2 : ℝ) • resolvent ΓB γ y - y) -
    ((2 : ℝ) • resolvent ΓB γ y - y) with hT_def
  have hT : LipschitzWith 1 T := by
    have h := (hA.lipschitzWith_reflection_resolvent hγ).comp
      (hB.lipschitzWith_reflection_resolvent hγ)
    rwa [mul_one] at h
  have hθ' (n : ℕ) : θ n / 2 ∈ Icc (0 : ℝ) 1 :=
    ⟨by linarith [(hθ n).1], by linarith [(hθ n).2]⟩
  have hdiv' : ¬ Summable fun n ↦ θ n / 2 * (1 - θ n / 2) := fun h ↦
    hdiv ((h.mul_left 4).congr fun n ↦ by ring)
  obtain ⟨x, u, hxA, hxB⟩ := hzer
  obtain ⟨-, hres, ybar, -, hfix, hweak⟩ := krasnoselskiiMann isClosed_univ convex_univ
    (mapsTo_univ T univ) hT.lipschitzOnWith
    ⟨x + γ • u, mem_univ _, reflection_comp_reflection_eq_self hA.prop hB.prop hγ hxA hxB⟩
    hθ' hdiv' (mem_univ (y 0)) fun n ↦ (hy n).trans (douglasRachford_step_eq ΓA ΓB γ (θ n) (y n))
  -- The shadows differ by `-(1 / 2) • (T (y n) - y n)`, which tends to zero.
  have hshadow : Tendsto (fun n ↦ resolvent ΓB γ (y n) -
      resolvent ΓA γ ((2 : ℝ) • resolvent ΓB γ (y n) - y n)) atTop (𝓝 0) := by
    have h := hres.const_smul (-(1 / 2) : ℝ)
    rw [smul_zero] at h
    refine h.congr fun n ↦ ?_
    simp only [hT_def]
    module
  refine ⟨ybar, hweak, mem_of_reflection_comp_reflection_eq_self hA hB hγ hfix, hshadow, ?_⟩
  -- The shadow sequence is bounded, and each of its weak sequential cluster points is `J_B ybar`.
  have hbdd : Bornology.IsBounded (range fun n ↦ resolvent ΓB γ (y n)) := by
    rw [range_comp']
    exact (lipschitzOnWith_univ.1 (resolvent_spec hB hγ).2.lipschitzOnWith_one).isBounded_image
      hweak.isBounded_range_of_toWeakSpace
  refine tendsto_toWeakSpace_of_isBounded_of_forall_subseq
    surjective_inclusionInDoubleDual_of_innerProductSpace hbdd fun φ x₀ hφ hx₀ ↦ ?_
  exact (resolvent_eq_of_tendsto_shadow hA hB hγ (hweak.comp hφ.tendsto_atTop) hx₀
    (hshadow.comp hφ.tendsto_atTop)).symm

end TauCeti
