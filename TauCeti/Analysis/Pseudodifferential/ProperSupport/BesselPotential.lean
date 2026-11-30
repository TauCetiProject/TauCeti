/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.ProperSupport.EllipticRegularity
public import TauCeti.Analysis.Sobolev.BesselPotential.Local

/-!
# Properly supported pseudodifferential operators on `H^{s,p}`

Let `a` be a scalar symbol of order `m` on `ℝⁿ` whose quantization has kernel supported within
distance `R` of the diagonal (`TauCeti.Symbol.HasNearDiagonalKernel a R`), so that `Op(a)` acts on
all distributions `T ∈ 𝓓'(ℝⁿ)` (`TauCeti.Symbol.quantizeDistribution`), and let `1 < p < ∞`. This
file proves the local mapping and the local elliptic regularity of `Op(a)` on the `Lᵖ`
Bessel-potential scale `H^{s,p}`, in the sense of `Distribution.IsLocallyMemSobolevAt`.

* **Local mapping.** If `T` is `H^{s + m,p}` near every point of the closed `R`-neighbourhood of
  the support of a test function `ψ`, then `ψ Op(a) T ∈ H^{s,p}`
  (`Distribution.memSobolev_cutoffTempered_quantizeDistribution_of_forall_isLocallyMemSobolevAt`).
  Pointwise: if `T` is `H^{s,p}` near every point of the closed ball of radius `R` about `x`, then
  `Op(a) T` is `H^{s - m,p}` near `x` (`TauCeti.Symbol.isLocallyMemSobolevAt_quantizeDistribution`).
* **Local elliptic regularity.** If `a` has a formal left parametrix `b`,
  `1 ∼ ∑ₖ sharpTerm b a k`, then

  `Op(a) T ∈ H^{s,p}` near `x` ⟹ `T ∈ H^{s + m,p}` near `x`,

  with no a priori regularity of `T` (`Distribution.IsLocallyMemSobolevAt.of_quantizeDistribution`).
  Every symbol elliptic above some radius
  (`TauCeti.Symbol.IsEllipticAbove.isLocallyMemSobolevAt_of_quantizeDistribution`) and every
  elliptic classical symbol
  (`TauCeti.ClassicalSymbol.IsElliptic.isLocallyMemSobolevAt_of_quantizeDistribution`) qualifies.

For `p = 2` these are the statements on the Sobolev scale `H^s`
(`TauCeti.Symbol.isLocallySobolevAt_quantizeDistribution`,
`Distribution.IsLocallySobolevAt.of_quantizeDistribution`), and on the Besov scale they are
`Distribution.memBesov_cutoffTempered_quantizeDistribution` and
`Distribution.IsLocallyMemBesovAt.of_quantizeDistribution`.

## The argument

Both directions reduce to tempered distributions as on the other scales. For a test function `ψ`
and a cutoff `χ` equal to one on the closed `R`-neighbourhood of its support,
`Op(ψ a) (χ T) = ψ Op(a) T` (`TauCeti.Symbol.quantizeTempered_cutoffTempered`), and `ψ a` has
compact spatial support. The mapping then follows from the `H^{s,p}` mapping of such symbols on
tempered distributions (`TemperedDistribution.MemSobolev.quantizeTempered`), and the regularity
from interior regularity on tempered distributions
(`TauCeti.Symbol.memSobolev_smulLeftCLM_of_memSobolev_quantizeTempered`), applied to `χ T`, which
lies in some `H^{r,p}` since every compactly supported distribution has finite order
(`Distribution.exists_memSobolev_cutoffTempered_of_one_lt`).

## References

* M. E. Taylor, *Pseudodifferential Operators: Four Lectures at MSRI*, September 2008,
  Lecture I, (4.6)–(4.11) (local elliptic regularity by the parametrix), and Lecture II,
  (3.1)–(3.8) (the `H^{s,p}` estimates).
* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, §18.1.
-/

public section

noncomputable section

open Metric Set TopologicalSpace TemperedDistribution
open scoped ContDiff Distributions ENNReal SchwartzMap Topology

namespace Distribution

open TauCeti TauCeti.Symbol

variable {n : ℕ} {m R : ℝ} {a : Symbol n ℂ ℂ m} {T : 𝓓'((⊤ : Opens (CoordinateSpace n)), ℂ)}
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **Properly supported operators map `H^{s + m,p}` locally to `H^{s,p}`.** Let `1 < p < ∞`. If
`Op(a)` has order `m` and kernel supported within distance `R` of the diagonal, and `T` is
`H^{s + m,p}` near every point of the closed `R`-neighbourhood of the support of a test function
`ψ`, then `ψ Op(a) T ∈ H^{s,p}`. -/
theorem memSobolev_cutoffTempered_quantizeDistribution_of_forall_isLocallyMemSobolevAt
    (ha : a.HasNearDiagonalKernel R) (hp : 1 < p) (hp_top : p ≠ (∞ : ℝ≥0∞))
    {ψ : 𝓓((⊤ : Opens (CoordinateSpace n)), ℂ)} {s : ℝ}
    (h : ∀ y ∈ cthickening R (tsupport ψ), T.IsLocallyMemSobolevAt (s + m) p y) :
    ((quantizeDistribution ha T).cutoffTempered ψ).MemSobolev s p := by
  obtain ⟨χ, hχ1, hχU⟩ := TestFunction.exists_complex_cutoff_tsupport_subset (n := ⊤) (Ω := ⊤)
    (ψ.hasCompactSupport.isCompact.cthickening (r := R))
    (isOpen_setOf_isLocallyMemSobolevAt _ p T) h (by simp)
  have hc := hasCompactSpatialSupport_smulLeft ψ.contDiff ψ.hasCompactSupport a
  have hca (x ξ : CoordinateSpace n) := coefficient_smulLeft ψ.contDiff a (x, ξ)
  rw [← quantizeTempered_cutoffTempered ha hc.isUniform hca
    (fun x hx ↦ hχ1.self_of_nhdsSet x hx) T]
  simpa using (memSobolev_cutoffTempered_of_forall_isLocallyMemSobolevAt
    fun y hy ↦ hχU hy).quantizeTempered (hc.hasBesselPotentialSpaceExtension hp hp_top) hp_top

/-- **Local elliptic regularity of properly supported operators on `H^{s,p}`.** Let `Op(a)` have
order `m` and kernel supported within distance `R` of the diagonal, let `a` have a formal left
parametrix `b`, `1 ∼ ∑ₖ sharpTerm b a k`, and let `1 < p < ∞`. If `Op(a) T` is `H^{s,p}` near `x`
for a distribution `T`, then `T` is `H^{s + m,p}` near `x`. -/
theorem IsLocallyMemSobolevAt.of_quantizeDistribution (ha : a.HasNearDiagonalKernel R)
    {b : Symbol n ℂ ℂ (-m)}
    (hab : IsAsymptoticSum (m := fun k : ℕ ↦ -m + m - k)
      (inclusion (by simp) (const (.id ℂ ℂ))) (b.sharpTerm a))
    (hp : 1 < p) (hp_top : p ≠ (∞ : ℝ≥0∞)) {x : CoordinateSpace n} {s : ℝ}
    (h : (quantizeDistribution ha T).IsLocallyMemSobolevAt s p x) :
    T.IsLocallyMemSobolevAt (s + m) p x := by
  obtain ⟨U, hU, -, hUs⟩ := isLocallyMemSobolevAt_iff.1 h
  obtain ⟨φ₀, ψ, χ, φS, hφ₀x, hψU, hφS, hca, hT⟩ := ha.exists_cutoffs_of_mem_nhds hU
  obtain ⟨hcT, hφ₀T⟩ := hT T
  -- `χ T` lies in some `H^{r,p}`, and `Op(ψ a) (χ T) = ψ Op(a) T ∈ H^{s,p}`.
  obtain ⟨r, hr⟩ := exists_memSobolev_cutoffTempered_of_one_lt hp hp_top T χ
  have hc := hasCompactSpatialSupport_smulLeft ψ.contDiff ψ.hasCompactSupport a
  have hreg := memSobolev_smulLeftCLM_of_memSobolev_quantizeTempered hab hφS hc hca hp hp_top hr
    (hcT ▸ hUs ψ hψU)
  exact (isLocallyMemSobolevAt_iff_exists_memSobolev_cutoffTempered hp hp_top).2
    ⟨φ₀, by simp [hφ₀x.self_of_nhds], hφ₀T ▸ hreg⟩

end Distribution

namespace TauCeti

variable {n : ℕ} {m R : ℝ} {T : 𝓓'((⊤ : Opens (CoordinateSpace n)), ℂ)} {x : CoordinateSpace n}
  {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **Local `H^{s,p}` mapping of properly supported operators.** Let `1 < p < ∞`. If `Op(a)` has
order `m` and kernel supported within distance `R` of the diagonal, and `T` is `H^{s,p}` near every
point of the closed ball of radius `R` about `x`, then `Op(a) T` is `H^{s - m,p}` near `x`. -/
theorem Symbol.isLocallyMemSobolevAt_quantizeDistribution {a : Symbol n ℂ ℂ m}
    (ha : a.HasNearDiagonalKernel R) (hp : 1 < p) (hp_top : p ≠ (∞ : ℝ≥0∞))
    (hT : ∀ y ∈ closedBall x R, T.IsLocallyMemSobolevAt s p y) :
    (quantizeDistribution ha T).IsLocallyMemSobolevAt (s - m) p x := by
  rcases le_or_gt R 0 with hR | hR
  · rw [ha.quantizeDistribution_eq_zero hR, zero_apply]
    exact Distribution.isLocallyMemSobolevAt_zero_iff.2 (Opens.mem_top x)
  -- `T` is `H^{s,p}` near every point of a larger closed ball `closedBall x (δ + R)`.
  obtain ⟨δ, hδ, hδG⟩ := (isCompact_closedBall x R).exists_cthickening_subset_open
    (Distribution.isOpen_setOf_isLocallyMemSobolevAt s p T) hT
  rw [cthickening_closedBall hδ.le hR.le] at hδG
  -- A cutoff `ψ` equal to one near `x` and supported in `ball x δ` has `ψ Op(a) T ∈ H^{s - m,p}`.
  obtain ⟨ψ, hψ1, hψδ⟩ := TestFunction.exists_complex_cutoff_tsupport_subset (n := ⊤) (Ω := ⊤)
    (isCompact_singleton (x := x)) isOpen_ball (singleton_subset_iff.2 (mem_ball_self hδ)) (by simp)
  rw [nhdsSet_singleton] at hψ1
  refine (Distribution.isLocallyMemSobolevAt_iff_exists_memSobolev_cutoffTempered hp hp_top).2
    ⟨ψ, by simp [hψ1.self_of_nhds],
      Distribution.memSobolev_cutoffTempered_quantizeDistribution_of_forall_isLocallyMemSobolevAt
        ha hp hp_top fun y hy ↦ ?_⟩
  -- The closed `R`-neighbourhood of `ball x δ` lies in `closedBall x (δ + R)`.
  rw [sub_add_cancel]
  refine hδG ?_
  have hy' := cthickening_subset_of_subset R (hψδ.trans ball_subset_closedBall) hy
  rwa [cthickening_closedBall hR.le hδ.le, add_comm] at hy'

/-- **Local `H^{s,p}` regularity for symbols elliptic above a radius.** If `a` is elliptic above
some radius, `Op(a)` has kernel supported within distance `R` of the diagonal and `1 < p < ∞`, then
`Op(a) T ∈ H^{s,p}` near `x` implies `T ∈ H^{s + m,p}` near `x`. -/
theorem Symbol.IsEllipticAbove.isLocallyMemSobolevAt_of_quantizeDistribution
    {a : Symbol n ℂ ℂ m} {R' : ℝ} (hell : a.IsEllipticAbove R') (ha : a.HasNearDiagonalKernel R)
    (hp : 1 < p) (hp_top : p ≠ (∞ : ℝ≥0∞))
    (h : (quantizeDistribution ha T).IsLocallyMemSobolevAt s p x) :
    T.IsLocallyMemSobolevAt (s + m) p x :=
  let ⟨_, hab, _⟩ := hell.exists_isAsymptoticSum_sharpTerm
  h.of_quantizeDistribution ha hab hp hp_top

/-- **Local `H^{s,p}` regularity for elliptic classical symbols.** If the classical symbol `a` is
elliptic, `Op(a)` has kernel supported within distance `R` of the diagonal and `1 < p < ∞`, then
`Op(a) T ∈ H^{s,p}` near `x` implies `T ∈ H^{s + m,p}` near `x`. -/
theorem ClassicalSymbol.IsElliptic.isLocallyMemSobolevAt_of_quantizeDistribution
    {a : ClassicalSymbol n ℂ ℂ m} (hell : a.IsElliptic) (ha : a.toSymbol.HasNearDiagonalKernel R)
    (hp : 1 < p) (hp_top : p ≠ (∞ : ℝ≥0∞))
    (h : (Symbol.quantizeDistribution ha T).IsLocallyMemSobolevAt s p x) :
    T.IsLocallyMemSobolevAt (s + m) p x :=
  let ⟨_, hab⟩ := hell.exists_isAsymptoticSum_sharpTerm_left
  h.of_quantizeDistribution ha hab hp hp_top

end TauCeti
