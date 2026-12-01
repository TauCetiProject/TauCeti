/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.FunctionalSpaces.BesovSpace.Local.Little
public import TauCeti.Analysis.Pseudodifferential.ProperSupport.Besov

/-!
# Pseudodifferential operators on the little Besov and little Hölder–Zygmund spaces

The little Besov space `b^s_{p,∞}` is the closure of the Schwartz functions in the Besov space
`B^s_{p,∞}` (`TemperedDistribution.MemLittleBesov`). For `p < ∞` it consists of the elements of
`B^s_{p,∞}` whose weighted Littlewood–Paley blocks `2^{js} ‖Δⱼ u‖_p` tend to zero. For `p = ∞` it
is the little Hölder–Zygmund space `c^s`: at positive non-integer orders `k + α` its elements are
the `C^{k,α}` functions whose `k`-th derivative has vanishing small-scale `α`-Hölder modulus and
which vanish at infinity
(`TauCeti.BesovSpace.mem_littleBesov_iff_memLittleHolder_and_tendsto_cocompact`), the second
condition being automatic for the compactly supported cut-offs `ψ T` of the local statements
below. This file restricts the local Besov mapping and elliptic regularity of properly supported
operators to these closed subspaces.

* **Local mapping on distributions.** If `Op(a)` has kernel supported within distance `R` of the
  diagonal, so that it acts on all distributions (`TauCeti.Symbol.quantizeDistribution`), and `T`
  is `b^{s + m}_{p,∞}` near every point of the closed `R`-neighbourhood of a neighbourhood of `x`,
  then `Op(a) T` is `b^s_{p,∞}` near `x`
  (`Distribution.isLocallyMemLittleBesovAt_quantizeDistribution`).
* **Local elliptic regularity on distributions.** If moreover `a` has a formal left parametrix and
  `1 < p ≤ ∞`, then `Op(a) T ∈ b^s_{p,∞}` near `x` implies `T ∈ b^{s + m}_{p,∞}` near `x`, with no
  a priori regularity of `T` (`Distribution.IsLocallyMemLittleBesovAt.of_quantizeDistribution`).
  Every symbol elliptic above some radius
  (`TauCeti.Symbol.IsEllipticAbove.isLocallyMemLittleBesovAt_of_quantizeDistribution`) and every
  elliptic classical symbol
  (`TauCeti.ClassicalSymbol.IsElliptic.isLocallyMemLittleBesovAt_of_quantizeDistribution`)
  qualifies.

## The argument

The global inputs are the little Besov mapping of symbols with uniform estimates
(`TemperedDistribution.MemLittleBesov.quantizeTempered`, in
`TauCeti.Analysis.Pseudodifferential.BesovSpace`) and interior regularity on the little Besov
spaces: if `ψ` is a compactly supported cutoff and `c` is a symbol with compact spatial support
which agrees with `a` near the support of `ψ`, then `u ∈ b^r_{p,∞}` and `Op(c) u ∈ b^s_{p,∞}`
give `ψ u ∈ b^{s + m}_{p,∞}`
(`TauCeti.Symbol.memLittleBesov_smulLeftCLM_of_memLittleBesov_quantizeTempered`, in
`TauCeti.Analysis.Pseudodifferential.InteriorRegularity`). The a priori regularity of `u` is asked
there in a little space; for distributions this costs nothing, since a cut-off distribution `χ T`
lies in some `b^r_{p,∞}` when `1 < p` (`Distribution.exists_memLittleBesov_cutoffTempered`).
The local statements then follow from the nested cutoffs of
`TauCeti.Symbol.HasNearDiagonalKernel.exists_cutoffs_of_mem_nhds`, exactly as on the Besov scale
(`TauCeti.Analysis.Pseudodifferential.ProperSupport.Besov`).

## References

* M. E. Taylor, *Pseudodifferential Operators: Four Lectures at MSRI*, September 2008,
  Lecture I, (3.32)–(3.34) (pseudodifferential operators on the Zygmund spaces) and
  (4.6)–(4.11) (local elliptic regularity by the parametrix).
* H. Bahouri, J.-Y. Chemin and R. Danchin, *Fourier Analysis and Nonlinear Partial Differential
  Equations*, Springer, 2011, §2.7 (the closure of the Schwartz functions in `B^s_{p,∞}`).
-/

public section

noncomputable section

open Set TopologicalSpace TemperedDistribution
open scoped ContDiff Distributions ENNReal NNReal SchwartzMap Topology

namespace Distribution

open TauCeti TauCeti.Symbol

variable {n : ℕ} {m R : ℝ} {a : Symbol n ℂ ℂ m} {T : 𝓓'((⊤ : Opens (CoordinateSpace n)), ℂ)}
  {φ : ContDiffBump (0 : CoordinateSpace n)} {p : ℝ≥0∞} [Fact (1 ≤ p)] {s : ℝ}
  {x : CoordinateSpace n}

/-- **Properly supported operators map `b^{s + m}_{p,∞}` locally to `b^s_{p,∞}`.** If `Op(a)`
has order `m` and kernel supported within distance `R` of the diagonal, and `T` is
`b^{s + m}_{p,∞}` near every point of the closed `R`-neighbourhood of the support of a test
function `ψ`, then `ψ Op(a) T ∈ b^s_{p,∞}`. -/
theorem memLittleBesov_cutoffTempered_quantizeDistribution (ha : a.HasNearDiagonalKernel R)
    {ψ : 𝓓((⊤ : Opens (CoordinateSpace n)), ℂ)}
    (h : ∀ y ∈ Metric.cthickening R (tsupport ψ), T.IsLocallyMemLittleBesovAt φ (s + m) p y) :
    ((quantizeDistribution ha T).cutoffTempered ψ).MemLittleBesov φ s p := by
  obtain ⟨χ, hχ1, hχU⟩ := TestFunction.exists_complex_cutoff_tsupport_subset (n := ⊤) (Ω := ⊤)
    (ψ.hasCompactSupport.isCompact.cthickening (r := R))
    (isOpen_setOf_isLocallyMemLittleBesovAt φ _ p T) h (by simp)
  have hc := hasCompactSpatialSupport_smulLeft ψ.contDiff ψ.hasCompactSupport a
  have hca (x ξ : CoordinateSpace n) := coefficient_smulLeft ψ.contDiff a (x, ξ)
  rw [← quantizeTempered_cutoffTempered ha hc.isUniform hca
    (fun x hx ↦ hχ1.self_of_nhdsSet x hx) T]
  simpa using (memLittleBesov_cutoffTempered_of_forall_isLocallyMemLittleBesovAt
    fun y hy ↦ hχU hy).quantizeTempered hc.isUniform

/-- **Properly supported operators map `b^{s + m}_{p,∞}` locally to `b^s_{p,∞}`, near a point.**
If `Op(a)` has order `m` and kernel supported within distance `R` of the diagonal, and `T` is
`b^{s + m}_{p,∞}` near every point of the closed `R`-neighbourhood of a neighbourhood `V` of `x`,
then `Op(a) T` is `b^s_{p,∞}` near `x`. -/
theorem isLocallyMemLittleBesovAt_quantizeDistribution (ha : a.HasNearDiagonalKernel R)
    {V : Set (CoordinateSpace n)} (hV : V ∈ 𝓝 x)
    (h : ∀ y ∈ Metric.cthickening R V, T.IsLocallyMemLittleBesovAt φ (s + m) p y) :
    (quantizeDistribution ha T).IsLocallyMemLittleBesovAt φ s p x := by
  -- A cutoff `ψ` equal to one near `x` and supported in `V` has `ψ Op(a) T ∈ b^s_{p,∞}`.
  obtain ⟨ψ, hψ1, hψV⟩ := TestFunction.exists_complex_cutoff_tsupport_subset (n := ⊤) (Ω := ⊤)
    isCompact_singleton isOpen_interior
    (singleton_subset_iff.2 (mem_interior_iff_mem_nhds.2 hV)) (by simp)
  rw [nhdsSet_singleton] at hψ1
  exact isLocallyMemLittleBesovAt_iff_exists_memLittleBesov_cutoffTempered.2
    ⟨ψ, hψ1, memLittleBesov_cutoffTempered_quantizeDistribution ha fun y hy ↦
      h y (Metric.cthickening_subset_of_subset R (hψV.trans interior_subset) hy)⟩

/-- **Local elliptic regularity of properly supported operators on little Besov spaces.** Let
`Op(a)` have order `m` and kernel supported within distance `R` of the diagonal, let `a` have a
formal left parametrix `b`, `1 ∼ ∑ₖ sharpTerm b a k`, and let `1 < p ≤ ∞`. If `Op(a) T` is
`b^s_{p,∞}` near `x` for a distribution `T`, then `T` is `b^{s + m}_{p,∞}` near `x`. -/
theorem IsLocallyMemLittleBesovAt.of_quantizeDistribution (ha : a.HasNearDiagonalKernel R)
    {b : Symbol n ℂ ℂ (-m)}
    (hab : IsAsymptoticSum (m := fun k : ℕ ↦ -m + m - k)
      (inclusion (by simp) (const (.id ℂ ℂ))) (b.sharpTerm a))
    (hp : 1 < p) (h : (quantizeDistribution ha T).IsLocallyMemLittleBesovAt φ s p x) :
    T.IsLocallyMemLittleBesovAt φ (s + m) p x := by
  obtain ⟨U, hU, -, hUs⟩ := isLocallyMemLittleBesovAt_iff.1 h
  obtain ⟨φ₀, ψ, χ, φS, hφ₀x, hψU, hφS, hca, hT⟩ := ha.exists_cutoffs_of_mem_nhds hU
  obtain ⟨hcT, hφ₀T⟩ := hT T
  -- `χ T` lies in some `b^r_{p,∞}`, and `Op(ψ a) (χ T) = ψ Op(a) T ∈ b^s_{p,∞}`.
  obtain ⟨r, hr⟩ := exists_memLittleBesov_cutoffTempered φ hp T χ
  have hc := hasCompactSpatialSupport_smulLeft ψ.contDiff ψ.hasCompactSupport a
  have hreg := memLittleBesov_smulLeftCLM_of_memLittleBesov_quantizeTempered hab hφS hc hca hr
    (hcT ▸ hUs ψ hψU)
  exact isLocallyMemLittleBesovAt_iff_exists_memLittleBesov_cutoffTempered.2
    ⟨φ₀, hφ₀x, hφ₀T ▸ hreg⟩

end Distribution

namespace TauCeti

variable {n : ℕ} {m R : ℝ} {T : 𝓓'((⊤ : Opens (CoordinateSpace n)), ℂ)} {x : CoordinateSpace n}
  {s : ℝ} {φ : ContDiffBump (0 : CoordinateSpace n)} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **Local little Besov regularity for symbols elliptic above a radius.** If `a` is elliptic
above some radius, `Op(a)` has kernel supported within distance `R` of the diagonal and
`1 < p ≤ ∞`, then `Op(a) T ∈ b^s_{p,∞}` near `x` implies `T ∈ b^{s + m}_{p,∞}` near `x`. -/
theorem Symbol.IsEllipticAbove.isLocallyMemLittleBesovAt_of_quantizeDistribution
    {a : Symbol n ℂ ℂ m} {R' : ℝ} (hell : a.IsEllipticAbove R') (ha : a.HasNearDiagonalKernel R)
    (hp : 1 < p) (h : (quantizeDistribution ha T).IsLocallyMemLittleBesovAt φ s p x) :
    T.IsLocallyMemLittleBesovAt φ (s + m) p x :=
  let ⟨_, hab, _⟩ := hell.exists_isAsymptoticSum_sharpTerm
  h.of_quantizeDistribution ha hab hp

/-- **Local little Besov regularity for elliptic classical symbols.** If the classical symbol `a`
is elliptic, `Op(a)` has kernel supported within distance `R` of the diagonal and `1 < p ≤ ∞`,
then `Op(a) T ∈ b^s_{p,∞}` near `x` implies `T ∈ b^{s + m}_{p,∞}` near `x`. -/
theorem ClassicalSymbol.IsElliptic.isLocallyMemLittleBesovAt_of_quantizeDistribution
    {a : ClassicalSymbol n ℂ ℂ m} (hell : a.IsElliptic) (ha : a.toSymbol.HasNearDiagonalKernel R)
    (hp : 1 < p) (h : (Symbol.quantizeDistribution ha T).IsLocallyMemLittleBesovAt φ s p x) :
    T.IsLocallyMemLittleBesovAt φ (s + m) p x :=
  let ⟨_, hab⟩ := hell.exists_isAsymptoticSum_sharpTerm_left
  h.of_quantizeDistribution ha hab hp

end TauCeti
