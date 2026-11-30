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
below. This file restricts the Besov mapping and regularity theorems for pseudodifferential
operators to these closed subspaces.

* **Mapping.** If `a` is a scalar symbol of order `m` whose estimates are uniform in the
  position, `Op(a)` maps `b^s_{p,∞}` into `b^{s - m}_{p,∞}`
  (`TemperedDistribution.MemLittleBesov.quantizeTempered`), for every real `s` and `1 ≤ p ≤ ∞`.
  This is the restriction of the Besov mapping `TemperedDistribution.MemBesov.quantizeTempered`
  to the little spaces.
* **Interior regularity.** If `a` has a formal left parametrix `b`, `1 ∼ ∑ₖ sharpTerm b a k`,
  `ψ` is a compactly supported cutoff and `c` is a symbol with compact spatial support which
  agrees with `a` near the support of `ψ`, then `u ∈ b^r_{p,∞}` and `Op(c) u ∈ b^s_{p,∞}` give
  `ψ u ∈ b^{s + m}_{p,∞}`
  (`TauCeti.Symbol.memLittleBesov_smulLeftCLM_of_memLittleBesov_quantizeTempered`).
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

`Op(a)` is bounded `B^s_{p,∞} → B^{s - m}_{p,∞}` (`TauCeti.Symbol.quantizeBesov`), and it sends
every Schwartz function `f` into every little Besov space, since `Op(a) f` lies in every
`B^r_{q,1}`: for `p < ∞`, `B^s_{p,1} ⊆ b^s_{p,∞}`, and for `p = ∞` one uses
`B^{s+n}_{2,1} ⊆ b^{s+n}_{2,∞}` followed by the Bernstein embedding into `b^s_{∞,∞}`
(`TemperedDistribution.MemBesov.memLittleBesov_top`). So it maps the closure of the Schwartz
functions into the closure. The interior
regularity uses the parametrix identity `ψ u = Op(ψ b) (Op(c) u) - Op(R) u` of
`TauCeti.Symbol.exists_smulLeftCLM_eq_quantizeTempered_sub_quantizeTempered`, where `R` has
compact spatial support and any prescribed order. Both terms on the right are little Besov by the
mapping theorem, which is why the a priori regularity of `u` is asked in a little space: the
remainder `Op(R) u` gains orders but stays in the closure of the Schwartz functions only if `u`
is in such a closure. For distributions this costs nothing, since a cut-off distribution `χ T`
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

namespace TauCeti

namespace Symbol

variable {n : ℕ} {m : ℝ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
  {φ : ContDiffBump (0 : CoordinateSpace n)} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- `Op(a)` sends a Schwartz function into every little Besov space `b^s_{p,∞}`. -/
private theorem memLittleBesov_quantizeTempered_schwartzMap {a : Symbol n ℂ ℂ m} (ha : a.IsUniform)
    (f : 𝓢(CoordinateSpace n, F)) (s : ℝ) :
    (quantizeTempered F a ha (f : 𝓢'(CoordinateSpace n, F))).MemLittleBesov φ s p := by
  have hB (r : ℝ) (q : ℝ≥0∞) [Fact (1 ≤ q)] :
      (quantizeTempered F a ha (f : 𝓢'(CoordinateSpace n, F))).MemBesov φ r q 1 := by
    simpa using (SchwartzMap.toBesovSpaceCLM F φ (r + m) q 1 f).memBesov_toDistr.quantizeTempered ha
  -- For `p < ∞`, `B^s_{p,1} ⊆ b^s_{p,∞}`; for `p = ∞`, `B^{s+n}_{2,1} ⊆ b^s_{∞,∞}`.
  rcases eq_or_ne p ∞ with rfl | hp
  · refine ((hB (s + n) 2).memLittleBesov_top ENNReal.one_ne_top).mono ?_
    simp only [finrank_euclideanSpace_fin]
    linarith
  · exact (hB s p).memLittleBesov_of_ne_top hp ENNReal.one_ne_top

/-- **Pseudodifferential operators preserve little Besov regularity up to their order.** If `u`
lies in the little Besov space `b^s_{p,∞}` and `a` is a symbol of order `m` whose estimates are
uniform in the position, then `Op(a) u` lies in `b^{s-m}_{p,∞}`. For `p = ∞` this is the mapping
`c^s → c^{s-m}` of the little Hölder–Zygmund spaces. -/
theorem _root_.TemperedDistribution.MemLittleBesov.quantizeTempered {s : ℝ}
    {u : 𝓢'(CoordinateSpace n, F)} (hu : u.MemLittleBesov φ s p) {a : Symbol n ℂ ℂ m}
    (ha : a.IsUniform) : (quantizeTempered F a ha u).MemLittleBesov φ (s - m) p := by
  -- `u` is the distribution of an element `v` of the little Besov space, and `Op(a)` restricted
  -- to `B^s_{p,∞}` sends the Schwartz functions, hence their closure, into `b^{s-m}_{p,∞}`.
  have hv := (MemBesov.toBesovSpace_mem_littleBesov_iff hu.memBesov).2 hu
  rw [← hu.memBesov.toDistr_toBesovSpace,
    ← toDistr_quantizeBesov (F := F) (φ := φ) (p := p) (q := ∞) a ha (s' := s - m) rfl,
    BesovSpace.memLittleBesov_toDistr_iff]
  refine BesovSpace.map_mem_littleBesov_of_toBesovSpaceCLM _ (fun f ↦ ?_) hv
  rw [← BesovSpace.memLittleBesov_toDistr_iff, toDistr_quantizeBesov,
    SchwartzMap.toDistr_toBesovSpaceCLM]
  exact memLittleBesov_quantizeTempered_schwartzMap ha f _

variable {a : Symbol n ℂ ℂ m} {b : Symbol n ℂ ℂ (-m)} {ψ : 𝓢(CoordinateSpace n, ℂ)}
  {c : Symbol n ℂ ℂ m}

/-- **Interior elliptic regularity on little Besov spaces.** Let `b` be a formal left parametrix
of the scalar symbol `a` of order `m`, `1 ∼ ∑ₖ sharpTerm b a k`, let `ψ` be a compactly supported
Schwartz function, and `c` a symbol with compact spatial support which agrees with `a` at all
positions near the support of `ψ`. If the tempered distribution `u` lies in `b^r_{p,∞}` and
`Op(c) u` lies in `b^s_{p,∞}`, then `ψ u ∈ b^{s + m}_{p,∞}`. -/
theorem memLittleBesov_smulLeftCLM_of_memLittleBesov_quantizeTempered
    (hab : IsAsymptoticSum (m := fun k : ℕ ↦ -m + m - k)
      (inclusion (by simp) (const (.id ℂ ℂ))) (b.sharpTerm a))
    (hψ : HasCompactSupport ψ) (hc : c.HasCompactSpatialSupport)
    (hca : ∀ᶠ x in 𝓝ˢ (tsupport ψ), ∀ ξ, c.coefficient (x, ξ) = a.coefficient (x, ξ))
    {r s : ℝ} {u : 𝓢'(CoordinateSpace n, F)} (hu : u.MemLittleBesov φ r p)
    (hcu : (quantizeTempered F c hc.isUniform u).MemLittleBesov φ s p) :
    (smulLeftCLM F (ψ : CoordinateSpace n → ℂ) u).MemLittleBesov φ (s + m) p := by
  obtain ⟨R, hR, hψu⟩ :=
    exists_smulLeftCLM_eq_quantizeTempered_sub_quantizeTempered (F := F) hab hψ hc hca (r - (s + m))
  -- `Op(ψ b)` has order `-m` and `Op(R)` has order `r - (s + m)`.
  have h₁ := hcu.quantizeTempered (hasCompactSpatialSupport_smulLeft (ψ.smooth ⊤) hψ b).isUniform
  have h₂ := hu.quantizeTempered hR.isUniform
  rw [sub_neg_eq_add] at h₁
  rw [sub_sub_cancel] at h₂
  exact hψu u ▸ h₁.sub h₂

end Symbol

end TauCeti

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
