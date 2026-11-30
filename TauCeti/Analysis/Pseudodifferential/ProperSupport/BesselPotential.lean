/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.FunctionalSpaces.BesovSpace.Local
public import TauCeti.Analysis.Pseudodifferential.ProperSupport.EllipticRegularity
public import TauCeti.Analysis.Pseudodifferential.ProperSupport.Microlocality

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
  Pointwise: if `T` is `H^{s,p}` near `x`, then `Op(a) T` is `H^{s - m,p}` near `x`
  (`TauCeti.Symbol.isLocallyMemSobolevAt_quantizeDistribution`), since `Op(a)` is pseudolocal.
  The same holds for the transpose `φ ↦ T (Re (Op(a) φ))` of the real part of `Op(a)`
  (`TauCeti.Symbol.exists_forall_apply_eq_re_quantizeTestFunctionCLM_and_isLocallyMemSobolevAt`),
  the Euclidean step of the order shift between vector bundles.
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

/-- **Properly supported operators shift local `H^{s,p}` regularity at each point.** Let
`1 < p < ∞`. If `Op(a)` has order `m` and kernel supported within distance `R` of the diagonal, and
the distribution `T` is `H^{s,p}` near `x`, then `Op(a) T` is `H^{s - m,p}` near `x`. Unlike
`Distribution.memSobolev_cutoffTempered_quantizeDistribution_of_forall_isLocallyMemSobolevAt`, no
regularity of `T` away from `x` is assumed: `Op(a)` is pseudolocal
(`TauCeti.Symbol.singularSupport_quantizeDistribution_subset`). -/
theorem Symbol.isLocallyMemSobolevAt_quantizeDistribution {a : Symbol n ℂ ℂ m}
    (ha : a.HasNearDiagonalKernel R) (hp : 1 < p) (hp_top : p ≠ (∞ : ℝ≥0∞))
    (h : T.IsLocallyMemSobolevAt s p x) :
    (quantizeDistribution ha T).IsLocallyMemSobolevAt (s - m) p x := by
  obtain ⟨χ, V, hV, hxV, hV1, hχs⟩ := TestFunction.exists_eqOn_one_tsupport_subset (n := ⊤)
    (𝕜 := ℂ) (Ω := ⊤) ((Distribution.isOpen_setOf_isLocallyMemSobolevAt s p T).mem_nhds h)
    trivial
  set D := toDistribution ⊤ (T.cutoffTempered χ)
  -- The cut-off `χ T` lies in `H^{s,p}`, so `Op(a) (χ T)` is `H^{s - m,p}` near `x`.
  have hD : MemSobolev s p (T.cutoffTempered χ) :=
    Distribution.memSobolev_cutoffTempered_of_forall_isLocallyMemSobolevAt fun _ hz ↦ hχs hz
  obtain ⟨ψ, hψ1, -⟩ := TestFunction.exists_complex_cutoff_tsupport_subset (n := ⊤)
    (Ω := (⊤ : Opens (CoordinateSpace n))) (isCompact_singleton (x := x)) isOpen_univ
    (subset_univ _) (by simp)
  rw [nhdsSet_singleton] at hψ1
  have hOpD : (quantizeDistribution ha D).IsLocallyMemSobolevAt (s - m) p x :=
    (Distribution.isLocallyMemSobolevAt_iff_exists_memSobolev_cutoffTempered hp hp_top).2
      ⟨ψ, by simp [hψ1.self_of_nhds],
        Distribution.memSobolev_cutoffTempered_quantizeDistribution_of_forall_isLocallyMemSobolevAt
          ha hp hp_top fun _ _ ↦ by
            rw [sub_add_cancel]
            exact hD.isLocallyMemSobolevAt_toDistribution hp hp_top trivial⟩
  -- `T - χ T` vanishes near `x`, so `Op(a) (T - χ T)` is smooth near `x`.
  have hxs : x ∉ (quantizeDistribution ha (T - D)).singularSupport := fun hx ↦
    ((T.isVanishingOn_sub_toDistribution_cutoffTempered fun y hy ↦ hV1 hy).disjoint_dsupport
      hV).ne_of_mem hxV ((T - D).singularSupport_subset_dsupport
        (singularSupport_quantizeDistribution_subset ha _ hx)) rfl
  rw [← add_sub_cancel D T, map_add]
  exact hOpD.add (Distribution.isLocallyMemSobolevAt_of_notMem_singularSupport trivial hxs)

/-- **The transpose of a properly supported operator shifts local `H^{s,p}` regularity.** Let `T`
be a distribution on `ℝⁿ` and `a` a scalar symbol of order `m` whose quantization has kernel
supported within distance `R` of the diagonal. The transpose `φ ↦ T (Re (Op(a) φ))` of the real
part of `Op(a)` is a distribution `D`, which for `1 < p < ∞` is `H^{s - m,p}` near every point
near which `T` is `H^{s,p}`. -/
theorem Symbol.exists_forall_apply_eq_re_quantizeTestFunctionCLM_and_isLocallyMemSobolevAt
    {a : Symbol n ℂ ℂ m} (ha : a.HasNearDiagonalKernel R)
    (T : 𝓓'((⊤ : Opens (CoordinateSpace n)), ℂ)) :
    ∃ D : 𝓓'((⊤ : Opens (CoordinateSpace n)), ℂ),
      (∀ φ, D φ = T (TestFunction.postcompCLM (𝕜 := ℝ) Complex.reCLM
        (quantizeTestFunctionCLM ha (TestFunction.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM φ)))) ∧
      ∀ (s : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)], 1 < p → p ≠ (∞ : ℝ≥0∞) → ∀ x : CoordinateSpace n,
        T.IsLocallyMemSobolevAt s p x → D.IsLocallyMemSobolevAt (s - m) p x :=
  -- `D` is the average of the quantization of the adjoint symbol applied to `T` and of its
  -- conjugate applied to the conjugate of `T`.
  ⟨_, smul_add_apply_eq_re_quantizeTestFunctionCLM ha T, fun _ _ _ hp hp_top _ h ↦
    ((isLocallyMemSobolevAt_quantizeDistribution _ hp hp_top h).add
      (Distribution.isLocallyMemSobolevAt_conj_iff.2 (isLocallyMemSobolevAt_quantizeDistribution _
        hp hp_top (Distribution.isLocallyMemSobolevAt_conj_iff.2 h)))).smul _⟩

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
