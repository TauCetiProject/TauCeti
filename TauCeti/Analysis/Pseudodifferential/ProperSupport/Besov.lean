/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.FunctionalSpaces.BesovSpace.Local
public import TauCeti.Analysis.Holder.Distribution
public import TauCeti.Analysis.Pseudodifferential.BesovSpace
public import TauCeti.Analysis.Pseudodifferential.ProperSupport.EllipticRegularity
public import TauCeti.Analysis.Pseudodifferential.ProperSupport.Microlocality
import TauCeti.Analysis.FunctionalSpaces.BesovSpace.Postcomp
import TauCeti.Analysis.Distribution.WaveFrontSet.VectorValued

/-!
# Elliptic regularity of properly supported pseudodifferential operators on Besov spaces

Let `a` be a symbol of order `m` on `ℝⁿ` with values in `V →L[ℂ] W`, for finite-dimensional
complex inner product spaces `V` and `W`, whose quantization has kernel supported within distance
`R` of the diagonal (`TauCeti.Symbol.HasNearDiagonalKernel a R`), so that `Op(a)` acts on all
`V`-valued distributions `T ∈ 𝓓'(ℝⁿ; V)` (`TauCeti.Symbol.quantizeDistribution`). This file proves
**local elliptic regularity** of `Op(a)` on the inhomogeneous Besov scale `B^s_{p,q}`, for every
real `s` and all `1 ≤ p, q ≤ ∞`: if `a` has a formal left parametrix `b`,
`1 ∼ ∑ₖ sharpTerm b a k`, then

`Op(a) T ∈ B^s_{p,q}` near `x` ⟹ `T ∈ B^{s + m}_{p,q}` near `x`,

with no a priori regularity of `T`, where a `V`-valued distribution is `B^s_{p,q}` near `x` when
each of its components `ℓ ∘ T` is
(`Distribution.isLocallyMemBesovAt_mapCLM_of_quantizeDistribution`).
Every system elliptic above some radius
(`TauCeti.Symbol.IsEllipticAbove.isLocallyMemBesovAt_mapCLM_of_quantizeDistribution`) and every
elliptic classical system
(`TauCeti.ClassicalSymbol.IsElliptic.isLocallyMemBesovAt_mapCLM_of_quantizeDistribution`)
qualifies. In a local frame, an operator between vector bundles has such a symbol and acts on
such distributions. For a system, ellipticity is the invertibility of the matrix `a(x, ξ)` at
large frequencies, and the scalar theorem does not apply entry by entry, since a component of
`Op(a) T` involves every component of `T`. The scalar case `V = W = ℂ` is
`Distribution.IsLocallyMemBesovAt.of_quantizeDistribution`, with its corollaries
`TauCeti.Symbol.IsEllipticAbove.isLocallyMemBesovAt_of_quantizeDistribution` and
`TauCeti.ClassicalSymbol.IsElliptic.isLocallyMemBesovAt_of_quantizeDistribution`.

Conversely, for all `1 ≤ p, q ≤ ∞`, properly supported scalar operators of order `m` map
`B^{s + m}_{p,q}` locally to `B^s_{p,q}`
(`Distribution.memBesov_cutoffTempered_quantizeDistribution`), and even point by point: if `T` is
`B^s_{p,q}` near `x`, then `Op(a) T` is `B^{s - m}_{p,q}` near `x`
(`TauCeti.Symbol.isLocallyMemBesovAt_quantizeDistribution`), since `Op(a)` is pseudolocal. For a
system this holds entry by entry: if every component of `T` is `B^s_{p,q}` near `x`, then so is
every component of `Op(a) T` at the order `s - m`
(`TauCeti.Symbol.isLocallyMemBesovAt_mapCLM_quantizeDistribution`). The same
holds for the transpose `φ ↦ T (Re (Op(a) φ))`
(`TauCeti.Symbol.exists_forall_apply_eq_re_quantizeTestFunctionCLM_and_isLocallyMemBesovAt`),
which is how operators between bundles over a manifold act on distributional sections.
For `p = q = ∞` these are the local mapping and regularity theorems on the Hölder–Zygmund scale
`𝒞^s = B^s_{∞,∞}`, which at positive non-integer orders `k + α` is the scale of the Hölder spaces
`C^{k,α}` (`TauCeti.BesovSpace.ckHolderSpaceEquiv`): an elliptic operator of order `m` gains back
`m` orders of Hölder–Zygmund regularity, as in the Schauder estimates. In Hölder form, for
`0 < α < 1` and natural numbers `k`, `l` with `k + m = l`,

`Op(a) T ∈ C^{k,α}` near `x` ⟹ `T ∈ C^{l,α}` near `x`

(`Distribution.isLocallyCkHolderAt_mapCLM_of_quantizeDistribution`, and in the scalar case
`Distribution.IsLocallyCkHolderAt.of_quantizeDistribution`), which is the local Schauder theorem
for properly supported elliptic systems of integer order acting on distributions, through the
local identification `Distribution.isLocallyMemBesovAt_iff_isLocallyCkHolderAt`. Conversely,
`Op(a)` maps `C^{l,α}` locally to `C^{k,α}`, point by point: if `T` is `C^{l,α}` near `x`, then
`Op(a) T` is `C^{k,α}` near `x` (`Distribution.isLocallyCkHolderAt_quantizeDistribution`, and
for systems `Distribution.isLocallyCkHolderAt_mapCLM_quantizeDistribution`).

## The argument

The local regularity reduces to interior regularity, exactly as on the `H^s` scale (the statement
`vectorSobolevSingularSupport_subset_vectorSobolevSingularSupport_quantizeDistribution` in the
namespace `Distribution`).
For the nested cutoffs `φ`, `ψ` and `χ` of `TauCeti.Symbol.exists_cutoffs_of_mem_nhds`, some
`u ∈ H^r(ℝⁿ; V)` has the cut-off components `χ (c_j ∘ T)` as coordinates
(`Distribution.exists_toDistr_postcomp_coord_eq_cutoffTempered`), and the components of
`Op(ψ a) u` are the cut-off components `ψ (ℓ ∘ Op(a) T)`
(`TauCeti.Symbol.toDistr_postcomp_quantizeSobolev_smulLeft`). Interior regularity of systems on the
Besov scale (`TauCeti.Symbol.memBesov_smulLeftCLM_of_memBesov_quantizeSobolev`) then places `φ u`,
whose coordinates are `φ (c_j ∘ T)`, in `B^{s + m}_{p,q}`. The Sobolev order `r` of `u` plays no
role there: the remainder of the local parametrix is smoothing, and maps `H^r` into every Besov
space, so no restriction on `p` is needed. The localization steps are shared with the `H^s` scale
(`Distribution.exists_eventually_eq_one_and_forall_cutoffTempered_of_quantizeDistribution`).

## References

* M. E. Taylor, *Pseudodifferential Operators: Four Lectures at MSRI*, September 2008,
  Lecture I, (3.32)–(3.34) (pseudodifferential operators on the Zygmund spaces) and
  (4.6)–(4.11) (local elliptic regularity by the parametrix).
* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, §18.1.
-/

public section

noncomputable section

open Set TopologicalSpace TemperedDistribution
open scoped ContDiff Distributions ENNReal NNReal SchwartzMap Topology

namespace Distribution

open TauCeti TauCeti.Symbol

variable {n : ℕ} {m R : ℝ} {a : Symbol n ℂ ℂ m} {T : 𝓓'((⊤ : Opens (CoordinateSpace n)), ℂ)}
  {φ : ContDiffBump (0 : CoordinateSpace n)} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]

/-- **Properly supported operators map `B^{s + m}_{p,q}` locally to `B^s_{p,q}`.** If `Op(a)` has
order `m` and kernel supported within distance `R` of the diagonal, and `T` is `B^{s + m}_{p,q}`
near every point of the closed `R`-neighbourhood of the support of a test function `ψ`, then
`ψ Op(a) T ∈ B^s_{p,q}`. -/
theorem memBesov_cutoffTempered_quantizeDistribution (ha : a.HasNearDiagonalKernel R)
    {ψ : 𝓓((⊤ : Opens (CoordinateSpace n)), ℂ)} {s : ℝ}
    (h : ∀ y ∈ Metric.cthickening R (tsupport ψ), T.IsLocallyMemBesovAt φ (s + m) p q y) :
    ((quantizeDistribution ha T).cutoffTempered ψ).MemBesov φ s p q := by
  obtain ⟨χ, hχ1, hχU⟩ :=
    TestFunction.exists_eventually_eq_one_tsupport_subset (n := ⊤) (𝕜 := ℂ) (Ω := ⊤)
      (ψ.hasCompactSupport.isCompact.cthickening (r := R))
      ((isOpen_setOf_isLocallyMemBesovAt φ _ p q T).mem_nhdsSet.2 h) (by simp)
  have hc := hasCompactSpatialSupport_smulLeft ψ.contDiff ψ.hasCompactSupport a
  have hca (x ξ : CoordinateSpace n) := coefficient_smulLeft ψ.contDiff a (x, ξ)
  rw [← quantizeTempered_cutoffTempered ha hc.isUniform hca
    (fun x hx ↦ hχ1.self_of_nhdsSet x hx) T]
  simpa using (memBesov_cutoffTempered_of_forall_isLocallyMemBesovAt
    fun y hy ↦ hχU hy).quantizeTempered hc.isUniform

/-! ### Systems -/

section Vector

variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]

/-- **Local elliptic regularity of properly supported systems on Besov spaces.** Let `a` be a
symbol of order `m` with values in `V →L[ℂ] W`, for finite-dimensional complex inner product spaces
`V` and `W`, whose quantization has kernel supported within distance `R` of the diagonal, and let
`a` have a formal left parametrix `b`, `1 ∼ ∑ₖ sharpTerm b a k`. If every component `ℓ ∘ Op(a) T`
of `Op(a) T` is `B^s_{p,q}` near `x`, for a `V`-valued distribution `T`, then every component
`ℓ ∘ T` of `T` is `B^{s + m}_{p,q}` near `x`, for all `1 ≤ p, q ≤ ∞`. -/
theorem isLocallyMemBesovAt_mapCLM_of_quantizeDistribution {a : Symbol n V W m}
    (ha : a.HasNearDiagonalKernel R) {b : Symbol n W V (-m)}
    (hab : IsAsymptoticSum (m := fun k : ℕ ↦ -m + m - k)
      (inclusion (by simp) (const (.id ℂ V))) (b.sharpTerm a))
    {T : 𝓓'((⊤ : Opens (CoordinateSpace n)), V)} {x : CoordinateSpace n} {s : ℝ}
    (h : ∀ ℓ : W →L[ℂ] ℂ, (mapCLM (ℓ.restrictScalars ℝ)
      (quantizeDistribution ha T)).IsLocallyMemBesovAt φ s p q x)
    (ℓ : V →L[ℂ] ℂ) :
    (mapCLM (ℓ.restrictScalars ℝ) T).IsLocallyMemBesovAt φ (s + m) p q x := by
  set bV := Module.finBasis ℂ V
  set bW := Module.finBasis ℂ W
  -- Interior regularity on the Besov scale places `φ₀ (c_j ∘ T)` in `B^{s + m}_{p,q}`.
  obtain ⟨φ₀, hφ₀x, hφ₀⟩ :=
    exists_eventually_eq_one_and_forall_cutoffTempered_of_quantizeDistribution bV bW ha
      (P := (·.MemBesov φ s p q)) (Q := (·.MemBesov φ (s + m) p q)) Filter.univ_mem
      (fun k ↦ (isLocallyMemBesovAt_iff.1 (h (bW.coord k).toContinuousLinearMap)).imp
        fun _ ⟨hU', _, hU's⟩ ↦ ⟨hU', hU's⟩)
      fun ψ _ _ _ hφSc hpa _ u hv _ ↦ (memBesov_smulLeftCLM_of_memBesov_quantizeSobolev hab hφSc
        (hasCompactSpatialSupport_smulLeft ψ.contDiff ψ.hasCompactSupport a) hpa u
        ((memBesov_iff_forall_postcomp_coord bW).2 hv)).postcomp _
  have hj (j : Fin (Module.finrank ℂ V)) :
      (mapCLM ((bV.coord j).toContinuousLinearMap.restrictScalars ℝ) T).IsLocallyMemBesovAt φ
        (s + m) p q x :=
    isLocallyMemBesovAt_iff_exists_memBesov_cutoffTempered.2 ⟨φ₀, hφ₀x, hφ₀ j⟩
  rw [mapCLM_eq_sum_basis bV]
  exact IsLocallyMemBesovAt.sum (mem_univ x) fun j _ ↦ (hj j).smul _

/-- **Local Schauder regularity of properly supported systems.** Let `a` be a symbol of order `m`
with values in `V →L[ℂ] W`, for finite-dimensional complex inner product spaces `V` and `W`, whose
quantization has kernel supported within distance `R` of the diagonal, let `a` have a formal left
parametrix `b`, `1 ∼ ∑ₖ sharpTerm b a k`, and let `0 < α < 1` and `k + m = l` for natural numbers
`k` and `l`. If every component `ℓ ∘ Op(a) T` of `Op(a) T` is a `C^{k,α}` function near `x`, for a
`V`-valued distribution `T`, then every component `ℓ ∘ T` of `T` is a `C^{l,α}` function near
`x`. -/
theorem isLocallyCkHolderAt_mapCLM_of_quantizeDistribution {a : Symbol n V W m}
    (ha : a.HasNearDiagonalKernel R) {b : Symbol n W V (-m)}
    (hab : IsAsymptoticSum (m := fun k : ℕ ↦ -m + m - k)
      (inclusion (by simp) (const (.id ℂ V))) (b.sharpTerm a))
    {k l : ℕ} {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α < 1) (hkl : (k : ℝ) + m = l)
    {T : 𝓓'((⊤ : Opens (CoordinateSpace n)), V)} {x : CoordinateSpace n}
    (h : ∀ ℓ : W →L[ℂ] ℂ, (mapCLM (ℓ.restrictScalars ℝ)
      (quantizeDistribution ha T)).IsLocallyCkHolderAt k α x)
    (ℓ : V →L[ℂ] ℂ) :
    (mapCLM (ℓ.restrictScalars ℝ) T).IsLocallyCkHolderAt l α x := by
  have hreg := isLocallyMemBesovAt_mapCLM_of_quantizeDistribution ha hab
    (fun ℓ' ↦ (h ℓ').isLocallyMemBesovAt default) ℓ
  rw [add_right_comm, hkl] at hreg
  exact hreg.isLocallyCkHolderAt hα0 hα1

end Vector

/-- **Local elliptic regularity of properly supported operators on Besov spaces.** Let `Op(a)`
have order `m` and kernel supported within distance `R` of the diagonal, and let `a` have a formal
left parametrix `b`, `1 ∼ ∑ₖ sharpTerm b a k`. If `Op(a) T` is `B^s_{p,q}` near `x` for a
distribution `T`, then `T` is `B^{s + m}_{p,q}` near `x`, for all `1 ≤ p, q ≤ ∞`. This is the
scalar case of `Distribution.isLocallyMemBesovAt_mapCLM_of_quantizeDistribution`. -/
theorem IsLocallyMemBesovAt.of_quantizeDistribution (ha : a.HasNearDiagonalKernel R)
    {b : Symbol n ℂ ℂ (-m)}
    (hab : IsAsymptoticSum (m := fun k : ℕ ↦ -m + m - k)
      (inclusion (by simp) (const (.id ℂ ℂ))) (b.sharpTerm a))
    {x : CoordinateSpace n} {s : ℝ}
    (h : (quantizeDistribution ha T).IsLocallyMemBesovAt φ s p q x) :
    T.IsLocallyMemBesovAt φ (s + m) p q x := by
  -- The components `ℓ ∘ S` of a complex distribution `S` are the multiples `ℓ 1 • S`.
  have h' := isLocallyMemBesovAt_mapCLM_of_quantizeDistribution ha hab
    (fun ℓ ↦ by rw [mapCLM_restrictScalars_eq_smul]; exact h.smul _) (.id ℂ ℂ)
  rwa [mapCLM_restrictScalars_eq_smul, ContinuousLinearMap.id_apply, one_smul] at h'

/-- **Local Schauder regularity of properly supported operators.** Let `Op(a)` have order `m` and
kernel supported within distance `R` of the diagonal, let `a` have a formal left parametrix `b`,
`1 ∼ ∑ₖ sharpTerm b a k`, and let `0 < α < 1` and `k + m = l` for natural numbers `k` and `l`. If
`Op(a) T` is a `C^{k,α}` function near `x` for a distribution `T`, then `T` is a `C^{l,α}` function
near `x`. -/
theorem IsLocallyCkHolderAt.of_quantizeDistribution (ha : a.HasNearDiagonalKernel R)
    {b : Symbol n ℂ ℂ (-m)}
    (hab : IsAsymptoticSum (m := fun k : ℕ ↦ -m + m - k)
      (inclusion (by simp) (const (.id ℂ ℂ))) (b.sharpTerm a))
    {k l : ℕ} {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α < 1) (hkl : (k : ℝ) + m = l)
    {x : CoordinateSpace n} (h : (quantizeDistribution ha T).IsLocallyCkHolderAt k α x) :
    T.IsLocallyCkHolderAt l α x := by
  have hreg := (h.isLocallyMemBesovAt default).of_quantizeDistribution ha hab
  rw [add_right_comm, hkl] at hreg
  exact hreg.isLocallyCkHolderAt hα0 hα1

end Distribution

namespace TauCeti

variable {n : ℕ} {m R : ℝ} {T : 𝓓'((⊤ : Opens (CoordinateSpace n)), ℂ)} {x : CoordinateSpace n}
  {s : ℝ} {φ : ContDiffBump (0 : CoordinateSpace n)} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]

/-- **Local Besov regularity for symbols elliptic above a radius.** If `a` is elliptic above some
radius and `Op(a)` has kernel supported within distance `R` of the diagonal, then
`Op(a) T ∈ B^s_{p,q}` near `x` implies `T ∈ B^{s + m}_{p,q}` near `x`. -/
theorem Symbol.IsEllipticAbove.isLocallyMemBesovAt_of_quantizeDistribution
    {a : Symbol n ℂ ℂ m} {R' : ℝ} (hell : a.IsEllipticAbove R') (ha : a.HasNearDiagonalKernel R)
    (h : (quantizeDistribution ha T).IsLocallyMemBesovAt φ s p q x) :
    T.IsLocallyMemBesovAt φ (s + m) p q x :=
  let ⟨_, hab, _⟩ := hell.exists_isAsymptoticSum_sharpTerm
  h.of_quantizeDistribution ha hab

/-- **Local Besov regularity for elliptic classical symbols.** If the classical symbol `a` is
elliptic and `Op(a)` has kernel supported within distance `R` of the diagonal, then
`Op(a) T ∈ B^s_{p,q}` near `x` implies `T ∈ B^{s + m}_{p,q}` near `x`. -/
theorem ClassicalSymbol.IsElliptic.isLocallyMemBesovAt_of_quantizeDistribution
    {a : ClassicalSymbol n ℂ ℂ m} (hell : a.IsElliptic) (ha : a.toSymbol.HasNearDiagonalKernel R)
    (h : (Symbol.quantizeDistribution ha T).IsLocallyMemBesovAt φ s p q x) :
    T.IsLocallyMemBesovAt φ (s + m) p q x :=
  let ⟨_, hab⟩ := hell.exists_isAsymptoticSum_sharpTerm_left
  h.of_quantizeDistribution ha hab

/-- **Properly supported operators shift local Besov regularity at each point.** If `Op(a)` has
order `m` and kernel supported within distance `R` of the diagonal, and the distribution `T` is
`B^s_{p,q}` near `x`, then `Op(a) T` is `B^{s - m}_{p,q}` near `x`. Unlike
`Distribution.memBesov_cutoffTempered_quantizeDistribution`, no regularity of `T` away from `x` is
assumed: `Op(a)` is pseudolocal (`TauCeti.Symbol.singularSupport_quantizeDistribution_subset`). -/
theorem Symbol.isLocallyMemBesovAt_quantizeDistribution {a : Symbol n ℂ ℂ m}
    (ha : a.HasNearDiagonalKernel R) (h : T.IsLocallyMemBesovAt φ s p q x) :
    (quantizeDistribution ha T).IsLocallyMemBesovAt φ (s - m) p q x :=
  quantizeDistribution_of_forall_cutoffTempered ha (fun _ _ ↦ .add)
    (fun _ ↦ Distribution.isLocallyMemBesovAt_of_notMem_singularSupport trivial)
    (Distribution.isOpen_setOf_isLocallyMemBesovAt φ s p q T) h fun χ hχ ↦
      -- The cut-off `χ T` lies in `B^s_{p,q}`, so `Op(a) (χ T)` is `B^{s - m}_{p,q}` everywhere.
      Distribution.isLocallyMemBesovAt_iff.2 ⟨univ, Filter.univ_mem, fun _ _ ↦ trivial, fun _ _ ↦
        Distribution.memBesov_cutoffTempered_quantizeDistribution ha fun _ _ ↦ by
          rw [sub_add_cancel]
          exact (Distribution.memBesov_cutoffTempered_of_forall_isLocallyMemBesovAt
            fun _ hz ↦ hχ hz).isLocallyMemBesovAt_toDistribution trivial⟩

/-- **The transpose of a properly supported operator shifts local Besov regularity.** Let `T` be a
distribution on `ℝⁿ` and `a` a scalar symbol of order `m` whose quantization has kernel supported
within distance `R` of the diagonal. The transpose `φ ↦ T (Re (Op(a) φ))` of the real part of
`Op(a)` is a distribution `D`, which is `B^{s - m}_{p,q}` near every point near which `T` is
`B^s_{p,q}`. Indeed `D` is the average of the quantization on distributions of the adjoint symbol,
of order `m`, applied to `T` and of the conjugate of the same quantization applied to the conjugate
of `T` (`TauCeti.Symbol.smul_add_apply_eq_re_quantizeTestFunctionCLM`). -/
theorem Symbol.exists_forall_apply_eq_re_quantizeTestFunctionCLM_and_isLocallyMemBesovAt
    {a : Symbol n ℂ ℂ m} (ha : a.HasNearDiagonalKernel R)
    (T : 𝓓'((⊤ : Opens (CoordinateSpace n)), ℂ)) :
    ∃ D : 𝓓'((⊤ : Opens (CoordinateSpace n)), ℂ),
      (∀ φ', D φ' = T (TestFunction.postcompCLM (𝕜 := ℝ) Complex.reCLM
        (quantizeTestFunctionCLM ha (TestFunction.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM φ')))) ∧
      ∀ (φ : ContDiffBump (0 : CoordinateSpace n)) (s : ℝ) (p q : ℝ≥0∞) [Fact (1 ≤ p)]
        [Fact (1 ≤ q)] (x : CoordinateSpace n), T.IsLocallyMemBesovAt φ s p q x →
          D.IsLocallyMemBesovAt φ (s - m) p q x :=
  let ⟨D, hD, h⟩ := exists_forall_apply_eq_re_quantizeTestFunctionCLM_and_imp ha T
  ⟨D, hD, fun φ s p q _ _ x hT ↦ h (P := (·.IsLocallyMemBesovAt φ s p q x))
    (Q := (·.IsLocallyMemBesovAt φ (s - m) p q x)) (isLocallyMemBesovAt_quantizeDistribution ·)
    Distribution.isLocallyMemBesovAt_conj_iff.2 Distribution.isLocallyMemBesovAt_conj_iff.2 .add
    (fun c _ h ↦ h.smul c) hT⟩

variable {k l : ℕ} {α : ℝ≥0}

/-- **Local Schauder regularity for symbols elliptic above a radius.** If `a` is elliptic above
some radius, `Op(a)` has kernel supported within distance `R` of the diagonal, `0 < α < 1` and
`k + m = l` for natural numbers `k` and `l`, then `Op(a) T ∈ C^{k,α}` near `x` implies
`T ∈ C^{l,α}` near `x`. -/
theorem Symbol.IsEllipticAbove.isLocallyCkHolderAt_of_quantizeDistribution
    {a : Symbol n ℂ ℂ m} {R' : ℝ} (hell : a.IsEllipticAbove R') (ha : a.HasNearDiagonalKernel R)
    (hα0 : 0 < α) (hα1 : α < 1) (hkl : (k : ℝ) + m = l)
    (h : (quantizeDistribution ha T).IsLocallyCkHolderAt k α x) : T.IsLocallyCkHolderAt l α x :=
  let ⟨_, hab, _⟩ := hell.exists_isAsymptoticSum_sharpTerm
  h.of_quantizeDistribution ha hab hα0 hα1 hkl

/-- **Local Schauder regularity for elliptic classical symbols.** If the classical symbol `a` is
elliptic, `Op(a)` has kernel supported within distance `R` of the diagonal, `0 < α < 1` and
`k + m = l` for natural numbers `k` and `l`, then `Op(a) T ∈ C^{k,α}` near `x` implies
`T ∈ C^{l,α}` near `x`. -/
theorem ClassicalSymbol.IsElliptic.isLocallyCkHolderAt_of_quantizeDistribution
    {a : ClassicalSymbol n ℂ ℂ m} (hell : a.IsElliptic) (ha : a.toSymbol.HasNearDiagonalKernel R)
    (hα0 : 0 < α) (hα1 : α < 1) (hkl : (k : ℝ) + m = l)
    (h : (Symbol.quantizeDistribution ha T).IsLocallyCkHolderAt k α x) :
    T.IsLocallyCkHolderAt l α x :=
  let ⟨_, hab⟩ := hell.exists_isAsymptoticSum_sharpTerm_left
  h.of_quantizeDistribution ha hab hα0 hα1 hkl

section Vector

variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  {T : 𝓓'((⊤ : Opens (CoordinateSpace n)), V)}

/-- **Properly supported systems shift local Besov regularity at each point.** Let `a` be a symbol
of order `m` with values in `V →L[ℂ] W`, for finite-dimensional complex inner product spaces `V`
and `W`, whose quantization has kernel supported within distance `R` of the diagonal. If every
component `ℓ ∘ T` of a `V`-valued distribution `T` is `B^s_{p,q}` near `x`, then every component
`ℓ ∘ Op(a) T` of `Op(a) T` is `B^{s - m}_{p,q}` near `x`. For `p = q = ∞` this is the order shift
on the Hölder–Zygmund scale. -/
theorem Symbol.isLocallyMemBesovAt_mapCLM_quantizeDistribution {a : Symbol n V W m}
    (ha : a.HasNearDiagonalKernel R)
    (h : ∀ ℓ : V →L[ℂ] ℂ,
      (Distribution.mapCLM (ℓ.restrictScalars ℝ) T).IsLocallyMemBesovAt φ s p q x)
    (ℓ : W →L[ℂ] ℂ) :
    (Distribution.mapCLM (ℓ.restrictScalars ℝ)
      (quantizeDistribution ha T)).IsLocallyMemBesovAt φ (s - m) p q x := by
  -- Each component of `Op(a) T` is a sum of scalar operators applied to components of `T`.
  rw [mapCLM_quantizeDistribution_eq_sum ha (Module.finBasis ℂ V) ℓ]
  exact Distribution.IsLocallyMemBesovAt.sum (mem_univ x) fun j _ ↦
    isLocallyMemBesovAt_quantizeDistribution _ (h _)

/-- **Local Besov regularity for systems elliptic above a radius.** If the matrix-valued symbol `a`
is elliptic above some radius and `Op(a)` has kernel supported within distance `R` of the diagonal,
then for a `V`-valued distribution `T` whose components `ℓ ∘ Op(a) T` are all `B^s_{p,q}` near `x`,
every component `ℓ ∘ T` is `B^{s + m}_{p,q}` near `x`. -/
theorem Symbol.IsEllipticAbove.isLocallyMemBesovAt_mapCLM_of_quantizeDistribution
    {a : Symbol n V W m} {R' : ℝ} (hell : a.IsEllipticAbove R') (ha : a.HasNearDiagonalKernel R)
    (h : ∀ ℓ : W →L[ℂ] ℂ, (Distribution.mapCLM (ℓ.restrictScalars ℝ)
      (quantizeDistribution ha T)).IsLocallyMemBesovAt φ s p q x)
    (ℓ : V →L[ℂ] ℂ) :
    (Distribution.mapCLM (ℓ.restrictScalars ℝ) T).IsLocallyMemBesovAt φ (s + m) p q x :=
  let ⟨_, hab, _⟩ := hell.exists_isAsymptoticSum_sharpTerm
  Distribution.isLocallyMemBesovAt_mapCLM_of_quantizeDistribution ha hab h ℓ

/-- **Local Besov regularity for elliptic classical systems.** If the matrix-valued classical
symbol `a` is elliptic and `Op(a)` has kernel supported within distance `R` of the diagonal, then
for a `V`-valued distribution `T` whose components `ℓ ∘ Op(a) T` are all `B^s_{p,q}` near `x`,
every component `ℓ ∘ T` is `B^{s + m}_{p,q}` near `x`. -/
theorem ClassicalSymbol.IsElliptic.isLocallyMemBesovAt_mapCLM_of_quantizeDistribution
    {a : ClassicalSymbol n V W m} (hell : a.IsElliptic) (ha : a.toSymbol.HasNearDiagonalKernel R)
    (h : ∀ ℓ : W →L[ℂ] ℂ, (Distribution.mapCLM (ℓ.restrictScalars ℝ)
      (Symbol.quantizeDistribution ha T)).IsLocallyMemBesovAt φ s p q x)
    (ℓ : V →L[ℂ] ℂ) :
    (Distribution.mapCLM (ℓ.restrictScalars ℝ) T).IsLocallyMemBesovAt φ (s + m) p q x :=
  let ⟨_, hab⟩ := hell.exists_isAsymptoticSum_sharpTerm_left
  Distribution.isLocallyMemBesovAt_mapCLM_of_quantizeDistribution ha hab h ℓ

/-- **Local Schauder regularity for systems elliptic above a radius.** If the matrix-valued symbol
`a` is elliptic above some radius, `Op(a)` has kernel supported within distance `R` of the diagonal,
`0 < α < 1` and `k + m = l` for natural numbers `k` and `l`, then for a `V`-valued distribution `T`
whose components `ℓ ∘ Op(a) T` are all `C^{k,α}` near `x`, every component `ℓ ∘ T` is `C^{l,α}`
near `x`. -/
theorem Symbol.IsEllipticAbove.isLocallyCkHolderAt_mapCLM_of_quantizeDistribution
    {a : Symbol n V W m} {R' : ℝ} (hell : a.IsEllipticAbove R') (ha : a.HasNearDiagonalKernel R)
    (hα0 : 0 < α) (hα1 : α < 1) (hkl : (k : ℝ) + m = l)
    (h : ∀ ℓ : W →L[ℂ] ℂ, (Distribution.mapCLM (ℓ.restrictScalars ℝ)
      (quantizeDistribution ha T)).IsLocallyCkHolderAt k α x)
    (ℓ : V →L[ℂ] ℂ) : (Distribution.mapCLM (ℓ.restrictScalars ℝ) T).IsLocallyCkHolderAt l α x :=
  let ⟨_, hab, _⟩ := hell.exists_isAsymptoticSum_sharpTerm
  Distribution.isLocallyCkHolderAt_mapCLM_of_quantizeDistribution ha hab hα0 hα1 hkl h ℓ

/-- **Local Schauder regularity for elliptic classical systems.** If the matrix-valued classical
symbol `a` is elliptic, `Op(a)` has kernel supported within distance `R` of the diagonal,
`0 < α < 1` and `k + m = l` for natural numbers `k` and `l`, then for a `V`-valued distribution `T`
whose components `ℓ ∘ Op(a) T` are all `C^{k,α}` near `x`, every component `ℓ ∘ T` is `C^{l,α}`
near `x`. -/
theorem ClassicalSymbol.IsElliptic.isLocallyCkHolderAt_mapCLM_of_quantizeDistribution
    {a : ClassicalSymbol n V W m} (hell : a.IsElliptic) (ha : a.toSymbol.HasNearDiagonalKernel R)
    (hα0 : 0 < α) (hα1 : α < 1) (hkl : (k : ℝ) + m = l)
    (h : ∀ ℓ : W →L[ℂ] ℂ, (Distribution.mapCLM (ℓ.restrictScalars ℝ)
      (Symbol.quantizeDistribution ha T)).IsLocallyCkHolderAt k α x)
    (ℓ : V →L[ℂ] ℂ) : (Distribution.mapCLM (ℓ.restrictScalars ℝ) T).IsLocallyCkHolderAt l α x :=
  let ⟨_, hab⟩ := hell.exists_isAsymptoticSum_sharpTerm_left
  Distribution.isLocallyCkHolderAt_mapCLM_of_quantizeDistribution ha hab hα0 hα1 hkl h ℓ

end Vector

end TauCeti

namespace Distribution

open TauCeti TauCeti.Symbol

variable {n : ℕ} {m R : ℝ} {a : Symbol n ℂ ℂ m} {T : 𝓓'((⊤ : Opens (CoordinateSpace n)), ℂ)}

/-- **Properly supported operators map `C^{l,α}` locally to `C^{k,α}`.** Let `Op(a)` have order
`m` and kernel supported within distance `R` of the diagonal, and let `0 < α < 1` and `k + m = l`
for natural numbers `k` and `l`. If `T` is a `C^{l,α}` function near `x`, then `Op(a) T` is a
`C^{k,α}` function near `x`. No regularity of `T` away from `x` is needed. -/
theorem isLocallyCkHolderAt_quantizeDistribution (ha : a.HasNearDiagonalKernel R) {k l : ℕ}
    {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α < 1) (hkl : (k : ℝ) + m = l) {x : CoordinateSpace n}
    (h : T.IsLocallyCkHolderAt l α x) :
    (quantizeDistribution ha T).IsLocallyCkHolderAt k α x := by
  have hB := Symbol.isLocallyMemBesovAt_quantizeDistribution ha (h.isLocallyMemBesovAt default)
  rw [← hkl, add_right_comm, add_sub_cancel_right] at hB
  exact hB.isLocallyCkHolderAt hα0 hα1

/-- **Properly supported systems map `C^{l,α}` locally to `C^{k,α}`.** Let `a` be a symbol of order
`m` with values in `V →L[ℂ] W`, for finite-dimensional complex inner product spaces `V` and `W`,
whose quantization has kernel supported within distance `R` of the diagonal, and let `0 < α < 1`
and `k + m = l` for natural numbers `k` and `l`. If every component `ℓ ∘ T` of a `V`-valued
distribution `T` is a `C^{l,α}` function near `x`, then every component `ℓ ∘ Op(a) T` of `Op(a) T`
is a `C^{k,α}` function near `x`. -/
theorem isLocallyCkHolderAt_mapCLM_quantizeDistribution {V W : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [FiniteDimensional ℂ W] {a : Symbol n V W m} (ha : a.HasNearDiagonalKernel R) {k l : ℕ}
    {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α < 1) (hkl : (k : ℝ) + m = l)
    {T : 𝓓'((⊤ : Opens (CoordinateSpace n)), V)} {x : CoordinateSpace n}
    (h : ∀ ℓ : V →L[ℂ] ℂ, (mapCLM (ℓ.restrictScalars ℝ) T).IsLocallyCkHolderAt l α x)
    (ℓ : W →L[ℂ] ℂ) :
    (mapCLM (ℓ.restrictScalars ℝ) (quantizeDistribution ha T)).IsLocallyCkHolderAt k α x := by
  have hB := Symbol.isLocallyMemBesovAt_mapCLM_quantizeDistribution ha
    (fun ℓ' ↦ (h ℓ').isLocallyMemBesovAt default) ℓ (p := ∞) (q := ∞)
  rw [← hkl, add_right_comm, add_sub_cancel_right] at hB
  exact hB.isLocallyCkHolderAt hα0 hα1

end Distribution
