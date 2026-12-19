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
* **Systems.** Both statements hold for symbols with values in `V →L[ℂ] W`, for finite-dimensional
  complex inner product spaces `V` and `W`, acting on `V`-valued distributions, which are `H^{s,p}`
  near `x` when each of their components `ℓ ∘ T` is. In a local frame, an operator between vector
  bundles has such a symbol. The local mapping
  (`TauCeti.Symbol.isLocallyMemSobolevAt_mapCLM_quantizeDistribution`) holds entry by entry. The
  local elliptic regularity
  (`Distribution.isLocallyMemSobolevAt_mapCLM_of_quantizeDistribution`, with the corollaries
  `TauCeti.Symbol.IsEllipticAbove.isLocallyMemSobolevAt_mapCLM_of_quantizeDistribution` and
  `TauCeti.ClassicalSymbol.IsElliptic.isLocallyMemSobolevAt_mapCLM_of_quantizeDistribution`) does
  not, since a component of `Op(a) T` involves every component of `T`; the scalar statement is its
  case `V = W = ℂ`.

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
tempered distributions (`TemperedDistribution.MemSobolev.quantizeTempered`). The regularity follows
as on the Besov scale (`TauCeti.Analysis.Pseudodifferential.ProperSupport.Besov`): some
`u ∈ H^r(ℝⁿ; V)` has the cut-off components of `T` as coordinates, and interior regularity of
systems on `H^{s,p}`
(`TauCeti.Symbol.memSobolev_smulLeftCLM_of_memSobolev_quantizeSobolev_of_one_lt`) applies to it.
The order `r` plays no role, since the remainder of the local parametrix is smoothing.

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
  obtain ⟨χ, hχ1, hχU⟩ :=
    TestFunction.exists_eventually_eq_one_tsupport_subset (n := ⊤) (𝕜 := ℂ) (Ω := ⊤)
      (ψ.hasCompactSupport.isCompact.cthickening (r := R))
      ((isOpen_setOf_isLocallyMemSobolevAt _ p T).mem_nhdsSet.2 h) (by simp)
  have hc := hasCompactSpatialSupport_smulLeft ψ.contDiff ψ.hasCompactSupport a
  have hca (x ξ : CoordinateSpace n) := coefficient_smulLeft ψ.contDiff a (x, ξ)
  rw [← quantizeTempered_cutoffTempered ha hc.isUniform hca
    (fun x hx ↦ hχ1.self_of_nhdsSet x hx) T]
  simpa using (memSobolev_cutoffTempered_of_forall_isLocallyMemSobolevAt
    fun y hy ↦ hχU hy).quantizeTempered (hc.hasBesselPotentialSpaceExtension hp hp_top) hp_top

/-! ### Systems -/

section Vector

variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]

/-- **Local elliptic regularity of properly supported systems on `H^{s,p}`.** Let `1 < p < ∞`, let
`a` be a symbol of order `m` with values in `V →L[ℂ] W`, for finite-dimensional complex inner
product spaces `V` and `W`, whose quantization has kernel supported within distance `R` of the
diagonal, and let `a` have a formal left parametrix `b`, `1 ∼ ∑ₖ sharpTerm b a k`. If every
component `ℓ ∘ Op(a) T` of `Op(a) T` is `H^{s,p}` near `x`, for a `V`-valued distribution `T`, then
every component `ℓ ∘ T` of `T` is `H^{s + m,p}` near `x`. -/
theorem isLocallyMemSobolevAt_mapCLM_of_quantizeDistribution {a : Symbol n V W m}
    (ha : a.HasNearDiagonalKernel R) {b : Symbol n W V (-m)}
    (hab : IsAsymptoticSum (m := fun k : ℕ ↦ -m + m - k)
      (inclusion (by simp) (const (.id ℂ V))) (b.sharpTerm a))
    (hp : 1 < p) (hp_top : p ≠ (∞ : ℝ≥0∞)) {T : 𝓓'((⊤ : Opens (CoordinateSpace n)), V)}
    {x : CoordinateSpace n} {s : ℝ}
    (h : ∀ ℓ : W →L[ℂ] ℂ, (mapCLM (ℓ.restrictScalars ℝ)
      (quantizeDistribution ha T)).IsLocallyMemSobolevAt s p x)
    (ℓ : V →L[ℂ] ℂ) :
    (mapCLM (ℓ.restrictScalars ℝ) T).IsLocallyMemSobolevAt (s + m) p x := by
  set bV := Module.finBasis ℂ V
  set bW := Module.finBasis ℂ W
  -- Interior regularity on `H^{s,p}` places `φ₀ (c_j ∘ T)` in `H^{s + m,p}`.
  obtain ⟨φ₀, hφ₀x, hφ₀⟩ :=
    exists_eventually_eq_one_and_forall_cutoffTempered_of_quantizeDistribution bV bW ha
      (P := (·.MemSobolev s p)) (Q := (·.MemSobolev (s + m) p)) Filter.univ_mem
      (fun k ↦ (isLocallyMemSobolevAt_iff.1 (h (bW.coord k).toContinuousLinearMap)).imp
        fun _ ⟨hU', _, hU's⟩ ↦ ⟨hU', hU's⟩)
      fun ψ _ _ _ hφSc hpa _ u hv _ ↦
        (memSobolev_smulLeftCLM_of_memSobolev_quantizeSobolev_of_one_lt hab hφSc
          (hasCompactSpatialSupport_smulLeft ψ.contDiff ψ.hasCompactSupport a) hpa hp hp_top u
          ((memSobolev_iff_forall_postcomp_coord bW).2 hv)).postcomp _
  have hj (j : Fin (Module.finrank ℂ V)) :
      (mapCLM ((bV.coord j).toContinuousLinearMap.restrictScalars ℝ) T).IsLocallyMemSobolevAt
        (s + m) p x :=
    (isLocallyMemSobolevAt_iff_exists_memSobolev_cutoffTempered hp hp_top).2
      ⟨φ₀, by simp [hφ₀x.self_of_nhds], hφ₀ j⟩
  rw [mapCLM_eq_sum_basis bV]
  exact IsLocallyMemSobolevAt.sum (mem_univ x) fun j _ ↦ (hj j).smul _

end Vector

/-- **Local elliptic regularity of properly supported operators on `H^{s,p}`.** Let `Op(a)` have
order `m` and kernel supported within distance `R` of the diagonal, let `a` have a formal left
parametrix `b`, `1 ∼ ∑ₖ sharpTerm b a k`, and let `1 < p < ∞`. If `Op(a) T` is `H^{s,p}` near `x`
for a distribution `T`, then `T` is `H^{s + m,p}` near `x`. This is the scalar case of
`Distribution.isLocallyMemSobolevAt_mapCLM_of_quantizeDistribution`. -/
theorem IsLocallyMemSobolevAt.of_quantizeDistribution (ha : a.HasNearDiagonalKernel R)
    {b : Symbol n ℂ ℂ (-m)}
    (hab : IsAsymptoticSum (m := fun k : ℕ ↦ -m + m - k)
      (inclusion (by simp) (const (.id ℂ ℂ))) (b.sharpTerm a))
    (hp : 1 < p) (hp_top : p ≠ (∞ : ℝ≥0∞)) {x : CoordinateSpace n} {s : ℝ}
    (h : (quantizeDistribution ha T).IsLocallyMemSobolevAt s p x) :
    T.IsLocallyMemSobolevAt (s + m) p x := by
  -- The components `ℓ ∘ S` of a complex distribution `S` are the multiples `ℓ 1 • S`.
  have h' := isLocallyMemSobolevAt_mapCLM_of_quantizeDistribution ha hab hp hp_top
    (fun ℓ ↦ by rw [mapCLM_restrictScalars_eq_smul]; exact h.smul _) (.id ℂ ℂ)
  rwa [mapCLM_restrictScalars_eq_smul, ContinuousLinearMap.id_apply, one_smul] at h'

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
    (quantizeDistribution ha T).IsLocallyMemSobolevAt (s - m) p x :=
  quantizeDistribution_of_forall_cutoffTempered ha (fun _ _ ↦ .add)
    (fun _ ↦ Distribution.isLocallyMemSobolevAt_of_notMem_singularSupport trivial)
    (Distribution.isOpen_setOf_isLocallyMemSobolevAt s p T) h fun χ hχ ↦
      -- The cut-off `χ T` lies in `H^{s,p}`, so `Op(a) (χ T)` is `H^{s - m,p}` everywhere.
      Distribution.isLocallyMemSobolevAt_iff.2 ⟨univ, Filter.univ_mem, fun _ _ ↦ trivial, fun _ _ ↦
        Distribution.memSobolev_cutoffTempered_quantizeDistribution_of_forall_isLocallyMemSobolevAt
          ha hp hp_top fun _ _ ↦ by
            rw [sub_add_cancel]
            exact (Distribution.memSobolev_cutoffTempered_of_forall_isLocallyMemSobolevAt
              fun _ hz ↦ hχ hz).isLocallyMemSobolevAt_toDistribution hp hp_top trivial⟩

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
  let ⟨D, hD, h⟩ := exists_forall_apply_eq_re_quantizeTestFunctionCLM_and_imp ha T
  ⟨D, hD, fun s p _ hp hp_top x hT ↦ h (P := (·.IsLocallyMemSobolevAt s p x))
    (Q := (·.IsLocallyMemSobolevAt (s - m) p x))
    (isLocallyMemSobolevAt_quantizeDistribution · hp hp_top)
    Distribution.isLocallyMemSobolevAt_conj_iff.2 Distribution.isLocallyMemSobolevAt_conj_iff.2
    .add (fun c _ h ↦ h.smul c) hT⟩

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

section Vector

variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  {T : 𝓓'((⊤ : Opens (CoordinateSpace n)), V)}

/-- **Properly supported systems shift local `H^{s,p}` regularity at each point.** Let `1 < p < ∞`
and let `a` be a symbol of order `m` with values in `V →L[ℂ] W`, for finite-dimensional complex
inner product spaces `V` and `W`, whose quantization has kernel supported within distance `R` of
the diagonal. If every component `ℓ ∘ T` of a `V`-valued distribution `T` is `H^{s,p}` near `x`,
then every component `ℓ ∘ Op(a) T` of `Op(a) T` is `H^{s - m,p}` near `x`. -/
theorem Symbol.isLocallyMemSobolevAt_mapCLM_quantizeDistribution {a : Symbol n V W m}
    (ha : a.HasNearDiagonalKernel R) (hp : 1 < p) (hp_top : p ≠ (∞ : ℝ≥0∞))
    (h : ∀ ℓ : V →L[ℂ] ℂ, (Distribution.mapCLM (ℓ.restrictScalars ℝ) T).IsLocallyMemSobolevAt s p x)
    (ℓ : W →L[ℂ] ℂ) :
    (Distribution.mapCLM (ℓ.restrictScalars ℝ)
      (quantizeDistribution ha T)).IsLocallyMemSobolevAt (s - m) p x := by
  -- Each component of `Op(a) T` is a sum of scalar operators applied to components of `T`.
  rw [mapCLM_quantizeDistribution_eq_sum ha (Module.finBasis ℂ V) ℓ]
  exact Distribution.IsLocallyMemSobolevAt.sum (mem_univ x) fun j _ ↦
    isLocallyMemSobolevAt_quantizeDistribution _ hp hp_top (h _)

/-- **Local `H^{s,p}` regularity for systems elliptic above a radius.** If the matrix-valued symbol
`a` is elliptic above some radius, `Op(a)` has kernel supported within distance `R` of the diagonal
and `1 < p < ∞`, then for a `V`-valued distribution `T` whose components `ℓ ∘ Op(a) T` are all
`H^{s,p}` near `x`, every component `ℓ ∘ T` is `H^{s + m,p}` near `x`. -/
theorem Symbol.IsEllipticAbove.isLocallyMemSobolevAt_mapCLM_of_quantizeDistribution
    {a : Symbol n V W m} {R' : ℝ} (hell : a.IsEllipticAbove R') (ha : a.HasNearDiagonalKernel R)
    (hp : 1 < p) (hp_top : p ≠ (∞ : ℝ≥0∞))
    (h : ∀ ℓ : W →L[ℂ] ℂ, (Distribution.mapCLM (ℓ.restrictScalars ℝ)
      (quantizeDistribution ha T)).IsLocallyMemSobolevAt s p x)
    (ℓ : V →L[ℂ] ℂ) :
    (Distribution.mapCLM (ℓ.restrictScalars ℝ) T).IsLocallyMemSobolevAt (s + m) p x :=
  let ⟨_, hab, _⟩ := hell.exists_isAsymptoticSum_sharpTerm
  Distribution.isLocallyMemSobolevAt_mapCLM_of_quantizeDistribution ha hab hp hp_top h ℓ

/-- **Local `H^{s,p}` regularity for elliptic classical systems.** If the matrix-valued classical
symbol `a` is elliptic, `Op(a)` has kernel supported within distance `R` of the diagonal and
`1 < p < ∞`, then for a `V`-valued distribution `T` whose components `ℓ ∘ Op(a) T` are all
`H^{s,p}` near `x`, every component `ℓ ∘ T` is `H^{s + m,p}` near `x`. -/
theorem ClassicalSymbol.IsElliptic.isLocallyMemSobolevAt_mapCLM_of_quantizeDistribution
    {a : ClassicalSymbol n V W m} (hell : a.IsElliptic) (ha : a.toSymbol.HasNearDiagonalKernel R)
    (hp : 1 < p) (hp_top : p ≠ (∞ : ℝ≥0∞))
    (h : ∀ ℓ : W →L[ℂ] ℂ, (Distribution.mapCLM (ℓ.restrictScalars ℝ)
      (Symbol.quantizeDistribution ha T)).IsLocallyMemSobolevAt s p x)
    (ℓ : V →L[ℂ] ℂ) :
    (Distribution.mapCLM (ℓ.restrictScalars ℝ) T).IsLocallyMemSobolevAt (s + m) p x :=
  let ⟨_, hab⟩ := hell.exists_isAsymptoticSum_sharpTerm_left
  Distribution.isLocallyMemSobolevAt_mapCLM_of_quantizeDistribution ha hab hp hp_top h ℓ

end Vector

end TauCeti
