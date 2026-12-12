/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Holder.Zygmund.Basic
public import TauCeti.Analysis.Pseudodifferential.ProperSupport.EllipticRegularity
import TauCeti.Analysis.FunctionalSpaces.BesovSpace.Embedding
import TauCeti.Analysis.Pseudodifferential.InteriorRegularity
import TauCeti.Analysis.Pseudodifferential.ProperSupport.Besov

/-!
# Interior elliptic estimates for properly supported operators on distributions

Let `a` be a scalar symbol of order `m` on `ℝⁿ` whose quantization has kernel supported within
distance `R` of the diagonal (`TauCeti.Symbol.HasNearDiagonalKernel a R`), so that `Op(a)` acts on
all distributions `T ∈ 𝓓'(ℝⁿ)` (`TauCeti.Symbol.quantizeDistribution`), and let `a` have a formal
left parametrix `b`, `1 ∼ ∑ₖ sharpTerm b a k`. Let `φ`, `ψ` and `χ` be test functions with `ψ = 1`
near the support of `φ` and `χ = 1` on the closed `R`-neighbourhood of the support of `ψ`. This
file proves the **interior elliptic estimate on distributions**: for `1 < p < ∞` and all real `r`
and `s` there is a constant `C` with

`‖φ T‖_{H^{s + m,p}} ≤ C (‖ψ Op(a) T‖_{H^{s,p}} + ‖χ T‖_{H^{r,p}})`

for every distribution `T` with `χ T ∈ H^{r,p}` and `ψ Op(a) T ∈ H^{s,p}`
(`exists_norm_le_of_toDistr_eq_cutoffTempered_quantizeDistribution` in the namespace
`TauCeti.Symbol.HasNearDiagonalKernel`); under these hypotheses `φ T` does lie in `H^{s + m,p}`
(`memSobolev_cutoffTempered_of_memSobolev_cutoffTempered_quantizeDistribution` in the same
namespace). The constant depends on `a`, the cutoffs, `p`, `r` and `s`, not on `T`. The
lower-order term is the `H^{r,p}` norm of `χ T` for any order `r` at which it is finite, and every
cut-off distribution `χ T` lies in some `H^{r,p}`
(`Distribution.exists_memSobolev_cutoffTempered_of_one_lt`). So `T` is an arbitrary
distribution, with no a priori Sobolev regularity: this is the quantitative form of local elliptic
regularity (`Distribution.IsLocallyMemSobolevAt.of_quantizeDistribution`). For `p = 2` it is the
estimate on the Sobolev scale `H^s`.

The estimate holds for **systems** as well
(`exists_norm_le_of_forall_postcomp_eq_cutoffTempered_quantizeDistribution` in the namespace
`TauCeti.Symbol.HasNearDiagonalKernel`). For a symbol `a` with values in `V →L[ℂ] W`, with `V` and
`W` finite-dimensional complex inner product spaces, and a `V`-valued distribution `T`, the
cut-off distributions are read in bases `(e_j)` of `V` and `(e'_k)` of `W` with dual bases
`(c_j)` and `(c'_k)`: `u ∈ H^{r,p}(ℝⁿ; V)` has the coordinates `χ (c_j ∘ T)`,
`f ∈ H^{s,p}(ℝⁿ; W)` the coordinates `ψ (c'_k ∘ Op(a) T)` and `v ∈ H^{s + m,p}(ℝⁿ; V)` the
coordinates `φ (c_j ∘ T)`, and then `‖v‖ ≤ C (‖f‖ + ‖u‖)`. In a local frame an operator between
vector bundles has such a symbol, so this is the interior estimate of an elliptic operator between
bundles, read in a chart, on distributional sections. Every elliptic classical symbol has a formal
left parametrix (`TauCeti.ClassicalSymbol.IsElliptic.exists_isAsymptoticSum_sharpTerm_left`),
which gives the two estimates of the same names in the namespace
`TauCeti.ClassicalSymbol.IsElliptic`.

The same estimate holds on the inhomogeneous **Besov scale** `B^s_{p,q}`, for all
`1 ≤ p, q ≤ ∞` and a fixed Littlewood–Paley bump `β`: for all real `r` and `s` there is `C` with

`‖φ T‖_{B^{s + m}_{p,q}} ≤ C (‖ψ Op(a) T‖_{B^s_{p,q}} + ‖χ T‖_{B^r_{p,q}})`

for every scalar distribution `T` with `χ T ∈ B^r_{p,q}` and `ψ Op(a) T ∈ B^s_{p,q}`
(`exists_norm_besov_le_of_toDistr_eq_cutoffTempered_quantizeDistribution` in the namespace
`TauCeti.Symbol.HasNearDiagonalKernel`). Under the second hypothesis alone `φ T` lies in
`B^{s + m}_{p,q}` (`memBesov_cutoffTempered_of_memBesov_cutoffTempered_quantizeDistribution` in the
same namespace, from `Distribution.IsLocallyMemBesovAt.of_quantizeDistribution`), and for `p > 1`
every cut-off distribution `χ T` lies in some `B^r_{p,q}`
(`Distribution.exists_memBesov_cutoffTempered`). For `p = q = ∞` this is the estimate on the
Hölder–Zygmund scale `𝒞^s`, and at non-integer orders it is the **interior Schauder estimate**: for
`0 < α < 1` and natural numbers `k`, `l` with `k + m = l`,

`‖φ T‖_{C^{l,α}} ≤ C (‖ψ Op(a) T‖_{C^{k,α}} + ‖χ T‖_{𝒞^r})`

for every distribution `T` such that `ψ Op(a) T` and `φ T` are bounded Hölder functions of these
classes (`TauCeti.CkHolderSpace`) and `χ T ∈ 𝒞^r`
(`exists_norm_ckHolderSpace_le_of_toLpTop_eq_cutoffTempered_quantizeDistribution` in the same
namespace), since `𝒞^{k + α}` is the space of such functions
(`TauCeti.BesovSpace.ckHolderSpaceEquiv`). Both estimates hold for elliptic classical symbols, in
the namespace `TauCeti.ClassicalSymbol.IsElliptic`.

The Besov and Schauder estimates hold for **systems** as well, read in coordinates as on the
`H^{s,p}` scale
(`exists_norm_besov_le_of_forall_postcomp_eq_cutoffTempered_quantizeDistribution` and
`exists_norm_ckHolderSpace_le_of_forall_postcomp_eq_cutoffTempered_quantizeDistribution` in the
namespace `TauCeti.Symbol.HasNearDiagonalKernel`): for a symbol `a` with values in `V →L[ℂ] W` and a
`V`-valued distribution `T`, if `u ∈ B^r_{p,q}(ℝⁿ; V)` has the coordinates `χ (c_j ∘ T)`,
`f ∈ B^s_{p,q}(ℝⁿ; W)` the coordinates `ψ (c'_k ∘ Op(a) T)` and `v ∈ B^{s + m}_{p,q}(ℝⁿ; V)` the
coordinates `φ (c_j ∘ T)`, then `‖v‖ ≤ C (‖f‖ + ‖u‖)`, and likewise for bounded Hölder maps
`f : ℝⁿ → W` of class `C^{k,α}` and `v : ℝⁿ → V` of class `C^{l,α}`. In a local frame these are the
interior Besov and Schauder estimates of an elliptic operator between vector bundles, read in a
chart, on distributional sections. The scalar estimates are their case `V = W = ℂ`, and all of
them hold for elliptic classical symbols, under the same names in the namespace
`TauCeti.ClassicalSymbol.IsElliptic`.

## The argument

The cutoffs reduce the estimate to the interior estimate on the Bessel-potential spaces
(`TauCeti.Symbol.exists_norm_le_of_toDistr_eq_smulLeftCLM`), whose lower-order term may have any
order `r`. The localized symbol `ψ a` has compact spatial support and agrees with `a` near the
support of `φ`, and on the tempered distribution `χ T`

`Op(ψ a) (χ T) = ψ Op(a) T` (`TauCeti.Symbol.quantizeTempered_cutoffTempered`),
`φ (χ T) = φ T` (`Distribution.smulLeftCLM_cutoffTempered`),

since `Op(a)` is properly supported. So `u = χ T ∈ H^{r,p}` has `Op(ψ a) u = f` and `φ u = v`. For
systems the first identity holds coordinate by coordinate: the component of `Op(ψ a) u` along a
functional `ℓ` on `W` is a sum of scalar quantizations of the entries of `ψ a`
(`TauCeti.Symbol.postcomp_toDistr_quantizeUniformBesselPotentialSpace`), the `H^{s,p}` form of
`TauCeti.Symbol.postcomp_toDistr_quantizeSobolev`, so it is `ψ (ℓ ∘ Op(a) T)`
(`TauCeti.Symbol.toDistr_postcomp_quantizeUniformBesselPotentialSpace_smulLeft`).

The same reduction gives the Besov estimate from the interior estimate for systems on Besov
spaces (`TauCeti.Symbol.exists_norm_besov_le_of_toDistr_eq_quantizeSobolev`), applied to an element
`w` of some `H^t(ℝⁿ; V)` with the coordinates `χ (c_j ∘ T)`
(`Distribution.exists_toDistr_postcomp_coord_eq_cutoffTempered`): its constant does not depend on
`t`, which depends on `T`. The Schauder estimate reads
`ψ Op(a) T` in `𝒞^{k + α}` and `φ T` in `𝒞^{l + α} = 𝒞^{k + α + m}` through the bounded maps
`TauCeti.BesovSpace.ofCkHolderSpace` and `TauCeti.BesovSpace.toCkHolderSpace`.

## References

* M. E. Taylor, *Pseudodifferential Operators: Four Lectures at MSRI*, September 2008,
  Lecture I, (4.6)–(4.11) (local elliptic regularity and the interior estimate by the parametrix),
  and Lecture II, (3.1)–(3.8) (the `H^{s,p}` estimates).
* M. E. Taylor, *Pseudodifferential Operators: Four Lectures at MSRI*, September 2008,
  Lecture I, (3.32)–(3.34) (pseudodifferential operators on the Zygmund spaces).
* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, §18.1.
-/

public section

noncomputable section

open Metric Set TopologicalSpace TemperedDistribution Distribution MeasureTheory
open scoped ContDiff Distributions ENNReal NNReal SchwartzMap Topology BesselPotentialSpace

namespace TauCeti.Symbol.HasNearDiagonalKernel

variable {n : ℕ} {m R : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {φ ψ χ : 𝓓((⊤ : Opens (CoordinateSpace n)), ℂ)}

/-! ### Regularity -/

/-- **Interior elliptic regularity on distributions, with cutoffs.** Let `1 < p < ∞`, let `Op(a)`
have order `m` and kernel supported within distance `R` of the diagonal, and let `a` have a formal
left parametrix `b`, `1 ∼ ∑ₖ sharpTerm b a k`. Let `ψ = 1` near the support of the test function
`φ`, and `χ = 1` on the closed `R`-neighbourhood of the support of `ψ`. If `χ T ∈ H^{r,p}` and
`ψ Op(a) T ∈ H^{s,p}` for a distribution `T`, then `φ T ∈ H^{s + m,p}`. -/
theorem memSobolev_cutoffTempered_of_memSobolev_cutoffTempered_quantizeDistribution
    {a : Symbol n ℂ ℂ m} (ha : a.HasNearDiagonalKernel R) {b : Symbol n ℂ ℂ (-m)}
    (hab : IsAsymptoticSum (m := fun k : ℕ ↦ -m + m - k)
      (inclusion (by simp) (const (.id ℂ ℂ))) (b.sharpTerm a))
    (hψ : ∀ᶠ y in 𝓝ˢ (tsupport φ), ψ y = 1) (hχ : ∀ y ∈ cthickening R (tsupport ψ), χ y = 1)
    (hp : 1 < p) (hp_top : p ≠ (∞ : ℝ≥0∞)) {r s : ℝ} {T : 𝓓'((⊤ : Opens (CoordinateSpace n)), ℂ)}
    (hT : (T.cutoffTempered χ).MemSobolev r p)
    (hPT : ((quantizeDistribution ha T).cutoffTempered ψ).MemSobolev s p) :
    (T.cutoffTempered φ).MemSobolev (s + m) p := by
  obtain ⟨φS, hφS, hφSc, hca⟩ := exists_schwartz_eq_and_coefficient_smulLeft_eq a hψ
  have hc := hasCompactSpatialSupport_smulLeft ψ.contDiff ψ.hasCompactSupport a
  rw [← quantizeTempered_cutoffTempered ha hc.isUniform
    (fun x ξ ↦ coefficient_smulLeft ψ.contDiff a (x, ξ)) hχ T] at hPT
  have h := memSobolev_smulLeftCLM_of_memSobolev_quantizeTempered hab hφSc hc hca hp hp_top hT hPT
  rwa [hφS, smulLeftCLM_cutoffTempered T fun y hy ↦ hχ y (self_subset_cthickening _
    (tsupport_subset_tsupport_of_forall_eq_one (fun y hy ↦ hψ.self_of_nhdsSet y hy) hy))] at h

/-! ### The estimate -/

section Vector

variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W] {ι κ : Type*}
  {a : Symbol n V W m} {b : Symbol n W V (-m)}

/-- **Interior elliptic estimate for systems on distributions.** Let `1 < p < ∞`, let `a` be a
symbol of order `m` with values in `V →L[ℂ] W`, for finite-dimensional complex inner product spaces
`V` and `W`, whose quantization has kernel supported within distance `R` of the diagonal, and let
`a` have a formal left parametrix `b`, `1 ∼ ∑ₖ sharpTerm b a k`. Let `ψ = 1` near the support of
the test function `φ`, and `χ = 1` on the closed `R`-neighbourhood of the support of `ψ`, and let
`(c_j)` and `(c'_k)` be the coordinate functionals of bases of `V` and `W`. For all real `r` and
`s` there is a constant `C` such that for every `V`-valued distribution `T`, if `u ∈ H^{r,p}(ℝⁿ; V)`
has the coordinates `χ (c_j ∘ T)`, `f ∈ H^{s,p}(ℝⁿ; W)` has the coordinates
`ψ (c'_k ∘ Op(a) T)` and `v ∈ H^{s + m,p}(ℝⁿ; V)` has the coordinates `φ (c_j ∘ T)`, then

`‖v‖ ≤ C (‖f‖ + ‖u‖)`. -/
theorem exists_norm_le_of_forall_postcomp_eq_cutoffTempered_quantizeDistribution
    (ha : a.HasNearDiagonalKernel R) (bV : Module.Basis ι ℂ V) (bW : Module.Basis κ ℂ W)
    (hab : IsAsymptoticSum (m := fun k : ℕ ↦ -m + m - k)
      (inclusion (by simp) (const (.id ℂ V))) (b.sharpTerm a))
    (hψ : ∀ᶠ y in 𝓝ˢ (tsupport φ), ψ y = 1) (hχ : ∀ y ∈ cthickening R (tsupport ψ), χ y = 1)
    (hp : 1 < p) (hp_top : p ≠ (∞ : ℝ≥0∞)) (r s : ℝ) :
    ∃ C, ∀ (T : 𝓓'((⊤ : Opens (CoordinateSpace n)), V)) (u : H^{r, p}(CoordinateSpace n, V))
      (f : H^{s, p}(CoordinateSpace n, W)) (v : H^{s + m, p}(CoordinateSpace n, V)),
        (∀ j, (BesselPotentialSpace.postcomp _ r p (bV.coord j).toContinuousLinearMap u).toDistr =
          (mapCLM ((bV.coord j).toContinuousLinearMap.restrictScalars ℝ) T).cutoffTempered χ) →
        (∀ k, (BesselPotentialSpace.postcomp _ s p (bW.coord k).toContinuousLinearMap f).toDistr =
          (mapCLM ((bW.coord k).toContinuousLinearMap.restrictScalars ℝ)
            (quantizeDistribution ha T)).cutoffTempered ψ) →
        (∀ j, (BesselPotentialSpace.postcomp _ (s + m) p (bV.coord j).toContinuousLinearMap
            v).toDistr =
          (mapCLM ((bV.coord j).toContinuousLinearMap.restrictScalars ℝ) T).cutoffTempered φ) →
          ‖v‖ ≤ C * (‖f‖ + ‖u‖) := by
  obtain ⟨φS, hφS, hφSc, hca⟩ := exists_schwartz_eq_and_coefficient_smulLeft_eq a hψ
  have hc := hasCompactSpatialSupport_smulLeft ψ.contDiff ψ.hasCompactSupport a
  obtain ⟨C, hC⟩ := exists_norm_le_of_toDistr_eq_smulLeftCLM hab hφSc hc hca hp hp_top r s
  refine ⟨C, fun T u f v hu hf hv ↦ hC u f v ?_ ?_⟩
  · -- Coordinate by coordinate, `Op(ψ a) u` is `ψ Op(a) T`.
    refine PointwiseConvergenceCLM.ext_postcomp_coord bW fun k ↦ ?_
    rw [← BesselPotentialSpace.toDistr_postcomp, hf k, ← BesselPotentialSpace.toDistr_postcomp,
      toDistr_postcomp_quantizeUniformBesselPotentialSpace_smulLeft bV ha hχ hp hp_top T u hu]
  · -- Coordinate by coordinate, `φ u` is `φ T`.
    refine PointwiseConvergenceCLM.ext_postcomp_coord bV fun j ↦ ?_
    rw [← BesselPotentialSpace.toDistr_postcomp, hv j, hφS,
      postcomp_smulLeftCLM_toDistr bV T (fun y hy ↦ hχ y (self_subset_cthickening _
        (tsupport_subset_tsupport_of_forall_eq_one (fun y hy ↦ hψ.self_of_nhdsSet y hy) hy))) u hu]

end Vector

/-- **Interior elliptic estimate on distributions.** Let `1 < p < ∞`, let `Op(a)` have order `m`
and kernel supported within distance `R` of the diagonal, and let `a` have a formal left parametrix
`b`, `1 ∼ ∑ₖ sharpTerm b a k`. Let `ψ = 1` near the support of the test function `φ`, and `χ = 1`
on the closed `R`-neighbourhood of the support of `ψ`. For all real `r` and `s` there is a constant
`C` with

`‖φ T‖_{H^{s + m,p}} ≤ C (‖ψ Op(a) T‖_{H^{s,p}} + ‖χ T‖_{H^{r,p}})`

for every distribution `T` with `χ T ∈ H^{r,p}` and `ψ Op(a) T ∈ H^{s,p}`. Here `u`, `f` and `v`
are the elements of `H^{r,p}`, `H^{s,p}` and `H^{s + m,p}` with the tempered distributions `χ T`,
`ψ Op(a) T` and `φ T`; the last exists by
`memSobolev_cutoffTempered_of_memSobolev_cutoffTempered_quantizeDistribution`. This is the scalar
case of the estimate for systems,
`exists_norm_le_of_forall_postcomp_eq_cutoffTempered_quantizeDistribution`, both in the namespace
`TauCeti.Symbol.HasNearDiagonalKernel`. -/
theorem exists_norm_le_of_toDistr_eq_cutoffTempered_quantizeDistribution {a : Symbol n ℂ ℂ m}
    (ha : a.HasNearDiagonalKernel R) {b : Symbol n ℂ ℂ (-m)}
    (hab : IsAsymptoticSum (m := fun k : ℕ ↦ -m + m - k)
      (inclusion (by simp) (const (.id ℂ ℂ))) (b.sharpTerm a))
    (hψ : ∀ᶠ y in 𝓝ˢ (tsupport φ), ψ y = 1) (hχ : ∀ y ∈ cthickening R (tsupport ψ), χ y = 1)
    (hp : 1 < p) (hp_top : p ≠ (∞ : ℝ≥0∞)) (r s : ℝ) :
    ∃ C, ∀ (T : 𝓓'((⊤ : Opens (CoordinateSpace n)), ℂ)) (u : H^{r, p}(CoordinateSpace n, ℂ))
      (f : H^{s, p}(CoordinateSpace n, ℂ)) (v : H^{s + m, p}(CoordinateSpace n, ℂ)),
        u.toDistr = T.cutoffTempered χ →
        f.toDistr = (quantizeDistribution ha T).cutoffTempered ψ →
        v.toDistr = T.cutoffTempered φ →
          ‖v‖ ≤ C * (‖f‖ + ‖u‖) := by
  -- In the basis `1` of `ℂ` the coordinate functional is the identity.
  set e := Module.Basis.singleton Unit ℂ
  have he : (e.coord ()).toContinuousLinearMap = ContinuousLinearMap.id ℂ ℂ := by
    ext
    simp [e]
  obtain ⟨C, hC⟩ :=
    exists_norm_le_of_forall_postcomp_eq_cutoffTempered_quantizeDistribution ha e e hab hψ hχ hp
      hp_top r s
  refine ⟨C, fun T u f v hu hf hv ↦ hC T u f v (fun _ ↦ ?_) (fun _ ↦ ?_) (fun _ ↦ ?_)⟩ <;>
    simpa only [he, BesselPotentialSpace.postcomp_id, ContinuousLinearMap.id_apply,
      mapCLM_restrictScalars_eq_smul, one_smul]

/-! ### Besov and Hölder spaces -/

section Besov

variable {β : ContDiffBump (0 : CoordinateSpace n)} {q : ℝ≥0∞} [Fact (1 ≤ q)]

section Vector

variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W] {ι κ : Type*}
  {a : Symbol n V W m} {b : Symbol n W V (-m)}

/-- **Interior elliptic estimate for systems on distributions in Besov spaces.** Let
`1 ≤ p, q ≤ ∞`, let `a` be a symbol of order `m` with values in `V →L[ℂ] W`, for
finite-dimensional complex inner product spaces `V` and `W`, whose quantization has kernel
supported within distance `R` of the diagonal, and let `a` have a formal left parametrix `b`,
`1 ∼ ∑ₖ sharpTerm b a k`. Let `ψ = 1` near the support of the test function `φ`, and `χ = 1` on
the closed `R`-neighbourhood of the support of `ψ`, and let `(c_j)` and `(c'_k)` be the coordinate
functionals of bases of `V` and `W`. For all real `r` and `s` there is a constant `C` such that for
every `V`-valued distribution `T`, if `u ∈ B^r_{p,q}(ℝⁿ; V)` has the coordinates `χ (c_j ∘ T)`,
`f ∈ B^s_{p,q}(ℝⁿ; W)` has the coordinates `ψ (c'_k ∘ Op(a) T)` and `v ∈ B^{s + m}_{p,q}(ℝⁿ; V)`
has the coordinates `φ (c_j ∘ T)`, then `‖v‖ ≤ C (‖f‖ + ‖u‖)`. For `p = q = ∞` this is the
estimate on the Hölder–Zygmund scale. -/
theorem exists_norm_besov_le_of_forall_postcomp_eq_cutoffTempered_quantizeDistribution
    (ha : a.HasNearDiagonalKernel R) (bV : Module.Basis ι ℂ V) (bW : Module.Basis κ ℂ W)
    (hab : IsAsymptoticSum (m := fun k : ℕ ↦ -m + m - k)
      (inclusion (by simp) (const (.id ℂ V))) (b.sharpTerm a))
    (hψ : ∀ᶠ y in 𝓝ˢ (tsupport φ), ψ y = 1) (hχ : ∀ y ∈ cthickening R (tsupport ψ), χ y = 1)
    (r s : ℝ) :
    ∃ C, ∀ (T : 𝓓'((⊤ : Opens (CoordinateSpace n)), V)) (u : BesovSpace V β r p q)
      (f : BesovSpace W β s p q) (v : BesovSpace V β (s + m) p q),
        (∀ j, (BesovSpace.postcomp β r p q (bV.coord j).toContinuousLinearMap u).toDistr =
          (mapCLM ((bV.coord j).toContinuousLinearMap.restrictScalars ℝ) T).cutoffTempered χ) →
        (∀ k, (BesovSpace.postcomp β s p q (bW.coord k).toContinuousLinearMap f).toDistr =
          (mapCLM ((bW.coord k).toContinuousLinearMap.restrictScalars ℝ)
            (quantizeDistribution ha T)).cutoffTempered ψ) →
        (∀ j, (BesovSpace.postcomp β (s + m) p q (bV.coord j).toContinuousLinearMap v).toDistr =
          (mapCLM ((bV.coord j).toContinuousLinearMap.restrictScalars ℝ) T).cutoffTempered φ) →
          ‖v‖ ≤ C * (‖f‖ + ‖u‖) := by
  obtain ⟨φS, hφS, hφSc, hca⟩ := exists_schwartz_eq_and_coefficient_smulLeft_eq a hψ
  have hc := hasCompactSpatialSupport_smulLeft ψ.contDiff ψ.hasCompactSupport a
  obtain ⟨C, hC⟩ := exists_norm_besov_le_of_toDistr_eq_quantizeSobolev (φ := β) (p := p) (q := q)
    hab hφSc hc hca r s
  refine ⟨C, fun T u f v hu hf hv ↦ ?_⟩
  -- The cut-off distribution `χ T` is an element `w` of some `H^t(ℝⁿ; V)`.
  obtain ⟨t, w, hw⟩ := exists_toDistr_postcomp_coord_eq_cutoffTempered bV T χ
  refine hC t w u f v ?_ ?_ ?_
  · refine PointwiseConvergenceCLM.ext_postcomp_coord bV fun j ↦ ?_
    rw [← BesovSpace.toDistr_postcomp, hu j, ← BesselPotentialSpace.toDistr_postcomp, hw j]
  · -- Coordinate by coordinate, `Op(ψ a) w` is `ψ Op(a) T`.
    refine PointwiseConvergenceCLM.ext_postcomp_coord bW fun k ↦ ?_
    rw [← BesovSpace.toDistr_postcomp, hf k, ← BesselPotentialSpace.toDistr_postcomp,
      toDistr_postcomp_quantizeSobolev_smulLeft bV ha hχ T w hw]
  · -- Coordinate by coordinate, `φ w` is `φ T`.
    refine PointwiseConvergenceCLM.ext_postcomp_coord bV fun j ↦ ?_
    rw [← BesovSpace.toDistr_postcomp, hv j, hφS,
      postcomp_smulLeftCLM_toDistr bV T (fun y hy ↦ hχ y (self_subset_cthickening _
        (tsupport_subset_tsupport_of_forall_eq_one (fun y hy ↦ hψ.self_of_nhdsSet y hy) hy))) w hw]

/-- **Interior Schauder estimate for systems on distributions.** Let `a` be a symbol of order `m`
with values in `V →L[ℂ] W`, for finite-dimensional complex inner product spaces `V` and `W`, whose
quantization has kernel supported within distance `R` of the diagonal, and let `a` have a formal
left parametrix `b`, `1 ∼ ∑ₖ sharpTerm b a k`. Let `ψ = 1` near the support of the test function
`φ`, and `χ = 1` on the closed `R`-neighbourhood of the support of `ψ`, and let `(c_j)` and `(c'_i)`
be the coordinate functionals of bases of `V` and `W`. Let `0 < α < 1` and let `k` and `l` be
natural numbers with `k + m = l`. For every real `r` there is a constant `C` with
`‖v‖_{C^{l,α}} ≤ C (‖f‖_{C^{k,α}} + ‖u‖_{𝒞^r})` for every `V`-valued distribution `T`, every
`u ∈ 𝒞^r(ℝⁿ; V) = B^r_{∞,∞}(ℝⁿ; V)` with the coordinates `χ (c_j ∘ T)`, every bounded `C^k` map
`f : ℝⁿ → W` with bounded derivatives through order `k` and `α`-Hölder `k`-th derivative whose
coordinates are `ψ (c'_i ∘ Op(a) T)`, and every such map `v : ℝⁿ → V` of class `C^{l,α}` whose
coordinates are `φ (c_j ∘ T)`. -/
theorem exists_norm_ckHolderSpace_le_of_forall_postcomp_eq_cutoffTempered_quantizeDistribution
    (ha : a.HasNearDiagonalKernel R) (bV : Module.Basis ι ℂ V) (bW : Module.Basis κ ℂ W)
    (hab : IsAsymptoticSum (m := fun k : ℕ ↦ -m + m - k)
      (inclusion (by simp) (const (.id ℂ V))) (b.sharpTerm a))
    (hψ : ∀ᶠ y in 𝓝ˢ (tsupport φ), ψ y = 1) (hχ : ∀ y ∈ cthickening R (tsupport ψ), χ y = 1)
    {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α < 1) {k l : ℕ} (hkl : (k : ℝ) + m = l) (r : ℝ) :
    ∃ C, ∀ (T : 𝓓'((⊤ : Opens (CoordinateSpace n)), V)) (u : BesovSpace V β r ∞ ∞)
      (f : CkHolderSpace k α (CoordinateSpace n) W) (v : CkHolderSpace l α (CoordinateSpace n) V),
        (∀ j, (BesovSpace.postcomp β r ∞ ∞ (bV.coord j).toContinuousLinearMap u).toDistr =
          (mapCLM ((bV.coord j).toContinuousLinearMap.restrictScalars ℝ) T).cutoffTempered χ) →
        (∀ i, PointwiseConvergenceCLM.postcomp _ (bW.coord i).toContinuousLinearMap
            (BoundedContinuousFunction.toLpTop volume ℂ f.toBoundedContinuousFunction :
              𝓢'(CoordinateSpace n, W)) =
          (mapCLM ((bW.coord i).toContinuousLinearMap.restrictScalars ℝ)
            (quantizeDistribution ha T)).cutoffTempered ψ) →
        (∀ j, PointwiseConvergenceCLM.postcomp _ (bV.coord j).toContinuousLinearMap
            (BoundedContinuousFunction.toLpTop volume ℂ v.toBoundedContinuousFunction :
              𝓢'(CoordinateSpace n, V)) =
          (mapCLM ((bV.coord j).toContinuousLinearMap.restrictScalars ℝ) T).cutoffTempered φ) →
          ‖v‖ ≤ C * (‖f‖ + ‖u‖) := by
  have hs : (l : ℝ) + α = k + α + m := by rw [← hkl]; ring
  obtain ⟨C, hC⟩ := exists_norm_besov_le_of_forall_postcomp_eq_cutoffTempered_quantizeDistribution
    (β := β) (p := ∞) (q := ∞) ha bV bW hab hψ hχ r (k + α)
  set F := BesovSpace.ofCkHolderSpace W β k α
  set J := BesovSpace.inclusion V β ∞ hs.le (le_refl (∞ : ℝ≥0∞))
  set H := BesovSpace.toCkHolderSpace V β l hα0 hα1
  refine ⟨‖H‖ * ‖J‖ * max C 0 * max ‖F‖ 1, fun T u f v hu hf hv ↦ ?_⟩
  -- Read `f` in `𝒞^{k + α}` and `v` in `𝒞^{l + α} = 𝒞^{k + α + m}`, as `w`.
  set w := BesovSpace.inclusion V β ∞ hs.ge (le_refl (∞ : ℝ≥0∞))
    (BesovSpace.ofCkHolderSpace V β l α v) with hw
  have hvw : v = H (J w) := by
    conv_lhs => rw [← BesovSpace.toCkHolderSpace_ofCkHolderSpace β l hα0 hα1 v]
    exact congrArg H (BesovSpace.ext (by simp [J, hw]))
  have hB := hC T u (F f) w hu
    (fun i ↦ by rw [BesovSpace.toDistr_postcomp, BesovSpace.toDistr_ofCkHolderSpace, hf i])
    (fun j ↦ by rw [hw, BesovSpace.toDistr_postcomp, BesovSpace.toDistr_inclusion,
      BesovSpace.toDistr_ofCkHolderSpace, hv j])
  have hFf : ‖F f‖ + ‖u‖ ≤ max ‖F‖ 1 * (‖f‖ + ‖u‖) := by
    rw [mul_add]
    exact add_le_add ((F.le_opNorm f).trans (by gcongr; exact le_max_left _ _))
      (le_mul_of_one_le_left (norm_nonneg u) (le_max_right _ _))
  calc ‖v‖ ≤ ‖H‖ * (‖J‖ * ‖w‖) := by
        rw [hvw]
        exact (H.le_opNorm _).trans (by gcongr; exact J.le_opNorm _)
    _ ≤ ‖H‖ * (‖J‖ * (max C 0 * (max ‖F‖ 1 * (‖f‖ + ‖u‖)))) := by
        gcongr
        exact hB.trans (mul_le_mul (le_max_left _ _) hFf (by positivity) (le_max_right _ _))
    _ = _ := by ring

end Vector

variable {a : Symbol n ℂ ℂ m} {b : Symbol n ℂ ℂ (-m)}

/-- **Interior elliptic regularity on distributions in Besov spaces, with cutoffs.** Let
`1 ≤ p, q ≤ ∞`, let `Op(a)` have order `m` and kernel supported within distance `R` of the
diagonal, and let `a` have a formal left parametrix `b`, `1 ∼ ∑ₖ sharpTerm b a k`. Let `ψ = 1` near
the support of the test function `φ`. If `ψ Op(a) T ∈ B^s_{p,q}` for a distribution `T`, then
`φ T ∈ B^{s + m}_{p,q}`. No a priori regularity of `T` is assumed. -/
theorem memBesov_cutoffTempered_of_memBesov_cutoffTempered_quantizeDistribution
    (ha : a.HasNearDiagonalKernel R)
    (hab : IsAsymptoticSum (m := fun k : ℕ ↦ -m + m - k)
      (inclusion (by simp) (const (.id ℂ ℂ))) (b.sharpTerm a))
    (hψ : ∀ᶠ y in 𝓝ˢ (tsupport φ), ψ y = 1) {s : ℝ} {T : 𝓓'((⊤ : Opens (CoordinateSpace n)), ℂ)}
    (hPT : ((quantizeDistribution ha T).cutoffTempered ψ).MemBesov β s p q) :
    (T.cutoffTempered φ).MemBesov β (s + m) p q :=
  memBesov_cutoffTempered_of_forall_isLocallyMemBesovAt fun _ hy ↦
    (isLocallyMemBesovAt_iff_exists_memBesov_cutoffTempered.2
      ⟨ψ, hψ.filter_mono (nhds_le_nhdsSet hy), hPT⟩).of_quantizeDistribution ha hab

/-- **Interior elliptic estimate on distributions in Besov spaces.** Let `1 ≤ p, q ≤ ∞`, let `Op(a)`
have order `m` and kernel supported within distance `R` of the diagonal, and let `a` have a formal
left parametrix `b`, `1 ∼ ∑ₖ sharpTerm b a k`. Let `ψ = 1` near the support of the test function
`φ`, and `χ = 1` on the closed `R`-neighbourhood of the support of `ψ`. For all real `r` and `s`
there is a constant `C` with

`‖φ T‖_{B^{s + m}_{p,q}} ≤ C (‖ψ Op(a) T‖_{B^s_{p,q}} + ‖χ T‖_{B^r_{p,q}})`

for every distribution `T` with `χ T ∈ B^r_{p,q}` and `ψ Op(a) T ∈ B^s_{p,q}`. Here `u`, `f` and
`v` are the elements of `B^r_{p,q}`, `B^s_{p,q}` and `B^{s + m}_{p,q}` with the tempered
distributions `χ T`, `ψ Op(a) T` and `φ T`; the last exists by
`memBesov_cutoffTempered_of_memBesov_cutoffTempered_quantizeDistribution`. For `p = q = ∞` this is
the estimate on the Hölder–Zygmund scale. This is the scalar case of the estimate for systems,
`exists_norm_besov_le_of_forall_postcomp_eq_cutoffTempered_quantizeDistribution`, both in the
namespace `TauCeti.Symbol.HasNearDiagonalKernel`. -/
theorem exists_norm_besov_le_of_toDistr_eq_cutoffTempered_quantizeDistribution
    (ha : a.HasNearDiagonalKernel R)
    (hab : IsAsymptoticSum (m := fun k : ℕ ↦ -m + m - k)
      (inclusion (by simp) (const (.id ℂ ℂ))) (b.sharpTerm a))
    (hψ : ∀ᶠ y in 𝓝ˢ (tsupport φ), ψ y = 1) (hχ : ∀ y ∈ cthickening R (tsupport ψ), χ y = 1)
    (r s : ℝ) :
    ∃ C, ∀ (T : 𝓓'((⊤ : Opens (CoordinateSpace n)), ℂ)) (u : BesovSpace ℂ β r p q)
      (f : BesovSpace ℂ β s p q) (v : BesovSpace ℂ β (s + m) p q),
        u.toDistr = T.cutoffTempered χ →
        f.toDistr = (quantizeDistribution ha T).cutoffTempered ψ →
        v.toDistr = T.cutoffTempered φ →
          ‖v‖ ≤ C * (‖f‖ + ‖u‖) := by
  -- In the basis `1` of `ℂ` the coordinate functional is the identity.
  set e := Module.Basis.singleton Unit ℂ
  have he : (e.coord ()).toContinuousLinearMap = ContinuousLinearMap.id ℂ ℂ := by
    ext
    simp [e]
  obtain ⟨C, hC⟩ :=
    exists_norm_besov_le_of_forall_postcomp_eq_cutoffTempered_quantizeDistribution (β := β)
      (p := p) (q := q) ha e e hab hψ hχ r s
  refine ⟨C, fun T u f v hu hf hv ↦ hC T u f v (fun _ ↦ ?_) (fun _ ↦ ?_) (fun _ ↦ ?_)⟩ <;>
    simpa only [he, BesovSpace.postcomp_id, ContinuousLinearMap.id_apply,
      mapCLM_restrictScalars_eq_smul, one_smul]

/-- **Interior Schauder estimate on distributions.** Let `Op(a)` have order `m` and kernel
supported within distance `R` of the diagonal, and let `a` have a formal left parametrix `b`,
`1 ∼ ∑ₖ sharpTerm b a k`. Let `ψ = 1` near the support of the test function `φ`, and `χ = 1` on the
closed `R`-neighbourhood of the support of `ψ`. Let `0 < α < 1` and let `k` and `l` be natural
numbers with `k + m = l`. For every real `r` there is a constant `C` with

`‖φ T‖_{C^{l,α}} ≤ C (‖ψ Op(a) T‖_{C^{k,α}} + ‖χ T‖_{𝒞^r})`

for every distribution `T` such that `χ T` lies in the Hölder–Zygmund space `𝒞^r = B^r_{∞,∞}`,
`ψ Op(a) T` is (the distribution of) a bounded `C^k` function `f` with bounded derivatives through
order `k` and `α`-Hölder `k`-th derivative, and `φ T` is such a function `v` of class `C^{l,α}`.
Given `f`, such a `v` exists, since `φ T ∈ 𝒞^{l + α}`
(`memBesov_cutoffTempered_of_memBesov_cutoffTempered_quantizeDistribution`) and `𝒞^{l + α}` is the
space of these functions (`TauCeti.BesovSpace.ckHolderSpaceEquiv`). This is the scalar case of the
estimate for systems,
`exists_norm_ckHolderSpace_le_of_forall_postcomp_eq_cutoffTempered_quantizeDistribution`, both in
the namespace `TauCeti.Symbol.HasNearDiagonalKernel`. -/
theorem exists_norm_ckHolderSpace_le_of_toLpTop_eq_cutoffTempered_quantizeDistribution
    (ha : a.HasNearDiagonalKernel R)
    (hab : IsAsymptoticSum (m := fun k : ℕ ↦ -m + m - k)
      (inclusion (by simp) (const (.id ℂ ℂ))) (b.sharpTerm a))
    (hψ : ∀ᶠ y in 𝓝ˢ (tsupport φ), ψ y = 1) (hχ : ∀ y ∈ cthickening R (tsupport ψ), χ y = 1)
    {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α < 1) {k l : ℕ} (hkl : (k : ℝ) + m = l) (r : ℝ) :
    ∃ C, ∀ (T : 𝓓'((⊤ : Opens (CoordinateSpace n)), ℂ)) (u : BesovSpace ℂ β r ∞ ∞)
      (f : CkHolderSpace k α (CoordinateSpace n) ℂ) (v : CkHolderSpace l α (CoordinateSpace n) ℂ),
        u.toDistr = T.cutoffTempered χ →
        BoundedContinuousFunction.toLpTop volume ℂ f.toBoundedContinuousFunction =
          (quantizeDistribution ha T).cutoffTempered ψ →
        BoundedContinuousFunction.toLpTop volume ℂ v.toBoundedContinuousFunction =
          T.cutoffTempered φ →
          ‖v‖ ≤ C * (‖f‖ + ‖u‖) := by
  -- In the basis `1` of `ℂ` the coordinate functional is the identity.
  set e := Module.Basis.singleton Unit ℂ
  have he : (e.coord ()).toContinuousLinearMap = ContinuousLinearMap.id ℂ ℂ := by
    ext
    simp [e]
  obtain ⟨C, hC⟩ :=
    exists_norm_ckHolderSpace_le_of_forall_postcomp_eq_cutoffTempered_quantizeDistribution
      (β := β) ha e e hab hψ hχ hα0 hα1 hkl r
  refine ⟨C, fun T u f v hu hf hv ↦ hC T u f v (fun _ ↦ ?_) (fun _ ↦ ?_) (fun _ ↦ ?_)⟩ <;>
    simpa only [he, BesovSpace.postcomp_id, PointwiseConvergenceCLM.postcomp_id,
      ContinuousLinearMap.id_apply, mapCLM_restrictScalars_eq_smul, one_smul]

end Besov

end TauCeti.Symbol.HasNearDiagonalKernel

namespace TauCeti.ClassicalSymbol.IsElliptic

variable {n : ℕ} {m R : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {φ ψ χ : 𝓓((⊤ : Opens (CoordinateSpace n)), ℂ)}

/-- **Interior elliptic estimate on distributions for elliptic classical symbols.** If the
classical symbol `a` of order `m` is elliptic and `Op(a)` has kernel supported within distance `R`
of the diagonal, then for `1 < p < ∞`, `ψ = 1` near the support of `φ` and `χ = 1` on the closed
`R`-neighbourhood of the support of `ψ`,
`‖φ T‖_{H^{s + m,p}} ≤ C (‖ψ Op(a) T‖_{H^{s,p}} + ‖χ T‖_{H^{r,p}})` for every distribution `T`,
by the estimate of the same name in the namespace `TauCeti.Symbol.HasNearDiagonalKernel`. -/
theorem exists_norm_le_of_toDistr_eq_cutoffTempered_quantizeDistribution
    {a : ClassicalSymbol n ℂ ℂ m} (hell : a.IsElliptic) (ha : a.toSymbol.HasNearDiagonalKernel R)
    (hψ : ∀ᶠ y in 𝓝ˢ (tsupport φ), ψ y = 1) (hχ : ∀ y ∈ cthickening R (tsupport ψ), χ y = 1)
    (hp : 1 < p) (hp_top : p ≠ (∞ : ℝ≥0∞)) (r s : ℝ) :
    ∃ C, ∀ (T : 𝓓'((⊤ : Opens (CoordinateSpace n)), ℂ)) (u : H^{r, p}(CoordinateSpace n, ℂ))
      (f : H^{s, p}(CoordinateSpace n, ℂ)) (v : H^{s + m, p}(CoordinateSpace n, ℂ)),
        u.toDistr = T.cutoffTempered χ →
        f.toDistr = (Symbol.quantizeDistribution ha T).cutoffTempered ψ →
        v.toDistr = T.cutoffTempered φ →
          ‖v‖ ≤ C * (‖f‖ + ‖u‖) :=
  let ⟨_, hab⟩ := hell.exists_isAsymptoticSum_sharpTerm_left
  ha.exists_norm_le_of_toDistr_eq_cutoffTempered_quantizeDistribution hab hψ hχ hp hp_top r s

/-- **Interior elliptic estimate for elliptic classical systems on distributions.** If the
matrix-valued classical symbol `a` of order `m` is elliptic and `Op(a)` has kernel supported within
distance `R` of the diagonal, the estimate of the same name in the namespace
`TauCeti.Symbol.HasNearDiagonalKernel` holds for every `V`-valued distribution `T`, read in
coordinates of bases of `V` and `W`. -/
theorem exists_norm_le_of_forall_postcomp_eq_cutoffTempered_quantizeDistribution {V W : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] [NormedAddCommGroup W]
    [InnerProductSpace ℂ W] [FiniteDimensional ℂ W] {ι κ : Type*} {a : ClassicalSymbol n V W m}
    (hell : a.IsElliptic) (ha : a.toSymbol.HasNearDiagonalKernel R) (bV : Module.Basis ι ℂ V)
    (bW : Module.Basis κ ℂ W) (hψ : ∀ᶠ y in 𝓝ˢ (tsupport φ), ψ y = 1)
    (hχ : ∀ y ∈ cthickening R (tsupport ψ), χ y = 1) (hp : 1 < p) (hp_top : p ≠ (∞ : ℝ≥0∞))
    (r s : ℝ) :
    ∃ C, ∀ (T : 𝓓'((⊤ : Opens (CoordinateSpace n)), V)) (u : H^{r, p}(CoordinateSpace n, V))
      (f : H^{s, p}(CoordinateSpace n, W)) (v : H^{s + m, p}(CoordinateSpace n, V)),
        (∀ j, (BesselPotentialSpace.postcomp _ r p (bV.coord j).toContinuousLinearMap u).toDistr =
          (Distribution.mapCLM ((bV.coord j).toContinuousLinearMap.restrictScalars ℝ)
            T).cutoffTempered χ) →
        (∀ k, (BesselPotentialSpace.postcomp _ s p (bW.coord k).toContinuousLinearMap f).toDistr =
          (Distribution.mapCLM ((bW.coord k).toContinuousLinearMap.restrictScalars ℝ)
            (Symbol.quantizeDistribution ha T)).cutoffTempered ψ) →
        (∀ j, (BesselPotentialSpace.postcomp _ (s + m) p (bV.coord j).toContinuousLinearMap
            v).toDistr =
          (Distribution.mapCLM ((bV.coord j).toContinuousLinearMap.restrictScalars ℝ)
            T).cutoffTempered φ) →
          ‖v‖ ≤ C * (‖f‖ + ‖u‖) :=
  let ⟨_, hab⟩ := hell.exists_isAsymptoticSum_sharpTerm_left
  ha.exists_norm_le_of_forall_postcomp_eq_cutoffTempered_quantizeDistribution bV bW hab hψ hχ hp
    hp_top r s

/-- **Interior elliptic estimate on distributions in Besov spaces for elliptic classical
symbols.** If the classical symbol `a` of order `m` is elliptic and `Op(a)` has kernel supported
within distance `R` of the diagonal, then for `1 ≤ p, q ≤ ∞`, `ψ = 1` near the support of `φ` and
`χ = 1` on the closed `R`-neighbourhood of the support of `ψ`,
`‖φ T‖_{B^{s + m}_{p,q}} ≤ C (‖ψ Op(a) T‖_{B^s_{p,q}} + ‖χ T‖_{B^r_{p,q}})` for every distribution
`T`, by the estimate of the same name in the namespace `TauCeti.Symbol.HasNearDiagonalKernel`. -/
theorem exists_norm_besov_le_of_toDistr_eq_cutoffTempered_quantizeDistribution
    {β : ContDiffBump (0 : CoordinateSpace n)} {q : ℝ≥0∞} [Fact (1 ≤ q)]
    {a : ClassicalSymbol n ℂ ℂ m} (hell : a.IsElliptic) (ha : a.toSymbol.HasNearDiagonalKernel R)
    (hψ : ∀ᶠ y in 𝓝ˢ (tsupport φ), ψ y = 1) (hχ : ∀ y ∈ cthickening R (tsupport ψ), χ y = 1)
    (r s : ℝ) :
    ∃ C, ∀ (T : 𝓓'((⊤ : Opens (CoordinateSpace n)), ℂ)) (u : BesovSpace ℂ β r p q)
      (f : BesovSpace ℂ β s p q) (v : BesovSpace ℂ β (s + m) p q),
        u.toDistr = T.cutoffTempered χ →
        f.toDistr = (Symbol.quantizeDistribution ha T).cutoffTempered ψ →
        v.toDistr = T.cutoffTempered φ →
          ‖v‖ ≤ C * (‖f‖ + ‖u‖) :=
  let ⟨_, hab⟩ := hell.exists_isAsymptoticSum_sharpTerm_left
  ha.exists_norm_besov_le_of_toDistr_eq_cutoffTempered_quantizeDistribution hab hψ hχ r s

/-- **Interior Schauder estimate on distributions for elliptic classical symbols.** If the
classical symbol `a` of order `m` is elliptic and `Op(a)` has kernel supported within distance `R`
of the diagonal, then for `ψ = 1` near the support of `φ`, `χ = 1` on the closed
`R`-neighbourhood of the support of `ψ`, `0 < α < 1` and natural numbers `k`, `l` with
`k + m = l`, `‖φ T‖_{C^{l,α}} ≤ C (‖ψ Op(a) T‖_{C^{k,α}} + ‖χ T‖_{𝒞^r})` for every distribution
`T`, by the estimate of the same name in the namespace `TauCeti.Symbol.HasNearDiagonalKernel`. -/
theorem exists_norm_ckHolderSpace_le_of_toLpTop_eq_cutoffTempered_quantizeDistribution
    {β : ContDiffBump (0 : CoordinateSpace n)} {a : ClassicalSymbol n ℂ ℂ m} (hell : a.IsElliptic)
    (ha : a.toSymbol.HasNearDiagonalKernel R) (hψ : ∀ᶠ y in 𝓝ˢ (tsupport φ), ψ y = 1)
    (hχ : ∀ y ∈ cthickening R (tsupport ψ), χ y = 1) {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α < 1)
    {k l : ℕ} (hkl : (k : ℝ) + m = l) (r : ℝ) :
    ∃ C, ∀ (T : 𝓓'((⊤ : Opens (CoordinateSpace n)), ℂ)) (u : BesovSpace ℂ β r ∞ ∞)
      (f : CkHolderSpace k α (CoordinateSpace n) ℂ) (v : CkHolderSpace l α (CoordinateSpace n) ℂ),
        u.toDistr = T.cutoffTempered χ →
        BoundedContinuousFunction.toLpTop volume ℂ f.toBoundedContinuousFunction =
          (Symbol.quantizeDistribution ha T).cutoffTempered ψ →
        BoundedContinuousFunction.toLpTop volume ℂ v.toBoundedContinuousFunction =
          T.cutoffTempered φ →
          ‖v‖ ≤ C * (‖f‖ + ‖u‖) :=
  let ⟨_, hab⟩ := hell.exists_isAsymptoticSum_sharpTerm_left
  ha.exists_norm_ckHolderSpace_le_of_toLpTop_eq_cutoffTempered_quantizeDistribution hab hψ hχ hα0
    hα1 hkl r

/-- **Interior elliptic estimate for elliptic classical systems on distributions in Besov
spaces.** If the matrix-valued classical symbol `a` of order `m` is elliptic and `Op(a)` has kernel
supported within distance `R` of the diagonal, the estimate of the same name in the namespace
`TauCeti.Symbol.HasNearDiagonalKernel` holds for every `V`-valued distribution `T`, read in
coordinates of bases of `V` and `W`, for all `1 ≤ p, q ≤ ∞`. -/
theorem exists_norm_besov_le_of_forall_postcomp_eq_cutoffTempered_quantizeDistribution
    {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W] {ι κ : Type*}
    {β : ContDiffBump (0 : CoordinateSpace n)} {q : ℝ≥0∞} [Fact (1 ≤ q)]
    {a : ClassicalSymbol n V W m} (hell : a.IsElliptic) (ha : a.toSymbol.HasNearDiagonalKernel R)
    (bV : Module.Basis ι ℂ V) (bW : Module.Basis κ ℂ W) (hψ : ∀ᶠ y in 𝓝ˢ (tsupport φ), ψ y = 1)
    (hχ : ∀ y ∈ cthickening R (tsupport ψ), χ y = 1) (r s : ℝ) :
    ∃ C, ∀ (T : 𝓓'((⊤ : Opens (CoordinateSpace n)), V)) (u : BesovSpace V β r p q)
      (f : BesovSpace W β s p q) (v : BesovSpace V β (s + m) p q),
        (∀ j, (BesovSpace.postcomp β r p q (bV.coord j).toContinuousLinearMap u).toDistr =
          (Distribution.mapCLM ((bV.coord j).toContinuousLinearMap.restrictScalars ℝ)
            T).cutoffTempered χ) →
        (∀ k, (BesovSpace.postcomp β s p q (bW.coord k).toContinuousLinearMap f).toDistr =
          (Distribution.mapCLM ((bW.coord k).toContinuousLinearMap.restrictScalars ℝ)
            (Symbol.quantizeDistribution ha T)).cutoffTempered ψ) →
        (∀ j, (BesovSpace.postcomp β (s + m) p q (bV.coord j).toContinuousLinearMap v).toDistr =
          (Distribution.mapCLM ((bV.coord j).toContinuousLinearMap.restrictScalars ℝ)
            T).cutoffTempered φ) →
          ‖v‖ ≤ C * (‖f‖ + ‖u‖) :=
  let ⟨_, hab⟩ := hell.exists_isAsymptoticSum_sharpTerm_left
  ha.exists_norm_besov_le_of_forall_postcomp_eq_cutoffTempered_quantizeDistribution bV bW hab hψ
    hχ r s

/-- **Interior Schauder estimate for elliptic classical systems on distributions.** If the
matrix-valued classical symbol `a` of order `m` is elliptic and `Op(a)` has kernel supported within
distance `R` of the diagonal, the estimate of the same name in the namespace
`TauCeti.Symbol.HasNearDiagonalKernel` holds for every `V`-valued distribution `T`, read in
coordinates of bases of `V` and `W`: for `0 < α < 1` and natural numbers `k`, `l` with
`k + m = l`, `‖v‖_{C^{l,α}} ≤ C (‖f‖_{C^{k,α}} + ‖u‖_{𝒞^r})`. -/
theorem exists_norm_ckHolderSpace_le_of_forall_postcomp_eq_cutoffTempered_quantizeDistribution
    {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W] {ι κ : Type*}
    {β : ContDiffBump (0 : CoordinateSpace n)} {a : ClassicalSymbol n V W m} (hell : a.IsElliptic)
    (ha : a.toSymbol.HasNearDiagonalKernel R) (bV : Module.Basis ι ℂ V) (bW : Module.Basis κ ℂ W)
    (hψ : ∀ᶠ y in 𝓝ˢ (tsupport φ), ψ y = 1) (hχ : ∀ y ∈ cthickening R (tsupport ψ), χ y = 1)
    {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α < 1) {k l : ℕ} (hkl : (k : ℝ) + m = l) (r : ℝ) :
    ∃ C, ∀ (T : 𝓓'((⊤ : Opens (CoordinateSpace n)), V)) (u : BesovSpace V β r ∞ ∞)
      (f : CkHolderSpace k α (CoordinateSpace n) W) (v : CkHolderSpace l α (CoordinateSpace n) V),
        (∀ j, (BesovSpace.postcomp β r ∞ ∞ (bV.coord j).toContinuousLinearMap u).toDistr =
          (Distribution.mapCLM ((bV.coord j).toContinuousLinearMap.restrictScalars ℝ)
            T).cutoffTempered χ) →
        (∀ i, PointwiseConvergenceCLM.postcomp _ (bW.coord i).toContinuousLinearMap
            (BoundedContinuousFunction.toLpTop volume ℂ f.toBoundedContinuousFunction :
              𝓢'(CoordinateSpace n, W)) =
          (Distribution.mapCLM ((bW.coord i).toContinuousLinearMap.restrictScalars ℝ)
            (Symbol.quantizeDistribution ha T)).cutoffTempered ψ) →
        (∀ j, PointwiseConvergenceCLM.postcomp _ (bV.coord j).toContinuousLinearMap
            (BoundedContinuousFunction.toLpTop volume ℂ v.toBoundedContinuousFunction :
              𝓢'(CoordinateSpace n, V)) =
          (Distribution.mapCLM ((bV.coord j).toContinuousLinearMap.restrictScalars ℝ)
            T).cutoffTempered φ) →
          ‖v‖ ≤ C * (‖f‖ + ‖u‖) :=
  let ⟨_, hab⟩ := hell.exists_isAsymptoticSum_sharpTerm_left
  ha.exists_norm_ckHolderSpace_le_of_forall_postcomp_eq_cutoffTempered_quantizeDistribution bV bW
    hab hψ hχ hα0 hα1 hkl r

end TauCeti.ClassicalSymbol.IsElliptic
