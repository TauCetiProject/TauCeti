/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.ProperSupport.BesselPotential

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
`TauCeti.Symbol.postcomp_toDistr_quantizeSobolev`.

## References

* M. E. Taylor, *Pseudodifferential Operators: Four Lectures at MSRI*, September 2008,
  Lecture I, (4.6)–(4.11) (local elliptic regularity and the interior estimate by the parametrix),
  and Lecture II, (3.1)–(3.8) (the `H^{s,p}` estimates).
* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, §18.1.
-/

public section

noncomputable section

open Metric Set TopologicalSpace TemperedDistribution Distribution
open scoped ContDiff Distributions ENNReal SchwartzMap Topology BesselPotentialSpace

namespace TauCeti.Symbol.HasNearDiagonalKernel

variable {n : ℕ} {m R : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {φ ψ χ : 𝓓((⊤ : Opens (CoordinateSpace n)), ℂ)}

/-- The test function `φ` as a compactly supported Schwartz function, and the localization `ψ a`
of a symbol, which agrees with `a` near the support of `φ` when `ψ = 1` there. -/
private theorem exists_schwartz_eq_and_smulLeft_eq {V W : Type*} [NormedAddCommGroup V]
    [NormedSpace ℂ V] [NormedAddCommGroup W] [NormedSpace ℂ W] (a : Symbol n V W m)
    (hψ : ∀ᶠ y in 𝓝ˢ (tsupport φ), ψ y = 1) :
    ∃ φS : 𝓢(CoordinateSpace n, ℂ), (φS : CoordinateSpace n → ℂ) = φ ∧ HasCompactSupport φS ∧
      ∀ᶠ y in 𝓝ˢ (tsupport φS), ∀ ξ,
        (smulLeft ψ.contDiff a).coefficient (y, ξ) = a.coefficient (y, ξ) := by
  have hφS : (φ.hasCompactSupport.toSchwartzMap φ.contDiff : CoordinateSpace n → ℂ) = φ :=
    funext (φ.hasCompactSupport.toSchwartzMap_toFun φ.contDiff)
  refine ⟨_, hφS, hφS ▸ φ.hasCompactSupport, ?_⟩
  rw [hφS]
  filter_upwards [hψ] with y hy ξ
  rw [coefficient_smulLeft, hy, one_smul]

/-- A test function equal to `1` near the support of `φ` has support containing that of `φ`. -/
private theorem tsupport_subset_tsupport_of_eventually_eq_one
    (hψ : ∀ᶠ y in 𝓝ˢ (tsupport φ), ψ y = 1) : tsupport φ ⊆ tsupport ψ := fun y hy ↦
  subset_tsupport _ (by rw [Function.mem_support, hψ.self_of_nhdsSet y hy]; exact one_ne_zero)

/-- A `W`-valued tempered distribution is determined by its coordinates in a basis of `W`. -/
private theorem eq_of_forall_postcomp_coord_eq {W κ : Type*} [NormedAddCommGroup W]
    [NormedSpace ℂ W] [FiniteDimensional ℂ W] (bW : Module.Basis κ ℂ W)
    {S S' : 𝓢'(CoordinateSpace n, W)}
    (h : ∀ k, PointwiseConvergenceCLM.postcomp _ (bW.coord k).toContinuousLinearMap S =
      PointwiseConvergenceCLM.postcomp _ (bW.coord k).toContinuousLinearMap S') : S = S' := by
  have := FiniteDimensional.fintypeBasisIndex bW
  rw [← PointwiseConvergenceCLM.sum_postcomp_toSpanSingleton_coord bW S,
    ← PointwiseConvergenceCLM.sum_postcomp_toSpanSingleton_coord bW S']
  simp only [h]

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
  obtain ⟨φS, hφS, hφSc, hca⟩ := exists_schwartz_eq_and_smulLeft_eq a hψ
  have hc := hasCompactSpatialSupport_smulLeft ψ.contDiff ψ.hasCompactSupport a
  rw [← quantizeTempered_cutoffTempered ha hc.isUniform
    (fun x ξ ↦ coefficient_smulLeft ψ.contDiff a (x, ξ)) hχ T] at hPT
  have h := memSobolev_smulLeftCLM_of_memSobolev_quantizeTempered hab hφSc hc hca hp hp_top hT hPT
  rwa [hφS, smulLeftCLM_cutoffTempered T fun y hy ↦
    hχ y (self_subset_cthickening _ (tsupport_subset_tsupport_of_eventually_eq_one hψ hy))] at h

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
  have := FiniteDimensional.fintypeBasisIndex bV
  obtain ⟨φS, hφS, hφSc, hca⟩ := exists_schwartz_eq_and_smulLeft_eq a hψ
  have hc := hasCompactSpatialSupport_smulLeft ψ.contDiff ψ.hasCompactSupport a
  obtain ⟨C, hC⟩ := exists_norm_le_of_toDistr_eq_smulLeftCLM hab hφSc hc hca hp hp_top r s
  refine ⟨C, fun T u f v hu hf hv ↦ hC u f v ?_ ?_⟩
  · -- Coordinate by coordinate, `Op(ψ a) u` is `ψ Op(a) T`.
    refine eq_of_forall_postcomp_coord_eq bW fun k ↦ ?_
    rw [← BesselPotentialSpace.toDistr_postcomp, hf k,
      postcomp_toDistr_quantizeUniformBesselPotentialSpace hc hp hp_top bV,
      mapCLM_quantizeDistribution_eq_sum ha bV, cutoffTempered_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← BesselPotentialSpace.toDistr_postcomp, hu j, quantizeTempered_cutoffTempered
        (ha.map (bW.coord k).toContinuousLinearMap _ (entryMap_apply _ (bV j)))
        (hc.map _).isUniform (fun x ξ ↦ by simp [coefficient_smulLeft]) hχ]
  · -- Coordinate by coordinate, `φ u` is `φ T`.
    refine eq_of_forall_postcomp_coord_eq bV fun j ↦ ?_
    rw [← BesselPotentialSpace.toDistr_postcomp, hv j, hφS,
      ← smulLeftCLM_cutoffTempered _ fun y hy ↦
        hχ y (self_subset_cthickening _ (tsupport_subset_tsupport_of_eventually_eq_one hψ hy)),
      ← hu j]
    ext g
    rw [TemperedDistribution.smulLeftCLM_apply_apply, BesselPotentialSpace.toDistr_postcomp_apply,
      PointwiseConvergenceCLM.postcomp_apply_apply, TemperedDistribution.smulLeftCLM_apply_apply]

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

end TauCeti.ClassicalSymbol.IsElliptic
