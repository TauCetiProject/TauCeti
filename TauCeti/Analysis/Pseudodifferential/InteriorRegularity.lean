/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.BesovSpace
public import TauCeti.Analysis.Pseudodifferential.BesselPotentialSpace
public import TauCeti.Analysis.Pseudodifferential.Composition.Parametrix
import TauCeti.Analysis.Pseudodifferential.Composition.Quantization
import TauCeti.Analysis.Pseudodifferential.Smoothing
import TauCeti.Analysis.Sobolev.BesselPotential.Distribution

/-!
# Interior elliptic regularity on Bessel-potential and Besov spaces

Let `a` be a symbol of order `m` on `ℝⁿ` with a *formal left parametrix*: a symbol `b` of order
`-m` whose formal composition with `a` is the identity,

`1 ∼ ∑ₖ sharpTerm b a k`,

meaning that `1 - ∑_{k < N} sharpTerm b a k` is a symbol of order `-N` for every `N`. This is a
left parametrix of `Op(a)` on the level of symbols, and ellipticity of `a` is what makes it exist:
every symbol elliptic above some radius has one
(`TauCeti.Symbol.IsEllipticAbove.exists_isAsymptoticSum_sharpTerm`). These symbol-level results
are in `TauCeti.Analysis.Pseudodifferential.Composition.Parametrix`.

To apply `Op(a)` to distributions of finite Sobolev order, localize: let `ψ` be a compactly
supported Schwartz function and `p` a symbol of order `m` with compact spatial support which
agrees with `a` at all positions near the support of `ψ`, for instance `φ(x) a(x, ξ)` for a
cutoff `φ` equal to `1` near the support of `ψ`. This file proves the **interior regularity**
of `Op(a)`:

* `TauCeti.Symbol.memSobolev_smulLeftCLM_of_memSobolev_quantizeSobolev`: if `u ∈ H^r` and
  `Op(p) u ∈ H^s`, then `ψ u ∈ H^{s + m}`. A distribution gains back near the support of `ψ` the
  `m` derivatives that `Op(a)` takes away.
* `TauCeti.Symbol.exists_norm_sobolev_le_of_toDistr_eq_smulLeftCLM`: the **interior estimate**
  `‖ψ u‖_{H^{s + m}} ≤ C (‖Op(p) u‖_{H^s} + ‖u‖_{H^r})` for `u ∈ H^r` with `Op(p) u ∈ H^s`, for
  all real `r` and `s`, with a constant `C` independent of `u`.

The same holds on the `Lᵖ` Bessel-potential spaces `H^{s,p}`, `1 < p < ∞`, for finite-dimensional
`V` and `W`, with the operators `TauCeti.Symbol.quantizeUniformBesselPotentialSpace` in place of
`TauCeti.Symbol.quantizeSobolev`; there the localized symbol is called `c`, since `p` is the
exponent:

* `TauCeti.Symbol.memSobolev_smulLeftCLM_of_memSobolev_quantizeUniformBesselPotentialSpace`: if
  `u ∈ H^{r,p}` and `Op(c) u ∈ H^{s,p}`, then `ψ u ∈ H^{s + m,p}`, and
  `IsEllipticAbove.memSobolev_smulLeftCLM_of_memSobolev_quantizeUniformBesselPotentialSpace` in
  the namespace `TauCeti.Symbol` for a symbol `a` elliptic above some radius.
* `TauCeti.Symbol.exists_norm_le_of_toDistr_eq_smulLeftCLM`: the interior estimate
  `‖ψ u‖_{H^{s + m,p}} ≤ C (‖Op(c) u‖_{H^{s,p}} + ‖u‖_{H^{r,p}})` for `u ∈ H^{r,p}` with
  `Op(c) u ∈ H^{s,p}`, for all real `r` and `s`, and
  `TauCeti.Symbol.IsEllipticAbove.exists_norm_le_of_toDistr_eq_smulLeftCLM` for a symbol `a`
  elliptic above some radius. It bounds every element of `H^{s + m,p}` with the tempered
  distribution `ψ u`.

For a scalar symbol `a`, the same argument runs once on all tempered distributions, with
`TauCeti.Symbol.quantizeTempered`:

* `TauCeti.Symbol.exists_smulLeftCLM_eq_quantizeTempered_sub_quantizeTempered`: the local
  parametrix identity `ψ u = Op(ψ b) (Op(c) u) - Op(R) u` for every tempered distribution `u`,
  with `R` of any prescribed order.
* `TauCeti.Symbol.memBesov_smulLeftCLM_of_memBesov_quantizeTempered`: interior regularity on the
  Besov scale, for all `1 ≤ p, q ≤ ∞`: if `u ∈ B^r_{p,q}` and `Op(c) u ∈ B^s_{p,q}`, then
  `ψ u ∈ B^{s + m}_{p,q}`, by the Besov mapping of symbols with uniform estimates
  (`TemperedDistribution.MemBesov.quantizeTempered`). For an elliptic scalar symbol and a scalar
  tempered distribution `u`, the hypothesis `u ∈ B^r_{p,q}` can be dropped
  (`TauCeti.Symbol.IsEllipticAbove.memBesov_smulLeftCLM_of_memBesov_quantizeTempered`).
* `TauCeti.Symbol.memLittleBesov_smulLeftCLM_of_memLittleBesov_quantizeTempered`: interior
  regularity on the little Besov spaces `b^s_{p,∞}`, the closures of the Schwartz functions in
  `B^s_{p,∞}`: if `u ∈ b^r_{p,∞}` and `Op(c) u ∈ b^s_{p,∞}`, then `ψ u ∈ b^{s + m}_{p,∞}`, by the
  little Besov mapping (`TemperedDistribution.MemLittleBesov.quantizeTempered`). The a priori
  regularity of `u` is asked in a little space because the remainder `Op(R) u` gains orders but
  stays in the closure of the Schwartz functions only if `u` does.
* `TauCeti.Symbol.exists_norm_besov_le_of_toDistr_eq_smulLeftCLM`: the interior estimate
  `‖ψ u‖_{B^{s + m}_{p,q}} ≤ C (‖Op(c) u‖_{B^s_{p,q}} + ‖u‖_{B^r_{p,q}})` for `u ∈ B^r_{p,q}` with
  `Op(c) u ∈ B^s_{p,q}`, for all real `r` and `s`, by the quantization on Besov spaces
  (`TauCeti.Symbol.quantizeBesov`).
* `TauCeti.Symbol.memBesov_smulLeftCLM_of_memBesov_quantizeSobolev`: interior regularity of
  systems on the Besov scale, for finite-dimensional complex inner product spaces `V` and `W` and
  all `1 ≤ p, q ≤ ∞`: if `u ∈ H^r(ℝⁿ; V)` and `Op(c) u ∈ B^s_{p,q}`, then
  `ψ u ∈ B^{s + m}_{p,q}`. It runs on the parametrix identity on `H^r`. The operator `Op(ψ b)` acts
  on the Besov scale through its scalar entries
  (`TauCeti.Symbol.memBesov_toDistr_quantizeSobolev`), and the remainder `R` is smoothing, so
  `Op(R)` maps `H^r` into every Besov space
  (`TauCeti.Symbol.IsSmoothing.memBesov_toDistr_quantizeSobolev`).
* `TauCeti.Symbol.exists_norm_besov_le_of_toDistr_eq_quantizeSobolev`: the interior estimate of
  systems on the Besov scale,
  `‖ψ w‖_{B^{s + m}_{p,q}} ≤ C (‖Op(c) w‖_{B^s_{p,q}} + ‖w‖_{B^r_{p,q}})` for `w ∈ H^t(ℝⁿ; V)` with
  `w ∈ B^r_{p,q}` and `Op(c) w ∈ B^s_{p,q}`, with `C` independent of the order `t`. On the Besov
  scale the operators `Op(ψ b)` and `Op(R)` act through the scalar quantizations of their entries
  (`TauCeti.Symbol.quantizeBesov`), and `ψ w` is reassembled from its coordinates.
* `TauCeti.Symbol.memSobolev_smulLeftCLM_of_memSobolev_quantizeTempered`: interior regularity on
  `H^{s,p}`, `1 < p < ∞`, for scalar tempered distributions: if `u ∈ H^{r,p}` and
  `Op(c) u ∈ H^{s,p}`, then `ψ u ∈ H^{s + m,p}`. It rests on the `H^{s,p}` mapping of `Op(a)` on
  tempered distributions (`TemperedDistribution.MemSobolev.quantizeTempered`), read off from the
  operator `TauCeti.Symbol.quantizeUniformBesselPotentialSpace`, which is `Op(a)` on the tempered
  distributions of the elements of `H^{s,p}`
  (`TauCeti.Symbol.HasBesselPotentialSpaceExtension.toDistr_quantizeUniformBesselPotentialSpace`).
* `TauCeti.Symbol.postcomp_toDistr_quantizeUniformBesselPotentialSpace`: for a symbol `a` with
  values in `V →L[ℂ] W` and compact spatial support, the component `ℓ ∘ Op(a) u` of its
  quantization on `H^{s,p}`, `1 < p < ∞`, is the sum of the scalar quantizations of the entries
  `ℓ ∘ a ∘ e_j` applied to the coordinates of `u`, the `H^{s,p}` form of
  `TauCeti.Symbol.postcomp_toDistr_quantizeSobolev`. It rests on
  `TauCeti.Symbol.quantizeUniformBesselPotentialSpace_map`.
* `TauCeti.Symbol.memSobolev_smulLeftCLM_of_memSobolev_quantizeSobolev_of_one_lt` and
  `TauCeti.Symbol.memLittleBesov_smulLeftCLM_of_memLittleBesov_quantizeSobolev`: interior
  regularity of systems on `H^{s,p}`, `1 < p < ∞`, and on the little Besov spaces `b^s_{p,∞}`,
  `1 ≤ p ≤ ∞`: if `u ∈ H^r(ℝⁿ; V)` and `Op(c) u` lies in `H^{s,p}` (respectively `b^s_{p,∞}`),
  then so does `ψ u` at the order `s + m`. As on the Besov scale, `Op(ψ b)` acts through its scalar
  entries (`TauCeti.Symbol.memSobolev_toDistr_quantizeSobolev_of_one_lt`,
  `TauCeti.Symbol.memLittleBesov_toDistr_quantizeSobolev`), and `Op(R) u` lies in every space of
  either scale (`TauCeti.Symbol.IsSmoothing.memLittleBesov_toDistr_quantizeSobolev` for the
  little Besov spaces). Since the a priori regularity is only `u ∈ H^r`, no little Besov
  regularity of `u` is needed here.

## The local parametrix

Let `q(x, ξ) = ψ(x) b(x, ξ)`. Each term of the formal composition `q # p` is `ψ` times the
corresponding term of `b # a`
(`TauCeti.Symbol.coefficient_sharpTerm_of_eq_smul_of_eventuallyEq`): the frequency derivatives of
`q` carry the factor `ψ(x)`, and near the support of `ψ` the position derivatives of `p` are those
of `a`. With the asymptotic expansion of the composition symbol, `q # p` therefore agrees with
`ψ(x)` up to symbols of every order (`TauCeti.Symbol.isSmoothing_sharp_sub_ofSpatial`):

`q # p = ψ + R` with `R` smoothing.

On Bessel-potential spaces `Op(q # p) = Op(q) ∘ Op(p)` (`TauCeti.Symbol.quantizeSobolev_sharp`)
and `Op(ψ)` is the multiplication by `ψ` (`TauCeti.Symbol.quantizeSobolev_ofSpatial_smul`), so

`ψ u = Op(q) (Op(p) u) - Op(R) u`.

The operator `Op(q)` maps `H^s` to `H^{s + m}`, and `Op(R)` maps `H^r` to `H^{s + m}` since `R`
has order `r - (s + m)`. Both statements follow, and the same identity on `H^{r,p}`
(`TauCeti.Symbol.toDistr_quantizeUniformBesselPotentialSpace_sharp`,
`TauCeti.Symbol.toDistr_quantizeUniformBesselPotentialSpace_ofSpatial_smul_id`) gives the `Lᵖ`
versions. On tempered distributions the identity follows from
`TauCeti.Symbol.quantizeTempered_sharp` and `TauCeti.Symbol.quantizeTempered_ofSpatial_smul_id`.

## References

* M. E. Taylor, *Pseudodifferential Operators: Four Lectures at MSRI*, September 2008,
  Lecture I, (4.6)–(4.11), and Lecture II, (3.1)–(3.8) (the `Lᵖ` estimates by the same parametrix
  argument); Lecture I, (3.32)–(3.34) (pseudodifferential operators on the Zygmund spaces, for the
  Besov version).
* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, §18.1.
-/

public section

noncomputable section

open Filter Finset Set TemperedDistribution
open scoped Topology BesselPotentialSpace SchwartzMap ContDiff ENNReal

namespace TauCeti

namespace Symbol

variable {n : ℕ} {m : ℝ}

/-! ### The norm bound of the estimates -/

section NormBound

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup W]
  [NormedSpace ℂ W]

/-- The norm bound behind both interior estimates: `‖Q x - T y‖ ≤ max ‖Q‖ ‖T‖ (‖x‖ + ‖y‖)`, with
`Q x` and `T y` moved to a common Bessel-potential space `H^{s,p}`. -/
private theorem norm_copy_sub_copy_le [CompleteSpace V] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {E F : Type*} [SeminormedAddCommGroup E] [NormedSpace ℂ E] [SeminormedAddCommGroup F]
    [NormedSpace ℂ F] {s t t' : ℝ} (Q : E →L[ℂ] H^{t, p}(CoordinateSpace n, V))
    (T : F →L[ℂ] H^{t', p}(CoordinateSpace n, V)) (x : E) (y : F) (ht : t = s) (ht' : t' = s) :
    ‖(Q x).copy s ht - (T y).copy s ht'‖ ≤ max ‖Q‖ ‖T‖ * (‖x‖ + ‖y‖) :=
  calc _ ≤ ‖Q x‖ + ‖T y‖ := by
        simpa only [BesselPotentialSpace.norm_copy] using
          norm_sub_le ((Q x).copy s ht) ((T y).copy s ht')
    _ ≤ ‖Q‖ * ‖x‖ + ‖T‖ * ‖y‖ := add_le_add (Q.le_opNorm x) (T.le_opNorm y)
    _ ≤ _ := by
      rw [mul_add]
      gcongr
      exacts [le_max_left _ _, le_max_right _ _]

end NormBound

/-! ### The remainder of the local parametrix -/

section Remainder

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
  [NormedAddCommGroup W] [NormedSpace ℂ W] [CompleteSpace W]

/-- The remainder of the local parametrix behind every interior regularity statement: `ψ b # c - ψ`
is smoothing, so for every order `μ` its coefficient is that of a smoothing symbol `R` of order
`μ`, which has compact spatial support. -/
private theorem exists_coefficient_eq_sharp_sub_ofSpatial {a : Symbol n V W m}
    {b : Symbol n W V (-m)} {ψ : 𝓢(CoordinateSpace n, ℂ)} {c : Symbol n V W m}
    (hab : IsAsymptoticSum (m := fun k : ℕ ↦ -m + m - k)
      (inclusion (by simp) (const (.id ℂ V))) (b.sharpTerm a))
    (hψ : HasCompactSupport ψ) (hc : c.HasCompactSpatialSupport)
    (hca : ∀ᶠ x in 𝓝ˢ (tsupport ψ), ∀ ξ, c.coefficient (x, ξ) = a.coefficient (x, ξ))
    (μ : ℝ) :
    ∃ R : Symbol n V V μ, R.IsSmoothing ∧ R.HasCompactSpatialSupport ∧
      R.coefficient = ((smulLeft (ψ.smooth ⊤) b).sharp c hc - inclusion (neg_add_cancel m).ge
        (ofSpatial (fun x ↦ ψ x • ContinuousLinearMap.id ℂ V)
          ((ψ.smooth ⊤).smul contDiff_const))).coefficient := by
  have hsm := isSmoothing_sharp_sub_ofSpatial hab (ψ.smooth ⊤)
    (fun x ξ ↦ coefficient_smulLeft (ψ.smooth ⊤) b (x, ξ)) hc hca
  obtain ⟨R, hR⟩ := isSmoothing_iff.1 hsm μ
  refine ⟨R, hsm.of_coefficient_eq hR, ?_, hR⟩
  exact (((hasCompactSpatialSupport_smulLeft _ hψ b).sharp hc).sub
    (((hasCompactSpatialSupport_ofSpatial_iff _).2 hψ.smul_right).inclusion _)).of_coefficient_eq
      hR

end Remainder

/-! ### Interior regularity -/

section Regularity

variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]

variable {a : Symbol n V W m} {b : Symbol n W V (-m)} {ψ : 𝓢(CoordinateSpace n, ℂ)}
  {p : Symbol n V W m}

/-- The parametrix identity `ψ u = Op(ψ b) (Op(p) u) - Op(R) u` on `H^r`, with a smoothing symbol
`R`, of which `Op(R)` is taken at the order `μ`. -/
private theorem exists_toDistr_quantizeSobolev_localize
    (hab : IsAsymptoticSum (m := fun k : ℕ ↦ -m + m - k)
      (inclusion (by simp) (const (.id ℂ V))) (b.sharpTerm a))
    (hψ : HasCompactSupport ψ) (hp : p.HasCompactSpatialSupport)
    (hpa : ∀ᶠ x in 𝓝ˢ (tsupport ψ), ∀ ξ, p.coefficient (x, ξ) = a.coefficient (x, ξ))
    (μ : ℝ) :
    ∃ (R : Symbol n V V μ) (hR : R.HasCompactSpatialSupport), R.IsSmoothing ∧ ∀ (r : ℝ)
      (u : H^{r}(CoordinateSpace n, V)),
        smulLeftCLM V (ψ : CoordinateSpace n → ℂ) u.toDistr =
          ((smulLeft (ψ.smooth ⊤) b).quantizeSobolev (hasCompactSpatialSupport_smulLeft _ hψ b)
            (r - m) (p.quantizeSobolev hp r u)).toDistr - (R.quantizeSobolev hR r u).toDistr := by
  have hψ' : ContDiff ℝ ∞ (ψ : CoordinateSpace n → ℂ) := ψ.smooth ⊤
  set ψs := ofSpatial (fun x ↦ ψ x • ContinuousLinearMap.id ℂ V) (hψ'.smul contDiff_const)
  have hψs : ψs.HasCompactSpatialSupport :=
    (hasCompactSpatialSupport_ofSpatial_iff _).2 hψ.smul_right
  have hq := hasCompactSpatialSupport_smulLeft hψ' hψ b
  have hqp := hq.sharp hp
  obtain ⟨R, hRs, hRc, hR⟩ := exists_coefficient_eq_sharp_sub_ofSpatial hab hψ hp hpa μ
  refine ⟨R, hRc, hRs, fun r u ↦ ?_⟩
  have hcomp := congrArg (fun T ↦ (T u).toDistr) (quantizeSobolev_sharp hq hp hqp r)
  have hsub := congrArg (fun T ↦ (T u).toDistr)
    (quantizeSobolev_sub hqp (hψs.inclusion (neg_add_cancel m).ge) (hqp.sub (hψs.inclusion _)) r)
  -- `Op(ψ) u` is the multiplication `ψ u`.
  have hmul : (((ψs.inclusion (neg_add_cancel m).ge).quantizeSobolev
      (hψs.inclusion _) r) u).toDistr = smulLeftCLM V (ψ : CoordinateSpace n → ℂ) u.toDistr := by
    simp only [quantizeSobolev_inclusion _ hψs, ψs, quantizeSobolev_ofSpatial_smul,
      ContinuousLinearMap.comp_apply, BesselPotentialSpace.toDistr_inclusion,
      BesselPotentialSpace.toDistr_smulLeftCLM]
  simp only [ContinuousLinearMap.comp_apply, BesselPotentialSpace.toDistr_inclusion,
    sub_apply, BesselPotentialSpace.toDistr_sub, hmul] at hcomp hsub
  rw [toDistr_quantizeSobolev_congr hR hRc (hqp.sub (hψs.inclusion _)) rfl, hsub,
    ← hcomp]
  abel

/-- **Interior elliptic regularity.** Let `b` be a formal left parametrix of the symbol `a` of
order `m`, `1 ∼ ∑ₖ sharpTerm b a k`, let `ψ` be a compactly supported Schwartz function, and `p`
a symbol with compact spatial support which agrees with `a` at all positions near the support of
`ψ`. If `u ∈ H^r` and `Op(p) u ∈ H^s`, then `ψ u ∈ H^{s + m}`. -/
theorem memSobolev_smulLeftCLM_of_memSobolev_quantizeSobolev
    (hab : IsAsymptoticSum (m := fun k : ℕ ↦ -m + m - k)
      (inclusion (by simp) (const (.id ℂ V))) (b.sharpTerm a))
    (hψ : HasCompactSupport ψ) (hp : p.HasCompactSpatialSupport)
    (hpa : ∀ᶠ x in 𝓝ˢ (tsupport ψ), ∀ ξ, p.coefficient (x, ξ) = a.coefficient (x, ξ))
    {r s : ℝ} (u : H^{r}(CoordinateSpace n, V))
    (hu : MemSobolev s 2 (p.quantizeSobolev hp r u).toDistr) :
    MemSobolev (s + m) 2 (smulLeftCLM V (ψ : CoordinateSpace n → ℂ) u.toDistr) := by
  obtain ⟨R, hR, -, hψu⟩ := exists_toDistr_quantizeSobolev_localize hab hψ hp hpa (r - (s + m))
  have hq := hasCompactSpatialSupport_smulLeft (ψ.smooth ⊤) hψ b
  rw [hψu r u, toDistr_quantizeSobolev_congr rfl hq hq
    (MemSobolev.toBesselPotentialSpace_toDistr hu).symm]
  exact (BesselPotentialSpace.memSobolev_toDistr_of_eq _ (by ring)).sub
    (BesselPotentialSpace.memSobolev_toDistr_of_eq _ (by ring))

/-- **Interior elliptic estimate.** Let `b` be a formal left parametrix of the symbol `a` of order
`m`, `1 ∼ ∑ₖ sharpTerm b a k`, let `ψ` be a compactly supported Schwartz function, and `p` a
symbol with compact spatial support which agrees with `a` at all positions near the support of
`ψ`. For all real `r` and `s` there is a constant `C` with

`‖ψ u‖_{H^{s + m}} ≤ C (‖Op(p) u‖_{H^s} + ‖u‖_{H^r})`

for every `u ∈ H^r` with `Op(p) u ∈ H^s`. Here `f` and `v` are elements of `H^s` and `H^{s + m}`
with the tempered distributions `Op(p) u` and `ψ u`; the latter exists by
`TauCeti.Symbol.memSobolev_smulLeftCLM_of_memSobolev_quantizeSobolev`. The order `r` is
arbitrary: `u` need not lie in `H^{s + m}`. -/
theorem exists_norm_sobolev_le_of_toDistr_eq_smulLeftCLM
    (hab : IsAsymptoticSum (m := fun k : ℕ ↦ -m + m - k)
      (inclusion (by simp) (const (.id ℂ V))) (b.sharpTerm a))
    (hψ : HasCompactSupport ψ) (hp : p.HasCompactSpatialSupport)
    (hpa : ∀ᶠ x in 𝓝ˢ (tsupport ψ), ∀ ξ, p.coefficient (x, ξ) = a.coefficient (x, ξ))
    (r s : ℝ) :
    ∃ C, ∀ (u : H^{r}(CoordinateSpace n, V)) (f : H^{s}(CoordinateSpace n, W))
      (v : H^{s + m}(CoordinateSpace n, V)),
        f.toDistr = (p.quantizeSobolev hp r u).toDistr →
        v.toDistr = smulLeftCLM V (ψ : CoordinateSpace n → ℂ) u.toDistr →
          ‖v‖ ≤ C * (‖f‖ + ‖u‖) := by
  obtain ⟨R, hR, -, hψu⟩ := exists_toDistr_quantizeSobolev_localize hab hψ hp hpa (r - (s + m))
  have hq := hasCompactSpatialSupport_smulLeft (ψ.smooth ⊤) hψ b
  set Q := (smulLeft (ψ.smooth ⊤) b).quantizeSobolev hq s
  set T := R.quantizeSobolev hR r
  refine ⟨max ‖Q‖ ‖T‖, fun u f v hf hv ↦ ?_⟩
  -- `v = ψ u = Q f - T u`, compared in `H^{s + m}`.
  have hXY : v = (Q f).copy (s + m) (by ring) - (T u).copy (s + m) (by ring) := by
    refine BesselPotentialSpace.ext ?_
    rw [hv, BesselPotentialSpace.toDistr_sub, BesselPotentialSpace.toDistr_copy _ (by ring),
      BesselPotentialSpace.toDistr_copy _ (by ring), hψu r u,
      toDistr_quantizeSobolev_congr rfl hq hq hf.symm]
  exact hXY ▸ norm_copy_sub_copy_le Q T _ _ _ _

end Regularity

/-! ### Interior regularity of systems on Besov spaces -/

section SystemBesov

variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [FiniteDimensional ℂ V] [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]
  [FiniteDimensional ℂ W] {a c : Symbol n V W m} {b : Symbol n W V (-m)}
  {ψ : 𝓢(CoordinateSpace n, ℂ)} {φ : ContDiffBump (0 : CoordinateSpace n)} {p q : ℝ≥0∞}
  [Fact (1 ≤ p)] [Fact (1 ≤ q)]

/-- **Interior elliptic regularity of systems on Besov spaces.** Let `V` and `W` be
finite-dimensional, let `b` be a formal left parametrix of the symbol `a` of order `m` with values
in `V →L[ℂ] W`, `1 ∼ ∑ₖ sharpTerm b a k`, let `ψ` be a compactly supported Schwartz function, and
`c` a symbol with compact spatial support which agrees with `a` at all positions near the support
of `ψ`. If `u ∈ H^r(ℝⁿ; V)` and `Op(c) u ∈ B^s_{p,q}`, then `ψ u ∈ B^{s + m}_{p,q}`, for all
`1 ≤ p, q ≤ ∞`. For `p = q = ∞` this is regularity on the Hölder–Zygmund scale `𝒞^s`. The order
`r` is arbitrary, and `u` is not assumed to lie in any Besov space. -/
theorem memBesov_smulLeftCLM_of_memBesov_quantizeSobolev
    (hab : IsAsymptoticSum (m := fun k : ℕ ↦ -m + m - k)
      (inclusion (by simp) (const (.id ℂ V))) (b.sharpTerm a))
    (hψ : HasCompactSupport ψ) (hc : c.HasCompactSpatialSupport)
    (hca : ∀ᶠ x in 𝓝ˢ (tsupport ψ), ∀ ξ, c.coefficient (x, ξ) = a.coefficient (x, ξ))
    {r s : ℝ} (u : H^{r}(CoordinateSpace n, V))
    (hu : (c.quantizeSobolev hc r u).toDistr.MemBesov φ s p q) :
    (smulLeftCLM V (ψ : CoordinateSpace n → ℂ) u.toDistr).MemBesov φ (s + m) p q := by
  obtain ⟨R, hR, hRs, hψu⟩ := exists_toDistr_quantizeSobolev_localize hab hψ hc hca 0
  rw [hψu r u]
  -- `Op(ψ b)` gains back `m` orders on `Op(c) u`, and `Op(R) u` lies in every Besov space.
  refine MemBesov.sub ?_ (hRs.memBesov_toDistr_quantizeSobolev hR u φ _ p
    (zero_lt_one.trans_le (Fact.out : (1 : ℝ≥0∞) ≤ q)).ne')
  simpa only [sub_neg_eq_add] using
    memBesov_toDistr_quantizeSobolev (hasCompactSpatialSupport_smulLeft (ψ.smooth ⊤) hψ b) hu

/-- **Interior elliptic estimate for systems on Besov spaces.** Let `V` and `W` be
finite-dimensional, let `b` be a formal left parametrix of the symbol `a` of order `m` with values
in `V →L[ℂ] W`, `1 ∼ ∑ₖ sharpTerm b a k`, let `ψ` be a compactly supported Schwartz function, and
`c` a symbol with compact spatial support which agrees with `a` at all positions near the support
of `ψ`. For all real `r` and `s` and all `1 ≤ p, q ≤ ∞` there is a constant `C` with

`‖ψ w‖_{B^{s + m}_{p,q}} ≤ C (‖Op(c) w‖_{B^s_{p,q}} + ‖w‖_{B^r_{p,q}})`

for every `w ∈ H^t(ℝⁿ; V)`, of any order `t`, with `w ∈ B^r_{p,q}` and `Op(c) w ∈ B^s_{p,q}`.
Here `u`, `f` and `v` are the elements of `B^r_{p,q}`, `B^s_{p,q}` and `B^{s + m}_{p,q}` with the
tempered distributions `w`, `Op(c) w` and `ψ w`; the last exists by
`TauCeti.Symbol.memBesov_smulLeftCLM_of_memBesov_quantizeSobolev`. The constant does not depend on
`t`. For `p = q = ∞` this is the estimate on the Hölder–Zygmund scale `𝒞^s`. -/
theorem exists_norm_besov_le_of_toDistr_eq_quantizeSobolev
    (hab : IsAsymptoticSum (m := fun k : ℕ ↦ -m + m - k)
      (inclusion (by simp) (const (.id ℂ V))) (b.sharpTerm a))
    (hψ : HasCompactSupport ψ) (hc : c.HasCompactSpatialSupport)
    (hca : ∀ᶠ x in 𝓝ˢ (tsupport ψ), ∀ ξ, c.coefficient (x, ξ) = a.coefficient (x, ξ))
    (r s : ℝ) :
    ∃ C, ∀ (t : ℝ) (w : H^{t}(CoordinateSpace n, V)) (u : BesovSpace V φ r p q)
      (f : BesovSpace W φ s p q) (v : BesovSpace V φ (s + m) p q),
        u.toDistr = w.toDistr →
        f.toDistr = (c.quantizeSobolev hc t w).toDistr →
        v.toDistr = smulLeftCLM V (ψ : CoordinateSpace n → ℂ) w.toDistr →
          ‖v‖ ≤ C * (‖f‖ + ‖u‖) := by
  obtain ⟨R, hR, -, hψu⟩ := exists_toDistr_quantizeSobolev_localize hab hψ hc hca (r - (s + m))
  have hq := hasCompactSpatialSupport_smulLeft (ψ.smooth ⊤) hψ b
  set bV := Module.finBasis ℂ V
  set bW := Module.finBasis ℂ W
  -- The `i`-th coordinate of `ψ w = Op(ψ b) (Op(c) w) - Op(R) w` is a sum of scalar quantizations
  -- of the entries of `ψ b` and `R`, applied to the coordinates of `Op(c) w` and `w`.
  set A : Fin (Module.finrank ℂ V) → BesovSpace W φ s p q →L[ℂ] BesovSpace ℂ φ (s + m) p q :=
    fun i ↦ ∑ k, quantizeBesov ℂ φ p q ((smulLeft (ψ.smooth ⊤) b).map
      (entryMap (bV.coord i).toContinuousLinearMap (bW k))) (hq.map _).isUniform (by ring) ∘L
        BesovSpace.postcomp φ s p q (bW.coord k).toContinuousLinearMap
  set B : Fin (Module.finrank ℂ V) → BesovSpace V φ r p q →L[ℂ] BesovSpace ℂ φ (s + m) p q :=
    fun i ↦ ∑ j, quantizeBesov ℂ φ p q (R.map (entryMap (bV.coord i).toContinuousLinearMap (bV j)))
      (hR.map _).isUniform (by ring) ∘L
        BesovSpace.postcomp φ r p q (bV.coord j).toContinuousLinearMap
  set S : Fin (Module.finrank ℂ V) → BesovSpace ℂ φ (s + m) p q →L[ℂ] BesovSpace V φ (s + m) p q :=
    fun i ↦ BesovSpace.postcomp φ (s + m) p q (ContinuousLinearMap.toSpanSingleton ℂ (bV i))
  refine ⟨max ‖∑ i, S i ∘L A i‖ ‖∑ i, S i ∘L B i‖, fun t w u f v hu hf hv ↦ ?_⟩
  have hcoord (i : Fin (Module.finrank ℂ V)) :
      BesovSpace.postcomp φ (s + m) p q (bV.coord i).toContinuousLinearMap v = A i f - B i u := by
    refine BesovSpace.ext ?_
    rw [BesovSpace.toDistr_postcomp, hv, hψu t w, map_sub,
      postcomp_toDistr_quantizeSobolev hq bW, postcomp_toDistr_quantizeSobolev hR bV,
      BesovSpace.toDistr_sub, ← BesovSpace.toDistrCLM_apply, ← BesovSpace.toDistrCLM_apply]
    simp only [A, B, _root_.sum_apply, map_sum, ContinuousLinearMap.comp_apply,
      BesovSpace.toDistrCLM_apply, toDistr_quantizeBesov, BesovSpace.toDistr_postcomp, ← hf, ← hu]
  -- Reassemble `v` from its coordinates.
  have hvAB : v = (∑ i, S i ∘L A i) f - (∑ i, S i ∘L B i) u := by
    rw [← BesovSpace.sum_postcomp_toSpanSingleton_coord bV v]
    simp only [hcoord, S, _root_.sum_apply, ContinuousLinearMap.comp_apply, map_sub,
      Finset.sum_sub_distrib]
  calc ‖v‖ ≤ ‖(∑ i, S i ∘L A i) f‖ + ‖(∑ i, S i ∘L B i) u‖ := hvAB ▸ norm_sub_le _ _
    _ ≤ ‖∑ i, S i ∘L A i‖ * ‖f‖ + ‖∑ i, S i ∘L B i‖ * ‖u‖ :=
      add_le_add (ContinuousLinearMap.le_opNorm _ f) (ContinuousLinearMap.le_opNorm _ u)
    _ ≤ _ := by
      rw [mul_add]
      gcongr
      exacts [le_max_left _ _, le_max_right _ _]

end SystemBesov

/-! ### Interior regularity on `H^{s,p}` -/

section BesselPotentialSpace

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  [CompleteSpace V] [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  [CompleteSpace W] {a : Symbol n V W m} {b : Symbol n W V (-m)} {ψ : 𝓢(CoordinateSpace n, ℂ)}
  {c : Symbol n V W m} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The parametrix identity `ψ u = Op(ψ b) (Op(c) u) - Op(R) u` on `H^{r,p}`, with a symbol `R`
of every order, of which `Op(R)` is taken at the order `μ`. -/
private theorem exists_toDistr_quantizeUniformBesselPotentialSpace_localize
    (hab : IsAsymptoticSum (m := fun k : ℕ ↦ -m + m - k)
      (inclusion (by simp) (const (.id ℂ V))) (b.sharpTerm a))
    (hψ : HasCompactSupport ψ) (hc : c.HasCompactSpatialSupport)
    (hca : ∀ᶠ x in 𝓝ˢ (tsupport ψ), ∀ ξ, c.coefficient (x, ξ) = a.coefficient (x, ξ))
    (hp : 1 < p) (hp_top : p ≠ (∞ : ℝ≥0∞)) (μ : ℝ) :
    ∃ (R : Symbol n V V μ) (hR : R.HasCompactSpatialSupport), ∀ (r : ℝ)
      (u : H^{r, p}(CoordinateSpace n, V)),
        smulLeftCLM V (ψ : CoordinateSpace n → ℂ) u.toDistr =
          ((smulLeft (ψ.smooth ⊤) b).quantizeUniformBesselPotentialSpace
            (hasCompactSpatialSupport_smulLeft _ hψ b).isUniform (r - m) p
            (c.quantizeUniformBesselPotentialSpace hc.isUniform r p u)).toDistr -
          (R.quantizeUniformBesselPotentialSpace hR.isUniform r p u).toDistr := by
  have hψ' : ContDiff ℝ ∞ (ψ : CoordinateSpace n → ℂ) := ψ.smooth ⊤
  set ψs := ofSpatial (fun x ↦ ψ x • ContinuousLinearMap.id ℂ V) (hψ'.smul contDiff_const)
  have hψs : ψs.HasCompactSpatialSupport :=
    (hasCompactSpatialSupport_ofSpatial_iff _).2 hψ.smul_right
  have hq := hasCompactSpatialSupport_smulLeft hψ' hψ b
  have hqc := hq.sharp hc
  have hψs' := hψs.inclusion (neg_add_cancel m).ge
  obtain ⟨R, -, hRc, hR⟩ := exists_coefficient_eq_sharp_sub_ofSpatial hab hψ hc hca μ
  refine ⟨R, hRc, fun r u ↦ ?_⟩
  -- `Op(R) u = Op(q # c) u - ψ u = Op(q) (Op(c) u) - ψ u`.
  have hRu : (R.quantizeUniformBesselPotentialSpace hRc.isUniform r p u).toDistr =
      ((smulLeft hψ' b).quantizeUniformBesselPotentialSpace hq.isUniform (r - m) p
        (c.quantizeUniformBesselPotentialSpace hc.isUniform r p u)).toDistr -
        smulLeftCLM V (ψ : CoordinateSpace n → ℂ) u.toDistr := by
    rw [hRc.toDistr_quantizeUniformBesselPotentialSpace_congr (hqc.sub hψs') hR hp hp_top rfl,
      hqc.quantizeUniformBesselPotentialSpace_sub hψs' r hp hp_top,
      _root_.sub_apply,
      BesselPotentialSpace.toDistr_sub,
      toDistr_quantizeUniformBesselPotentialSpace_sharp hq hc r hp hp_top,
      hψs'.toDistr_quantizeUniformBesselPotentialSpace_congr hψs (by simp [coefficient_inclusion])
        hp hp_top rfl,
      toDistr_quantizeUniformBesselPotentialSpace_ofSpatial_smul_id ψ hψs r hp hp_top]
  rw [hRu, sub_sub_cancel]

/-- **Interior elliptic regularity on `H^{s,p}`.** Let `1 < p < ∞`, let `V` and `W` be
finite-dimensional, let `b` be a formal left parametrix of the symbol `a` of order `m`,
`1 ∼ ∑ₖ sharpTerm b a k`, let `ψ` be a compactly supported Schwartz function, and `c` a symbol with
compact spatial support which agrees with `a` at all positions near the support of `ψ`. If
`u ∈ H^{r,p}` and `Op(c) u ∈ H^{s,p}`, then `ψ u ∈ H^{s + m,p}`. Every symbol elliptic above some
radius has such a parametrix (`TauCeti.Symbol.IsEllipticAbove.exists_isAsymptoticSum_sharpTerm`). -/
theorem memSobolev_smulLeftCLM_of_memSobolev_quantizeUniformBesselPotentialSpace
    (hab : IsAsymptoticSum (m := fun k : ℕ ↦ -m + m - k)
      (inclusion (by simp) (const (.id ℂ V))) (b.sharpTerm a))
    (hψ : HasCompactSupport ψ) (hc : c.HasCompactSpatialSupport)
    (hca : ∀ᶠ x in 𝓝ˢ (tsupport ψ), ∀ ξ, c.coefficient (x, ξ) = a.coefficient (x, ξ))
    (hp : 1 < p) (hp_top : p ≠ (∞ : ℝ≥0∞)) {r s : ℝ} (u : H^{r, p}(CoordinateSpace n, V))
    (hu : MemSobolev s p (c.quantizeUniformBesselPotentialSpace hc.isUniform r p u).toDistr) :
    MemSobolev (s + m) p (smulLeftCLM V (ψ : CoordinateSpace n → ℂ) u.toDistr) := by
  obtain ⟨R, hR, hψu⟩ := exists_toDistr_quantizeUniformBesselPotentialSpace_localize hab hψ hc hca
    hp hp_top (r - (s + m))
  have hq := hasCompactSpatialSupport_smulLeft (ψ.smooth ⊤) hψ b
  rw [hψu r u, hq.toDistr_quantizeUniformBesselPotentialSpace_congr hq rfl hp hp_top
    (MemSobolev.toBesselPotentialSpace_toDistr hu).symm]
  exact (BesselPotentialSpace.memSobolev_toDistr_of_eq _ (by ring)).sub
    (BesselPotentialSpace.memSobolev_toDistr_of_eq _ (by ring))

/-- **Interior elliptic regularity on `H^{s,p}` for elliptic symbols.** Let `1 < p < ∞`, let `V`
and `W` be finite-dimensional, let `a` be a symbol of order `m` elliptic above some radius, let `ψ`
be a compactly supported Schwartz function, and `c` a symbol with compact spatial support which
agrees with `a` at all positions near the support of `ψ`. If `u ∈ H^{r,p}` and
`Op(c) u ∈ H^{s,p}`, then `ψ u ∈ H^{s + m,p}`. -/
theorem IsEllipticAbove.memSobolev_smulLeftCLM_of_memSobolev_quantizeUniformBesselPotentialSpace
    {R : ℝ} (ha : a.IsEllipticAbove R) (hψ : HasCompactSupport ψ)
    (hc : c.HasCompactSpatialSupport)
    (hca : ∀ᶠ x in 𝓝ˢ (tsupport ψ), ∀ ξ, c.coefficient (x, ξ) = a.coefficient (x, ξ))
    (hp : 1 < p) (hp_top : p ≠ (∞ : ℝ≥0∞)) {r s : ℝ} (u : H^{r, p}(CoordinateSpace n, V))
    (hu : MemSobolev s p (c.quantizeUniformBesselPotentialSpace hc.isUniform r p u).toDistr) :
    MemSobolev (s + m) p (smulLeftCLM V (ψ : CoordinateSpace n → ℂ) u.toDistr) :=
  have ⟨_, hab, _⟩ := ha.exists_isAsymptoticSum_sharpTerm
  Symbol.memSobolev_smulLeftCLM_of_memSobolev_quantizeUniformBesselPotentialSpace hab hψ hc hca hp
    hp_top u hu

/-- **Interior elliptic estimate on `H^{s,p}`.** Let `1 < p < ∞`, let `V` and `W` be
finite-dimensional, let `b` be a formal left parametrix of the symbol `a` of order `m`,
`1 ∼ ∑ₖ sharpTerm b a k`, let `ψ` be a compactly supported Schwartz function, and `c` a symbol with
compact spatial support which agrees with `a` at all positions near the support of `ψ`. For all
real `r` and `s` there is a constant `C` with

`‖ψ u‖_{H^{s + m,p}} ≤ C (‖Op(c) u‖_{H^{s,p}} + ‖u‖_{H^{r,p}})`

for every `u ∈ H^{r,p}` with `Op(c) u ∈ H^{s,p}`. Here `f` and `v` are elements of `H^{s,p}` and
`H^{s + m,p}` with the tempered distributions `Op(c) u` and `ψ u`; the latter exists by
`TauCeti.Symbol.memSobolev_smulLeftCLM_of_memSobolev_quantizeUniformBesselPotentialSpace`. The
order `r` is arbitrary: `u` need not lie in `H^{s + m,p}`. -/
theorem exists_norm_le_of_toDistr_eq_smulLeftCLM
    (hab : IsAsymptoticSum (m := fun k : ℕ ↦ -m + m - k)
      (inclusion (by simp) (const (.id ℂ V))) (b.sharpTerm a))
    (hψ : HasCompactSupport ψ) (hc : c.HasCompactSpatialSupport)
    (hca : ∀ᶠ x in 𝓝ˢ (tsupport ψ), ∀ ξ, c.coefficient (x, ξ) = a.coefficient (x, ξ))
    (hp : 1 < p) (hp_top : p ≠ (∞ : ℝ≥0∞)) (r s : ℝ) :
    ∃ C, ∀ (u : H^{r, p}(CoordinateSpace n, V)) (f : H^{s, p}(CoordinateSpace n, W))
      (v : H^{s + m, p}(CoordinateSpace n, V)),
        f.toDistr = (c.quantizeUniformBesselPotentialSpace hc.isUniform r p u).toDistr →
        v.toDistr = smulLeftCLM V (ψ : CoordinateSpace n → ℂ) u.toDistr →
          ‖v‖ ≤ C * (‖f‖ + ‖u‖) := by
  obtain ⟨R, hR, hψu⟩ := exists_toDistr_quantizeUniformBesselPotentialSpace_localize hab hψ hc hca
    hp hp_top (r - (s + m))
  have hq := hasCompactSpatialSupport_smulLeft (ψ.smooth ⊤) hψ b
  set Q := (smulLeft (ψ.smooth ⊤) b).quantizeUniformBesselPotentialSpace hq.isUniform s p
  set T := R.quantizeUniformBesselPotentialSpace hR.isUniform r p
  refine ⟨max ‖Q‖ ‖T‖, fun u f v hf hv ↦ ?_⟩
  -- `v = ψ u = Q f - T u`, compared in `H^{s + m,p}`.
  have hXY : v = (Q f).copy (s + m) (by ring) - (T u).copy (s + m) (by ring) := by
    refine BesselPotentialSpace.ext ?_
    rw [hv, BesselPotentialSpace.toDistr_sub, BesselPotentialSpace.toDistr_copy _ (by ring),
      BesselPotentialSpace.toDistr_copy _ (by ring), hψu r u,
      hq.toDistr_quantizeUniformBesselPotentialSpace_congr hq rfl hp hp_top hf]
  exact hXY ▸ norm_copy_sub_copy_le Q T _ _ _ _

/-- **Interior elliptic estimate on `H^{s,p}` for elliptic symbols.** Let `1 < p < ∞`, let `V` and
`W` be finite-dimensional, let `a` be a symbol of order `m` elliptic above some radius, let `ψ` be a
compactly supported Schwartz function, and `c` a symbol with compact spatial support which agrees
with `a` at all positions near the support of `ψ`. For all real `r` and `s` there is a constant `C`
with `‖ψ u‖_{H^{s + m,p}} ≤ C (‖Op(c) u‖_{H^{s,p}} + ‖u‖_{H^{r,p}})` for every `u ∈ H^{r,p}` with
`Op(c) u ∈ H^{s,p}`, where `f` and `v` are as in
`TauCeti.Symbol.exists_norm_le_of_toDistr_eq_smulLeftCLM`. -/
theorem IsEllipticAbove.exists_norm_le_of_toDistr_eq_smulLeftCLM
    {R : ℝ} (ha : a.IsEllipticAbove R) (hψ : HasCompactSupport ψ)
    (hc : c.HasCompactSpatialSupport)
    (hca : ∀ᶠ x in 𝓝ˢ (tsupport ψ), ∀ ξ, c.coefficient (x, ξ) = a.coefficient (x, ξ))
    (hp : 1 < p) (hp_top : p ≠ (∞ : ℝ≥0∞)) (r s : ℝ) :
    ∃ C, ∀ (u : H^{r, p}(CoordinateSpace n, V)) (f : H^{s, p}(CoordinateSpace n, W))
      (v : H^{s + m, p}(CoordinateSpace n, V)),
        f.toDistr = (c.quantizeUniformBesselPotentialSpace hc.isUniform r p u).toDistr →
        v.toDistr = smulLeftCLM V (ψ : CoordinateSpace n → ℂ) u.toDistr →
          ‖v‖ ≤ C * (‖f‖ + ‖u‖) :=
  have ⟨_, hab, _⟩ := ha.exists_isAsymptoticSum_sharpTerm
  Symbol.exists_norm_le_of_toDistr_eq_smulLeftCLM hab hψ hc hca hp hp_top r s

end BesselPotentialSpace

/-! ### Interior regularity on tempered distributions and Besov spaces -/

section Tempered

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] {a : Symbol n ℂ ℂ m}
  {b : Symbol n ℂ ℂ (-m)} {ψ : 𝓢(CoordinateSpace n, ℂ)} {c : Symbol n ℂ ℂ m}

/-- **The local parametrix identity on tempered distributions.** Let `b` be a formal left
parametrix of the scalar symbol `a` of order `m`, `1 ∼ ∑ₖ sharpTerm b a k`, let `ψ` be a compactly
supported Schwartz function, and `c` a symbol with compact spatial support which agrees with `a` at
all positions near the support of `ψ`. For every order `μ` there is a symbol `R` of order `μ` with
compact spatial support such that

`ψ u = Op(ψ b) (Op(c) u) - Op(R) u`

for every tempered distribution `u`. -/
theorem exists_smulLeftCLM_eq_quantizeTempered_sub_quantizeTempered
    (hab : IsAsymptoticSum (m := fun k : ℕ ↦ -m + m - k)
      (inclusion (by simp) (const (.id ℂ ℂ))) (b.sharpTerm a))
    (hψ : HasCompactSupport ψ) (hc : c.HasCompactSpatialSupport)
    (hca : ∀ᶠ x in 𝓝ˢ (tsupport ψ), ∀ ξ, c.coefficient (x, ξ) = a.coefficient (x, ξ)) (μ : ℝ) :
    ∃ (R : Symbol n ℂ ℂ μ) (hR : R.HasCompactSpatialSupport), ∀ u : 𝓢'(CoordinateSpace n, F),
      smulLeftCLM F (ψ : CoordinateSpace n → ℂ) u =
        quantizeTempered F (smulLeft (ψ.smooth ⊤) b)
            (hasCompactSpatialSupport_smulLeft _ hψ b).isUniform
            (quantizeTempered F c hc.isUniform u) -
          quantizeTempered F R hR.isUniform u := by
  have hψ' : ContDiff ℝ ∞ (ψ : CoordinateSpace n → ℂ) := ψ.smooth ⊤
  set ψs := ofSpatial (fun x ↦ ψ x • ContinuousLinearMap.id ℂ ℂ) (hψ'.smul contDiff_const)
  have hψs : ψs.HasCompactSpatialSupport :=
    (hasCompactSpatialSupport_ofSpatial_iff _).2 hψ.smul_right
  have hψs' := hψs.inclusion (neg_add_cancel m).ge
  have hq := hasCompactSpatialSupport_smulLeft hψ' hψ b
  have hqc := hq.sharp hc
  obtain ⟨R, -, hRc, hR⟩ := exists_coefficient_eq_sharp_sub_ofSpatial hab hψ hc hca μ
  -- `Op(q) ∘ Op(c) = Op(q # c) = Op(R) + Op(ψ)`, and `Op(ψ)` is the multiplication by `ψ`.
  have hsum : quantizeTempered F (smulLeft hψ' b) hq.isUniform ∘L
      quantizeTempered F c hc.isUniform =
        quantizeTempered F R hRc.isUniform + smulLeftCLM F (ψ : CoordinateSpace n → ℂ) := by
    rw [← quantizeTempered_sharp hq.isUniform hc,
      quantizeTempered_congr _ ((hqc.sub hψs').add hψs').isUniform (sub_add_cancel _ _).symm,
      quantizeTempered_add (hqc.sub hψs').isUniform hψs'.isUniform,
      quantizeTempered_congr _ hRc.isUniform hR.symm,
      quantizeTempered_inclusion hψs.isUniform,
      quantizeTempered_ofSpatial_smul_id ψ hψs.isUniform]
  refine ⟨R, hRc, fun u ↦ ?_⟩
  rw [← ContinuousLinearMap.comp_apply, hsum, add_apply, add_sub_cancel_left]

variable {φ : ContDiffBump (0 : CoordinateSpace n)} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]

/-- **Interior elliptic regularity on Besov spaces.** Let `b` be a formal left parametrix of the
scalar symbol `a` of order `m`, `1 ∼ ∑ₖ sharpTerm b a k`, let `ψ` be a compactly supported Schwartz
function, and `c` a symbol with compact spatial support which agrees with `a` at all positions near
the support of `ψ`. If the tempered distribution `u` lies in `B^r_{p,q}` and `Op(c) u` lies in
`B^s_{p,q}`, then `ψ u ∈ B^{s + m}_{p,q}`. For a scalar symbol `a` elliptic above some radius
and a scalar tempered distribution `u`, the hypothesis `u ∈ B^r_{p,q}` can be dropped
(`TauCeti.Symbol.IsEllipticAbove.memBesov_smulLeftCLM_of_memBesov_quantizeTempered`). -/
theorem memBesov_smulLeftCLM_of_memBesov_quantizeTempered [CompleteSpace F]
    (hab : IsAsymptoticSum (m := fun k : ℕ ↦ -m + m - k)
      (inclusion (by simp) (const (.id ℂ ℂ))) (b.sharpTerm a))
    (hψ : HasCompactSupport ψ) (hc : c.HasCompactSpatialSupport)
    (hca : ∀ᶠ x in 𝓝ˢ (tsupport ψ), ∀ ξ, c.coefficient (x, ξ) = a.coefficient (x, ξ))
    {r s : ℝ} {u : 𝓢'(CoordinateSpace n, F)} (hu : u.MemBesov φ r p q)
    (hcu : (quantizeTempered F c hc.isUniform u).MemBesov φ s p q) :
    (smulLeftCLM F (ψ : CoordinateSpace n → ℂ) u).MemBesov φ (s + m) p q := by
  obtain ⟨R, hR, hψu⟩ :=
    exists_smulLeftCLM_eq_quantizeTempered_sub_quantizeTempered (F := F) hab hψ hc hca (r - (s + m))
  -- `Op(ψ b)` has order `-m` and `Op(R)` has order `r - (s + m)`.
  have h₁ := hcu.quantizeTempered (hasCompactSpatialSupport_smulLeft (ψ.smooth ⊤) hψ b).isUniform
  have h₂ := hu.quantizeTempered hR.isUniform
  rw [sub_neg_eq_add] at h₁
  rw [sub_sub_cancel] at h₂
  exact hψu u ▸ h₁.sub h₂

/-- **Interior elliptic regularity on little Besov spaces.** Let `b` be a formal left parametrix
of the scalar symbol `a` of order `m`, `1 ∼ ∑ₖ sharpTerm b a k`, let `ψ` be a compactly supported
Schwartz function, and `c` a symbol with compact spatial support which agrees with `a` at all
positions near the support of `ψ`. If the tempered distribution `u` lies in `b^r_{p,∞}` and
`Op(c) u` lies in `b^s_{p,∞}`, then `ψ u ∈ b^{s + m}_{p,∞}`. -/
theorem memLittleBesov_smulLeftCLM_of_memLittleBesov_quantizeTempered [CompleteSpace F]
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

/-- **Interior elliptic estimate on Besov spaces.** Let `b` be a formal left parametrix of the
scalar symbol `a` of order `m`, `1 ∼ ∑ₖ sharpTerm b a k`, let `ψ` be a compactly supported Schwartz
function, and `c` a symbol with compact spatial support which agrees with `a` at all positions near
the support of `ψ`. For all real `r` and `s` there is a constant `C` with

`‖ψ u‖_{B^{s + m}_{p,q}} ≤ C (‖Op(c) u‖_{B^s_{p,q}} + ‖u‖_{B^r_{p,q}})`

for every `u ∈ B^r_{p,q}` with `Op(c) u ∈ B^s_{p,q}`. Here `f` and `v` are elements of
`B^s_{p,q}` and `B^{s + m}_{p,q}` with the tempered distributions `Op(c) u` and `ψ u`; the latter
exists by `TauCeti.Symbol.memBesov_smulLeftCLM_of_memBesov_quantizeTempered`. The order `r` is
arbitrary: `u` need not lie in `B^{s + m}_{p,q}`. This is the Besov counterpart of the estimate on
`H^{s,p}`, `TauCeti.Symbol.exists_norm_le_of_toDistr_eq_smulLeftCLM`. -/
theorem exists_norm_besov_le_of_toDistr_eq_smulLeftCLM [CompleteSpace F]
    (hab : IsAsymptoticSum (m := fun k : ℕ ↦ -m + m - k)
      (inclusion (by simp) (const (.id ℂ ℂ))) (b.sharpTerm a))
    (hψ : HasCompactSupport ψ) (hc : c.HasCompactSpatialSupport)
    (hca : ∀ᶠ x in 𝓝ˢ (tsupport ψ), ∀ ξ, c.coefficient (x, ξ) = a.coefficient (x, ξ))
    (r s : ℝ) :
    ∃ C, ∀ (u : BesovSpace F φ r p q) (f : BesovSpace F φ s p q) (v : BesovSpace F φ (s + m) p q),
      f.toDistr = quantizeTempered F c hc.isUniform u.toDistr →
      v.toDistr = smulLeftCLM F (ψ : CoordinateSpace n → ℂ) u.toDistr →
        ‖v‖ ≤ C * (‖f‖ + ‖u‖) := by
  obtain ⟨e, he, h⟩ :=
    exists_smulLeftCLM_eq_quantizeTempered_sub_quantizeTempered (F := F) hab hψ hc hca (r - (s + m))
  set Q := quantizeBesov F φ p q (smulLeft (ψ.smooth ⊤) b)
    (hasCompactSpatialSupport_smulLeft _ hψ b).isUniform (s := s) (s' := s + m) (by ring)
  set E := quantizeBesov F φ p q e he.isUniform (s := r) (s' := s + m) (by ring)
  refine ⟨max ‖Q‖ ‖E‖, fun u f v hf hv ↦ ?_⟩
  -- `v = ψ u = Q f - E u`.
  have hvQE : v = Q f - E u := by
    refine BesovSpace.ext ?_
    rw [hv, BesovSpace.toDistr_sub, toDistr_quantizeBesov, toDistr_quantizeBesov, hf, h u.toDistr]
  calc ‖v‖ ≤ ‖Q f‖ + ‖E u‖ := hvQE ▸ norm_sub_le _ _
    _ ≤ ‖Q‖ * ‖f‖ + ‖E‖ * ‖u‖ := add_le_add (Q.le_opNorm f) (E.le_opNorm u)
    _ ≤ _ := by
      rw [mul_add]
      gcongr
      exacts [le_max_left _ _, le_max_right _ _]

/-- **`Op(a)` on `H^{s,p}` is `Op(a)` on tempered distributions.** Let `p < ∞`, and let the scalar
symbol `a` have the extension property on `H^{·,p}`, for instance because it has compact spatial
support and `1 < p` (`TauCeti.Symbol.HasCompactSpatialSupport.hasBesselPotentialSpaceExtension`).
Then the operator `Op(a) : H^{s,p} → H^{s - m,p}` sends every `u ∈ H^{s,p}` to `Op(a)` of its
tempered distribution. For `p = 2` this is `TauCeti.Symbol.toDistr_eq_quantizeTempered`. -/
theorem HasBesselPotentialSpaceExtension.toDistr_quantizeUniformBesselPotentialSpace
    {a : Symbol n ℂ ℂ m} {ha : a.IsUniform} (h : a.HasBesselPotentialSpaceExtension ha p)
    (hp_top : p ≠ (∞ : ℝ≥0∞)) {s : ℝ} (u : H^{s, p}(CoordinateSpace n, ℂ)) :
    (a.quantizeUniformBesselPotentialSpace ha s p u).toDistr =
      quantizeTempered ℂ a ha u.toDistr := by
  rw [h.toDistr_quantizeUniformBesselPotentialSpace_eq_of_forall hp_top
    (quantizeTempered ℂ a ha ∘L BesselPotentialSpace.toDistrCLM _ ℂ s p) fun v ↦ by
      simp [BesselPotentialSpace.toDistrCLM_apply, SchwartzMap.toDistr_toBesselPotentialSpaceCLM]]
  simp [BesselPotentialSpace.toDistrCLM_apply]

/-- **Pseudodifferential operators preserve `H^{s,p}` regularity up to their order.** Let
`p < ∞`, and let the scalar symbol `a` of order `m` have the extension property on `H^{·,p}`, for
instance because it has compact spatial support and `1 < p`. If the tempered distribution `u`
lies in `H^{s,p}`, then `Op(a) u` lies in `H^{s - m,p}`. -/
theorem _root_.TemperedDistribution.MemSobolev.quantizeTempered {s : ℝ}
    {u : 𝓢'(CoordinateSpace n, ℂ)} (hu : u.MemSobolev s p) {a : Symbol n ℂ ℂ m}
    {ha : a.IsUniform} (h : a.HasBesselPotentialSpaceExtension ha p) (hp_top : p ≠ (∞ : ℝ≥0∞)) :
    (quantizeTempered ℂ a ha u).MemSobolev (s - m) p := by
  rw [← hu.toBesselPotentialSpace_toDistr,
    ← h.toDistr_quantizeUniformBesselPotentialSpace hp_top]
  exact BesselPotentialSpace.memSobolev_toDistr _

/-- **Interior elliptic regularity on `H^{s,p}`, on tempered distributions.** Let `1 < p < ∞`, let
`b` be a formal left parametrix of the scalar symbol `a` of order `m`, `1 ∼ ∑ₖ sharpTerm b a k`,
let `ψ` be a compactly supported Schwartz function, and `c` a symbol with compact spatial support
which agrees with `a` at all positions near the support of `ψ`. If the tempered distribution `u`
lies in `H^{r,p}` and `Op(c) u` lies in `H^{s,p}`, then `ψ u ∈ H^{s + m,p}`. This is the form of
`TauCeti.Symbol.memSobolev_smulLeftCLM_of_memSobolev_quantizeUniformBesselPotentialSpace` for the
action of `Op(c)` on tempered distributions. -/
theorem memSobolev_smulLeftCLM_of_memSobolev_quantizeTempered
    (hab : IsAsymptoticSum (m := fun k : ℕ ↦ -m + m - k)
      (inclusion (by simp) (const (.id ℂ ℂ))) (b.sharpTerm a))
    (hψ : HasCompactSupport ψ) (hc : c.HasCompactSpatialSupport)
    (hca : ∀ᶠ x in 𝓝ˢ (tsupport ψ), ∀ ξ, c.coefficient (x, ξ) = a.coefficient (x, ξ))
    (hp : 1 < p) (hp_top : p ≠ (∞ : ℝ≥0∞)) {r s : ℝ} {u : 𝓢'(CoordinateSpace n, ℂ)}
    (hu : u.MemSobolev r p) (hcu : (quantizeTempered ℂ c hc.isUniform u).MemSobolev s p) :
    (smulLeftCLM ℂ (ψ : CoordinateSpace n → ℂ) u).MemSobolev (s + m) p := by
  obtain ⟨R, hR, hψu⟩ :=
    exists_smulLeftCLM_eq_quantizeTempered_sub_quantizeTempered (F := ℂ) hab hψ hc hca (r - (s + m))
  -- `Op(ψ b)` has order `-m` and `Op(R)` has order `r - (s + m)`.
  have hq := hasCompactSpatialSupport_smulLeft (ψ.smooth ⊤) hψ b
  have h₁ := hcu.quantizeTempered (hq.hasBesselPotentialSpaceExtension hp hp_top) hp_top
  have h₂ := hu.quantizeTempered (hR.hasBesselPotentialSpaceExtension hp hp_top) hp_top
  rw [sub_neg_eq_add] at h₁
  rw [sub_sub_cancel] at h₂
  exact hψu u ▸ h₁.sub h₂

end Tempered

/-! ### Matrix-valued symbols on `H^{s,p}` -/

section MatrixBesselPotential

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
  [FiniteDimensional ℂ V] [NormedAddCommGroup W] [NormedSpace ℂ W] [CompleteSpace W]
  [FiniteDimensional ℂ W] {a : Symbol n V W m} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **Components of a matrix-valued quantization on `H^{s,p}`.** Let `1 < p < ∞`. For a functional
`ℓ` on `W` and a basis `(e_j)` of `V` with dual basis `(c_j)`, the component `ℓ ∘ Op(a) u` of the
quantization on `H^{s,p}` of a symbol `a` with compact spatial support is the sum over `j` of the
scalar quantizations of the entries `ℓ ∘ a ∘ e_j`, applied to the coordinates `c_j u`. This is the
`H^{s,p}` form of `TauCeti.Symbol.postcomp_toDistr_quantizeSobolev`. -/
theorem postcomp_toDistr_quantizeUniformBesselPotentialSpace (ha : a.HasCompactSpatialSupport)
    (hp : 1 < p) (hp_top : p ≠ (∞ : ℝ≥0∞)) {ι : Type*} [Fintype ι] (b : Module.Basis ι ℂ V)
    (ℓ : W →L[ℂ] ℂ) {s : ℝ}
    (u : H^{s, p}(CoordinateSpace n, V)) :
    PointwiseConvergenceCLM.postcomp _ ℓ
        (a.quantizeUniformBesselPotentialSpace ha.isUniform s p u).toDistr =
      ∑ j, quantizeTempered ℂ (a.map (entryMap ℓ (b j))) (ha.map _).isUniform
        (PointwiseConvergenceCLM.postcomp _ (b.coord j).toContinuousLinearMap u.toDistr) := by
  -- The term of `u = ∑ⱼ (c_j u) e_j` along `e_j` contributes the scalar quantization of the entry
  -- `ℓ ∘ a ∘ e_j`.
  have h (j : ι) : PointwiseConvergenceCLM.postcomp _ ℓ
      (a.quantizeUniformBesselPotentialSpace ha.isUniform s p
        (BesselPotentialSpace.postcomp _ s p (ContinuousLinearMap.toSpanSingleton ℂ (b j))
          (BesselPotentialSpace.postcomp _ s p (b.coord j).toContinuousLinearMap u))).toDistr =
      quantizeTempered ℂ (a.map (entryMap ℓ (b j))) (ha.map _).isUniform
        (PointwiseConvergenceCLM.postcomp _ (b.coord j).toContinuousLinearMap u.toDistr) := by
    have hj := congrArg (fun L ↦
        (L (BesselPotentialSpace.postcomp _ s p (b.coord j).toContinuousLinearMap u)).toDistr)
      (quantizeUniformBesselPotentialSpace_map ha hp hp_top ℓ _ (entryMap_apply ℓ (b j)) s)
    simp only [ContinuousLinearMap.comp_apply] at hj
    rw [← BesselPotentialSpace.toDistr_postcomp, ← hj,
      ((ha.map _).hasBesselPotentialSpaceExtension hp
        hp_top).toDistr_quantizeUniformBesselPotentialSpace hp_top,
      BesselPotentialSpace.toDistr_postcomp]
  conv_lhs => rw [← BesselPotentialSpace.sum_postcomp_toSpanSingleton_coord b u]
  rw [map_sum, ← _root_.BesselPotentialSpace.toDistrCLM_apply, map_sum, map_sum]
  simp only [_root_.BesselPotentialSpace.toDistrCLM_apply, h]

end MatrixBesselPotential

/-! ### Interior regularity of systems on `H^{s,p}` and little Besov spaces -/

section SystemTempered

variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [FiniteDimensional ℂ V] [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]
  [FiniteDimensional ℂ W] {a c : Symbol n V W m} {b : Symbol n W V (-m)}
  {ψ : 𝓢(CoordinateSpace n, ℂ)} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **Matrix-valued symbols on `H^{s,p}`.** Let `1 < p < ∞` and let `a` be a symbol of order `m`
with values in `V →L[ℂ] W`, for finite-dimensional complex inner product spaces `V` and `W`, with
compact spatial support. If `u ∈ H^t(ℝⁿ; V)` lies in `H^{s,p}`, then `Op(a) u ∈ H^{s - m,p}`,
whatever the order `t` at which `Op(a)` is applied: each entry of the matrix of scalar operators
(`TauCeti.Symbol.postcomp_toDistr_quantizeSobolev`) does so
(`TemperedDistribution.MemSobolev.quantizeTempered`). -/
theorem memSobolev_toDistr_quantizeSobolev_of_one_lt (ha : a.HasCompactSpatialSupport) (hp : 1 < p)
    (hp_top : p ≠ (∞ : ℝ≥0∞)) {s t : ℝ} {u : H^{t}(CoordinateSpace n, V)}
    (hu : u.toDistr.MemSobolev s p) :
    (a.quantizeSobolev ha t u).toDistr.MemSobolev (s - m) p := by
  refine (memSobolev_iff_forall_postcomp_coord (Module.finBasis ℂ W)).2 fun k ↦ ?_
  rw [postcomp_toDistr_quantizeSobolev ha (Module.finBasis ℂ V)]
  exact MemSobolev.sum fun j _ ↦ (hu.postcomp _).quantizeTempered
    ((ha.map _).hasBesselPotentialSpaceExtension hp hp_top) hp_top

/-- **Interior elliptic regularity of systems on `H^{s,p}`.** Let `1 < p < ∞`, let `V` and `W` be
finite-dimensional, let `b` be a formal left parametrix of the symbol `a` of order `m` with values
in `V →L[ℂ] W`, `1 ∼ ∑ₖ sharpTerm b a k`, let `ψ` be a compactly supported Schwartz function, and
`c` a symbol with compact spatial support which agrees with `a` at all positions near the support
of `ψ`. If `u ∈ H^r(ℝⁿ; V)` and `Op(c) u ∈ H^{s,p}`, then `ψ u ∈ H^{s + m,p}`. The order `r` is
arbitrary, and `u` is not assumed to lie in any `H^{σ,p}`. -/
theorem memSobolev_smulLeftCLM_of_memSobolev_quantizeSobolev_of_one_lt
    (hab : IsAsymptoticSum (m := fun k : ℕ ↦ -m + m - k)
      (inclusion (by simp) (const (.id ℂ V))) (b.sharpTerm a))
    (hψ : HasCompactSupport ψ) (hc : c.HasCompactSpatialSupport)
    (hca : ∀ᶠ x in 𝓝ˢ (tsupport ψ), ∀ ξ, c.coefficient (x, ξ) = a.coefficient (x, ξ))
    (hp : 1 < p) (hp_top : p ≠ (∞ : ℝ≥0∞)) {r s : ℝ} (u : H^{r}(CoordinateSpace n, V))
    (hu : (c.quantizeSobolev hc r u).toDistr.MemSobolev s p) :
    (smulLeftCLM V (ψ : CoordinateSpace n → ℂ) u.toDistr).MemSobolev (s + m) p := by
  obtain ⟨R, hR, hRs, hψu⟩ := exists_toDistr_quantizeSobolev_localize hab hψ hc hca 0
  rw [hψu r u]
  -- `Op(ψ b)` gains back `m` orders on `Op(c) u`, and `Op(R) u` lies in every `B^σ_{p,1}`.
  refine MemSobolev.sub ?_
    (hRs.memBesov_toDistr_quantizeSobolev hR u default _ p one_ne_zero).memSobolev
  simpa only [sub_neg_eq_add] using memSobolev_toDistr_quantizeSobolev_of_one_lt
    (hasCompactSpatialSupport_smulLeft (ψ.smooth ⊤) hψ b) hp hp_top hu

/-- **Interior elliptic regularity of systems on little Besov spaces.** Let `V` and `W` be
finite-dimensional, let `b` be a formal left parametrix of the symbol `a` of order `m` with values
in `V →L[ℂ] W`, `1 ∼ ∑ₖ sharpTerm b a k`, let `ψ` be a compactly supported Schwartz function, and
`c` a symbol with compact spatial support which agrees with `a` at all positions near the support
of `ψ`. If `u ∈ H^r(ℝⁿ; V)` and `Op(c) u ∈ b^s_{p,∞}`, then `ψ u ∈ b^{s + m}_{p,∞}`, for every
`1 ≤ p ≤ ∞`. The order `r` is arbitrary, and `u` is not assumed to lie in any little Besov
space. -/
theorem memLittleBesov_smulLeftCLM_of_memLittleBesov_quantizeSobolev
    (hab : IsAsymptoticSum (m := fun k : ℕ ↦ -m + m - k)
      (inclusion (by simp) (const (.id ℂ V))) (b.sharpTerm a))
    (hψ : HasCompactSupport ψ) (hc : c.HasCompactSpatialSupport)
    (hca : ∀ᶠ x in 𝓝ˢ (tsupport ψ), ∀ ξ, c.coefficient (x, ξ) = a.coefficient (x, ξ))
    {φ : ContDiffBump (0 : CoordinateSpace n)} {r s : ℝ} (u : H^{r}(CoordinateSpace n, V))
    (hu : (c.quantizeSobolev hc r u).toDistr.MemLittleBesov φ s p) :
    (smulLeftCLM V (ψ : CoordinateSpace n → ℂ) u.toDistr).MemLittleBesov φ (s + m) p := by
  obtain ⟨R, hR, hRs, hψu⟩ := exists_toDistr_quantizeSobolev_localize hab hψ hc hca 0
  rw [hψu r u]
  -- `Op(ψ b)` gains back `m` orders on `Op(c) u`, and `Op(R) u` lies in every little Besov space.
  refine MemLittleBesov.sub ?_ (hRs.memLittleBesov_toDistr_quantizeSobolev hR u φ _ p)
  simpa only [sub_neg_eq_add] using
    memLittleBesov_toDistr_quantizeSobolev (hasCompactSpatialSupport_smulLeft (ψ.smooth ⊤) hψ b) hu

end SystemTempered

end Symbol

end TauCeti
