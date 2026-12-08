/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.TemperedDistribution.Cutoff
public import TauCeti.Analysis.Distribution.WaveFrontSet.Sobolev.SingularSupport
public import TauCeti.Analysis.Pseudodifferential.CharacteristicSet
public import TauCeti.Analysis.Pseudodifferential.Microlocality
public import TauCeti.Analysis.Pseudodifferential.ProperSupport.Adjoint
public import TauCeti.Analysis.Pseudodifferential.ProperSupport.Distribution
public import TauCeti.Analysis.Pseudodifferential.TemperedDistribution
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Distribution.WaveFrontSet.Sobolev.Closure
import TauCeti.Analysis.Distribution.WaveFrontSet.Sobolev.Tempered
import TauCeti.Analysis.Normed.Module.Cone
import TauCeti.Analysis.Pseudodifferential.Microlocal
import TauCeti.Analysis.Pseudodifferential.ProperSupport.EllipticRegularity
import TauCeti.Analysis.Pseudodifferential.ProperSupport.LocalSobolev
import TauCeti.Topology.MetricSpace.Thickening

/-!
# Microlocality and elliptic regularity of properly supported pseudodifferential operators

Let `a` be a scalar symbol on `ℝⁿ` whose quantization has kernel supported within distance `R` of
the diagonal (`TauCeti.Symbol.HasNearDiagonalKernel a R`), acting on all distributions
`T ∈ 𝓓'(ℝⁿ)` by transposition (`TauCeti.Symbol.quantizeDistribution`). No compact spatial support
and no estimate uniform in the position is assumed. This file proves that such an operator does not
enlarge the wave front set,

`WF(Op(a) T) ⊆ WF(T)`

(`TauCeti.Symbol.waveFrontSet_quantizeDistribution_subset`), and hence not the singular support
either (`TauCeti.Symbol.singularSupport_quantizeDistribution_subset`). For symbols with compact
spatial support acting on a Bessel-potential space `H^t` this is
`TauCeti.Symbol.waveFrontSet_toDistribution_quantizeSobolev_subset`; the point here is that `T` is
an arbitrary distribution, with no global Sobolev regularity, and that the symbol is only properly
supported.

The same holds on the Sobolev scale, where `Op(a)` loses `m` orders of microlocal regularity: if
`T` is microlocally `H^s` at `(x, ξ)`, then `Op(a) T` is microlocally `H^{s - m}` there
(`TauCeti.Symbol.isMicrolocallySobolevAt_quantizeDistribution`), so

`WF_{s - m}(Op(a) T) ⊆ WF_s(T)` and `singsupp_{s - m}(Op(a) T) ⊆ singsupp_s(T)`

(`TauCeti.Symbol.sobolevWaveFrontSet_quantizeDistribution_subset`,
`TauCeti.Symbol.sobolevSingularSupport_quantizeDistribution_subset`). For symbols with compact
spatial support acting on `H^t` this is
`TauCeti.Symbol.HasCompactSpatialSupport.sobolevWaveFrontSet_toDistribution_quantizeSobolev_subset`.
Unlike `TauCeti.Symbol.sobolevSingularSupport_quantizeDistribution_subset_cthickening`, the
`H^{s - m}` singular support of `Op(a) T` lies in the `H^s` singular support of `T` itself, not
only in its closed `R`-neighbourhood.

Conversely, properly supported elliptic operators of order `0` detect the covectors at which a
distribution is smooth. If `(x₀, ξ₀) ∉ WF(T)`, then for every `ε > 0` some symbol `c` of order `0`
whose quantization has kernel supported within distance `ε` of the diagonal is not characteristic at
`(x₀, ξ₀)` and makes `Op(c) T` smooth
(`TauCeti.Symbol.exists_notMem_characteristicSet_and_waveFrontSet_quantizeDistribution_eq_empty`).
The construction does not depend on `T`: for every order `m`, every neighbourhood `U` of `x₀` and
every open cone `Γ` containing `ξ₀`, some such `c` of order `m`, not characteristic at `(x₀, ξ₀)`,
has `WF(Op(c) T) ⊆ U × Γ` for every distribution `T`
(`TauCeti.Symbol.exists_notMem_characteristicSet_and_waveFrontSet_quantizeDistribution_subset`).
With microlocal elliptic regularity this identifies the Fourier-decay definition of the wave front
set with the definition by elliptic test operators,

`WF(T) = ⋂ {Char(c) | c of order 0 properly supported, Op(c) T smooth}`

(`TauCeti.Symbol.waveFrontSet_eq_iInter_characteristicSet`), for every distribution `T`, with no
Sobolev regularity or compact support assumed. For `T` in a Bessel-potential space `H^t` and test
symbols with compact spatial support this is
`TauCeti.Symbol.waveFrontSet_toDistribution_eq_iInter_characteristicSet`.

For **systems**, symbols `a` with values in `V →L[ℂ] W` for finite-dimensional complex inner
product spaces `V` and `W`, acting on `V`-valued distributions, microlocality and microlocal
elliptic regularity hold for the wave front set of vector-valued distributions, the union of the
wave front sets of the components (`Distribution.vectorWaveFrontSet`):

`WF(Op(a) T) ⊆ WF(T) ⊆ WF(Op(a) T) ∪ Char(a)`

(`TauCeti.Symbol.vectorWaveFrontSet_quantizeDistribution_subset`,
`TauCeti.Symbol.vectorWaveFrontSet_subset_quantizeDistribution_union_characteristicSet`), and
on the Sobolev scale, for the `H^s` wave front sets of vector-valued distributions
(`Distribution.vectorSobolevWaveFrontSet`),

`WF_{s - m}(Op(a) T) ⊆ WF_s(T)` and `WF_{s + m}(T) ⊆ WF_s(Op(a) T) ∪ Char(a)`

(`TauCeti.Symbol.vectorSobolevWaveFrontSet_quantizeDistribution_subset`,
`TauCeti.Symbol.vectorSobolevWaveFrontSet_subset_quantizeDistribution_union_characteristicSet`).
In a local frame this is how a properly supported operator between vector bundles acts on
distributional sections in a chart. Elliptic test operators detect the wave front set of systems
too: `WF(T) = ⋂ Char(c)` over the properly supported `c` of order `0` with values in `V →L[ℂ] V`
for which `Op(c) T` is smooth (`TauCeti.Symbol.vectorWaveFrontSet_eq_iInter_characteristicSet`).
Here one test symbol serves for every distribution smooth on a given conic region
(`TauCeti.Symbol.exists_principal_eq_id_and_vectorWaveFrontSet_quantizeDistribution_eq_empty`),
as is needed to read one operator in all frame components at once.

## Proof

The reduction to the Sobolev statement is by localization in the input and in the symbol.

* **Localizing the symbol.** For a test function `χ`, the cut-off distribution `χ T` is the
  tempered distribution `Distribution.cutoffTempered T χ`, supported in `tsupport χ ⊆ U` for an
  open set `U`. If `ψ = 1` on the closed `R`-neighbourhood of `U`, then `Op(a)` and the
  quantization of `ψ a`, a symbol with compact spatial support, agree on the test functions
  supported in `U`. By duality their transposes agree on `U`, so `Op(a) (χ T)` is the tempered
  quantization of `ψ a` applied to `χ T`
  (`TauCeti.Symbol.quantizeDistribution_toDistribution_cutoffTempered`).
* **Localizing the input.** Take `χ = 1` on a ball around `x₀` of radius larger than `R`. Then
  `T - χ T` vanishes on that ball, and by proper support `Op(a) (T - χ T)` vanishes near `x₀`
  (`TauCeti.Symbol.dsupport_quantizeDistribution_subset`). Since `χ T` lies in some `H^t`
  (`Distribution.exists_memSobolev_cutoffTempered`), the Sobolev statement applies to
  `Op(a) (χ T)`, and `χ T` agrees with `T` near `x₀`.

The `H^s` order shift is proved by the same two localizations, from
`TauCeti.Symbol.HasCompactSpatialSupport.isMicrolocallySobolevAt_toDistribution_quantizeSobolev`.

Conversely, an elliptic operator gains back these `m` orders: if `a` is elliptic in a conic
neighbourhood of `(x, ξ)` and `Op(a) T` is microlocally `H^s` at `(x, ξ)`, then `T` is microlocally
`H^{s + m}` there (`Distribution.IsMicrolocallySobolevAt.of_quantizeDistribution`). The same two
localizations reduce this to microlocal elliptic regularity on `H^t`,
`TauCeti.Symbol.HasCompactSpatialSupport.isMicrolocallySobolevAt_toDistribution_of_quantizeSobolev`,
for the cut-off symbol `ψ a`, which agrees with `a` near `x`. Letting `s` vary gives the `C^∞`
statement `WF(T) ⊆ WF(Op(a) T) ∪ Char(a)`, and for symbols elliptic everywhere the wave front set
and every `H^s` wave front set are preserved up to the shift by `m`.

## Main results

* `TauCeti.Symbol.quantizeDistribution_toDistribution_cutoffTempered`: on a cut-off distribution,
  `Op(a)` is the tempered quantization of a cut-off symbol with compact spatial support.
* `TauCeti.Symbol.waveFrontSet_quantizeDistribution_subset`: **microlocality**,
  `WF(Op(a) T) ⊆ WF(T)` for every distribution `T`.
* `TauCeti.Symbol.singularSupport_quantizeDistribution_subset`: **pseudolocality**,
  `singsupp (Op(a) T) ⊆ singsupp T`.
* `TauCeti.Symbol.quantizeDistribution_of_forall_cutoffTempered`: a local property, additive and
  true at smooth points, holds for `Op(a) T` near `x` once it holds for every `Op(a) (χ T)` with
  `χ` supported near `x`.
* `TauCeti.Symbol.exists_forall_apply_eq_re_quantizeTestFunctionCLM_and_isMicrolocallySmoothAt`:
  for a distribution `T`, the transpose `φ ↦ T (Re (Op(a) φ))` is a distribution which is
  microlocally smooth wherever `T` is. This is how operators between bundles act on the components
  of a distribution in a chart and a frame.
* `TauCeti.Symbol.exists_forall_apply_eq_re_quantizeTestFunctionCLM_and_imp`: that transpose
  inherits every regularity property which the quantizations of order `m` map and complex
  conjugation preserves.
* `TauCeti.Symbol.waveFrontSet_eq_empty_of_forall_apply_eq_re_quantizeTestFunctionCLM`: for a
  smoothing symbol `a`, that transpose has empty wave front set.
* `TauCeti.Symbol.exists_forall_apply_eq_re_quantizeTestFunctionCLM_and_isMicrolocallySobolevAt`:
  the same transpose is microlocally `H^{s - m}` wherever `T` is microlocally `H^s`.
* `TauCeti.Symbol.isMicrolocallySobolevAt_quantizeDistribution`: if `T` is microlocally `H^s` at
  `(x, ξ)`, then `Op(a) T` is microlocally `H^{s - m}` there.
* `TauCeti.Symbol.sobolevWaveFrontSet_quantizeDistribution_subset`: **the order shift of the `H^s`
  wave front set**, `WF_{s - m}(Op(a) T) ⊆ WF_s(T)`.
* `TauCeti.Symbol.sobolevSingularSupport_quantizeDistribution_subset`:
  `singsupp_{s - m}(Op(a) T) ⊆ singsupp_s(T)`.
* `Distribution.IsMicrolocallySobolevAt.of_quantizeDistribution`: **microlocal elliptic
  regularity**, if `Op(a) T` is microlocally `H^s` at `(x, ξ)` and `a` is elliptic in a conic
  neighbourhood of `(x, ξ)`, then `T` is microlocally `H^{s + m}` there.
* `Distribution.IsMicrolocallySmoothAt.of_quantizeDistribution`: the same for microlocal
  smoothness, `WF(T) ⊆ WF(Op(a) T) ∪ Char(a)`.
* `TauCeti.Symbol.sobolevWaveFrontSet_quantizeDistribution_of_forall_isEllipticOn`,
  `TauCeti.Symbol.waveFrontSet_quantizeDistribution_of_forall_isEllipticOn`: for `a` elliptic near
  every position, `WF_s(Op(a) T) = WF_{s + m}(T)` and `WF(Op(a) T) = WF(T)`.
* `TauCeti.Symbol.IsEllipticAbove.sobolevWaveFrontSet_quantizeDistribution`,
  `TauCeti.ClassicalSymbol.IsElliptic.sobolevWaveFrontSet_quantizeDistribution`: for elliptic `a`,
  `WF_s(Op(a) T) = WF_{s + m}(T)`.
* `TauCeti.Symbol.IsEllipticAbove.waveFrontSet_quantizeDistribution`,
  `TauCeti.ClassicalSymbol.IsElliptic.waveFrontSet_quantizeDistribution`: for elliptic `a`,
  `WF(Op(a) T) = WF(T)`.
* `TauCeti.Symbol.notMem_waveFrontSet_quantizeDistribution_of_isSmoothing_sub`: `Op(a) T` is
  microlocally smooth where `a` agrees, up to a smoothing symbol, with a symbol vanishing conically.
* `TauCeti.Symbol.exists_notMem_characteristicSet_and_waveFrontSet_quantizeDistribution_eq_empty`:
  **elliptic test operators detect regular covectors** of an arbitrary distribution.
* `TauCeti.Symbol.notMem_waveFrontSet_iff_exists_quantizeDistribution`,
  `TauCeti.Symbol.waveFrontSet_eq_iInter_characteristicSet`: **the wave front set by elliptic test
  operators**, `WF(T) = ⋂ Char(c)` over the properly supported `c` of order `0` with `Op(c) T`
  smooth.
* `TauCeti.Symbol.vectorWaveFrontSet_quantizeDistribution_subset`: **microlocality of systems**,
  `WF(Op(a) T) ⊆ WF(T)` for `V`-valued `T`.
* `TauCeti.Symbol.vectorWaveFrontSet_inter_subset_quantizeDistribution_of_isEllipticOn`,
  `TauCeti.Symbol.vectorWaveFrontSet_subset_quantizeDistribution_union_characteristicSet`:
  **microlocal elliptic regularity of systems**, `WF(T) ⊆ WF(Op(a) T) ∪ Char(a)`.
* `TauCeti.Symbol.vectorWaveFrontSet_quantizeDistribution_sdiff_characteristicSet_eq`:
  `WF(Op(a) T) \ Char(a) = WF(T) \ Char(a)` for systems.
* `TauCeti.Symbol.isMicrolocallySmoothAt_re_inner_of_quantizeDistribution`: **microlocal elliptic
  regularity of systems for real parts**: if every `Re ⟪w, Op(a) T⟫` is microlocally smooth at
  `(x, ξ)` and neither `(x, ξ)` nor `(x, -ξ)` lies in `Char(a)`, then so is every `Re ⟪v, T⟫`. This
  is how a system acts on the components of a real functional on vector-valued test functions.
* `TauCeti.Symbol.vectorSobolevWaveFrontSet_quantizeDistribution_subset`,
  `TauCeti.Symbol.vectorSobolevWaveFrontSet_inter_subset_quantizeDistribution_of_isEllipticOn`,
  `TauCeti.Symbol.vectorSobolevWaveFrontSet_subset_quantizeDistribution_union_characteristicSet`,
  `TauCeti.Symbol.isMicrolocallySobolevAt_re_inner_of_quantizeDistribution`: the same for the
  `H^s` wave front sets of systems, which lose at most `m` orders and, off `Char(a)`, gain them
  back; the last statement is the form for real parts of components.
* `TauCeti.Symbol.exists_principal_eq_id_and_vectorWaveFrontSet_quantizeDistribution_eq_empty`:
  a properly supported test symbol of order `0`, the identity over a compact set of positions and
  a closed cone of frequencies, which makes `Op(c) T` smooth for every `V`-valued `T` smooth on a
  given conic neighbourhood of them.
* `exists_notMem_characteristicSet_and_vectorWaveFrontSet_quantizeDistribution_eq_empty`, in the
  namespace `TauCeti.Symbol`, and
  `TauCeti.Symbol.notMem_vectorWaveFrontSet_iff_exists_quantizeDistribution`,
  `TauCeti.Symbol.vectorWaveFrontSet_eq_iInter_characteristicSet`: **the wave front set of a
  system by elliptic test operators**.

## References

* M. E. Taylor, *Pseudodifferential Operators: Four Lectures at MSRI*, September 2008, Lecture I,
  Proposition 7.3 (`WF(Pu) ⊆ WF(u)` for properly supported operators) and §7 (microlocal
  parametrices, `WF(u) ⊆ WF(Pu) ∪ Char(P)`).
* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, Springer, 1985,
  §18.1 (properly supported pseudodifferential operators and wave front sets, and the description
  of `WF(u)` as the intersection of the characteristic sets of the properly supported operators of
  order `0` mapping `u` to a smooth function).
* L. Hörmander, *Lectures on Nonlinear Hyperbolic Differential Equations*, Springer, 1997,
  §11.1 (the `H^s` wave front set and its behaviour under pseudodifferential operators).
-/

public section

noncomputable section

open MeasureTheory Complex Set Metric TopologicalSpace Distribution TemperedDistribution
open scoped SchwartzMap Distributions ContDiff BesselPotentialSpace Topology

namespace TauCeti

namespace Symbol

variable {n : ℕ} {m R : ℝ} {a : Symbol n ℂ ℂ m}

/-- The transpose `Op(a)ᵗ φ = conj (Op(a)* φ)` of a properly supported operator on a real test
function `φ`, as in the definition of `TauCeti.Symbol.quantizeDistribution`. -/
private abbrev transposeTest (ha : a.HasNearDiagonalKernel R)
    (φ : 𝓓((⊤ : Opens (CoordinateSpace n)), ℝ)) : 𝓓((⊤ : Opens (CoordinateSpace n)), ℂ) :=
  TestFunction.postcompCLM (𝕜 := ℝ) Complex.conjCLE.toContinuousLinearMap
    (adjointTestFunctionCLM ha (TestFunction.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM φ))

/-- The transpose of `Op(a)` pairs with test functions as `Op(a)` does:
`∫ Op(a)ᵗ φ · u = ∫ φ · Op(a) u`. -/
private theorem integral_mul_transposeTest (ha : a.HasNearDiagonalKernel R)
    (φ : 𝓓((⊤ : Opens (CoordinateSpace n)), ℝ)) (u : 𝓓((⊤ : Opens (CoordinateSpace n)), ℂ)) :
    ∫ x, transposeTest ha φ x * u x = ∫ x, (φ x : ℂ) * quantizeTestFunctionCLM ha u x := by
  have hloc (f : 𝓓((⊤ : Opens (CoordinateSpace n)), ℂ)) :
      LocallyIntegrableOn f (⊤ : Opens (CoordinateSpace n)) volume :=
    f.continuous.locallyIntegrable.locallyIntegrableOn _
  have h := congr($(quantizeDistribution_ofFun ha u) φ)
  rw [quantizeDistribution_apply, Distribution.complexPairing_ofFun (hloc u),
    Distribution.ofFun_apply (hloc _)] at h
  simpa [Complex.real_smul] using h

/-- The transpose of `Op(ψ a)` pairs with a test function `u` supported in `U` as `Op(a)` does,
when `ψ = 1` on the closed `R`-neighbourhood of `U`: `∫ Op(ψ a)ᵗ φ · u = ∫ φ · Op(a) u`. -/
private theorem integral_mul_transposeUniformCLM_cutoff_comp (ha : a.HasNearDiagonalKernel R)
    {ψ : CoordinateSpace n → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    {U : Set (CoordinateSpace n)} (hψU : EqOn ψ 1 (cthickening R U))
    (φ : 𝓓((⊤ : Opens (CoordinateSpace n)), ℝ)) {u : 𝓓((⊤ : Opens (CoordinateSpace n)), ℂ)}
    (huU : tsupport u ⊆ U) :
    ∫ x, transposeUniformCLM ((cutoff ℂ hψ).comp a)
        ((hasCompactSpatialSupport_cutoff hψ hψc).comp_right a).isUniform
        (TestFunction.toSchwartzMapCLM ℝ (TestFunction.postcompCLM Complex.ofRealCLM φ)) x * u x =
      ∫ x, (φ x : ℂ) * quantizeTestFunctionCLM ha u x := by
  set hb := ((hasCompactSpatialSupport_cutoff (V := ℂ) hψ hψc).comp_right a).isUniform
  -- On `u`, `Op(ψ a) u = Op(a) u`, since `Op(a) u` is supported where `ψ = 1`.
  have hu : TestFunction.toSchwartzMapCLM ℝ u = u.hasCompactSupport.toSchwartzMap u.contDiff := by
    ext y
    rw [TestFunction.toSchwartzMapCLM_apply, HasCompactSupport.toSchwartzMap_toFun]
  have hop (x : CoordinateSpace n) :
      quantizeUniformCLM _ hb (TestFunction.toSchwartzMapCLM ℝ u) x =
        quantizeTestFunctionCLM ha u x := by
    rw [quantizeUniformCLM_apply, quantizeTestFunctionCLM_apply, hu,
      ha.quantizeSchwartzValue_cutoff_comp hψ (hψU.mono (cthickening_subset_of_subset R ?_))]
    rwa [← hu, TestFunction.coe_toSchwartzMapCLM]
  calc ∫ x, transposeUniformCLM _ hb
        (TestFunction.toSchwartzMapCLM ℝ (TestFunction.postcompCLM Complex.ofRealCLM φ)) x * u x
      = ∫ x, transposeUniformCLM _ hb
          (TestFunction.toSchwartzMapCLM ℝ (TestFunction.postcompCLM Complex.ofRealCLM φ)) x *
            TestFunction.toSchwartzMapCLM ℝ u x := by
        simp only [TestFunction.toSchwartzMapCLM_apply]
    _ = ∫ x, TestFunction.toSchwartzMapCLM ℝ (TestFunction.postcompCLM Complex.ofRealCLM φ) x *
          quantizeUniformCLM _ hb (TestFunction.toSchwartzMapCLM ℝ u) x :=
        (integral_mul_quantizeUniformCLM _ hb _ _).symm
    _ = ∫ x, (φ x : ℂ) * quantizeTestFunctionCLM ha u x := by
        refine integral_congr_ae (.of_forall fun x ↦ ?_)
        dsimp only
        rw [hop x, TestFunction.toSchwartzMapCLM_apply, TestFunction.postcompCLM_apply,
          Function.comp_apply, Complex.ofRealCLM_apply]

/-- **Transposes are local.** If `ψ = 1` on the closed `R`-neighbourhood of an open set `U`, then
the transposes of `Op(a)` and of `Op(ψ a)` agree on `U`: both operators agree on the test functions
supported in `U`, and the transposes are smooth. -/
private theorem eqOn_transposeTest (ha : a.HasNearDiagonalKernel R) {ψ : CoordinateSpace n → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) {U : Set (CoordinateSpace n)}
    (hU : IsOpen U) (hψU : EqOn ψ 1 (cthickening R U))
    (φ : 𝓓((⊤ : Opens (CoordinateSpace n)), ℝ)) :
    EqOn (transposeTest ha φ) (transposeUniformCLM ((cutoff ℂ hψ).comp a)
      ((hasCompactSpatialSupport_cutoff hψ hψc).comp_right a).isUniform
      (TestFunction.toSchwartzMapCLM ℝ (TestFunction.postcompCLM Complex.ofRealCLM φ))) U := by
  set b := transposeUniformCLM ((cutoff ℂ hψ).comp a)
    ((hasCompactSpatialSupport_cutoff hψ hψc).comp_right a).isUniform
    (TestFunction.toSchwartzMapCLM ℝ (TestFunction.postcompCLM Complex.ofRealCLM φ))
  -- Compare the multiplication operators by the two transposes, tested against every compactly
  -- supported Schwartz function `u` supported in `U`, viewed as a test function.
  have hK {g : CoordinateSpace n → ℂ} (hg : Continuous g) :
      ContinuousOn (fun y ↦ ContinuousLinearMap.mul ℂ ℂ (g y)) U :=
    ((ContinuousLinearMap.mul ℂ ℂ).continuous.comp hg).continuousOn
  intro x hx
  have h := hU.eqOn_of_integral_clm_apply_eq (μ := volume) (hK (transposeTest ha φ).continuous)
    (hK b.continuous) (fun u hu huU ↦ ?_) hx
  · simpa using congr($h 1)
  set v : 𝓓((⊤ : Opens (CoordinateSpace n)), ℂ) := u.toTestFunction hu (subset_univ _)
  have hv : ⇑v = u := SchwartzMap.coe_toTestFunction u hu _
  have h₁ := integral_mul_transposeTest ha φ v
  have h₂ := integral_mul_transposeUniformCLM_cutoff_comp ha hψ hψc hψU φ (u := v) (hv ▸ huU)
  rw [hv] at h₁ h₂
  simp only [ContinuousLinearMap.mul_apply']
  rw [h₁, h₂]

/-- **Localizing a properly supported operator.** Let `χ` be a test function supported in an open
set `U`, and `ψ` a compactly supported smooth function equal to `1` on the closed `R`-neighbourhood
of `U`. On the cut-off distribution `χ T`, the properly supported operator `Op(a)` is the
quantization on tempered distributions of the symbol `ψ a`, which has compact spatial support. -/
theorem quantizeDistribution_toDistribution_cutoffTempered (ha : a.HasNearDiagonalKernel R)
    {ψ : CoordinateSpace n → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    {U : Set (CoordinateSpace n)} (hU : IsOpen U) (hψU : EqOn ψ 1 (cthickening R U))
    (T : 𝓓'((⊤ : Opens (CoordinateSpace n)), ℂ)) {χ : 𝓓((⊤ : Opens (CoordinateSpace n)), ℂ)}
    (hχU : tsupport χ ⊆ U) :
    quantizeDistribution ha (toDistribution ⊤ (T.cutoffTempered χ)) =
      toDistribution ⊤ (quantizeTempered ℂ ((cutoff ℂ hψ).comp a)
        ((hasCompactSpatialSupport_cutoff hψ hψc).comp_right a).isUniform
        (T.cutoffTempered χ)) := by
  ext φ
  rw [quantizeDistribution_apply, complexPairing_toDistribution, toDistribution_apply,
    quantizeTempered_apply_apply]
  refine T.cutoffTempered_apply_congr χ fun x hx ↦ ?_
  rw [TestFunction.toSchwartzMapCLM_apply, eqOn_transposeTest ha hψ hψc hU hψU φ (hχU hx)]

/-- **Reduction to the Sobolev case.** On a cut-off distribution `χ T`, which lies in some `H^t`,
`Op(a)` is the quantization on `H^t` of a symbol with compact spatial support: take the cut-off
symbol `ψ a`, with `ψ = 1` on the closed `R`-neighbourhood of a neighbourhood of `supp χ`. This
symbol agrees with `a` at the positions of `supp χ`. -/
private theorem exists_quantizeDistribution_toDistribution_cutoffTempered_eq
    (ha : a.HasNearDiagonalKernel R) (T : 𝓓'((⊤ : Opens (CoordinateSpace n)), ℂ))
    (χ : 𝓓((⊤ : Opens (CoordinateSpace n)), ℂ)) :
    ∃ (b : Symbol n ℂ ℂ (0 + m)) (hb : b.HasCompactSpatialSupport) (t : ℝ)
      (u : H^{t}(CoordinateSpace n, ℂ)), T.cutoffTempered χ = u.toDistr ∧
        quantizeDistribution ha (toDistribution ⊤ (T.cutoffTempered χ)) =
          toDistribution ⊤ (b.quantizeSobolev hb t u).toDistr ∧
        ∀ x ∈ tsupport χ, ∀ ξ, b.coefficient (x, ξ) = a.coefficient (x, ξ) := by
  -- A cutoff `ψ = 1` on the closed `R`-neighbourhood of the open set `U = thickening 1 (supp χ)`.
  have hK : IsCompact (cthickening R (cthickening 1 (tsupport χ))) :=
    χ.hasCompactSupport.isCompact.cthickening.cthickening
  obtain ⟨ψ, hψ, -, hψ1, hψc, -⟩ := hK.exists_contDiff_cutoff isOpen_univ (subset_univ _)
  have hψU : EqOn ψ 1 (cthickening R (thickening 1 (tsupport χ))) := fun x hx ↦ by
    simpa using interior_subset (hψ1 (cthickening_subset_of_subset R
      (thickening_subset_cthickening _ _) hx))
  have hb := (hasCompactSpatialSupport_cutoff (V := ℂ) hψ hψc).comp_right a
  -- `χ T ∈ H^t` for some `t`, and `Op(a) (χ T) = Op(ψ a) (χ T)` there.
  obtain ⟨t, ht⟩ := T.exists_memSobolev_cutoffTempered χ
  refine ⟨_, hb, t, ht.toBesselPotentialSpace, ht.toBesselPotentialSpace_toDistr.symm, ?_,
    fun x hx ξ ↦ ?_⟩
  · rw [toDistr_quantizeSobolev, ht.toBesselPotentialSpace_toDistr]
    exact quantizeDistribution_toDistribution_cutoffTempered ha hψ hψc isOpen_thickening hψU T
      (self_subset_thickening one_pos _)
  · have hx1 : ψ x = 1 :=
      hψU (self_subset_cthickening _ (self_subset_thickening one_pos _ hx))
    simp [hx1]

/-- Microlocality on cut-off distributions: if `χ T` is microlocally smooth at `(x₀, ξ₀)`, so is
`Op(a) (χ T)`. Since `χ T` lies in some `H^t` and `Op(a) (χ T) = Op(ψ a) (χ T)` for a cutoff `ψ`,
this is microlocality of operators with compact spatial support on `H^t`. -/
private theorem isMicrolocallySmoothAt_quantizeDistribution_toDistribution_cutoffTempered
    (ha : a.HasNearDiagonalKernel R) (T : 𝓓'((⊤ : Opens (CoordinateSpace n)), ℂ))
    (χ : 𝓓((⊤ : Opens (CoordinateSpace n)), ℂ)) {x₀ ξ₀ : CoordinateSpace n} (hξ₀ : ξ₀ ≠ 0)
    (h : (toDistribution ⊤ (T.cutoffTempered χ)).IsMicrolocallySmoothAt x₀ ξ₀) :
    (quantizeDistribution ha (toDistribution ⊤ (T.cutoffTempered χ))).IsMicrolocallySmoothAt
      x₀ ξ₀ := by
  obtain ⟨b, hb, t, u, hu, hOp, -⟩ :=
    exists_quantizeDistribution_toDistribution_cutoffTempered_eq ha T χ
  by_contra hn
  have hmem := waveFrontSet_toDistribution_quantizeSobolev_subset hb t u
    (hOp ▸ mem_waveFrontSet_iff.2 ⟨trivial, hξ₀, hn⟩)
  exact (mem_waveFrontSet_iff.1 (hu ▸ hmem)).2.2 h

/-- **Localizing the input.** For every point `x₀` there is a test function `χ`, supported on a
neighbourhood of `x₀`, such that `T - χ T` vanishes near `x₀`, and so does `Op(a) (T - χ T)`: take
`χ = 1` on a ball about `x₀` of radius larger than `R`, so that `Op(a)`, which enlarges supports by
at most `R`, maps `T - χ T` to a distribution vanishing near `x₀`. -/
private theorem exists_notMem_dsupport_sub_cutoffTempered (ha : a.HasNearDiagonalKernel R)
    (T : 𝓓'((⊤ : Opens (CoordinateSpace n)), ℂ)) (x₀ : CoordinateSpace n) :
    ∃ χ : 𝓓((⊤ : Opens (CoordinateSpace n)), ℂ),
      x₀ ∉ dsupport (T - toDistribution ⊤ (T.cutoffTempered χ)) ∧
        x₀ ∉ dsupport (quantizeDistribution ha (T - toDistribution ⊤ (T.cutoffTempered χ))) ∧
          tsupport χ ∈ 𝓝 x₀ := by
  -- A cutoff `χ = 1` on `ball x₀ r`, where `r > R`.
  set r : ℝ := |R| + 1
  have hr₀ : 0 < r := by positivity
  let ρ : ContDiffBump x₀ := ⟨r, 2 * r, hr₀, by linarith⟩
  let χ : 𝓓((⊤ : Opens (CoordinateSpace n)), ℂ) :=
    ⟨fun x ↦ (ρ x : ℂ), ofRealCLM.contDiff.comp ρ.contDiff,
      ρ.hasCompactSupport.comp_left ofReal_zero, subset_univ _⟩
  -- `χ` is the bump function `ρ`, viewed as a complex-valued test function.
  have hχx (x : CoordinateSpace n) : χ x = ρ x := (rfl)
  -- `T - χ T` vanishes on `ball x₀ r`.
  have hdsupp : dsupport (T - toDistribution ⊤ (T.cutoffTempered χ)) ⊆ (ball x₀ r)ᶜ := by
    refine subset_compl_comm.1 fun x hx hx' ↦
      ((T.isVanishingOn_sub_toDistribution_cutoffTempered fun y hy ↦ ?_).disjoint_dsupport
        isOpen_ball).ne_of_mem hx hx' rfl
    rw [hχx, ρ.one_of_mem_closedBall (ball_subset_closedBall hy), ofReal_one]
  exact ⟨χ, fun h ↦ hdsupp h (mem_ball_self hr₀), fun h ↦ notMem_cthickening_compl_ball
    (by linarith [le_abs_self R]) hr₀ (cthickening_subset_of_subset R hdsupp
      (dsupport_quantizeDistribution_subset ha _ h)),
    Filter.mem_of_superset (ball_mem_nhds x₀ hr₀) fun y hy ↦ subset_tsupport _ (by
      rw [Function.mem_support, hχx, ρ.one_of_mem_closedBall (ball_subset_closedBall hy)]
      exact one_ne_zero)⟩

/-- **Microlocality of properly supported pseudodifferential operators.** For a scalar symbol `a`
whose quantization has kernel supported within distance `R` of the diagonal, and every distribution
`T` on `ℝⁿ`, the wave front set of `Op(a) T` is contained in the wave front set of `T`:
`WF(Op(a) T) ⊆ WF(T)`. -/
theorem waveFrontSet_quantizeDistribution_subset (ha : a.HasNearDiagonalKernel R)
    (T : 𝓓'((⊤ : Opens (CoordinateSpace n)), ℂ)) :
    (quantizeDistribution ha T).waveFrontSet ⊆ T.waveFrontSet := by
  rintro ⟨x₀, ξ₀⟩ hp
  obtain ⟨-, hξ₀, hnot⟩ := mem_waveFrontSet_iff.1 hp
  refine mem_waveFrontSet_iff.2 ⟨trivial, hξ₀, fun hT ↦ hnot ?_⟩
  obtain ⟨χ, hTD, hOpTD, -⟩ := exists_notMem_dsupport_sub_cutoffTempered ha T x₀
  set D := toDistribution ⊤ (T.cutoffTempered χ)
  -- `χ T` agrees with `T` near `x₀`, so it is microlocally smooth at `(x₀, ξ₀)`.
  have hD : D.IsMicrolocallySmoothAt x₀ ξ₀ := by
    convert hT.add ((isMicrolocallySmoothAt_of_notMem_dsupport trivial hTD ξ₀).smul (-1)) using 1
    module
  rw [← add_sub_cancel D T, map_add]
  exact (isMicrolocallySmoothAt_quantizeDistribution_toDistribution_cutoffTempered ha T χ hξ₀
    hD).add (isMicrolocallySmoothAt_of_notMem_dsupport trivial hOpTD ξ₀)

/-- **Pseudolocality of properly supported pseudodifferential operators.** For a scalar symbol
`a` whose quantization has kernel supported within distance `R` of the diagonal, and every
distribution `T` on `ℝⁿ`, `Op(a) T` is smooth wherever `T` is: the singular support of `Op(a) T` is
contained in that of `T`. -/
theorem singularSupport_quantizeDistribution_subset (ha : a.HasNearDiagonalKernel R)
    (T : 𝓓'((⊤ : Opens (CoordinateSpace n)), ℂ)) :
    (quantizeDistribution ha T).singularSupport ⊆ T.singularSupport := by
  rw [← fst_image_waveFrontSet, ← fst_image_waveFrontSet]
  exact image_mono (waveFrontSet_quantizeDistribution_subset ha T)

/-- **Pseudolocality transfers local regularity from cut-offs.** Let `P` be a property of
distributions on `ℝⁿ` which is preserved by sums and holds for every distribution smooth near `x`.
If `P (Op(a) (χ T))` for every test function `χ` supported in an open set `G ∋ x`, then
`P (Op(a) T)`. Indeed, for `χ` equal to one near `x`, `Op(a) (T - χ T)` is smooth near `x`, since
`T - χ T` vanishes there and `Op(a)` is pseudolocal. -/
theorem quantizeDistribution_of_forall_cutoffTempered (ha : a.HasNearDiagonalKernel R)
    {P : 𝓓'((⊤ : Opens (CoordinateSpace n)), ℂ) → Prop} {x : CoordinateSpace n}
    (add : ∀ S S', P S → P S' → P (S + S'))
    (of_notMem_singularSupport : ∀ S, x ∉ S.singularSupport → P S)
    {T : 𝓓'((⊤ : Opens (CoordinateSpace n)), ℂ)} {G : Set (CoordinateSpace n)} (hG : IsOpen G)
    (hx : x ∈ G)
    (h : ∀ χ : 𝓓((⊤ : Opens (CoordinateSpace n)), ℂ), tsupport χ ⊆ G →
      P (quantizeDistribution ha (toDistribution ⊤ (T.cutoffTempered χ)))) :
    P (quantizeDistribution ha T) := by
  obtain ⟨χ, V, hV, hxV, hV1, hχG⟩ := TestFunction.exists_eqOn_one_tsupport_subset (n := ⊤)
    (𝕜 := ℂ) (Ω := ⊤) (hG.mem_nhds hx) trivial
  set D := toDistribution ⊤ (T.cutoffTempered χ)
  -- `T - χ T` vanishes near `x`, so `Op(a) (T - χ T)` is smooth near `x`.
  have hxs : x ∉ (quantizeDistribution ha (T - D)).singularSupport := fun hx ↦
    ((T.isVanishingOn_sub_toDistribution_cutoffTempered fun y hy ↦ hV1 hy).disjoint_dsupport
      hV).ne_of_mem hxV ((T - D).singularSupport_subset_dsupport
        (singularSupport_quantizeDistribution_subset ha _ hx)) rfl
  rw [← add_sub_cancel D T, map_add]
  exact add _ _ (h χ hχG) (of_notMem_singularSupport _ hxs)

/-! ### The transpose action on real distributions -/

/-- **The transpose of the real part of `Op(a)` in terms of `Op(a*)`.** The distribution
`φ ↦ T (Re (Op(a) φ))` is the average of the quantization on distributions of the adjoint symbol
applied to `T` (`TauCeti.Symbol.quantizeDistribution_properAdjoint_apply`) and of the conjugate of
the same quantization applied to the conjugate of `T`. -/
theorem smul_add_apply_eq_re_quantizeTestFunctionCLM (ha : a.HasNearDiagonalKernel R)
    (T : 𝓓'((⊤ : Opens (CoordinateSpace n)), ℂ)) (φ : 𝓓((⊤ : Opens (CoordinateSpace n)), ℝ)) :
    ((2⁻¹ : ℂ) • (quantizeDistribution (ha.properAdjoint (lt_add_one R)) T +
      mapCLM (Ω := (⊤ : Opens (CoordinateSpace n))) Complex.conjCLE.toContinuousLinearMap
        (quantizeDistribution (ha.properAdjoint (lt_add_one R))
          (mapCLM (Ω := (⊤ : Opens (CoordinateSpace n)))
            Complex.conjCLE.toContinuousLinearMap T)))) φ =
      T (TestFunction.postcompCLM (𝕜 := ℝ) Complex.reCLM
        (quantizeTestFunctionCLM ha (TestFunction.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM φ))) := by
  set conj := mapCLM (Ω := (⊤ : Opens (CoordinateSpace n))) Complex.conjCLE.toContinuousLinearMap
  set Q := quantizeDistribution (ha.properAdjoint (lt_add_one R))
  -- With `g = Op(a) φ`, `Q S φ = S (Re g) - i S (Im g)` for every distribution `S`.
  set g := quantizeTestFunctionCLM ha (TestFunction.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM φ)
  have hre : TestFunction.postcompCLM (𝕜 := ℝ) Complex.reCLM
      (TestFunction.postcompCLM (𝕜 := ℝ) Complex.conjCLE.toContinuousLinearMap g) =
        TestFunction.postcompCLM (𝕜 := ℝ) Complex.reCLM g := by
    ext y
    simp
  have him : TestFunction.postcompCLM (𝕜 := ℝ) Complex.imCLM
      (TestFunction.postcompCLM (𝕜 := ℝ) Complex.conjCLE.toContinuousLinearMap g) =
        -TestFunction.postcompCLM (𝕜 := ℝ) Complex.imCLM g := by
    ext y
    simp
  have hQ (S : 𝓓'((⊤ : Opens (CoordinateSpace n)), ℂ)) : Q S φ =
      S (TestFunction.postcompCLM (𝕜 := ℝ) Complex.reCLM g) -
        I * S (TestFunction.postcompCLM (𝕜 := ℝ) Complex.imCLM g) := by
    rw [quantizeDistribution_properAdjoint_apply ha (lt_add_one R), complexPairing_apply, hre,
      him, map_neg]
    ring
  simp only [_root_.smul_apply, _root_.add_apply, conj, mapCLM_apply,
    ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, hQ, map_sub, map_mul,
    Complex.conj_conj, Complex.conj_I, smul_eq_mul]
  ring

/-- **The transpose of a properly supported operator maps local regularity like `Op(a)`.** Let `P`
and `Q` be properties of distributions on `ℝⁿ`, both preserved by complex conjugation, with `Q`
preserved by sums and complex multiples, such that `Op(b)` maps `P` into `Q` for every symbol `b`
of order `m` whose quantization has kernel supported near the diagonal. For a distribution `T`,
the transpose `φ ↦ T (Re (Op(a) φ))` of the real part of `Op(a)` is a distribution `D` with `Q D`
whenever `P T`. Indeed `D` is the average of the quantization on distributions of the adjoint
symbol, of order `m`, applied to `T` and of the conjugate of the same quantization applied to the
conjugate of `T` (`TauCeti.Symbol.smul_add_apply_eq_re_quantizeTestFunctionCLM`). -/
theorem exists_forall_apply_eq_re_quantizeTestFunctionCLM_and_imp
    (ha : a.HasNearDiagonalKernel R) (T : 𝓓'((⊤ : Opens (CoordinateSpace n)), ℂ)) :
    ∃ D : 𝓓'((⊤ : Opens (CoordinateSpace n)), ℂ),
      (∀ φ, D φ = T (TestFunction.postcompCLM (𝕜 := ℝ) Complex.reCLM
        (quantizeTestFunctionCLM ha (TestFunction.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM φ)))) ∧
      ∀ {P Q : 𝓓'((⊤ : Opens (CoordinateSpace n)), ℂ) → Prop},
        (∀ {R' : ℝ} {b : Symbol n ℂ ℂ m} (hb : b.HasNearDiagonalKernel R') {S}, P S →
          Q (quantizeDistribution hb S)) →
        (∀ {S}, P S → P (mapCLM Complex.conjCLE.toContinuousLinearMap S)) →
        (∀ {S}, Q S → Q (mapCLM Complex.conjCLE.toContinuousLinearMap S)) →
        (∀ {S S'}, Q S → Q S' → Q (S + S')) → (∀ (c : ℂ) {S}, Q S → Q (c • S)) → P T → Q D :=
  ⟨_, smul_add_apply_eq_re_quantizeTestFunctionCLM ha T, fun hPQ hP hQ add smul h ↦
    smul _ (add (hPQ _ h) (hQ (hPQ _ (hP h))))⟩

/-- **The transpose of a properly supported operator does not enlarge wave front sets.** Let `T` be
a distribution on `ℝⁿ` and `a` a scalar symbol whose quantization has kernel supported within
distance `R` of the diagonal. The transpose `φ ↦ T (Re (Op(a) φ))` of the real part of `Op(a)` is a
distribution `D`, and `D` is microlocally smooth at every `(x, ξ)` with `ξ ≠ 0` at which `T` is.
Indeed `D` is the average of the quantization on distributions of the adjoint symbol applied to `T`
(`TauCeti.Symbol.quantizeDistribution_properAdjoint_apply`) and of the conjugate of the same
quantization applied to the conjugate of `T`. -/
theorem exists_forall_apply_eq_re_quantizeTestFunctionCLM_and_isMicrolocallySmoothAt
    (ha : a.HasNearDiagonalKernel R) (T : 𝓓'((⊤ : Opens (CoordinateSpace n)), ℂ)) :
    ∃ D : 𝓓'((⊤ : Opens (CoordinateSpace n)), ℂ),
      (∀ φ, D φ = T (TestFunction.postcompCLM (𝕜 := ℝ) Complex.reCLM
        (quantizeTestFunctionCLM ha (TestFunction.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM φ)))) ∧
      ∀ x ξ, ξ ≠ 0 → T.IsMicrolocallySmoothAt x ξ → D.IsMicrolocallySmoothAt x ξ := by
  set conj := mapCLM (Ω := (⊤ : Opens (CoordinateSpace n))) Complex.conjCLE.toContinuousLinearMap
  set Q := quantizeDistribution (ha.properAdjoint (lt_add_one R))
  refine ⟨(2⁻¹ : ℂ) • (Q T + conj (Q (conj T))), smul_add_apply_eq_re_quantizeTestFunctionCLM ha T,
    fun x ξ hξ h ↦ ?_⟩
  -- `Q` does not enlarge wave front sets, and conjugation reflects them.
  have hQ (S : 𝓓'((⊤ : Opens (CoordinateSpace n)), ℂ)) (η : CoordinateSpace n) (hη : η ≠ 0)
      (hS : S.IsMicrolocallySmoothAt x η) : (Q S).IsMicrolocallySmoothAt x η := by
    by_contra hQη
    exact (mem_waveFrontSet_iff.1 (waveFrontSet_quantizeDistribution_subset _ S
      (mem_waveFrontSet_iff.2 ⟨trivial, hη, hQη⟩))).2.2 hS
  refine ((hQ T ξ hξ h).add (isMicrolocallySmoothAt_conj_iff.2
    (hQ _ (-ξ) (neg_ne_zero.2 hξ) (isMicrolocallySmoothAt_conj_iff.2 ?_)))).smul _
  rwa [neg_neg]

/-! ### The order shift of the `H^s` wave front set -/

/-- The `H^s` order shift on cut-off distributions: if `χ T` is microlocally `H^s` at `(x₀, ξ₀)`,
then `Op(a) (χ T)` is microlocally `H^{s - m}` there. Since `χ T` lies in some `H^t` and
`Op(a) (χ T) = Op(ψ a) (χ T)` for a cutoff `ψ`, this is the order shift for operators with compact
spatial support on `H^t`. -/
private theorem isMicrolocallySobolevAt_quantizeDistribution_toDistribution_cutoffTempered
    (ha : a.HasNearDiagonalKernel R) (T : 𝓓'((⊤ : Opens (CoordinateSpace n)), ℂ))
    (χ : 𝓓((⊤ : Opens (CoordinateSpace n)), ℂ)) {s : ℝ} {x₀ ξ₀ : CoordinateSpace n}
    (h : (toDistribution ⊤ (T.cutoffTempered χ)).IsMicrolocallySobolevAt s x₀ ξ₀) :
    (quantizeDistribution ha (toDistribution ⊤ (T.cutoffTempered χ))).IsMicrolocallySobolevAt
      (s - m) x₀ ξ₀ := by
  obtain ⟨b, hb, t, u, hu, hOp, -⟩ :=
    exists_quantizeDistribution_toDistribution_cutoffTempered_eq ha T χ
  rw [hOp]
  -- The cut-off symbol `b` has order `0 + m`.
  convert hb.isMicrolocallySobolevAt_toDistribution_quantizeSobolev (hu ▸ h) using 2
  rw [zero_add]

/-- **Microlocal Sobolev mapping of properly supported pseudodifferential operators.** For a scalar
symbol `a` of order `m` whose quantization has kernel supported within distance `R` of the
diagonal, if a distribution `T` on `ℝⁿ` is microlocally `H^s` at `(x₀, ξ₀)`, then `Op(a) T` is
microlocally `H^{s - m}` at `(x₀, ξ₀)`. -/
theorem isMicrolocallySobolevAt_quantizeDistribution (ha : a.HasNearDiagonalKernel R)
    {T : 𝓓'((⊤ : Opens (CoordinateSpace n)), ℂ)} {s : ℝ} {x₀ ξ₀ : CoordinateSpace n}
    (hT : T.IsMicrolocallySobolevAt s x₀ ξ₀) :
    (quantizeDistribution ha T).IsMicrolocallySobolevAt (s - m) x₀ ξ₀ := by
  obtain ⟨χ, hTD, hOpTD, -⟩ := exists_notMem_dsupport_sub_cutoffTempered ha T x₀
  set D := toDistribution ⊤ (T.cutoffTempered χ)
  -- `χ T` agrees with `T` near `x₀`, so it is microlocally `H^s` at `(x₀, ξ₀)`.
  have hD : D.IsMicrolocallySobolevAt s x₀ ξ₀ := by
    convert hT.add (((isLocallySobolevAt_of_notMem_dsupport trivial hTD s).isMicrolocallySobolevAt
      ξ₀).smul (-1)) using 1
    module
  rw [← add_sub_cancel D T, map_add]
  exact (isMicrolocallySobolevAt_quantizeDistribution_toDistribution_cutoffTempered ha T χ
    hD).add ((isLocallySobolevAt_of_notMem_dsupport trivial hOpTD _).isMicrolocallySobolevAt ξ₀)

/-- **The order shift of the `H^s` wave front set.** A scalar pseudodifferential operator of order
`m` whose kernel is supported within distance `R` of the diagonal loses at most `m` orders of
microlocal Sobolev regularity: for every distribution `T` on `ℝⁿ` and every real `s`,
`WF_{s - m}(Op(a) T) ⊆ WF_s(T)`. -/
theorem sobolevWaveFrontSet_quantizeDistribution_subset (ha : a.HasNearDiagonalKernel R) (s : ℝ)
    (T : 𝓓'((⊤ : Opens (CoordinateSpace n)), ℂ)) :
    (quantizeDistribution ha T).sobolevWaveFrontSet (s - m) ⊆ T.sobolevWaveFrontSet s := by
  rintro ⟨x, ξ⟩ hp
  rw [mem_sobolevWaveFrontSet_iff] at hp ⊢
  exact ⟨hp.1, hp.2.1, fun hT ↦ hp.2.2 (isMicrolocallySobolevAt_quantizeDistribution ha hT)⟩

/-- **The order shift of the `H^s` singular support.** For a scalar symbol `a` of order `m` whose
quantization has kernel supported within distance `R` of the diagonal, `Op(a) T` is `H^{s - m}`
near every point near which the distribution `T` is `H^s`:
`singsupp_{s - m}(Op(a) T) ⊆ singsupp_s(T)`. -/
theorem sobolevSingularSupport_quantizeDistribution_subset (ha : a.HasNearDiagonalKernel R)
    (s : ℝ) (T : 𝓓'((⊤ : Opens (CoordinateSpace n)), ℂ)) :
    (quantizeDistribution ha T).sobolevSingularSupport (s - m) ⊆ T.sobolevSingularSupport s := by
  rw [← fst_image_sobolevWaveFrontSet, ← fst_image_sobolevWaveFrontSet]
  exact image_mono (sobolevWaveFrontSet_quantizeDistribution_subset ha s T)

/-- **The transpose of a properly supported operator shifts microlocal Sobolev regularity.** Let
`T` be a distribution on `ℝⁿ` and `a` a scalar symbol of order `m` whose quantization has kernel
supported within distance `R` of the diagonal. The transpose `φ ↦ T (Re (Op(a) φ))` of the real
part of `Op(a)` is a distribution `D`, and `D` is microlocally `H^{s - m}` at every `(x, ξ)` at
which `T` is microlocally `H^s`. As for microlocal smoothness, `D` is the average of the
quantization on distributions of the adjoint symbol, of order `m`, applied to `T` and of the
conjugate of the same quantization applied to the conjugate of `T`. -/
theorem exists_forall_apply_eq_re_quantizeTestFunctionCLM_and_isMicrolocallySobolevAt
    (ha : a.HasNearDiagonalKernel R) (T : 𝓓'((⊤ : Opens (CoordinateSpace n)), ℂ)) :
    ∃ D : 𝓓'((⊤ : Opens (CoordinateSpace n)), ℂ),
      (∀ φ, D φ = T (TestFunction.postcompCLM (𝕜 := ℝ) Complex.reCLM
        (quantizeTestFunctionCLM ha (TestFunction.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM φ)))) ∧
      ∀ s x ξ, T.IsMicrolocallySobolevAt s x ξ → D.IsMicrolocallySobolevAt (s - m) x ξ := by
  refine ⟨_, smul_add_apply_eq_re_quantizeTestFunctionCLM ha T, fun s x ξ h ↦ ?_⟩
  -- The adjoint quantization loses `m` orders, and conjugation reflects the covector.
  refine ((isMicrolocallySobolevAt_quantizeDistribution _ h).add
    (isMicrolocallySobolevAt_conj_iff.2 (isMicrolocallySobolevAt_quantizeDistribution _
      (isMicrolocallySobolevAt_conj_iff.2 ?_)))).smul _
  rwa [neg_neg]

end Symbol

end TauCeti

/-! ### Microlocal elliptic regularity -/

namespace Distribution

open TauCeti TauCeti.Symbol Set Filter
open scoped Topology

variable {n : ℕ} {m R R' s : ℝ} {a : Symbol n ℂ ℂ m} {T : 𝓓'((⊤ : Opens (CoordinateSpace n)), ℂ)}
  {x ξ : CoordinateSpace n} {U Γ : Set (CoordinateSpace n)}

/-- **Microlocal elliptic regularity of properly supported pseudodifferential operators.** Let `a`
be a scalar symbol of order `m` whose quantization has kernel supported within distance `R` of the
diagonal, and which is elliptic at the frequencies of norm at least `R'` in an open cone `Γ ∋ ξ`,
at all positions of a neighbourhood `U` of `x`. If `Op(a) T` is microlocally `H^s` at `(x, ξ)` for
a distribution `T` on `ℝⁿ`, then `T` is microlocally `H^{s + m}` at `(x, ξ)`. Thus
`WF_{s + m}(T) ⊆ WF_s(Op(a) T) ∪ Char(a)`, where `Char(a)` is the set of `(x, ξ)`, `ξ ≠ 0`, at which
`a` is not elliptic in this conic sense. No a priori regularity of `T` is assumed, and the symbol
needs neither compact spatial support nor estimates uniform in the position. -/
theorem IsMicrolocallySobolevAt.of_quantizeDistribution (ha : a.HasNearDiagonalKernel R)
    (hU : U ∈ 𝓝 x) (hΓ : IsOpen Γ) (hcone : ∀ r : ℝ, 0 < r → ∀ η ∈ Γ, r • η ∈ Γ) (hξ : ξ ∈ Γ)
    (hell : a.IsEllipticOn {p | p.1 ∈ U ∧ p.2 ∈ Γ ∧ R' ≤ ‖p.2‖})
    (h : (quantizeDistribution ha T).IsMicrolocallySobolevAt s x ξ) :
    T.IsMicrolocallySobolevAt (s + m) x ξ := by
  obtain ⟨χ, hTD, hOpTD, hχx⟩ := exists_notMem_dsupport_sub_cutoffTempered ha T x
  -- `Op(a) (χ T)` agrees with `Op(a) T` near `x`, so it is microlocally `H^s` at `(x, ξ)`.
  have hOpD : (quantizeDistribution ha
      (toDistribution ⊤ (T.cutoffTempered χ))).IsMicrolocallySobolevAt s x ξ := by
    convert h.add (((isLocallySobolevAt_of_notMem_dsupport trivial hOpTD s).isMicrolocallySobolevAt
      ξ).smul (-1)) using 1
    rw [map_sub]
    module
  -- `χ T = u ∈ H^t` and `Op(a) (χ T) = Op(b) u`, where `b` has compact spatial support and agrees
  -- with `a` on `tsupport χ`, a neighbourhood of `x`; so `b` is elliptic near `(x, ξ)`.
  obtain ⟨b, hb, t, u, hu, hOp, hba⟩ :=
    exists_quantizeDistribution_toDistribution_cutoffTempered_eq ha T χ
  have hellb : b.IsEllipticOn {p | p.1 ∈ U ∩ tsupport χ ∧ p.2 ∈ Γ ∧ R' ≤ ‖p.2‖} := by
    refine (hell.mono fun _ hp ↦ ?_).congr (zero_add m) fun p hp ↦ hba p.1 hp.1.2 p.2
    exact ⟨hp.1.1, hp.2⟩
  -- Microlocal elliptic regularity on `H^t` makes `χ T` microlocally `H^{s + m}` at `(x, ξ)`, and
  -- `T - χ T` vanishes near `x`.
  have hD := hb.isMicrolocallySobolevAt_toDistribution_of_quantizeSobolev (Ω := ⊤)
    (inter_mem hU hχx) hΓ hcone hξ hellb (hOp ▸ hOpD)
  rw [zero_add, ← hu] at hD
  convert hD.add ((isLocallySobolevAt_of_notMem_dsupport trivial hTD _).isMicrolocallySobolevAt ξ)
    using 1
  exact (add_sub_cancel _ _).symm

/-- **Microlocal elliptic regularity of properly supported pseudodifferential operators, for
smoothness.** Let `a` be a scalar symbol whose quantization has kernel supported within distance
`R` of the diagonal, and which is elliptic at the frequencies of norm at least `R'` in an open cone
`Γ ∋ ξ`, at all positions of a neighbourhood `U` of `x`. If `Op(a) T` is microlocally smooth at
`(x, ξ)` for a distribution `T` on `ℝⁿ`, then so is `T`: `WF(T) ⊆ WF(Op(a) T) ∪ Char(a)`. -/
theorem IsMicrolocallySmoothAt.of_quantizeDistribution (ha : a.HasNearDiagonalKernel R)
    (hU : U ∈ 𝓝 x) (hΓ : IsOpen Γ) (hcone : ∀ r : ℝ, 0 < r → ∀ η ∈ Γ, r • η ∈ Γ) (hξ : ξ ∈ Γ)
    (hell : a.IsEllipticOn {p | p.1 ∈ U ∧ p.2 ∈ Γ ∧ R' ≤ ‖p.2‖})
    (h : (quantizeDistribution ha T).IsMicrolocallySmoothAt x ξ) :
    T.IsMicrolocallySmoothAt x ξ := by
  refine isMicrolocallySmoothAt_of_eventually_forall_isMicrolocallySobolevAt ?_
  -- Near `(x, ξ)`, `Op(a) T` is microlocally `H^s` for every `s`, and `a` stays elliptic.
  filter_upwards [isMicrolocallySmoothAt_iff_eventually_forall_isMicrolocallySobolevAt.1 h,
    prod_mem_nhds (interior_mem_nhds.2 hU) (hΓ.mem_nhds hξ)] with p hp hpW s
  simpa using (hp (s - m)).of_quantizeDistribution ha (mem_interior_iff_mem_nhds.1 hpW.1) hΓ hcone
    hpW.2 hell

end Distribution

namespace TauCeti

open Distribution Set Metric
open scoped Topology

variable {n : ℕ} {m R R' : ℝ}

namespace Symbol

/-- **Locally elliptic operators shift the `H^s` wave front set by exactly their order.** If the
scalar symbol `a` of order `m` is elliptic near every position, at the frequencies of norm at least
a radius depending on the position, and `Op(a)` has kernel supported within distance `R` of the
diagonal, then `WF_s(Op(a) T) = WF_{s + m}(T)` for every distribution `T` on `ℝⁿ` and every real
`s`. -/
theorem sobolevWaveFrontSet_quantizeDistribution_of_forall_isEllipticOn {a : Symbol n ℂ ℂ m}
    (hell : ∀ x, ∃ U ∈ 𝓝 x, ∃ R' : ℝ, a.IsEllipticOn {p | p.1 ∈ U ∧ R' ≤ ‖p.2‖})
    (ha : a.HasNearDiagonalKernel R) (s : ℝ) (T : 𝓓'((⊤ : Opens (CoordinateSpace n)), ℂ)) :
    (quantizeDistribution ha T).sobolevWaveFrontSet s = T.sobolevWaveFrontSet (s + m) := by
  refine Subset.antisymm
    (by simpa using sobolevWaveFrontSet_quantizeDistribution_subset ha (s + m) T) fun p hp ↦ ?_
  rw [mem_sobolevWaveFrontSet_iff] at hp ⊢
  obtain ⟨U, hU, R', hell⟩ := hell p.1
  exact ⟨hp.1, hp.2.1, fun h ↦ hp.2.2 (h.of_quantizeDistribution ha hU isOpen_univ
    (fun _ _ _ _ ↦ trivial) trivial (hell.mono fun q hq ↦ ⟨hq.1, hq.2.2⟩))⟩

/-- **Locally elliptic operators preserve the wave front set.** If the scalar symbol `a` is
elliptic near every position, at the frequencies of norm at least a radius depending on the
position, and `Op(a)` has kernel supported within distance `R` of the diagonal, then
`WF(Op(a) T) = WF(T)` for every distribution `T` on `ℝⁿ`. -/
theorem waveFrontSet_quantizeDistribution_of_forall_isEllipticOn {a : Symbol n ℂ ℂ m}
    (hell : ∀ x, ∃ U ∈ 𝓝 x, ∃ R' : ℝ, a.IsEllipticOn {p | p.1 ∈ U ∧ R' ≤ ‖p.2‖})
    (ha : a.HasNearDiagonalKernel R) (T : 𝓓'((⊤ : Opens (CoordinateSpace n)), ℂ)) :
    (quantizeDistribution ha T).waveFrontSet = T.waveFrontSet := by
  refine Subset.antisymm (waveFrontSet_quantizeDistribution_subset ha T) fun p hp ↦ ?_
  rw [mem_waveFrontSet_iff] at hp ⊢
  obtain ⟨U, hU, R', hell⟩ := hell p.1
  exact ⟨hp.1, hp.2.1, fun h ↦ hp.2.2 (h.of_quantizeDistribution ha hU isOpen_univ
    (fun _ _ _ _ ↦ trivial) trivial (hell.mono fun q hq ↦ ⟨hq.1, hq.2.2⟩))⟩

end Symbol

/-- A symbol elliptic above a radius is elliptic near every position. -/
private theorem Symbol.IsEllipticAbove.forall_exists_isEllipticOn {a : Symbol n ℂ ℂ m}
    (hell : a.IsEllipticAbove R') :
    ∀ x : CoordinateSpace n, ∃ U ∈ 𝓝 x, ∃ R'' : ℝ, a.IsEllipticOn {p | p.1 ∈ U ∧ R'' ≤ ‖p.2‖} :=
  fun _ ↦ ⟨univ, Filter.univ_mem, R',
    (isEllipticAbove_iff_isEllipticOn.1 hell).mono fun _ hp ↦ hp.2⟩

/-- An elliptic classical symbol is elliptic near every position, above a radius depending on the
position. -/
private theorem ClassicalSymbol.IsElliptic.forall_exists_isEllipticOn
    {a : ClassicalSymbol n ℂ ℂ m} (hell : a.IsElliptic) :
    ∀ x : CoordinateSpace n, ∃ U ∈ 𝓝 x, ∃ R' : ℝ,
      a.toSymbol.IsEllipticOn {p | p.1 ∈ U ∧ R' ≤ ‖p.2‖} := fun x ↦
  ⟨closedBall x 1, closedBall_mem_nhds x one_pos,
    hell.exists_isEllipticOn (isCompact_closedBall x 1)⟩

/-- **Elliptic operators shift the `H^s` wave front set by exactly their order.** If the scalar
symbol `a` of order `m` is elliptic above some radius and `Op(a)` has kernel supported within
distance `R` of the diagonal, then `WF_s(Op(a) T) = WF_{s + m}(T)` for every distribution `T` on
`ℝⁿ` and every real `s`. -/
theorem Symbol.IsEllipticAbove.sobolevWaveFrontSet_quantizeDistribution {a : Symbol n ℂ ℂ m}
    (hell : a.IsEllipticAbove R') (ha : a.HasNearDiagonalKernel R) (s : ℝ)
    (T : 𝓓'((⊤ : Opens (CoordinateSpace n)), ℂ)) :
    (Symbol.quantizeDistribution ha T).sobolevWaveFrontSet s = T.sobolevWaveFrontSet (s + m) :=
  Symbol.sobolevWaveFrontSet_quantizeDistribution_of_forall_isEllipticOn
    hell.forall_exists_isEllipticOn ha s T

/-- **Elliptic operators preserve the wave front set.** If the scalar symbol `a` is elliptic above
some radius and `Op(a)` has kernel supported within distance `R` of the diagonal, then
`WF(Op(a) T) = WF(T)` for every distribution `T` on `ℝⁿ`. -/
theorem Symbol.IsEllipticAbove.waveFrontSet_quantizeDistribution {a : Symbol n ℂ ℂ m}
    (hell : a.IsEllipticAbove R') (ha : a.HasNearDiagonalKernel R)
    (T : 𝓓'((⊤ : Opens (CoordinateSpace n)), ℂ)) :
    (Symbol.quantizeDistribution ha T).waveFrontSet = T.waveFrontSet :=
  Symbol.waveFrontSet_quantizeDistribution_of_forall_isEllipticOn
    hell.forall_exists_isEllipticOn ha T

/-- **Elliptic classical operators shift the `H^s` wave front set by exactly their order.** If the
classical symbol `a` of order `m` is elliptic and `Op(a)` has kernel supported within distance `R`
of the diagonal, then `WF_s(Op(a) T) = WF_{s + m}(T)` for every distribution `T` on `ℝⁿ` and every
real `s`. -/
theorem ClassicalSymbol.IsElliptic.sobolevWaveFrontSet_quantizeDistribution
    {a : ClassicalSymbol n ℂ ℂ m} (hell : a.IsElliptic) (ha : a.toSymbol.HasNearDiagonalKernel R)
    (s : ℝ) (T : 𝓓'((⊤ : Opens (CoordinateSpace n)), ℂ)) :
    (Symbol.quantizeDistribution ha T).sobolevWaveFrontSet s = T.sobolevWaveFrontSet (s + m) :=
  Symbol.sobolevWaveFrontSet_quantizeDistribution_of_forall_isEllipticOn
    hell.forall_exists_isEllipticOn ha s T

/-- **Elliptic classical operators preserve the wave front set.** If the classical symbol `a` is
elliptic and `Op(a)` has kernel supported within distance `R` of the diagonal, then
`WF(Op(a) T) = WF(T)` for every distribution `T` on `ℝⁿ`. -/
theorem ClassicalSymbol.IsElliptic.waveFrontSet_quantizeDistribution
    {a : ClassicalSymbol n ℂ ℂ m} (hell : a.IsElliptic) (ha : a.toSymbol.HasNearDiagonalKernel R)
    (T : 𝓓'((⊤ : Opens (CoordinateSpace n)), ℂ)) :
    (Symbol.quantizeDistribution ha T).waveFrontSet = T.waveFrontSet :=
  Symbol.waveFrontSet_quantizeDistribution_of_forall_isEllipticOn
    hell.forall_exists_isEllipticOn ha T

end TauCeti

/-! ### Elliptic test operators

Properly supported operators of order `0` detect the covectors at which a distribution is smooth.
If `T` is microlocally smooth at `(x₀, ξ₀)`, a microlocal cutoff `c₀` living in a conic
neighbourhood of `(x₀, ξ₀)` on which `T` is smooth is the identity near `(x₀, ξ₀)`. Cutting its
kernel off near the diagonal changes it by a smoothing symbol
(`TauCeti.Symbol.exists_isSmoothing_sub_and_hasNearDiagonalKernel`), which changes neither the
characteristic set (`TauCeti.Symbol.characteristicSet_eq_of_isSmoothing_sub`) nor the
singularities of the output away from the conic support of `c₀`
(`TauCeti.Symbol.notMem_waveFrontSet_quantizeDistribution_of_isSmoothing_sub`). So the resulting
properly supported `c` is not characteristic at `(x₀, ξ₀)`, and `Op(c) T` is smooth. With
microlocal elliptic regularity this identifies the Fourier-decay definition of the wave front set
of an arbitrary distribution with the definition by elliptic test operators. The construction is
carried out for systems below, and the scalar statements are its case `V = ℂ`.

The same statement with `b = 0` says that a properly supported smoothing operator `Op(a)` maps
every distribution `T` to a smooth one. Its transpose on real test functions does too
(`TauCeti.Symbol.waveFrontSet_eq_empty_of_forall_apply_eq_re_quantizeTestFunctionCLM`), since the
adjoint symbol of a smoothing symbol is smoothing. -/

namespace TauCeti

namespace Symbol

open Distribution Set Metric
open scoped Topology

variable {n : ℕ} {m R : ℝ} {a : Symbol n ℂ ℂ m}

/-- **Properly supported operators are smoothing where their symbol vanishes conically, up to a
smoothing symbol.** Let `a` be a scalar symbol whose quantization has kernel supported within
distance `R` of the diagonal, and let `a - b` be smoothing for a symbol `b` which vanishes at large
frequencies conically near `(x₀, ξ₀)`: `b(x, ξ) = 0` for `x` in a neighbourhood `U` of `x₀` and `ξ`
of norm at least `R'` in an open cone `Γ` containing `ξ₀`. Then `(x₀, ξ₀)` does not lie in the
wave front set of `Op(a) T`, for every distribution `T` on `ℝⁿ`. The symbol `b` need not be
properly supported. -/
theorem notMem_waveFrontSet_quantizeDistribution_of_isSmoothing_sub
    (ha : a.HasNearDiagonalKernel R) {b : Symbol n ℂ ℂ m} (hab : (a - b).IsSmoothing)
    (T : 𝓓'((⊤ : Opens (CoordinateSpace n)), ℂ)) {x₀ ξ₀ : CoordinateSpace n}
    {U Γ : Set (CoordinateSpace n)} (hU : U ∈ 𝓝 x₀) (hΓ : IsOpen Γ) (hξ₀ : ξ₀ ∈ Γ)
    (hcone : ∀ s : ℝ, 0 < s → ∀ η ∈ Γ, s • η ∈ Γ) {R' : ℝ}
    (hbΓ : ∀ x ∈ U, ∀ ξ ∈ Γ, R' ≤ ‖ξ‖ → b.coefficient (x, ξ) = 0) :
    (x₀, ξ₀) ∉ (quantizeDistribution ha T).waveFrontSet := by
  intro hp
  obtain ⟨-, hξ0, hnot⟩ := mem_waveFrontSet_iff.1 hp
  -- `Op(a) T` agrees near `x₀` with `Op(a) (χ T) = Op(a') u`, where `u ∈ H^t` and `a'` has compact
  -- spatial support and agrees with `a` on `supp χ`, a neighbourhood of `x₀`.
  obtain ⟨χ, -, hOpTD, hχx₀⟩ := exists_notMem_dsupport_sub_cutoffTempered ha T x₀
  obtain ⟨a', ha', t, u, -, hOp, ha'a⟩ :=
    exists_quantizeDistribution_toDistribution_cutoffTempered_eq ha T χ
  refine hnot ?_
  rw [← add_sub_cancel (toDistribution ⊤ (T.cutoffTempered χ)) T, map_add, hOp]
  refine IsMicrolocallySmoothAt.add ?_ (isMicrolocallySmoothAt_of_notMem_dsupport trivial hOpTD ξ₀)
  -- A cutoff `φ` equal to `1` on the unit ball about `x₀`, and the smoothing symbol `s = φ (a - b)`
  -- with compact spatial support: `Op(a') u = Op(a' - s) u + Op(s) u`.
  let ρ : ContDiffBump x₀ := ⟨1, 2, one_pos, one_lt_two⟩
  have hφ : ContDiff ℝ ∞ fun x ↦ (ρ x : ℂ) := ofRealCLM.contDiff.comp ρ.contDiff
  have hφc : HasCompactSupport fun x ↦ (ρ x : ℂ) := ρ.hasCompactSupport.comp_left ofReal_zero
  set s : Symbol n ℂ ℂ (0 + m) := inclusion (zero_add m).ge (smulLeft hφ (a - b))
  have hs : s.IsSmoothing := (hab.smulLeft hφ).inclusion _
  have hsc : s.HasCompactSpatialSupport :=
    (hasCompactSpatialSupport_smulLeft hφ hφc _).of_coefficient_eq (coefficient_inclusion _ _)
  have he := ha'.sub hsc
  rw [← sub_add_cancel (a'.quantizeSobolev ha' t u).toDistr (s.quantizeSobolev hsc t u).toDistr,
    ← toDistr_quantizeSobolev_sub_apply ha' hsc he, map_add]
  refine IsMicrolocallySmoothAt.add (isMicrolocallySmoothAt_of_notMem_waveFrontSet trivial hξ0 ?_)
    (isMicrolocallySmoothAt_of_notMem_waveFrontSet trivial hξ0 ?_)
  · -- Near `x₀`, `a' - s = a - (a - b) = b`, which vanishes conically.
    refine notMem_waveFrontSet_toDistribution_quantizeSobolev_of_eq_zero he t u
      (Filter.inter_mem (Filter.inter_mem hU (ball_mem_nhds x₀ one_pos)) hχx₀) hΓ hξ₀ hcone
      (R := R') fun x hx ξ hξ hR ↦ ?_
    have hρ : ρ x = 1 := ρ.one_of_mem_closedBall (ball_subset_closedBall hx.1.2)
    simp [s, ha'a x hx.2 ξ, hρ, hbΓ x hx.1.1 ξ hξ hR]
  · -- `Op(s) u` lies in every `H^r`.
    rw [TemperedDistribution.waveFrontSet_toDistribution_eq_empty
      fun r ↦ hs.memSobolev_toDistr_quantizeSobolev hsc t r u]
    exact notMem_empty _

/-- **Properly supported operators are smooth off the conic support of their symbol, up to a
smoothing symbol.** Let `a` be a scalar symbol whose quantization has kernel supported within
distance `R` of the diagonal, and let `a - b` be smoothing for a symbol `b` which vanishes outside
`K × F`, for a closed set `K` of positions and a closed cone `F` of frequencies. Then
`WF(Op(a) T) ⊆ K × F` for every distribution `T` on `ℝⁿ`. -/
theorem waveFrontSet_quantizeDistribution_subset_prod_of_isSmoothing_sub
    (ha : a.HasNearDiagonalKernel R) {b : Symbol n ℂ ℂ m} (hab : (a - b).IsSmoothing)
    {K F : Set (CoordinateSpace n)} (hK : IsClosed K) (hF : IsClosed F)
    (hFcone : ∀ t : ℝ, 0 < t → ∀ η ∈ F, t • η ∈ F) (hb : ∀ p ∉ K ×ˢ F, b.coefficient p = 0)
    (T : 𝓓'((⊤ : Opens (CoordinateSpace n)), ℂ)) :
    (quantizeDistribution ha T).waveFrontSet ⊆ K ×ˢ F := by
  rintro ⟨x, ξ⟩ hp
  by_contra hxξ
  rcases not_and_or.1 (mem_prod.not.1 hxξ) with hx | hξ
  · exact notMem_waveFrontSet_quantizeDistribution_of_isSmoothing_sub ha hab T
      (hK.isOpen_compl.mem_nhds hx) isOpen_univ (mem_univ ξ) (fun _ _ _ _ ↦ mem_univ _) (R' := 0)
      (fun _ hy _ _ _ ↦ hb _ fun hq ↦ hy hq.1) hp
  · exact notMem_waveFrontSet_quantizeDistribution_of_isSmoothing_sub ha hab T Filter.univ_mem
      hF.isOpen_compl hξ (TauCeti.isConic_iff.mp (TauCeti.isConic_iff.mpr hFcone).compl) (R' := 0)
      (fun _ _ _ hη _ ↦ hb _ fun hq ↦ hη hq.2) hp

/-- **The transpose of a smoothing operator is smooth.** Let `a` be a smoothing symbol whose
quantization has kernel supported within distance `R` of the diagonal. For every distribution `T` on
`ℝⁿ`, the transpose `D : φ ↦ T (Re (Op(a) φ))` of the real part of `Op(a)` has empty wave front set.
Indeed `D` is the average of `Op(a*) T` and of the conjugate of `Op(a*)` applied to the conjugate of
`T`, and the adjoint symbol `a*` is smoothing (`TauCeti.Symbol.IsSmoothing.properAdjoint`). -/
theorem waveFrontSet_eq_empty_of_forall_apply_eq_re_quantizeTestFunctionCLM
    (ha : a.HasNearDiagonalKernel R) (has : a.IsSmoothing)
    {T D : 𝓓'((⊤ : Opens (CoordinateSpace n)), ℂ)}
    (hD : ∀ φ, D φ = T (TestFunction.postcompCLM (𝕜 := ℝ) Complex.reCLM
      (quantizeTestFunctionCLM ha (TestFunction.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM φ)))) :
    D.waveFrontSet = ∅ := by
  set Q := quantizeDistribution (ha.properAdjoint (lt_add_one R))
  have hDQ : D = (2⁻¹ : ℂ) • (Q T + mapCLM (Ω := (⊤ : Opens (CoordinateSpace n)))
      Complex.conjCLE.toContinuousLinearMap
      (Q (mapCLM (Ω := (⊤ : Opens (CoordinateSpace n))) Complex.conjCLE.toContinuousLinearMap
        T))) := by
    ext φ
    rw [hD, smul_add_apply_eq_re_quantizeTestFunctionCLM]
  -- `Q` is the quantization of the smoothing adjoint symbol, so every `Q S` is smooth.
  have hQ (S : 𝓓'((⊤ : Opens (CoordinateSpace n)), ℂ)) (x η : CoordinateSpace n) (hη : η ≠ 0) :
      (Q S).IsMicrolocallySmoothAt x η :=
    isMicrolocallySmoothAt_of_notMem_waveFrontSet trivial hη
      ((singularSupport_eq_empty_iff_waveFrontSet_eq_empty.1
        ((has.properAdjoint ha).singularSupport_quantizeDistribution_eq_empty _ S)).symm ▸
          notMem_empty _)
  refine eq_empty_iff_forall_notMem.2 fun p hp ↦ ?_
  obtain ⟨-, hη, hnot⟩ := mem_waveFrontSet_iff.1 hp
  rw [hDQ] at hnot
  exact hnot (((hQ T p.1 p.2 hη).add (isMicrolocallySmoothAt_conj_iff.2
    (hQ _ p.1 (-p.2) (neg_ne_zero.2 hη)))).smul _)

/-- **A smoothing test operator.** For every real order `m` and every `ε > 0` there is a symbol `c`
of order `m` whose quantization has kernel supported within distance `ε` of the diagonal such that
`Op(c) T` has empty wave front set for every distribution `T` on `ℝⁿ`. Every symbol is
noncharacteristic at the zero frequency, so this is the test operator at the covectors `(x₀, 0)`. -/
theorem exists_hasNearDiagonalKernel_and_waveFrontSet_quantizeDistribution_eq_empty (m : ℝ) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ (c : Symbol n ℂ ℂ m) (hc : c.HasNearDiagonalKernel ε),
      ∀ T : 𝓓'((⊤ : Opens (CoordinateSpace n)), ℂ),
        (quantizeDistribution hc T).waveFrontSet = ∅ := by
  obtain ⟨c, hc0, hc⟩ := exists_isSmoothing_sub_and_hasNearDiagonalKernel (0 : Symbol n ℂ ℂ m) hε
  refine ⟨c, hc, fun T ↦ ?_⟩
  rw [← image_eq_empty (f := Prod.fst), fst_image_waveFrontSet]
  exact IsSmoothing.singularSupport_quantizeDistribution_eq_empty hc (by simpa using hc0) T

/-- **Elliptic test operators microlocalized in a conic neighbourhood.** Let `U` be a neighbourhood
of `x₀` and `Γ` an open cone containing `ξ₀`. For every real order `m` and every `ε > 0` there is a
symbol `c` of order `m` whose quantization has kernel supported within distance `ε` of the diagonal,
not characteristic at `(x₀, ξ₀)`, such that `WF(Op(c) T) ⊆ U × Γ` for every distribution `T` on
`ℝⁿ`. The symbol is the Bessel weight `⟨ξ / 2π⟩ ^ m` times a microlocal cutoff `c₀` of order `0`
living in a small conic neighbourhood of `(x₀, ξ₀)` and equal to the identity near it, with its
kernel then cut off near the diagonal. -/
theorem exists_notMem_characteristicSet_and_waveFrontSet_quantizeDistribution_subset
    {x₀ ξ₀ : CoordinateSpace n} {U Γ : Set (CoordinateSpace n)} (hU : U ∈ 𝓝 x₀) (hΓ : IsOpen Γ)
    (hξ₀Γ : ξ₀ ∈ Γ) (hcone : ∀ t : ℝ, 0 < t → ∀ η ∈ Γ, t • η ∈ Γ) (m : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (c : Symbol n ℂ ℂ m) (hc : c.HasNearDiagonalKernel ε), (x₀, ξ₀) ∉ c.characteristicSet ∧
      ∀ T : 𝓓'((⊤ : Opens (CoordinateSpace n)), ℂ),
        (quantizeDistribution hc T).waveFrontSet ⊆ U ×ˢ Γ := by
  obtain ⟨δ, hδ, hδU⟩ := Metric.mem_nhds_iff.1 hU
  -- A closed cone `F` with `Γ' ⊆ F` and `F \ {0} ⊆ Γ`, and a cutoff `c₀` of order `0` living in
  -- `ball x₀ (δ / 2) × Γ'` which is the identity near `(x₀, ξ₀)`.
  obtain ⟨F, Γ', hF, hFcone, hFΓ, hΓ', hξ₀Γ', hcone', hΓ'F⟩ :=
    hΓ.exists_isOpen_cone_subset_isClosed_cone hcone hξ₀Γ
  obtain ⟨c₀, -, hc₀0, U', Γ'', hU', hx₀U', hΓ'', hξ₀Γ'', hcone'', R', hc₀1⟩ :=
    exists_microlocalCutoff_of_mem (V := ℂ) isOpen_ball (mem_ball_self (half_pos hδ)) hΓ'
      hξ₀Γ' hcone' 0
  -- The symbol `b = ⟨ξ / 2π⟩ ^ m c₀` of order `m`, and a properly supported `c` differing from `b`
  -- by a smoothing symbol.
  set b : Symbol n ℂ ℂ m := inclusion (add_zero m).le ((besselPotential m).comp c₀)
  have hb (p : CoordinateSpace n × CoordinateSpace n) : b.coefficient p =
      (besselPotential m : Symbol n ℂ ℂ m).coefficient p ∘L c₀.coefficient p := by
    rw [coefficient_inclusion, coefficient_comp]
  obtain ⟨c, hcs, hc⟩ := exists_isSmoothing_sub_and_hasNearDiagonalKernel b hε
  refine ⟨c, hc, ?_, fun T ⟨x, ξ⟩ hp ↦ ?_⟩
  · -- Where `c₀` is the identity, `b` is the Bessel weight, which is elliptic.
    rw [characteristicSet_eq_of_isSmoothing_sub hcs]
    exact notMem_characteristicSet_of_coefficient_eq
      (isUniformlyEllipticAbove_besselPotential m 0).isEllipticAbove (hU'.mem_nhds hx₀U') hΓ''
      hξ₀Γ'' hcone'' fun x hx ξ hξ hR ↦ by rw [hb, hc₀1 x hx ξ hξ hR, ContinuousLinearMap.comp_id]
  -- `b` vanishes outside `closedBall x₀ (δ / 2) × F`, and the nonzero elements of `F` lie in `Γ`.
  obtain ⟨hx, hξ⟩ := waveFrontSet_quantizeDistribution_subset_prod_of_isSmoothing_sub hc hcs
    isClosed_closedBall hF hFcone (fun q hq ↦ by
      rw [hb, hc₀0 q fun hq' ↦ hq ⟨ball_subset_closedBall hq'.1, hΓ'F hq'.2.1⟩,
        ContinuousLinearMap.comp_zero]) T hp
  exact ⟨hδU (closedBall_subset_ball (half_lt_self hδ) hx),
    hFΓ ξ hξ (mem_waveFrontSet_iff.1 hp).2.1⟩

end Symbol

end TauCeti

/-! ### Systems

A symbol `a` with values in `V →L[ℂ] W`, for finite-dimensional complex inner product spaces `V`
and `W`, whose quantization has kernel supported within distance `R` of the diagonal, acts on all
`V`-valued distributions on `ℝⁿ` (`TauCeti.Symbol.quantizeDistribution`). In a local frame this is
how a properly supported operator between vector bundles acts on distributional sections in a
chart. Both microlocality and microlocal elliptic regularity hold for these systems, for the wave
front sets of vector-valued distributions (`Distribution.vectorWaveFrontSet`). Microlocality
reduces to the scalar case entry by entry
(`TauCeti.Symbol.mapCLM_quantizeDistribution_eq_sum`). Microlocal Sobolev elliptic regularity
on a conic region reduces to the statement for systems on `H^r`,
`vectorSobolevWaveFrontSet_toDistribution_inter_subset_quantizeSobolev_of_isEllipticOn`:
a cut-off distribution `χ T` lies in some `H^r(ℝⁿ; V)`, and the components of `Op(ψ a) (χ T)` are
`ψ (ℓ ∘ Op(a) T)` when `χ = 1` on the closed `R`-neighbourhood of the support of `ψ`
(`TauCeti.Symbol.toDistr_postcomp_quantizeSobolev_smulLeft`). Microlocal elliptic regularity for
the wave front set follows on the open region `U × Γ`, since away from `ξ = 0` the wave front set
of each component is the closure of the union of its `H^s` wave front sets
(`Distribution.vectorWaveFrontSet_inter_subset_of_forall_vectorSobolevWaveFrontSet`).

Elliptic test operators for systems are built as in the scalar case, from a microlocal cutoff
`c₀` which is a scalar multiple of the identity. Each component `ℓ ∘ Op(c) T` is a sum of scalar
operators, with the entries of `c` as symbols, applied to the frame components of `T`
(`TauCeti.Symbol.mapCLM_quantizeDistribution_eq_sum`); each of them is smooth where `T` is, and
where the entries of `c₀` vanish conically. -/

namespace TauCeti

namespace Symbol

open Distribution Set Metric
open scoped Topology

variable {n : ℕ} {m R R' : ℝ} {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [CompleteSpace V] [FiniteDimensional ℂ V] [NormedAddCommGroup W] [InnerProductSpace ℂ W]
  [CompleteSpace W] [FiniteDimensional ℂ W] {a : Symbol n V W m}

/-- **Microlocality of properly supported systems.** For a symbol `a` with values in `V →L[ℂ] W`
whose quantization has kernel supported within distance `R` of the diagonal, and every `V`-valued
distribution `T` on `ℝⁿ`, `WF(Op(a) T) ⊆ WF(T)`, for the wave front sets of vector-valued
distributions. -/
theorem vectorWaveFrontSet_quantizeDistribution_subset (ha : a.HasNearDiagonalKernel R)
    (T : 𝓓'((⊤ : Opens (CoordinateSpace n)), V)) :
    (quantizeDistribution ha T).vectorWaveFrontSet ⊆ T.vectorWaveFrontSet := by
  intro p hp
  obtain ⟨ℓ, hp⟩ := mem_vectorWaveFrontSet_iff.1 hp
  rw [mapCLM_quantizeDistribution_eq_sum ha (Module.finBasis ℂ V) ℓ] at hp
  obtain ⟨j, -, hj⟩ := mem_iUnion₂.1 (waveFrontSet_sum_subset _ _ hp)
  exact waveFrontSet_mapCLM_subset_vectorWaveFrontSet _ _
    (waveFrontSet_quantizeDistribution_subset _ _ hj)

/-- **Microlocal Sobolev elliptic regularity of properly supported systems on a conic region.** Let
`a` be a symbol of order `m` with values in `V →L[ℂ] W` whose quantization has kernel supported
within distance `R` of the diagonal, and which is elliptic on the points `(x, ξ)` with `x ∈ U`,
`ξ ∈ Γ` and `‖ξ‖ ≥ R'`, for an open set `U` and an open cone `Γ`. Then for every `V`-valued
distribution `T` on `ℝⁿ`, `WF_{s + m}(T) ∩ (U × Γ) ⊆ WF_s(Op(a) T)`, for the `H^s` wave front sets
of vector-valued distributions. No a priori regularity of `T` is assumed. -/
theorem vectorSobolevWaveFrontSet_inter_subset_quantizeDistribution_of_isEllipticOn
    (ha : a.HasNearDiagonalKernel R) (s : ℝ) (T : 𝓓'((⊤ : Opens (CoordinateSpace n)), V))
    {U Γ : Set (CoordinateSpace n)} (hU : IsOpen U) (hΓ : IsOpen Γ)
    (hcone : ∀ r : ℝ, 0 < r → ∀ η ∈ Γ, r • η ∈ Γ)
    (hell : a.IsEllipticOn {p | p.1 ∈ U ∧ p.2 ∈ Γ ∧ R' ≤ ‖p.2‖}) :
    T.vectorSobolevWaveFrontSet (s + m) ∩ U ×ˢ Γ ⊆
      (quantizeDistribution ha T).vectorSobolevWaveFrontSet s := by
  rintro ⟨x, ξ⟩ ⟨hp, hx, hξ⟩
  -- A cutoff `ψ` equal to `1` on an open neighbourhood `O` of `x`, and a cutoff `χ` equal to `1`
  -- on the closed `R`-neighbourhood of the support of `ψ`.
  obtain ⟨ψ, O, hO, hxO, hψO, -⟩ := TestFunction.exists_eqOn_one_tsupport_subset (n := ⊤)
    (𝕜 := ℂ) (Ω := ⊤) Filter.univ_mem (mem_univ x)
  obtain ⟨χ, hχ1, -⟩ := TestFunction.exists_complex_cutoff_tsupport_subset (n := ⊤) (Ω := ⊤)
    (ψ.hasCompactSupport.isCompact.cthickening (r := R)) isOpen_univ (subset_univ _) (by simp)
  have hχψ (y : CoordinateSpace n) (hy : y ∈ cthickening R (tsupport ψ)) : χ y = 1 :=
    hχ1.self_of_nhdsSet y hy
  have hOψ : O ⊆ tsupport ψ := fun y hy ↦ subset_tsupport _ (by simp [hψO hy])
  -- Some `u ∈ H^r(ℝⁿ; V)` has the cut-off coordinates `χ (c_j ∘ T)`, so it agrees with `T` on
  -- `O` and is not `H^{s + m}` at `(x, ξ)`.
  set b := Module.finBasis ℂ V
  obtain ⟨r, u, hu⟩ := exists_toDistr_postcomp_coord_eq_cutoffTempered b T χ
  have hpu : (x, ξ) ∈ (toDistribution ⊤ u.toDistr).vectorSobolevWaveFrontSet (s + m) := by
    rw [vectorSobolevWaveFrontSet_eq_iUnion_basis _ b] at hp ⊢
    obtain ⟨j, hj⟩ := mem_iUnion.1 hp
    refine mem_iUnion.2 ⟨j, ?_⟩
    rw [← BesselPotentialSpace.toDistribution_toDistr_postcomp, hu j]
    exact (mem_sobolevWaveFrontSet_iff_of_isVanishingOn_sub hO hxO
      (isVanishingOn_sub_toDistribution_cutoffTempered _ fun y hy ↦
        hχψ y (self_subset_cthickening _ (hOψ hy)))).1 hj
  -- `ψ a` agrees with `a` on `O`, so it is elliptic on `(U ∩ O) × Γ` at large frequencies, and the
  -- statement on `H^r` puts `(x, ξ)` in the `H^s` wave front set of `Op(ψ a) u`.
  have hb := hasCompactSpatialSupport_smulLeft ψ.contDiff ψ.hasCompactSupport a
  have hellb : (smulLeft ψ.contDiff a).IsEllipticOn
      {q | q.1 ∈ U ∩ O ∧ q.2 ∈ Γ ∧ R' ≤ ‖q.2‖} :=
    (hell.mono (S' := {q | q.1 ∈ U ∩ O ∧ q.2 ∈ Γ ∧ R' ≤ ‖q.2‖})
      fun _ hq ↦ ⟨hq.1.1, hq.2⟩).congr rfl fun q hq ↦ by
      rw [coefficient_smulLeft, hψO hq.1.2, Pi.one_apply, one_smul]
  obtain ⟨ℓ, hℓ⟩ := mem_vectorSobolevWaveFrontSet_iff.1
    (vectorSobolevWaveFrontSet_toDistribution_inter_subset_quantizeSobolev_of_isEllipticOn hb s r
      u (hU.inter hO) hΓ hcone hellb ⟨hpu, ⟨hx, hxO⟩, hξ⟩)
  -- The component of `Op(ψ a) u` along `ℓ` is `ψ (ℓ ∘ Op(a) T)`, which agrees with `ℓ ∘ Op(a) T`
  -- on `O`.
  rw [← BesselPotentialSpace.toDistribution_toDistr_postcomp,
    toDistr_postcomp_quantizeSobolev_smulLeft b ha hχψ T u hu ℓ] at hℓ
  exact sobolevWaveFrontSet_mapCLM_subset_vectorSobolevWaveFrontSet _ ℓ _
    ((mem_sobolevWaveFrontSet_iff_of_isVanishingOn_sub hO hxO
      (isVanishingOn_sub_toDistribution_cutoffTempered _ fun y hy ↦ hψO hy)).2 hℓ)

/-- **Microlocal elliptic regularity of properly supported systems on a conic region.** Let `a` be
a symbol with values in `V →L[ℂ] W` whose quantization has kernel supported within distance `R` of
the diagonal, and which is elliptic on the points `(x, ξ)` with `x ∈ U`, `ξ ∈ Γ` and `‖ξ‖ ≥ R'`,
for an open set `U` and an open cone `Γ`. Then `Op(a)` keeps every singularity in `U × Γ` of a
`V`-valued distribution `T` on `ℝⁿ`: `WF(T) ∩ (U × Γ) ⊆ WF(Op(a) T)`. No a priori regularity of
`T` is assumed, and the symbol needs neither compact spatial support nor estimates uniform in the
position. -/
theorem vectorWaveFrontSet_inter_subset_quantizeDistribution_of_isEllipticOn
    (ha : a.HasNearDiagonalKernel R) (T : 𝓓'((⊤ : Opens (CoordinateSpace n)), V))
    {U Γ : Set (CoordinateSpace n)} (hU : IsOpen U) (hΓ : IsOpen Γ)
    (hcone : ∀ s : ℝ, 0 < s → ∀ η ∈ Γ, s • η ∈ Γ)
    (hell : a.IsEllipticOn {p | p.1 ∈ U ∧ p.2 ∈ Γ ∧ R' ≤ ‖p.2‖}) :
    T.vectorWaveFrontSet ∩ U ×ˢ Γ ⊆ (quantizeDistribution ha T).vectorWaveFrontSet :=
  vectorWaveFrontSet_inter_subset_of_forall_vectorSobolevWaveFrontSet (hU.prod hΓ) m fun s ↦
    vectorSobolevWaveFrontSet_inter_subset_quantizeDistribution_of_isEllipticOn ha s T hU hΓ hcone
      hell

/-- **Microlocal elliptic regularity of properly supported systems.** For a symbol `a` with values
in `V →L[ℂ] W` whose quantization has kernel supported within distance `R` of the diagonal, and
every `V`-valued distribution `T` on `ℝⁿ`, every singularity of `T` is a singularity of `Op(a) T`
or a characteristic point of `a`: `WF(T) ⊆ WF(Op(a) T) ∪ Char(a)`. -/
theorem vectorWaveFrontSet_subset_quantizeDistribution_union_characteristicSet
    (ha : a.HasNearDiagonalKernel R) (T : 𝓓'((⊤ : Opens (CoordinateSpace n)), V)) :
    T.vectorWaveFrontSet ⊆
      (quantizeDistribution ha T).vectorWaveFrontSet ∪ a.characteristicSet :=
  subset_union_characteristicSet (fun _ hp ↦ (vectorWaveFrontSet_subset _ hp).2)
    fun hU hΓ hcone _ hell ↦
      vectorWaveFrontSet_inter_subset_quantizeDistribution_of_isEllipticOn ha T hU hΓ hcone hell

/-- Off the characteristic set of a symbol `a` with values in `V →L[ℂ] W` whose quantization has
kernel supported within distance `R` of the diagonal, `Op(a)` neither creates nor removes
singularities: `WF(Op(a) T) \ Char(a) = WF(T) \ Char(a)` for every `V`-valued distribution `T` on
`ℝⁿ`. -/
theorem vectorWaveFrontSet_quantizeDistribution_sdiff_characteristicSet_eq
    (ha : a.HasNearDiagonalKernel R) (T : 𝓓'((⊤ : Opens (CoordinateSpace n)), V)) :
    (quantizeDistribution ha T).vectorWaveFrontSet \ a.characteristicSet =
      T.vectorWaveFrontSet \ a.characteristicSet :=
  sdiff_characteristicSet_eq_of_subset (vectorWaveFrontSet_quantizeDistribution_subset ha T)
    (vectorWaveFrontSet_subset_quantizeDistribution_union_characteristicSet ha T)

/-- **Microlocal elliptic regularity of properly supported systems, for real parts.** Let `a` be a
symbol with values in `V →L[ℂ] W` whose quantization has kernel supported within distance `R` of
the diagonal, `T` a `V`-valued distribution on `ℝⁿ`, and `ξ ≠ 0` such that neither `(x, ξ)` nor
`(x, -ξ)` is a characteristic point of `a`. If the real parts `Re ⟪w, Op(a) T⟫` of all components
of `Op(a) T` are microlocally smooth at `(x, ξ)`, then so are the real parts `Re ⟪v, T⟫` of all
components of `T`. The real part of a distribution is singular at `(x, ξ)` exactly when it is
singular at `(x, -ξ)`, which is why both covectors have to be non-characteristic. -/
theorem isMicrolocallySmoothAt_re_inner_of_quantizeDistribution (ha : a.HasNearDiagonalKernel R)
    (T : 𝓓'((⊤ : Opens (CoordinateSpace n)), V)) {x ξ : CoordinateSpace n} (hξ : ξ ≠ 0)
    (hc : (x, ξ) ∉ a.characteristicSet) (hc' : (x, -ξ) ∉ a.characteristicSet)
    (h : ∀ w : W, (mapCLM (ofRealCLM ∘L reCLM) (mapCLM ((innerSL ℂ w).restrictScalars ℝ)
      (quantizeDistribution ha T))).IsMicrolocallySmoothAt x ξ) (v : V) :
    (mapCLM (ofRealCLM ∘L reCLM)
      (mapCLM ((innerSL ℂ v).restrictScalars ℝ) T)).IsMicrolocallySmoothAt x ξ := by
  set Y := quantizeDistribution ha T
  -- The real parts are fixed by conjugation, so they are also microlocally smooth at `(x, -ξ)`.
  have hneg (w : W) : (mapCLM (ofRealCLM ∘L reCLM)
      (mapCLM ((innerSL ℂ w).restrictScalars ℝ) Y)).IsMicrolocallySmoothAt x (-ξ) :=
    (isMicrolocallySmoothAt_neg_iff_of_mapCLM_conj_eq (by ext; simp)).2 (h w)
  -- Every component `⟪w, Y⟫ = Re ⟪w, Y⟫ + i Re ⟪i w, Y⟫` of `Y` is microlocally smooth wherever
  -- the real parts of all components are.
  have hY (ζ : CoordinateSpace n) (hζ : ∀ w : W, (mapCLM (ofRealCLM ∘L reCLM)
      (mapCLM ((innerSL ℂ w).restrictScalars ℝ) Y)).IsMicrolocallySmoothAt x ζ) :
      (x, ζ) ∉ Y.vectorWaveFrontSet := fun hp ↦ by
    obtain ⟨ℓ, hℓ⟩ := mem_vectorWaveFrontSet_iff.1 hp
    exact (mem_waveFrontSet_iff.1 hℓ).2.2 (mapCLM_eq_re_inner_add_I_smul_re_inner ℓ Y ▸
      (hζ _).add ((hζ _).smul I))
  -- By microlocal elliptic regularity, the components of `T` are microlocally smooth at `(x, ±ξ)`.
  have hT (ζ : CoordinateSpace n) (hζ0 : ζ ≠ 0) (hζc : (x, ζ) ∉ a.characteristicSet)
      (hζY : (x, ζ) ∉ Y.vectorWaveFrontSet) :
      (mapCLM ((innerSL ℂ v).restrictScalars ℝ) T).IsMicrolocallySmoothAt x ζ :=
    isMicrolocallySmoothAt_of_notMem_waveFrontSet trivial hζ0 fun hp ↦
      (vectorWaveFrontSet_subset_quantizeDistribution_union_characteristicSet ha T
        (waveFrontSet_mapCLM_subset_vectorWaveFrontSet _ T hp)).elim hζY hζc
  exact (hT ξ hξ hc (hY ξ h)).re (hT (-ξ) (neg_ne_zero.2 hξ) hc' (hY (-ξ) hneg))

/-! ### Systems on the Sobolev scale

The `H^s` order shift of properly supported systems reduces to the scalar case entry by entry, as
microlocality does. Microlocal Sobolev elliptic regularity follows from its form on conic regions,
`TauCeti.Symbol.vectorSobolevWaveFrontSet_inter_subset_quantizeDistribution_of_isEllipticOn`. -/

/-- **Properly supported systems lose their order microlocally.** For a symbol `a` of order `m`
with values in `V →L[ℂ] W` whose quantization has kernel supported within distance `R` of the
diagonal, and every `V`-valued distribution `T` on `ℝⁿ`, `WF_{s - m}(Op(a) T) ⊆ WF_s(T)`, for the
`H^s` wave front sets of vector-valued distributions. -/
theorem vectorSobolevWaveFrontSet_quantizeDistribution_subset (ha : a.HasNearDiagonalKernel R)
    (s : ℝ) (T : 𝓓'((⊤ : Opens (CoordinateSpace n)), V)) :
    (quantizeDistribution ha T).vectorSobolevWaveFrontSet (s - m) ⊆
      T.vectorSobolevWaveFrontSet s := by
  intro p hp
  obtain ⟨ℓ, hp⟩ := mem_vectorSobolevWaveFrontSet_iff.1 hp
  rw [mapCLM_quantizeDistribution_eq_sum ha (Module.finBasis ℂ V) ℓ] at hp
  obtain ⟨j, -, hj⟩ := mem_iUnion₂.1 (sobolevWaveFrontSet_sum_subset _ _ _ hp)
  exact sobolevWaveFrontSet_mapCLM_subset_vectorSobolevWaveFrontSet _ _ _
    (sobolevWaveFrontSet_quantizeDistribution_subset _ s _ hj)

/-- **Microlocal Sobolev elliptic regularity of properly supported systems.** For a symbol `a` of
order `m` with values in `V →L[ℂ] W` whose quantization has kernel supported within distance `R` of
the diagonal, and every `V`-valued distribution `T` on `ℝⁿ`,
`WF_{s + m}(T) ⊆ WF_s(Op(a) T) ∪ Char(a)`. -/
theorem vectorSobolevWaveFrontSet_subset_quantizeDistribution_union_characteristicSet
    (ha : a.HasNearDiagonalKernel R) (s : ℝ) (T : 𝓓'((⊤ : Opens (CoordinateSpace n)), V)) :
    T.vectorSobolevWaveFrontSet (s + m) ⊆
      (quantizeDistribution ha T).vectorSobolevWaveFrontSet s ∪ a.characteristicSet :=
  subset_union_characteristicSet (fun _ hp ↦ (vectorSobolevWaveFrontSet_subset _ _ hp).2)
    fun hU hΓ hcone _ hell ↦
      vectorSobolevWaveFrontSet_inter_subset_quantizeDistribution_of_isEllipticOn ha s T hU hΓ
        hcone hell

/-- **Microlocal Sobolev elliptic regularity of properly supported systems, for real parts.** Let
`a` be a symbol of order `m` with values in `V →L[ℂ] W` whose quantization has kernel supported
within distance `R` of the diagonal, `T` a `V`-valued distribution on `ℝⁿ`, and `ξ ≠ 0` such that
neither `(x, ξ)` nor `(x, -ξ)` is a characteristic point of `a`. If the real parts
`Re ⟪w, Op(a) T⟫` of all components of `Op(a) T` are microlocally `H^s` at `(x, ξ)`, then the real
parts `Re ⟪v, T⟫` of all components of `T` are microlocally `H^{s + m}` there. -/
theorem isMicrolocallySobolevAt_re_inner_of_quantizeDistribution (ha : a.HasNearDiagonalKernel R)
    (T : 𝓓'((⊤ : Opens (CoordinateSpace n)), V)) {x ξ : CoordinateSpace n} (hξ : ξ ≠ 0)
    (hc : (x, ξ) ∉ a.characteristicSet) (hc' : (x, -ξ) ∉ a.characteristicSet) {s : ℝ}
    (h : ∀ w : W, (mapCLM (ofRealCLM ∘L reCLM) (mapCLM ((innerSL ℂ w).restrictScalars ℝ)
      (quantizeDistribution ha T))).IsMicrolocallySobolevAt s x ξ) (v : V) :
    (mapCLM (ofRealCLM ∘L reCLM)
      (mapCLM ((innerSL ℂ v).restrictScalars ℝ) T)).IsMicrolocallySobolevAt (s + m) x ξ := by
  set Y := quantizeDistribution ha T
  -- The real parts are fixed by conjugation, so they are also microlocally `H^s` at `(x, -ξ)`.
  have hneg (w : W) : (mapCLM (ofRealCLM ∘L reCLM)
      (mapCLM ((innerSL ℂ w).restrictScalars ℝ) Y)).IsMicrolocallySobolevAt s x (-ξ) :=
    (isMicrolocallySobolevAt_neg_iff_of_mapCLM_conj_eq (by ext; simp)).2 (h w)
  -- Every component `⟪w, Y⟫ = Re ⟪w, Y⟫ + i Re ⟪i w, Y⟫` of `Y` is microlocally `H^s` wherever
  -- the real parts of all components are.
  have hY (ζ : CoordinateSpace n) (hζ : ∀ w : W, (mapCLM (ofRealCLM ∘L reCLM)
      (mapCLM ((innerSL ℂ w).restrictScalars ℝ) Y)).IsMicrolocallySobolevAt s x ζ) :
      (x, ζ) ∉ Y.vectorSobolevWaveFrontSet s := fun hp ↦ by
    obtain ⟨ℓ, hℓ⟩ := mem_vectorSobolevWaveFrontSet_iff.1 hp
    exact (mem_sobolevWaveFrontSet_iff.1 hℓ).2.2 (mapCLM_eq_re_inner_add_I_smul_re_inner ℓ Y ▸
      (hζ _).add ((hζ _).smul I))
  -- By microlocal elliptic regularity, the components of `T` are microlocally `H^{s + m}` at
  -- `(x, ±ξ)`.
  have hT (ζ : CoordinateSpace n) (hζ0 : ζ ≠ 0) (hζc : (x, ζ) ∉ a.characteristicSet)
      (hζY : (x, ζ) ∉ Y.vectorSobolevWaveFrontSet s) :
      (mapCLM ((innerSL ℂ v).restrictScalars ℝ) T).IsMicrolocallySobolevAt (s + m) x ζ :=
    not_not.1 fun hn ↦
      (vectorSobolevWaveFrontSet_subset_quantizeDistribution_union_characteristicSet ha s T
        (sobolevWaveFrontSet_mapCLM_subset_vectorSobolevWaveFrontSet _ _ T
          (mem_sobolevWaveFrontSet_iff.2 ⟨trivial, hζ0, hn⟩))).elim hζY hζc
  exact (hT ξ hξ hc (hY ξ h)).re (hT (-ξ) (neg_ne_zero.2 hξ) hc' (hY (-ξ) hneg))

/-- **Elliptic test operators for systems, uniformly.** Let `K` be a compact set inside an open set
`U` of positions, and `F` a closed cone inside an open cone `Γ` of frequencies, in the sense that
every nonzero `ξ ∈ F` lies in `Γ`. For every `ε > 0` there is a classical symbol `c` of order `0`
with values in `V →L[ℂ] V`, whose quantization has kernel supported within distance `ε` of the
diagonal and whose principal symbol is the identity over `K × F`, such that `Op(c) T` has empty
wave front set for every `V`-valued distribution `T` on `ℝⁿ` without singularities over `U × Γ`.

The symbol `c` is a microlocal cutoff living in a conic neighbourhood of `K × F` inside `U × Γ`
(`TauCeti.ClassicalSymbol.exists_microlocalCutoff`), changed by a smoothing symbol to make it
properly supported; it does not depend on `T`. -/
theorem exists_principal_eq_id_and_vectorWaveFrontSet_quantizeDistribution_eq_empty
    {K U F Γ : Set (CoordinateSpace n)} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    (hF : IsClosed F) (hFcone : ∀ t : ℝ, 0 < t → ∀ ξ ∈ F, t • ξ ∈ F) (hΓ : IsOpen Γ)
    (hΓcone : ∀ t : ℝ, 0 < t → ∀ ξ ∈ Γ, t • ξ ∈ Γ) (hFΓ : ∀ ξ ∈ F, ξ ≠ 0 → ξ ∈ Γ) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ (c : ClassicalSymbol n V V 0) (hc : c.toSymbol.HasNearDiagonalKernel ε),
      (∀ x ∈ K, ∀ ξ ∈ F, ξ ≠ 0 →
        c.principal.coefficient (x, ξ) = ContinuousLinearMap.id ℂ V) ∧
      ∀ T : 𝓓'((⊤ : Opens (CoordinateSpace n)), V),
        (∀ x ∈ U, ∀ ξ ∈ Γ, (x, ξ) ∉ T.vectorWaveFrontSet) →
          (quantizeDistribution hc T).vectorWaveFrontSet = ∅ := by
  -- A microlocal cutoff `c₀`, the identity over `K × F` and living in `L × G ⊆ U × Γ`, and a
  -- properly supported `c` differing from it by a smoothing symbol.
  obtain ⟨c₀, -, hc₀1, -, L, G, hL, hLU, hG, hGcone, hGΓ, hc₀0⟩ :=
    ClassicalSymbol.exists_microlocalCutoff (V := V) hK hU hKU hF hFcone hΓ hΓcone hFΓ
  obtain ⟨c, hcs, hc⟩ := exists_isSmoothing_sub_and_hasNearDiagonalKernel c₀.toSymbol hε
  -- `c` is the symbol of the classical symbol `c₀ + (c - c₀)`, which has the principal symbol of
  -- `c₀`.
  obtain ⟨c', rfl, hc'₀⟩ : ∃ c' : ClassicalSymbol n V V 0, c'.toSymbol = c ∧
      ∀ z, c'.principal.coefficient z = c₀.principal.coefficient z :=
    ⟨c₀ + ClassicalSymbol.ofIsSmoothing _ hcs, by simp, fun z ↦ by simp⟩
  refine ⟨c', hc, fun x hx ξ hξ hξ0 ↦ by rw [hc'₀, hc₀1 x hx ξ hξ hξ0], fun T hT ↦ ?_⟩
  -- A component `ℓ ∘ Op(c) T` is a sum of scalar operators applied to the frame components of `T`.
  refine eq_empty_iff_forall_notMem.2 fun ⟨x, ξ⟩ hp ↦ ?_
  obtain ⟨ℓ, hℓ⟩ := mem_vectorWaveFrontSet_iff.1 hp
  obtain ⟨-, hξ0, hns⟩ := mem_waveFrontSet_iff.1 hℓ
  set b := Module.finBasis ℂ V
  rw [mapCLM_quantizeDistribution_eq_sum hc b ℓ] at hns
  refine hns (IsMicrolocallySmoothAt.sum _ trivial fun j _ ↦ ?_)
  set S := mapCLM ((b.coord j).toContinuousLinearMap.restrictScalars ℝ) T
  refine isMicrolocallySmoothAt_of_notMem_waveFrontSet trivial hξ0 ?_
  by_cases hxξ : x ∈ U ∧ ξ ∈ Γ
  · -- Over `U × Γ` the component `S` of `T` is smooth, and `Op` does not enlarge wave front sets.
    exact fun h ↦ hT x hxξ.1 ξ hxξ.2 (waveFrontSet_mapCLM_subset_vectorWaveFrontSet _ T
      (waveFrontSet_quantizeDistribution_subset _ S h))
  -- Elsewhere the entries of `c₀` vanish conically, and `c` differs from `c₀` by a smoothing
  -- symbol.
  have hab :
      (c'.toSymbol.map (entryMap ℓ (b j)) - c₀.toSymbol.map (entryMap ℓ (b j))).IsSmoothing := by
    convert hcs.map (entryMap ℓ (b j)) using 1
    ext1
    funext p
    simp [map_sub]
  by_cases hxL : x ∈ L
  · have hξG : ξ ∉ G := fun hξG ↦ hxξ ⟨hLU hxL, hGΓ ξ hξG hξ0⟩
    refine notMem_waveFrontSet_quantizeDistribution_of_isSmoothing_sub _ hab S Filter.univ_mem
      hG.isOpen_compl hξG (fun t ht η hη hη' ↦ hη ?_) (R' := 0) fun x' _ ξ' hξ' _ ↦ ?_
    · simpa [smul_smul, inv_mul_cancel₀ ht.ne'] using hGcone t⁻¹ (inv_pos.2 ht) _ hη'
    · rw [coefficient_map]
      by_contra h
      exact hξ' (hc₀0 x' ξ' fun h0 ↦ h (by simp [h0])).2.1
  · refine notMem_waveFrontSet_quantizeDistribution_of_isSmoothing_sub _ hab S
      (hL.isClosed.isOpen_compl.mem_nhds hxL) isOpen_univ (mem_univ ξ) (fun _ _ _ _ ↦ mem_univ _)
      (R' := 0) fun x' hx' ξ' _ _ ↦ ?_
    rw [coefficient_map]
    by_contra h
    exact hx' (hc₀0 x' ξ' fun h0 ↦ h (by simp [h0])).1

/-- **Elliptic test operators detect regular covectors of systems.** If a `V`-valued distribution
`T` on `ℝⁿ` is smooth at `(x₀, ξ₀)`, then for every `ε > 0` some symbol `c` of order `0` with values
in `V →L[ℂ] V`, whose quantization has kernel supported within distance `ε` of the diagonal and
which is not characteristic at `(x₀, ξ₀)`, makes `Op(c) T` smooth. -/
theorem exists_notMem_characteristicSet_and_vectorWaveFrontSet_quantizeDistribution_eq_empty
    (T : 𝓓'((⊤ : Opens (CoordinateSpace n)), V)) {x₀ ξ₀ : CoordinateSpace n}
    (hT : (x₀, ξ₀) ∉ T.vectorWaveFrontSet) {ε : ℝ} (hε : 0 < ε) :
    ∃ (c : Symbol n V V 0) (hc : c.HasNearDiagonalKernel ε), (x₀, ξ₀) ∉ c.characteristicSet ∧
      (quantizeDistribution hc T).vectorWaveFrontSet = ∅ := by
  -- An open neighbourhood `U` of `x₀` and an open cone `Γ` on which `T` is smooth, and a closed
  -- cone `F ⊆ Γ` containing `ξ₀`; at the zero frequency take `Γ = ∅` and `F = {0}`.
  obtain ⟨U, Γ, F, hU, hx₀, hΓ, hΓcone, hF, hFcone, hFΓ, hξ₀, hUΓ⟩ :
      ∃ U Γ F : Set (CoordinateSpace n), IsOpen U ∧ x₀ ∈ U ∧ IsOpen Γ ∧
        (∀ t : ℝ, 0 < t → ∀ ξ ∈ Γ, t • ξ ∈ Γ) ∧ IsClosed F ∧
        (∀ t : ℝ, 0 < t → ∀ ξ ∈ F, t • ξ ∈ F) ∧ (∀ ξ ∈ F, ξ ≠ 0 → ξ ∈ Γ) ∧ ξ₀ ∈ F ∧
        ∀ x ∈ U, ∀ ξ ∈ Γ, (x, ξ) ∉ T.vectorWaveFrontSet := by
    rcases eq_or_ne ξ₀ 0 with rfl | hξ₀
    · exact ⟨univ, ∅, {0}, isOpen_univ, mem_univ _, isOpen_empty, by simp, isClosed_singleton,
        by simp, by simp, rfl, by simp⟩
    obtain ⟨U, Γ, hU, hx₀, -, hΓ, hξ₀Γ, hcone, hUΓ⟩ :=
      exists_isOpen_cone_forall_notMem_vectorWaveFrontSet trivial hξ₀ hT
    obtain ⟨F, Γ', hF, hFcone, hFΓ, -, hξ₀Γ', -, hΓ'F⟩ :=
      hΓ.exists_isOpen_cone_subset_isClosed_cone hcone hξ₀Γ
    exact ⟨U, Γ, F, hU, hx₀, hΓ, hcone, hF, hFcone, hFΓ, hΓ'F hξ₀Γ', hUΓ⟩
  obtain ⟨c, hc, hc1, hcT⟩ :=
    exists_principal_eq_id_and_vectorWaveFrontSet_quantizeDistribution_eq_empty (V := V)
      isCompact_singleton hU (singleton_subset_iff.2 hx₀) hF hFcone hΓ hΓcone hFΓ hε
  refine ⟨c.toSymbol, hc, fun h ↦ ?_, hcT T hUΓ⟩
  obtain ⟨hξ₀0, hinv⟩ := ClassicalSymbol.mem_characteristicSet_toSymbol_iff.1 h
  exact hinv (by rw [hc1 x₀ rfl ξ₀ hξ₀ hξ₀0]; exact ⟨ContinuousLinearEquiv.refl ℂ V, rfl⟩)

/-- **The wave front set of a system by elliptic test operators.** For a `V`-valued distribution
`T` on `ℝⁿ`, the covector `(x₀, ξ₀)` lies outside `WF(T)` if and only if some symbol `c` of order
`0` with values in `V →L[ℂ] V`, whose quantization has kernel supported near the diagonal and which
is not characteristic at `(x₀, ξ₀)`, makes `Op(c) T` smooth. -/
theorem notMem_vectorWaveFrontSet_iff_exists_quantizeDistribution
    (T : 𝓓'((⊤ : Opens (CoordinateSpace n)), V)) {x₀ ξ₀ : CoordinateSpace n} :
    (x₀, ξ₀) ∉ T.vectorWaveFrontSet ↔
      ∃ (c : Symbol n V V 0) (R : ℝ) (hc : c.HasNearDiagonalKernel R),
        (x₀, ξ₀) ∉ c.characteristicSet ∧ (quantizeDistribution hc T).vectorWaveFrontSet = ∅ := by
  refine ⟨fun hT ↦ ?_, fun ⟨c, R, hc, hchar, hWF⟩ hp ↦ ?_⟩
  · obtain ⟨c, hc, h⟩ :=
      exists_notMem_characteristicSet_and_vectorWaveFrontSet_quantizeDistribution_eq_empty T hT
        one_pos
    exact ⟨c, 1, hc, h⟩
  · simpa [hWF, hchar] using
      vectorWaveFrontSet_subset_quantizeDistribution_union_characteristicSet hc T hp

/-- **The wave front set of a system as an intersection of characteristic sets.** For a `V`-valued
distribution `T` on `ℝⁿ`, `WF(T)` is the intersection of the characteristic sets of the symbols `c`
of order `0` with values in `V →L[ℂ] V` whose quantization has kernel supported near the diagonal
and for which `Op(c) T` has empty wave front set. -/
theorem vectorWaveFrontSet_eq_iInter_characteristicSet
    (T : 𝓓'((⊤ : Opens (CoordinateSpace n)), V)) :
    T.vectorWaveFrontSet = ⋂ (c : Symbol n V V 0) (R : ℝ) (hc : c.HasNearDiagonalKernel R)
      (_ : (quantizeDistribution hc T).vectorWaveFrontSet = ∅), c.characteristicSet := by
  ext ⟨x, ξ⟩
  simp only [mem_iInter]
  refine ⟨fun hp c R hc hWF ↦ ?_, fun h ↦ by_contra fun hp ↦ ?_⟩
  · by_contra hchar
    exact (notMem_vectorWaveFrontSet_iff_exists_quantizeDistribution T).2 ⟨c, R, hc, hchar, hWF⟩
      hp
  · obtain ⟨c, R, hc, hchar, hWF⟩ :=
      (notMem_vectorWaveFrontSet_iff_exists_quantizeDistribution T).1 hp
    exact hchar (h c R hc hWF)

/-- **Elliptic test operators detect regular covectors.** If a distribution `T` on `ℝⁿ` is
microlocally smooth at `(x₀, ξ₀)`, then for every `ε > 0` there is a symbol `c` of order `0` whose
quantization has kernel supported within distance `ε` of the diagonal, not characteristic at
`(x₀, ξ₀)`, such that `Op(c) T` has empty wave front set. This is the case `V = ℂ` of the
statement for systems. -/
theorem exists_notMem_characteristicSet_and_waveFrontSet_quantizeDistribution_eq_empty
    (T : 𝓓'((⊤ : Opens (CoordinateSpace n)), ℂ)) {x₀ ξ₀ : CoordinateSpace n}
    (hT : (x₀, ξ₀) ∉ T.waveFrontSet) {ε : ℝ} (hε : 0 < ε) :
    ∃ (c : Symbol n ℂ ℂ 0) (hc : c.HasNearDiagonalKernel ε), (x₀, ξ₀) ∉ c.characteristicSet ∧
      (quantizeDistribution hc T).waveFrontSet = ∅ := by
  simpa only [vectorWaveFrontSet_eq_waveFrontSet] using
    exists_notMem_characteristicSet_and_vectorWaveFrontSet_quantizeDistribution_eq_empty T
      (by rwa [vectorWaveFrontSet_eq_waveFrontSet]) hε

/-- **The wave front set by elliptic test operators.** For a distribution `T` on `ℝⁿ`, the
covector `(x₀, ξ₀)` lies outside `WF(T)` if and only if some symbol `c` of order `0` whose
quantization has kernel supported near the diagonal, not characteristic at `(x₀, ξ₀)`, gives
`Op(c) T` empty wave front set. -/
theorem notMem_waveFrontSet_iff_exists_quantizeDistribution
    (T : 𝓓'((⊤ : Opens (CoordinateSpace n)), ℂ)) {x₀ ξ₀ : CoordinateSpace n} :
    (x₀, ξ₀) ∉ T.waveFrontSet ↔
      ∃ (c : Symbol n ℂ ℂ 0) (R : ℝ) (hc : c.HasNearDiagonalKernel R),
        (x₀, ξ₀) ∉ c.characteristicSet ∧ (quantizeDistribution hc T).waveFrontSet = ∅ := by
  simpa only [vectorWaveFrontSet_eq_waveFrontSet] using
    notMem_vectorWaveFrontSet_iff_exists_quantizeDistribution T (x₀ := x₀) (ξ₀ := ξ₀)

/-- **The wave front set as an intersection of characteristic sets.** For a distribution `T` on
`ℝⁿ`, `WF(T)` is the intersection of the characteristic sets of the symbols `c` of order `0` whose
quantization has kernel supported near the diagonal and for which `Op(c) T` has empty wave front
set. -/
theorem waveFrontSet_eq_iInter_characteristicSet (T : 𝓓'((⊤ : Opens (CoordinateSpace n)), ℂ)) :
    T.waveFrontSet = ⋂ (c : Symbol n ℂ ℂ 0) (R : ℝ) (hc : c.HasNearDiagonalKernel R)
      (_ : (quantizeDistribution hc T).waveFrontSet = ∅), c.characteristicSet := by
  simpa only [vectorWaveFrontSet_eq_waveFrontSet] using
    vectorWaveFrontSet_eq_iInter_characteristicSet T

end Symbol

end TauCeti
