/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.ChartQuantization
public import TauCeti.Analysis.Pseudodifferential.Manifold.PrincipalSymbol
import TauCeti.Algebra.GroupWithZero.Indicator
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Distribution.TestFunction.PartitionOfUnity
import TauCeti.Analysis.Pseudodifferential.CoordinateChange.Chart
import TauCeti.Analysis.Pseudodifferential.OutputSupport.Basic
import TauCeti.Geometry.Manifold.PartitionOfUnity.Compact
import TauCeti.Topology.Compactness.Compact

/-!
# Smoothing operators and pseudolocality on a manifold

Let `M` be a manifold modelled on `ℝⁿ`. The **operators of order `-∞`** on `M` are the
operators that are classical pseudodifferential operators of every real order
(`TauCeti.smoothingPseudodifferentialOperators`). Equivalently, they are the properly supported
operators all of whose chart compressions are quantizations of smoothing symbols
(`TauCeti.mem_smoothingPseudodifferentialOperators_iff_isSmoothing`). Their principal symbols
vanish in every order. Having order `-∞` is a local property of a properly supported operator `P`:
it holds as soon as `f P g` has order `-∞` for all compactly supported smooth functions `f` and `g`
(`TauCeti.mem_smoothingPseudodifferentialOperators_of_forall_hasCompactSupport`).

The patching of pseudodifferential operators from local data rests on two facts, as in
Hörmander (III, §18.1) and Melrose (*Introduction to Microlocal Analysis*, §5.3):

* **Pseudolocality.** If `P` is a classical pseudodifferential operator and `f`, `g` are smooth
  functions with disjoint supports, then `f P g` has order `-∞`
  (`TauCeti.mulLeft_comp_comp_mulLeft_mem_smoothingPseudodifferentialOperators`). In a chart, its
  compression only involves the kernel of the chart symbol away from the diagonal, which is
  smooth (`TauCeti.Symbol.exists_isSmoothing_smul_quantizeSchwartzValue_comp_eq`).
* **Localization.** If `φ` and `ψ` are cutoffs in a chart `e` and `a` is the symbol of the chart
  compression of `P` by `φ` and `ψ`, then `φ P ψ`, with the cutoffs read on `M`, is exactly the
  chart quantization of `a`
  (`OpenPartialHomeomorph.chartQuantization_eq_mulLeft_comp_comp_mulLeft`, next to the chart
  quantization itself).

Together they show that a classical pseudodifferential operator is, modulo an operator of order
`-∞`, the sum of the chart quantizations of its chart symbols: for cutoffs `ρᵢ` in charts `eᵢ`
and cutoffs `χᵢ` equal to `1` near the supports of the `ρᵢ`, the operator `(∑ᵢ ρᵢ) P` differs from
`∑ᵢ Op_{eᵢ}(aᵢ)` by an operator of order `-∞`, where `aᵢ` is the symbol of the compression of `P`
by `ρᵢ` and `χᵢ`
(`TauCeti.mulLeft_sum_comp_sub_sum_chartQuantization_mem_smoothingPseudodifferentialOperators`).
When the `ρᵢ` add up to `1`, this is `P` itself
(`TauCeti.sub_sum_chartQuantization_mem_smoothingPseudodifferentialOperators`). This is the
converse of `OpenPartialHomeomorph.chartQuantization_mem_classicalPseudodifferentialOperators`.
On a σ-compact manifold, the locally finite version with charts and cutoffs chosen once for all
operators is `TauCeti.exists_sub_patchedQuantization_mem_smoothingPseudodifferentialOperators`.

## Main definitions

* `TauCeti.smoothingPseudodifferentialOperators`: the operators of order `-∞` on `M`.

## Main results

* `TauCeti.mem_smoothingPseudodifferentialOperators_iff_isSmoothing`: an operator has order `-∞`
  exactly when it is properly supported and its chart compressions are quantizations of smoothing
  symbols.
* `TauCeti.isSmoothing_of_eq_complexChartCompression`: every chart symbol of an operator of order
  `-∞` is smoothing.
* `OpenPartialHomeomorph.chartQuantization_mem_smoothingPseudodifferentialOperators`: chart
  quantizations of classical symbols whose full symbol is smoothing have order `-∞`.
* `TauCeti.mem_smoothingPseudodifferentialOperators_of_eq_complexChartCompression`: conversely, an
  operator localized in a chart with a smoothing chart symbol has order `-∞`.
* `TauCeti.mem_smoothingPseudodifferentialOperators_iff_forall_mem`: an operator has order `-∞`
  exactly when it has every order `m - N`, `N ∈ ℕ`, for one real `m`.
* `TauCeti.classicalPrincipalSymbol_eq_zero_of_mem_smoothingPseudodifferentialOperators`: the
  principal symbol of an operator of order `-∞` vanishes in every order.
* `TauCeti.mem_smoothingPseudodifferentialOperators_of_forall_hasCompactSupport`: a properly
  supported operator has order `-∞` as soon as all its localizations by compactly supported smooth
  functions do.
* `TauCeti.mulLeft_comp_comp_mulLeft_mem_smoothingPseudodifferentialOperators`: pseudolocality.
* `TauCeti.mem_smoothingPseudodifferentialOperators_of_forall_mulLeft_comp_comp_mulLeft_mem`: order
  `-∞` is local: an operator has order `-∞` when its compressions by cutoffs in the charts of a
  family covering `M` do.
* `TauCeti.sub_sum_chartQuantization_mem_smoothingPseudodifferentialOperators`: a classical
  pseudodifferential operator is a sum of chart quantizations modulo an operator of order `-∞`,
  given cutoffs in charts adding up to `1`.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, §18.1, Theorem 18.1.17
  and Definition 18.1.20.
* R. Melrose, *Introduction to Microlocal Analysis*, §5.3, Proposition 5.1.
* M. Taylor, *Pseudodifferential Operators: Four Lectures at MSRI* (2008), Lecture I, §8.
-/

public section

open Set Filter
open scoped ContDiff Manifold Distributions SchwartzMap Topology

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M]
  {P : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
    C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯}

/-! ### Operators of order `-∞` -/

/-- The **operators of order `-∞`** on a manifold `M` modelled on `ℝⁿ`: the classical
pseudodifferential operators of every real order. Their chart compressions are the quantizations
of smoothing symbols (`TauCeti.mem_smoothingPseudodifferentialOperators_iff_isSmoothing`). -/
noncomputable def smoothingPseudodifferentialOperators :
    Submodule ℂ (C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
      C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) :=
  ⨅ m : ℝ, classicalPseudodifferentialOperators m

theorem mem_smoothingPseudodifferentialOperators_iff :
    P ∈ smoothingPseudodifferentialOperators ↔
      ∀ m : ℝ, P ∈ classicalPseudodifferentialOperators m :=
  Submodule.mem_iInf _

/-- An operator of order `-∞` is a classical pseudodifferential operator of every order `m`. -/
theorem smoothingPseudodifferentialOperators_le_classicalPseudodifferentialOperators (m : ℝ) :
    smoothingPseudodifferentialOperators (n := n) (M := M) ≤
      classicalPseudodifferentialOperators m :=
  iInf_le _ m

/-- An operator differing from a classical pseudodifferential operator of order `m` by an operator
of order `-∞` is a classical pseudodifferential operator of order `m`. -/
theorem mem_classicalPseudodifferentialOperators_of_sub_mem_smoothingPseudodifferentialOperators
    {T Q : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
      C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯} {m : ℝ}
    (hQ : Q ∈ classicalPseudodifferentialOperators m)
    (h : T - Q ∈ smoothingPseudodifferentialOperators) :
    T ∈ classicalPseudodifferentialOperators m := by
  simpa using add_mem hQ
    (smoothingPseudodifferentialOperators_le_classicalPseudodifferentialOperators m h)

/-- **Operators of order `-∞` in charts.** For any real `m`, an operator has order `-∞` exactly
when it is properly supported and, for every chart `e` of the maximal atlas and all cutoffs `φ`,
`ψ`, its chart compression is the quantization of a smoothing symbol of order `m`. -/
theorem mem_smoothingPseudodifferentialOperators_iff_isSmoothing (m : ℝ) :
    P ∈ smoothingPseudodifferentialOperators ↔ IsProperlySupported P ∧
      ∀ (e : OpenPartialHomeomorph M (CoordinateSpace n))
        (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
        (φ ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ)), ∃ r : Symbol n ℂ ℂ m, r.IsSmoothing ∧
          ∀ (u : 𝓢(CoordinateSpace n, ℂ)) (x : CoordinateSpace n),
            quantizeSchwartzValue r.coefficient u x =
              e.complexChartCompression he φ ψ P (ContMDiffMap.ofContDiff u (u.smooth ⊤)) x := by
  refine ⟨fun hP ↦ ⟨(mem_classicalPseudodifferentialOperators_iff.1
      (mem_smoothingPseudodifferentialOperators_iff.1 hP m)).1, fun e he φ ψ ↦ ?_⟩,
    fun ⟨hP, h⟩ ↦ mem_smoothingPseudodifferentialOperators_iff.2 fun m' ↦ ?_⟩
  · -- The chart symbols of order `m` and of order `m'` have the same quantization, hence the
    -- same coefficient.
    obtain ⟨a, ha⟩ := (mem_classicalPseudodifferentialOperators_iff.1
      (mem_smoothingPseudodifferentialOperators_iff.1 hP m)).2 e he φ ψ
    refine ⟨a.toSymbol,
      Symbol.isSmoothing_iff_forall_exists_quantizeSchwartzValue_eq.2 fun m' ↦ ?_, ha⟩
    obtain ⟨b, hb⟩ := (mem_classicalPseudodifferentialOperators_iff.1
      (mem_smoothingPseudodifferentialOperators_iff.1 hP m')).2 e he φ ψ
    exact ⟨b.toSymbol, fun u _ ↦ funext fun x ↦ (hb u x).trans (ha u x).symm⟩
  · refine mem_classicalPseudodifferentialOperators_iff.2 ⟨hP, fun e he φ ψ ↦ ?_⟩
    obtain ⟨r, hr, hop⟩ := h e he φ ψ
    obtain ⟨b, hb⟩ := Symbol.isSmoothing_iff.1 hr m'
    refine ⟨ClassicalSymbol.ofIsSmoothing b (hr.of_coefficient_eq hb), fun u x ↦ ?_⟩
    rw [ClassicalSymbol.toSymbol_ofIsSmoothing, hb, hop]

/-- **The chart symbols of an operator of order `-∞` are smoothing.** If `P` has order `-∞`, then
every symbol whose quantization is a chart compression of `P` is smoothing: it has the coefficient
of the smoothing symbol given by `TauCeti.mem_smoothingPseudodifferentialOperators_iff_isSmoothing`.
-/
theorem isSmoothing_of_eq_complexChartCompression (hP : P ∈ smoothingPseudodifferentialOperators)
    {e : OpenPartialHomeomorph M (CoordinateSpace n)}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    {φ ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ)} {m : ℝ} {a : Symbol n ℂ ℂ m}
    (ha : ∀ (u : 𝓢(CoordinateSpace n, ℂ)) (x : CoordinateSpace n),
      quantizeSchwartzValue a.coefficient u x =
        e.complexChartCompression he φ ψ P (ContMDiffMap.ofContDiff u (u.smooth ⊤)) x) :
    a.IsSmoothing := by
  obtain ⟨r, hr, hrq⟩ :=
    ((mem_smoothingPseudodifferentialOperators_iff_isSmoothing m).1 hP).2 e he φ ψ
  have hcoeff : r.coefficient = a.coefficient :=
    Symbol.coefficient_eq_of_forall_quantizeSchwartzValue_eq fun u _ ↦
      funext fun x ↦ (hrq u x).trans (ha u x).symm
  exact hr.of_coefficient_eq hcoeff.symm

/-- **Chart quantizations of smoothing symbols have order `-∞`.** If the full symbol of the
classical symbol `a` is smoothing, then its chart quantization by cutoffs `φ`, `ψ` has order
`-∞`. -/
theorem _root_.OpenPartialHomeomorph.chartQuantization_mem_smoothingPseudodifferentialOperators
    {e : OpenPartialHomeomorph M (CoordinateSpace n)}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (φ ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ)) {m : ℝ} {a : ClassicalSymbol n ℂ ℂ m}
    (ha : a.toSymbol.IsSmoothing) :
    e.chartQuantization he φ ψ a ∈ smoothingPseudodifferentialOperators := by
  refine mem_smoothingPseudodifferentialOperators_iff.2 fun μ ↦ ?_
  -- In order `μ`, `a` has the full symbol of a classical symbol `b` of order `μ`.
  obtain ⟨b, hb⟩ := Symbol.isSmoothing_iff.1 ha μ
  rw [e.chartQuantization_congr he φ ψ
    (b := ClassicalSymbol.ofIsSmoothing b (ha.of_coefficient_eq hb))
    (by rw [ClassicalSymbol.toSymbol_ofIsSmoothing, hb])]
  exact e.chartQuantization_mem_classicalPseudodifferentialOperators he _ _ _

/-- **An operator localized in a chart with a smoothing chart symbol has order `-∞`.** Let `P` be
an operator equal to its localization `u ↦ φ · P (ψ u)` by cutoffs `φ` and `ψ` in a chart `e`, read
on `M`. If the chart compression of `P` by `φ` and `ψ` is the quantization of a smoothing symbol,
then `P` has order `-∞`. This is a converse of
`TauCeti.isSmoothing_of_eq_complexChartCompression`. -/
theorem mem_smoothingPseudodifferentialOperators_of_eq_complexChartCompression
    {e : OpenPartialHomeomorph M (CoordinateSpace n)}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    {φ ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ)}
    (hP : LinearMap.mulLeft ℂ (e.complexCutoffPullback he φ 1) ∘ₗ P ∘ₗ
      LinearMap.mulLeft ℂ (e.complexCutoffPullback he ψ 1) = P)
    {m : ℝ} {a : Symbol n ℂ ℂ m} (ha : a.IsSmoothing)
    (hop : ∀ (u : 𝓢(CoordinateSpace n, ℂ)) (x : CoordinateSpace n),
      quantizeSchwartzValue a.coefficient u x =
        e.complexChartCompression he φ ψ P (ContMDiffMap.ofContDiff u (u.smooth ⊤)) x) :
    P ∈ smoothingPseudodifferentialOperators := by
  -- `P` is the chart quantization, localized by cutoffs equal to `1` near the supports of `φ` and
  -- `ψ`, of the smoothing symbol `a` seen as a classical symbol.
  obtain ⟨φ₁, hφ₁, -⟩ := TestFunction.exists_eventually_eq_one (n := ⊤)
    φ.hasCompactSupport.isCompact φ.tsupport_subset
  obtain ⟨ψ₁, hψ₁, -⟩ := TestFunction.exists_eventually_eq_one (n := ⊤)
    ψ.hasCompactSupport.isCompact ψ.tsupport_subset
  rw [← hP, ← e.chartQuantization_eq_mulLeft_comp_comp_mulLeft he (P := P)
    (a := ClassicalSymbol.ofIsSmoothing a ha)
    (fun u x ↦ by rw [ClassicalSymbol.toSymbol_ofIsSmoothing, hop])
    (fun y hy ↦ hφ₁.self_of_nhdsSet y hy) (fun y hy ↦ hψ₁.self_of_nhdsSet y hy)]
  exact e.chartQuantization_mem_smoothingPseudodifferentialOperators he _ _
    (by rwa [ClassicalSymbol.toSymbol_ofIsSmoothing])

/-- **Operators of order `-∞` through the orders `m - N`.** For any real `m`, an operator has order
`-∞` exactly when it is a classical pseudodifferential operator of order `m - N` for every natural
number `N`. -/
theorem mem_smoothingPseudodifferentialOperators_iff_forall_mem (m : ℝ) :
    P ∈ smoothingPseudodifferentialOperators ↔
      ∀ N : ℕ, P ∈ classicalPseudodifferentialOperators (m - N) := by
  refine ⟨fun hP N ↦ smoothingPseudodifferentialOperators_le_classicalPseudodifferentialOperators _
    hP, fun h ↦ (mem_smoothingPseudodifferentialOperators_iff_isSmoothing m).2
      ⟨(mem_classicalPseudodifferentialOperators_iff.1 (h 0)).1, fun e he φ ψ ↦ ?_⟩⟩
  -- The chart symbols of the orders `m - N` have the same quantization, hence the same full symbol.
  choose a ha using fun N : ℕ ↦ (mem_classicalPseudodifferentialOperators_iff.1 (h N)).2 e he φ ψ
  have hcoeff (N : ℕ) : (a N).toSymbol.coefficient = (a 0).toSymbol.coefficient :=
    Symbol.coefficient_eq_of_forall_quantizeSchwartzValue_eq fun u _ ↦
      funext fun x ↦ (ha N u x).trans (ha 0 u x).symm
  refine ⟨Symbol.inclusion (by simp) (a 0).toSymbol, Symbol.isSmoothing_iff.2 fun μ ↦ ?_,
    fun u x ↦ by rw [Symbol.coefficient_inclusion, ha]⟩
  obtain ⟨N, hN⟩ := exists_nat_ge (m - μ)
  exact ⟨Symbol.inclusion (by linarith) (a N).toSymbol, by
    rw [Symbol.coefficient_inclusion, Symbol.coefficient_inclusion, hcoeff]⟩

/-- An operator of order `-∞` has principal symbol `0` in every order. -/
theorem classicalPrincipalSymbol_eq_zero_of_mem_smoothingPseudodifferentialOperators
    [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] (hP : P ∈ smoothingPseudodifferentialOperators)
    (m : ℝ) (x : M)
    (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) :
    classicalPrincipalSymbol m P x ξ = 0 :=
  classicalPrincipalSymbol_eq_zero_of_mem_sub_one
    (smoothingPseudodifferentialOperators_le_classicalPseudodifferentialOperators (m - 1) hP) x ξ

/-- Multiplying an operator of order `-∞` on the left by a smooth function keeps it of order
`-∞`. -/
theorem mulLeft_comp_mem_smoothingPseudodifferentialOperators
    (hP : P ∈ smoothingPseudodifferentialOperators)
    (g : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) :
    LinearMap.mulLeft ℂ g ∘ₗ P ∈ smoothingPseudodifferentialOperators :=
  mem_smoothingPseudodifferentialOperators_iff.2 fun m ↦
    mulLeft_comp_mem_classicalPseudodifferentialOperators
      (mem_smoothingPseudodifferentialOperators_iff.1 hP m) g

/-- Multiplying an operator of order `-∞` on the right by a smooth function keeps it of order
`-∞`. -/
theorem comp_mulLeft_mem_smoothingPseudodifferentialOperators
    (hP : P ∈ smoothingPseudodifferentialOperators)
    (g : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) :
    P ∘ₗ LinearMap.mulLeft ℂ g ∈ smoothingPseudodifferentialOperators :=
  mem_smoothingPseudodifferentialOperators_iff.2 fun m ↦
    comp_mulLeft_mem_classicalPseudodifferentialOperators
      (mem_smoothingPseudodifferentialOperators_iff.1 hP m) g

/-- **Order `-∞` is detected between compactly supported cutoffs.** A properly supported operator
`P` has order `-∞` as soon as `f P g` has order `-∞` for all compactly supported smooth functions
`f` and `g`. -/
theorem mem_smoothingPseudodifferentialOperators_of_forall_hasCompactSupport
    [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] (hP : IsProperlySupported P)
    (h : ∀ f g : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯, HasCompactSupport f →
      HasCompactSupport g → LinearMap.mulLeft ℂ f ∘ₗ P ∘ₗ LinearMap.mulLeft ℂ g ∈
        smoothingPseudodifferentialOperators) :
    P ∈ smoothingPseudodifferentialOperators := by
  refine mem_smoothingPseudodifferentialOperators_iff.2 fun m ↦
    mem_classicalPseudodifferentialOperators_of_forall_mulLeft_comp_mem hP fun K hK ↦ ?_
  -- A compactly supported `χ` equal to `1` near `K`, and a compactly supported `θ` with
  -- `χ P θ = χ P`.
  obtain ⟨χ, hχc, hχ⟩ := hK.exists_contMDiffMap_one_nhds_hasCompactSupport 𝓘(ℝ, CoordinateSpace n)
  have hχc' : HasCompactSupport (ContMDiffMap.ofReal χ) :=
    ContMDiffMap.hasCompactSupport_ofReal.2 hχc
  obtain ⟨θ, hθc, hθ⟩ := hP.exists_hasCompactSupport_mulLeft_comp_comp_mulLeft_eq hχc'
  refine ⟨ContMDiffMap.ofReal χ, fun x hx ↦ by simp [hχ.self_of_nhdsSet x hx], ?_⟩
  rw [← hθ]
  exact smoothingPseudodifferentialOperators_le_classicalPseudodifferentialOperators m
    (h _ _ hχc' hθc)

/-! ### Pseudolocality -/

/-- In a chart `e`, the compression of `f P g` by `φ` and `ψ` vanishes off the set of points of
`tsupport φ` read on `M` inside `tsupport f`, and only sees its input on the set of points of
`tsupport ψ` read on `M` inside `tsupport g`. So the input may be multiplied by a cutoff `ψ₁` equal
to `1` on the second set, and the output by a cutoff `φ₁` equal to `1` on the first. -/
private theorem complexChartCompression_mulLeft_comp_comp_mulLeft_eq_smul
    {e : OpenPartialHomeomorph M (CoordinateSpace n)}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (φ ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ)) {f g : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯}
    {φ₁ ψ₁ : CoordinateSpace n → ℝ} (hφ₁ : EqOn φ₁ 1 (tsupport φ ∩ e.symm ⁻¹' tsupport f))
    (hψ₁ : EqOn ψ₁ 1 (tsupport ψ ∩ e.symm ⁻¹' tsupport g)) {u w : 𝓢(CoordinateSpace n, ℂ)}
    (hw : ∀ y, w y = ψ₁ y • u y) (x : CoordinateSpace n) :
    φ₁ x • e.complexChartCompression he φ ψ
        (LinearMap.mulLeft ℂ f ∘ₗ P ∘ₗ LinearMap.mulLeft ℂ g)
        (ContMDiffMap.ofContDiff w (w.smooth ⊤)) x =
      e.complexChartCompression he φ ψ (LinearMap.mulLeft ℂ f ∘ₗ P ∘ₗ LinearMap.mulLeft ℂ g)
        (ContMDiffMap.ofContDiff u (u.smooth ⊤)) x := by
  have hinput : g * e.complexCutoffPullback he ψ (ContMDiffMap.ofContDiff w (w.smooth ⊤)) =
      g * e.complexCutoffPullback he ψ (ContMDiffMap.ofContDiff u (u.smooth ⊤)) := by
    ext p
    by_cases hp : p ∈ e.source
    · rw [ContMDiffMap.coe_mul, Pi.mul_apply, ContMDiffMap.coe_mul, Pi.mul_apply,
        e.mul_complexCutoffPullback_apply_of_eq_smul he ψ hψ₁
          (fun y ↦ by rw [ContMDiffMap.coe_ofContDiff, hw]) hp,
        e.complexCutoffPullback_apply_of_mem he _ _ hp, ContMDiffMap.coe_ofContDiff]
    · simp [OpenPartialHomeomorph.complexCutoffPullback_apply_of_notMem he _ _ hp]
  simp only [OpenPartialHomeomorph.complexChartCompression_apply, LinearMap.comp_apply,
    LinearMap.mulLeft_apply, hinput, ContMDiffMap.coe_mul, Pi.mul_apply]
  exact smul_eq_right_of_ne_zero_imp_eq_one fun h ↦
    hφ₁ ⟨subset_tsupport _ (left_ne_zero_of_smul h),
      subset_tsupport _ (left_ne_zero_of_mul (right_ne_zero_of_smul h))⟩

/-- **Pseudolocality.** If `P` is a classical pseudodifferential operator and `f`, `g` are smooth
functions with disjoint supports, then `u ↦ f · P (g u)` has order `-∞`. -/
theorem mulLeft_comp_comp_mulLeft_mem_smoothingPseudodifferentialOperators {m : ℝ}
    (hP : P ∈ classicalPseudodifferentialOperators m)
    {f g : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯}
    (hfg : Disjoint (tsupport f) (tsupport g)) :
    LinearMap.mulLeft ℂ f ∘ₗ P ∘ₗ LinearMap.mulLeft ℂ g ∈
      smoothingPseudodifferentialOperators := by
  have hQ := mem_classicalPseudodifferentialOperators_iff.1
    (mulLeft_comp_mem_classicalPseudodifferentialOperators
      (comp_mulLeft_mem_classicalPseudodifferentialOperators hP g) f)
  refine (mem_smoothingPseudodifferentialOperators_iff_isSmoothing m).2
    ⟨hQ.1, fun e he φ ψ ↦ ?_⟩
  obtain ⟨a, ha⟩ := hQ.2 e he φ ψ
  -- In the chart, the output of the compression is supported in the compact set `F` and only
  -- depends on the input on the compact set `G`; these are disjoint since `f` and `g` are. Choose
  -- cutoffs `φ₁ = 1` on `F` and `ψ₁ = 1` on `G` with disjoint supports.
  have hF := φ.hasCompactSupport.isCompact.inter_preimage
    (e.continuousOn_symm.mono φ.tsupport_subset) (isClosed_tsupport f)
  have hG := ψ.hasCompactSupport.isCompact.inter_preimage
    (e.continuousOn_symm.mono ψ.tsupport_subset) (isClosed_tsupport g)
  obtain ⟨U, V, hU, hV, hFU, hGV, hUV⟩ := SeparatedNhds.of_isCompact_isCompact hF hG
    (disjoint_left.2 fun x hxF hxG ↦ hfg.ne_of_mem hxF.2 hxG.2 rfl)
  obtain ⟨φ₁, hφ₁, -, hφ₁1, hφ₁c, hφ₁U⟩ := hF.exists_contDiff_cutoff hU hFU
  obtain ⟨ψ₁, hψ₁, -, hψ₁1, hψ₁c, hψ₁V⟩ := hG.exists_contDiff_cutoff hV hGV
  -- Away from the diagonal the kernel of `Op(a)` is smooth, so `φ₁ Op(a) ψ₁` is smoothing.
  obtain ⟨r, hr, hop⟩ := a.toSymbol.exists_isSmoothing_smul_quantizeSchwartzValue_comp_eq
    (κ := OpenPartialHomeomorph.refl (CoordinateSpace n)) contDiff_id.contDiffOn
    contDiff_id.contDiffOn hφ₁ hφ₁c (subset_univ _) hψ₁ hψ₁c (subset_univ _)
    (hUV.mono hφ₁U hψ₁V)
  refine ⟨r, hr, fun u x ↦ ?_⟩
  -- The compression of `f P g` is `φ₁ Op(a) ψ₁`.
  set w : 𝓢(CoordinateSpace n, ℂ) :=
    (hψ₁c.smul_right (f' := ⇑u)).toSchwartzMap (hψ₁.smul (u.smooth ⊤))
  have hw (y : CoordinateSpace n) : w y = ψ₁ y • u y := HasCompactSupport.toSchwartzMap_toFun _ _ y
  rw [← hop u w (fun y _ ↦ hw y) (fun z hz ↦ (hz (mem_univ z)).elim) x,
    ← complexChartCompression_mulLeft_comp_comp_mulLeft_eq_smul he φ ψ
      (fun y hy ↦ interior_subset (hφ₁1 hy)) (fun y hy ↦ interior_subset (hψ₁1 hy)) hw x, ← ha]
  simp

/-! ### Order `-∞` is a local property -/

/-- **Order `-∞` is local.** Let `e` be a family of charts of the maximal atlas whose sources cover
`M`. A classical pseudodifferential operator `P` has order `-∞` as soon as, for every chart of the
family and all cutoffs `φ`, `ψ` in it, the compression `u ↦ φ · P (ψ u)` has order `-∞`. -/
theorem mem_smoothingPseudodifferentialOperators_of_forall_mulLeft_comp_comp_mulLeft_mem
    [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] {m : ℝ}
    (hP : P ∈ classicalPseudodifferentialOperators m)
    {ι : Type*} {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
    (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (hcover : ∀ x, ∃ i, x ∈ (e i).source)
    (h : ∀ i (φ ψ : 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)),
      LinearMap.mulLeft ℂ ((e i).complexCutoffPullback (he i) φ 1) ∘ₗ P ∘ₗ
        LinearMap.mulLeft ℂ ((e i).complexCutoffPullback (he i) ψ 1) ∈
          smoothingPseudodifferentialOperators) :
    P ∈ smoothingPseudodifferentialOperators := by
  choose j hj using hcover
  refine mem_smoothingPseudodifferentialOperators_iff.2 fun m' ↦
    mem_classicalPseudodifferentialOperators_of_forall_mulLeft_comp_mem
      (mem_classicalPseudodifferentialOperators_iff.1 hP).1 fun K hK ↦ ?_
  -- Chart cutoffs `ρₖ` adding up to `1` on `K`, each supported in the source of a chart of the
  -- family.
  obtain ⟨N, c, ρ, hρU, hρ1⟩ := hK.exists_sum_cutoffPullback_eq_one_of_mem_nhds
    (E := CoordinateSpace n) (U := fun x ↦ (e (j x)).source)
    fun x _ ↦ (e (j x)).open_source.mem_nhds (hj x)
  set k : Fin N → ι := fun i ↦ j (c i)
  -- Read each `ρᵢ` as a cutoff `σᵢ` in the chart `e_{kᵢ}` of the family.
  have hσ (i : Fin N) : ∃ σ : 𝓓(⟨(e (k i)).target, (e (k i)).open_target⟩, ℝ),
      (e (k i)).cutoffPullback (he (k i)) σ 1 =
        (chartAt (CoordinateSpace n) (c i)).cutoffPullback
          (IsManifold.chart_mem_maximalAtlas (c i)) (ρ i) 1 := by
    have hsupp := (chartAt (CoordinateSpace n) (c i)).tsupport_cutoffPullback_one
      (IsManifold.chart_mem_maximalAtlas (c i)) (ρ i)
    refine (e (k i)).exists_cutoffPullback_one_eq (he (k i)) ?_ ?_
    · rw [HasCompactSupport, hsupp]
      exact (chartAt (CoordinateSpace n) (c i)).isCompact_symm_image_tsupport (ρ i)
    · rw [hsupp]
      exact (hρU i).2
  choose σ hσ using hσ
  -- Cutoffs `χᵢ` equal to `1` near the supports of the `σᵢ`.
  choose χ hχ using fun i ↦ TestFunction.exists_eventually_eq_one (n := ⊤)
    (Ω := ⟨(e (k i)).target, (e (k i)).open_target⟩) (σ i).hasCompactSupport.isCompact
    (σ i).tsupport_subset
  set G := fun i ↦ (e (k i)).complexCutoffPullback (he (k i)) (σ i) 1
  set X := fun i ↦ (e (k i)).complexCutoffPullback (he (k i)) (χ i) 1
  refine ⟨∑ i, G i, fun y hy ↦ ?_, ?_⟩
  · simp only [G, ContMDiffMap.coe_sum, Finset.sum_apply,
      OpenPartialHomeomorph.complexCutoffPullback_one_apply, hσ, ← Complex.ofReal_sum,
      hρ1 y hy, Complex.ofReal_one, Pi.one_apply]
  -- `(∑ᵢ Gᵢ) P = ∑ᵢ Gᵢ P Xᵢ + ∑ᵢ Gᵢ P (1 - Xᵢ)`: the first terms have order `-∞` by assumption
  -- and the second by pseudolocality.
  have key : LinearMap.mulLeft ℂ (∑ i, G i) ∘ₗ P =
      ∑ i, (LinearMap.mulLeft ℂ (G i) ∘ₗ P ∘ₗ LinearMap.mulLeft ℂ (X i) +
        LinearMap.mulLeft ℂ (G i) ∘ₗ P ∘ₗ LinearMap.mulLeft ℂ (1 - X i)) := by
    ext1 u
    rw [LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply, ← mul_add,
      ← map_add, ← add_mul, add_sub_cancel, one_mul]
  rw [key]
  exact smoothingPseudodifferentialOperators_le_classicalPseudodifferentialOperators m'
    (Submodule.sum_mem _ fun i _ ↦ add_mem (h (k i) (σ i) (χ i))
      (mulLeft_comp_comp_mulLeft_mem_smoothingPseudodifferentialOperators hP
        ((e (k i)).disjoint_tsupport_complexCutoffPullback_one_sub (he (k i)) (hχ i).1)))

end TauCeti

/-! ### Chart quantizations modulo operators of order `-∞` -/

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] {m : ℝ}
  {P : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
    C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯}
  {ι : Type*} {s : Finset ι} {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
  {he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
  {ρ χ φ ψ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)} {a : ι → ClassicalSymbol n ℂ ℂ m}

/-- **Classical pseudodifferential operators are patched from their chart symbols, modulo order
`-∞`.** Let `P` be a classical pseudodifferential operator of order `m`. For finitely many charts
`eᵢ`, let `ρᵢ` be cutoffs, `χᵢ` cutoffs equal to `1` near the supports of the `ρᵢ`, and `aᵢ` the
symbol of the chart compression of `P` by `ρᵢ` and `χᵢ`. If `φᵢ` and `ψᵢ` are cutoffs equal to
`1` on the supports of `ρᵢ` and `χᵢ`, then `(∑ᵢ ρᵢ) P` and the patched operator
`∑ᵢ Op_{eᵢ}(aᵢ)`, localized by the `φᵢ` and `ψᵢ`, differ by an operator of order `-∞`. -/
theorem mulLeft_sum_comp_sub_sum_chartQuantization_mem_smoothingPseudodifferentialOperators
    (hP : P ∈ classicalPseudodifferentialOperators m)
    (hχ : ∀ i ∈ s, ∀ᶠ y in 𝓝ˢ (tsupport (ρ i)), χ i y = 1)
    (ha : ∀ i ∈ s, ∀ (u : 𝓢(CoordinateSpace n, ℂ)) (x : CoordinateSpace n),
      quantizeSchwartzValue (a i).toSymbol.coefficient u x =
        (e i).complexChartCompression (he i) (ρ i) (χ i) P
          (ContMDiffMap.ofContDiff u (u.smooth ⊤)) x)
    (hφ : ∀ i ∈ s, EqOn (φ i) 1 (tsupport (ρ i))) (hψ : ∀ i ∈ s, EqOn (ψ i) 1 (tsupport (χ i))) :
    LinearMap.mulLeft ℂ (∑ i ∈ s, (e i).complexCutoffPullback (he i) (ρ i) 1) ∘ₗ P -
        ∑ i ∈ s, (e i).chartQuantization (he i) (φ i) (ψ i) (a i) ∈
      smoothingPseudodifferentialOperators := by
  -- Each chart quantization is `ρᵢ P χᵢ`, so the difference is `∑ᵢ ρᵢ P (1 - χᵢ)`.
  have key : LinearMap.mulLeft ℂ (∑ i ∈ s, (e i).complexCutoffPullback (he i) (ρ i) 1) ∘ₗ P -
      ∑ i ∈ s, (e i).chartQuantization (he i) (φ i) (ψ i) (a i) =
      ∑ i ∈ s, LinearMap.mulLeft ℂ ((e i).complexCutoffPullback (he i) (ρ i) 1) ∘ₗ P ∘ₗ
        LinearMap.mulLeft ℂ (1 - (e i).complexCutoffPullback (he i) (χ i) 1) := by
    rw [Finset.sum_congr rfl fun i hi ↦ (e i).chartQuantization_eq_mulLeft_comp_comp_mulLeft (he i)
      (ha i hi) (hφ i hi) (hψ i hi)]
    ext u : 1
    simp [Finset.sum_mul, sub_mul, mul_sub, Finset.sum_sub_distrib]
  rw [key]
  exact Submodule.sum_mem _ fun i hi ↦
    mulLeft_comp_comp_mulLeft_mem_smoothingPseudodifferentialOperators hP
      (OpenPartialHomeomorph.disjoint_tsupport_complexCutoffPullback_one_sub (he i) (hχ i hi))

/-- **A classical pseudodifferential operator is a sum of chart quantizations modulo order
`-∞`.** In the setting of
`TauCeti.mulLeft_sum_comp_sub_sum_chartQuantization_mem_smoothingPseudodifferentialOperators`, if
the cutoffs `ρᵢ`, read on `M`, add up to `1`, then `P - ∑ᵢ Op_{eᵢ}(aᵢ)` has order `-∞`. -/
theorem sub_sum_chartQuantization_mem_smoothingPseudodifferentialOperators
    (hP : P ∈ classicalPseudodifferentialOperators m)
    (hρ : ∑ i ∈ s, (e i).complexCutoffPullback (he i) (ρ i) 1 = 1)
    (hχ : ∀ i ∈ s, ∀ᶠ y in 𝓝ˢ (tsupport (ρ i)), χ i y = 1)
    (ha : ∀ i ∈ s, ∀ (u : 𝓢(CoordinateSpace n, ℂ)) (x : CoordinateSpace n),
      quantizeSchwartzValue (a i).toSymbol.coefficient u x =
        (e i).complexChartCompression (he i) (ρ i) (χ i) P
          (ContMDiffMap.ofContDiff u (u.smooth ⊤)) x)
    (hφ : ∀ i ∈ s, EqOn (φ i) 1 (tsupport (ρ i))) (hψ : ∀ i ∈ s, EqOn (ψ i) 1 (tsupport (χ i))) :
    P - ∑ i ∈ s, (e i).chartQuantization (he i) (φ i) (ψ i) (a i) ∈
      smoothingPseudodifferentialOperators := by
  simpa [hρ, LinearMap.mulLeft_one] using
    mulLeft_sum_comp_sub_sum_chartQuantization_mem_smoothingPseudodifferentialOperators hP hχ ha hφ
      hψ

end TauCeti
