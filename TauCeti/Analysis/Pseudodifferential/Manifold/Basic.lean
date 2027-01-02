/-
Copyright (c) 2026 Tau Ceti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tau Ceti
-/
module

public import TauCeti.Analysis.Pseudodifferential.ProperSupport.Basic
public import TauCeti.Analysis.Pseudodifferential.Symbol.ChartCompression
public import TauCeti.Geometry.Manifold.ContMDiffMap.Basic
public import TauCeti.Geometry.Manifold.ContMDiffMap.LocallyFiniteSum
public import TauCeti.Geometry.Manifold.DifferentialOperator.ChartCompression.Basic
import TauCeti.Analysis.Distribution.TestFunction.SmulLeft
import TauCeti.Analysis.Pseudodifferential.OutputSupport.Basic
import TauCeti.Geometry.Manifold.Algebra.VanishingIdeal.Pow
import TauCeti.Geometry.Manifold.DifferentialOperator.Complexification
import TauCeti.Geometry.Manifold.PartitionOfUnity.Complex
import TauCeti.Topology.LocallyFinite.Basic

/-!
# Classical pseudodifferential operators on a manifold

Let `M` be a manifold modelled on `ℝⁿ`. A complex-linear operator `P` on the complex-valued smooth
functions on `M` is read in a chart `e` of the maximal smooth atlas through two cutoffs `φ` and `ψ`
with compact supports in the chart target: its chart compression is the operator

`u ↦ φ · (P ((ψ u) ∘ e)) ∘ e⁻¹`

on functions on `ℝⁿ` (`OpenPartialHomeomorph.complexChartCompression`). Following Hörmander
(III, Definition 18.1.20, for properly supported operators), `P` is a **classical
pseudodifferential operator of order `m`** when it is properly supported and every such
compression, for every chart and every pair of cutoffs, is the left quantization `Op(a)` of a
classical symbol `a` of order `m` on Schwartz functions
(`TauCeti.classicalPseudodifferentialOperators`). No smoothing remainder needs to be added
separately: a smoothing symbol is a classical symbol of every order
(`TauCeti.ClassicalSymbol.ofIsSmoothing`), so the operators `Op(a) + Op(r)` with `r` smoothing are
already of this form.

The charts range over the whole maximal atlas, which also contains the charts whose domain is a
disjoint union of two small coordinate balls mapped to disjoint balls of `ℝⁿ`; on such a chart,
cutoffs with disjoint supports in the two balls see the part of `P` between two distant points.
So the condition also controls `P` off the diagonal, which is why it is imposed in every chart
and not only in the charts of a fixed atlas. Once the part of `P` off the diagonal is known to have
order `-∞`, the charts of one covering atlas suffice
(`TauCeti.mem_classicalPseudodifferentialOperators_iff_atlas`).

The chart compressions only apply `P` to compactly supported functions. The operators here are
defined on all smooth functions, so the class also asks `P` to be properly supported: for every
compact set `K` there is a compact set `K'` such that `P` sends functions supported in `K` to
functions supported in `K'`, and `P f` vanishes on `K` whenever `f` vanishes near `K'`. The second
condition makes `P f` on `K` depend only on `f` near `K'`. On a smooth manifold, multiplying `f`
by a compactly supported cutoff equal to `1` near `K'` then shows that `P` is determined by its
values on compactly supported functions, and hence by its chart compressions.

## Main results

* `TauCeti.IsProperlySupported P`: the operator `P` is properly supported. The identity, sums,
  scalar multiples, compositions (`TauCeti.IsProperlySupported.comp`), products with smooth
  functions on either side and local operators (`TauCeti.IsProperlySupported.of_local`) are
  properly supported. A local operator takes the same value at `x` on functions that agree near
  `x` (`TauCeti.apply_eq_of_eventuallyEq_of_local`) and does not enlarge supports
  (`TauCeti.apply_eq_zero_of_notMem_tsupport_of_local`). On a compact set, a properly supported
  operator only sees its input on another compact set
  (`TauCeti.IsProperlySupported.exists_isCompact_forall_eqOn`), so that `f P θ = f P` for a
  compactly supported `f` and a compactly supported `θ` equal to `1` there
  (`TauCeti.IsProperlySupported.exists_hasCompactSupport_mulLeft_comp_comp_mulLeft_eq`).
* `TauCeti.IsUniformlyProperlySupported P`: the family of operators `(Pᵢ)` is properly supported
  with compact sets chosen independently of `i`. A single operator is properly supported exactly
  when the family with this one member is uniformly properly supported
  (`TauCeti.isProperlySupported_iff_isUniformlyProperlySupported_const`), and the sums,
  compositions (`TauCeti.IsUniformlyProperlySupported.comp`), products with smooth functions and
  transports by diffeomorphisms of properly supported operators are derived from those of uniformly
  properly supported families.
* `TauCeti.IsProperlySupported.locallyFinite_setOf_mem_union_and_mulLeft_comp_comp_mulLeft_ne_zero`:
  for a properly supported `P` and compactly supported functions `gᵢ` with locally finite supports,
  only finitely many pieces `gᵢ P gⱼ` are nonzero near every compact set
  (`TauCeti.IsProperlySupported.finite_setOf_mulLeft_comp_comp_mulLeft_ne_zero_left` and
  `TauCeti.IsProperlySupported.finite_setOf_mulLeft_comp_comp_mulLeft_ne_zero_right`).
* `TauCeti.isProperlySupported_locallyFiniteSum`: the locally finite sum
  `ContMDiffMap.locallyFiniteSum P hP` of operators `f ↦ ∑ᵢ Pᵢ f` is properly supported when the
  outputs of `Pᵢ` lie in compact sets `Sᵢ` forming a locally finite family and each `Pᵢ` only sees
  its input near `Sᵢ`.
* `TauCeti.classicalPseudodifferentialOperators m`: the properly supported operators all of whose
  chart compressions are quantizations of classical symbols of order `m`, a complex submodule of
  the operators on `C^∞(M, ℂ)`.
* `OpenPartialHomeomorph.chartCompressionSymbol`,
  `OpenPartialHomeomorph.chartCompressionSymbol_eq_iff`: the symbol of the chart compression of an
  operator of order `m`, the unique classical symbol whose quantization is this compression, as a
  linear function of the operator.
* `OpenPartialHomeomorph.chartCompressionSymbol_mulLeft_comp`,
  `OpenPartialHomeomorph.chartCompressionSymbol_comp_mulLeft`: the symbol of the chart compression
  of the product of an operator with a smooth function, on either side.
* `TauCeti.exists_hasNearDiagonalKernel_of_eq_complexChartCompression`: the symbol of a chart
  compression has its kernel supported within a bounded distance of the diagonal.
* `TauCeti.classicalPseudodifferentialOperators_le`: an operator of order `m - k`, `k ∈ ℕ`, has
  order `m`.
* `TauCeti.mem_classicalPseudodifferentialOperators_of_forall_mulLeft_comp_mem`: the class is
  local; a properly supported operator which near every compact set agrees with a classical
  pseudodifferential operator of order `m` is one.
* `TauCeti.mem_classicalPseudodifferentialOperators_iff_forall_isCompact`: membership is local on
  inputs. A properly supported operator has order `m` exactly when, on the functions supported in
  any given compact set, it agrees with some operator of order `m`.
* `TauCeti.locallyFiniteSum_mem_classicalPseudodifferentialOperators`: a locally finite sum
  `ContMDiffMap.locallyFiniteSum P hP = ∑ᵢ Pᵢ` of classical pseudodifferential operators of
  order `m` is one, provided each `Pᵢ` has outputs supported in a compact set `Sᵢ` and only sees its
  input near `Sᵢ`, with `(Sᵢ)` locally finite. Near a compact set only finitely many `Pᵢ` matter.
  Without the second condition, the sum is one as soon as it is properly supported
  (`TauCeti.locallyFiniteSum_mem_classicalPseudodifferentialOperators_of_isProperlySupported`).
* `TauCeti.mem_classicalPseudodifferentialOperators_of_forall_isCompact`: a properly supported
  operator which agrees on every compact set with a classical pseudodifferential operator of
  order `m` is one.
* `TauCeti.exists_mem_classicalPseudodifferentialOperators_forall_apply_eq`: a properly supported
  assignment of functions `T u` to smooth functions `u`, given over every compact set by a classical
  pseudodifferential operator of order `m`, is given by a single one.
* `TauCeti.conj_mem_classicalPseudodifferentialOperators_iff`: invariance under diffeomorphisms.
  For a diffeomorphism `Φ : N → M`, the transport `f ↦ (P (f ∘ Φ⁻¹)) ∘ Φ` of `P` to `N` is a
  classical pseudodifferential operator of order `m` exactly when `P` is one; proper support is
  transported by `TauCeti.IsProperlySupported.conj`. Since the class is defined through every
  chart of the maximal atlas, the chart compressions of the transport are chart compressions of `P`
  (`OpenPartialHomeomorph.complexChartCompression_conj`).
* `TauCeti.mem_classicalPseudodifferentialOperators_of_dim_eq_zero`: on a manifold modelled on `ℝ⁰`,
  every properly supported operator has every order.
* `TauCeti.id_mem_classicalPseudodifferentialOperators` and
  `TauCeti.mulLeft_mem_classicalPseudodifferentialOperators`: the identity and multiplication by a
  smooth function have order `0`.
* `TauCeti.mulLeft_comp_mem_classicalPseudodifferentialOperators` and
  `TauCeti.comp_mulLeft_mem_classicalPseudodifferentialOperators`: multiplying an operator of order
  `m` by a smooth function, on either side, gives an operator of order `m`.
* `TauCeti.complexifyLinearMap_mem_classicalPseudodifferentialOperators`: the complexification of a
  differential operator of order at most `m` on the real-valued smooth functions on `M`, in
  Grothendieck's sense, is a classical pseudodifferential operator of order `m`. Its symbol in a
  chart is the polynomial symbol of the compression, with no smoothing remainder
  (`ClassicalSymbol.quantizeSchwartzValue_ofDifferentialOperator_eq_complexChartCompression`).
  Applied to a function `(θ w) ∘ e` pulled back from a chart, when `θ = 1` on the support of `w`,
  it is the pullback of the quantization of the symbol of its chart compression by `θ`
  (`TauCeti.complexifyLinearMap_complexCutoffPullback_eq_quantizeSchwartzValue`).
* `TauCeti.mem_classicalPseudodifferentialOperators_of_mem_differentialOperators`: more generally,
  a complex-linear differential operator of order at most `m` on the complex-valued smooth
  functions, for commutators with complex-valued functions, is a classical pseudodifferential
  operator of order `m`, being `A + i B` for complexifications `A` and `B` of real ones: the real
  and imaginary parts `u ↦ Re (Q u)` and `u ↦ Im (Q u)` on real-valued functions are real
  differential operators of order at most `m`
  (`TauCeti.re_comp_restrictScalars_comp_ofReal_mem_differentialOperators`,
  `TauCeti.im_comp_restrictScalars_comp_ofReal_mem_differentialOperators`).

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, §18.1, Definition
  18.1.20.
* M. Taylor, *Pseudodifferential Operators: Four Lectures at MSRI* (2008), Lecture I, §8.
* R. Melrose, *Introduction to Microlocal Analysis*, §5.3.
-/

public section

noncomputable section

open Filter Set
open scoped ContDiff Manifold Distributions SchwartzMap Topology

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]

/-! ### Properly supported operators -/

section ProperSupport

/-- An operator `P` on the complex-valued smooth functions on `M` is **properly supported** when
for every compact set `K` there is a compact set `K'` such that `P f` is supported in `K'`
whenever `f` is supported in `K`, and `P f` vanishes on `K` whenever `f` vanishes on a
neighbourhood of `K'`. -/
def IsProperlySupported
    (P : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
      C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) : Prop :=
  ∀ K : Set M, IsCompact K → ∃ K' : Set M, IsCompact K' ∧
    (∀ f : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯,
      tsupport f ⊆ K → tsupport (P f) ⊆ K') ∧
      ∀ f, (∀ᶠ y in 𝓝ˢ K', f y = 0) → ∀ x ∈ K, P f x = 0

/-! #### Uniformly properly supported families -/

section Uniform

variable {ι : Type*}

/-- A family `(Pᵢ)` of operators on the complex-valued smooth functions on `M` is **uniformly
properly supported** when for every compact set `K` there is a compact set `K'`, the same for all
`i`, such that `Pᵢ f` is supported in `K'` whenever `f` is supported in `K`, and `Pᵢ f` vanishes on
`K` whenever `f` vanishes on a neighbourhood of `K'`. For one operator this is
`TauCeti.IsProperlySupported`
(`TauCeti.isProperlySupported_iff_isUniformlyProperlySupported_const`), and the basic properties
of properly supported operators are derived from the uniform ones. -/
def IsUniformlyProperlySupported
    (P : ι → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
      C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) : Prop :=
  ∀ K : Set M, IsCompact K → ∃ K' : Set M, IsCompact K' ∧
    (∀ i, ∀ f : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯,
      tsupport f ⊆ K → tsupport (P i f) ⊆ K') ∧
      ∀ i f, (∀ᶠ y in 𝓝ˢ K', f y = 0) → ∀ x ∈ K, P i f x = 0

variable {P Q : ι → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
  C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯}

theorem isUniformlyProperlySupported_iff :
    IsUniformlyProperlySupported P ↔ ∀ K : Set M, IsCompact K → ∃ K' : Set M, IsCompact K' ∧
      (∀ i, ∀ f : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯,
        tsupport f ⊆ K → tsupport (P i f) ⊆ K') ∧
        ∀ i f, (∀ᶠ y in 𝓝ˢ K', f y = 0) → ∀ x ∈ K, P i f x = 0 :=
  Iff.rfl

/-- Every member of a uniformly properly supported family is properly supported. -/
theorem IsUniformlyProperlySupported.isProperlySupported (hP : IsUniformlyProperlySupported P)
    (i : ι) : IsProperlySupported (P i) := fun K hK ↦
  let ⟨K', hK', h₁, h₂⟩ := hP K hK
  ⟨K', hK', h₁ i, h₂ i⟩

/-- A constant family is uniformly properly supported when its value is properly supported. -/
theorem IsProperlySupported.isUniformlyProperlySupported_const
    {P : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
      C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯} (hP : IsProperlySupported P) :
    IsUniformlyProperlySupported fun _ : ι ↦ P := fun K hK ↦
  let ⟨K', hK', h₁, h₂⟩ := hP K hK
  ⟨K', hK', fun _ ↦ h₁, fun _ ↦ h₂⟩

/-- An operator is properly supported exactly when the family with this operator as its only
member is uniformly properly supported. -/
theorem isProperlySupported_iff_isUniformlyProperlySupported_const
    {P : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
      C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯} :
    IsProperlySupported P ↔ IsUniformlyProperlySupported fun _ : Unit ↦ P :=
  ⟨IsProperlySupported.isUniformlyProperlySupported_const, fun h ↦ h.isProperlySupported ()⟩

/-- Reindexing a uniformly properly supported family keeps it uniformly properly supported. -/
theorem IsUniformlyProperlySupported.comp_index {κ : Type*} (hP : IsUniformlyProperlySupported P)
    (g : κ → ι) : IsUniformlyProperlySupported fun k ↦ P (g k) := fun K hK ↦
  let ⟨K', hK', h₁, h₂⟩ := hP K hK
  ⟨K', hK', fun k ↦ h₁ (g k), fun k ↦ h₂ (g k)⟩

/-- On a compact manifold every family of operators is uniformly properly supported. -/
theorem isUniformlyProperlySupported_of_compactSpace [CompactSpace M]
    (P : ι → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
      C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) :
    IsUniformlyProperlySupported P := fun _ _ ↦
  ⟨univ, isCompact_univ, fun _ _ _ ↦ subset_univ _, fun i f hf x _ ↦ by
    -- A function vanishing near `univ` is zero.
    have hf0 : f = 0 := ContMDiffMap.ext fun y ↦ by simpa using hf.self_of_nhdsSet y (mem_univ y)
    simp [hf0]⟩

theorem IsUniformlyProperlySupported.add (hP : IsUniformlyProperlySupported P)
    (hQ : IsUniformlyProperlySupported Q) : IsUniformlyProperlySupported (P + Q) := by
  intro K hK
  obtain ⟨K₁, hK₁, hP₁, hP₂⟩ := hP K hK
  obtain ⟨K₂, hK₂, hQ₁, hQ₂⟩ := hQ K hK
  refine ⟨K₁ ∪ K₂, hK₁.union hK₂, fun i f hf ↦ ?_, fun i f hf x hx ↦ ?_⟩
  · rw [Pi.add_apply, LinearMap.add_apply, ContMDiffMap.coe_add]
    exact (tsupport_add _ _).trans (union_subset_union (hP₁ i f hf) (hQ₁ i f hf))
  · rw [Pi.add_apply, LinearMap.add_apply, ContMDiffMap.coe_add, Pi.add_apply,
      hP₂ i f (hf.filter_mono (nhdsSet_mono subset_union_left)) x hx,
      hQ₂ i f (hf.filter_mono (nhdsSet_mono subset_union_right)) x hx, add_zero]

/-- Multiplying a uniformly properly supported family on the left by a smooth function keeps it
uniformly properly supported. -/
theorem IsUniformlyProperlySupported.mulLeft_comp (hP : IsUniformlyProperlySupported P)
    (g : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) :
    IsUniformlyProperlySupported fun i ↦ LinearMap.mulLeft ℂ g ∘ₗ P i := by
  intro K hK
  obtain ⟨K', hK', hP₁, hP₂⟩ := hP K hK
  refine ⟨K', hK', fun i f hf ↦ ?_, fun i f hf x hx ↦ by simp [hP₂ i f hf x hx]⟩
  rw [LinearMap.comp_apply, LinearMap.mulLeft_apply, ContMDiffMap.coe_mul]
  exact tsupport_mul_subset_right.trans (hP₁ i f hf)

theorem IsUniformlyProperlySupported.smul (hP : IsUniformlyProperlySupported P) (c : ℂ) :
    IsUniformlyProperlySupported (c • P) := by
  have h : c • P = fun i ↦ LinearMap.mulLeft ℂ
      (c • (1 : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯)) ∘ₗ P i := by
    funext i
    ext f x
    simp
  exact h ▸ hP.mulLeft_comp _

/-- Multiplying a uniformly properly supported family on the right by a smooth function keeps it
uniformly properly supported. -/
theorem IsUniformlyProperlySupported.comp_mulLeft (hP : IsUniformlyProperlySupported P)
    (g : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) :
    IsUniformlyProperlySupported fun i ↦ P i ∘ₗ LinearMap.mulLeft ℂ g := by
  intro K hK
  obtain ⟨K', hK', hP₁, hP₂⟩ := hP K hK
  refine ⟨K', hK', fun i f hf ↦ hP₁ i _ ?_, fun i f hf ↦ hP₂ i _ (hf.mono fun y hy ↦ by simp [hy])⟩
  rw [LinearMap.mulLeft_apply, ContMDiffMap.coe_mul]
  exact tsupport_mul_subset_right.trans hf

/-- **A uniformly properly supported family localized on the left sees a compactly supported part of
its input.** If `f` is a compactly supported smooth function, there is one compactly supported
smooth function `θ` with `f Pᵢ θ = f Pᵢ` for every `i`: on the support of `f`, the outputs of the
`Pᵢ` only depend on the inputs near one compact set `K'`, and `θ` equals `1` near it. -/
theorem IsUniformlyProperlySupported.exists_hasCompactSupport_mulLeft_comp_comp_mulLeft_eq
    [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] (hP : IsUniformlyProperlySupported P)
    {f : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯} (hf : HasCompactSupport f) :
    ∃ θ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯, HasCompactSupport θ ∧
      ∀ i, LinearMap.mulLeft ℂ f ∘ₗ P i ∘ₗ LinearMap.mulLeft ℂ θ =
        LinearMap.mulLeft ℂ f ∘ₗ P i := by
  obtain ⟨K', hK', -, hP₂⟩ := hP _ hf.isCompact
  obtain ⟨θ, hθc, hθ⟩ := hK'.exists_contMDiffMap_complex_one_nhds_hasCompactSupport
    𝓘(ℝ, CoordinateSpace n)
  refine ⟨θ, hθc, fun i ↦ ?_⟩
  ext u x
  simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, ContMDiffMap.coe_mul, Pi.mul_apply]
  by_cases hx : x ∈ tsupport f
  · -- `θ u - u` vanishes near `K'`.
    have h := hP₂ i (θ * u - u) (hθ.mono fun y hy ↦ by simp [hy]) x hx
    rw [map_sub, ContMDiffMap.coe_sub, Pi.sub_apply, sub_eq_zero] at h
    rw [h]
  · rw [image_eq_zero_of_notMem_tsupport hx, zero_mul, zero_mul]

/-- **A uniformly properly supported family only sees its input on a compact set.** For a uniformly
properly supported family `(Pᵢ)` and a compact set `K`, there is a compact set `K'`, the same for
all `i`, such that `Pᵢ f` and `Pᵢ g` agree on `K` whenever `f` and `g` agree on `K'`. -/
theorem IsUniformlyProperlySupported.exists_isCompact_forall_eqOn
    (hP : IsUniformlyProperlySupported P) {K : Set M} (hK : IsCompact K) :
    ∃ K' : Set M, IsCompact K' ∧ ∀ i, ∀ f g : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯,
      EqOn f g K' → EqOn (P i f) (P i g) K := by
  have := ChartedSpace.locallyCompactSpace (CoordinateSpace n) M
  obtain ⟨K₁, hK₁, -, hP₂⟩ := hP K hK
  -- `f - g` vanishes on the interior of `K'`, a neighbourhood of `K₁`.
  obtain ⟨K', hK', hK₁K'⟩ := exists_compact_superset hK₁
  refine ⟨K', hK', fun i f g hfg x hx ↦ ?_⟩
  have h := hP₂ i (f - g) (Filter.mem_of_superset (isOpen_interior.mem_nhdsSet.2 hK₁K')
    fun y hy ↦ by simp [hfg (interior_subset hy)]) x hx
  simpa [sub_eq_zero] using h

/-- **Composition.** The compositions `Pᵢ ∘ Qᵢ` of two uniformly properly supported families form a
uniformly properly supported family. -/
theorem IsUniformlyProperlySupported.comp (hP : IsUniformlyProperlySupported P)
    (hQ : IsUniformlyProperlySupported Q) : IsUniformlyProperlySupported fun i ↦ P i ∘ₗ Q i := by
  intro K hK
  obtain ⟨K₁, hK₁, hQ₁, -⟩ := hQ K hK
  obtain ⟨K₂, hK₂, hP₁, -⟩ := hP K₁ hK₁
  obtain ⟨L, hL, hPL⟩ := hP.exists_isCompact_forall_eqOn hK
  obtain ⟨K₄, hK₄, -, hQ₂⟩ := hQ L hL
  refine ⟨K₂ ∪ K₄, hK₂.union hK₄,
    fun i f hf ↦ (hP₁ i _ (hQ₁ i f hf)).trans subset_union_left, fun i f hf x hx ↦ ?_⟩
  have hQf := hQ₂ i f (hf.filter_mono (nhdsSet_mono subset_union_right))
  simpa using hPL i (Q i f) 0 (fun y hy ↦ by simpa using hQf y hy) hx

/-- **Uniform proper support under a diffeomorphism.** Transporting a uniformly properly supported
family on `M` to `N` along a diffeomorphism `Φ : N → M`, by conjugation `f ↦ (Pᵢ (f ∘ Φ⁻¹)) ∘ Φ`
with the pullback, gives a uniformly properly supported family. -/
theorem IsUniformlyProperlySupported.conj (hP : IsUniformlyProperlySupported P) {N : Type*}
    [TopologicalSpace N] [ChartedSpace (CoordinateSpace n) N]
    (Φ : N ≃ₘ⟮𝓘(ℝ, CoordinateSpace n), 𝓘(ℝ, CoordinateSpace n)⟯ M) :
    IsUniformlyProperlySupported fun i ↦
      Φ.compRightComplexAlgEquiv.toLinearEquiv.conj (P i) := by
  have hconj (i : ι) (f : C^∞⟮𝓘(ℝ, CoordinateSpace n), N; 𝓘(ℝ, ℂ), ℂ⟯) :
      ⇑(Φ.compRightComplexAlgEquiv.toLinearEquiv.conj (P i) f) =
        P i (Φ.symm.compRightComplexAlgEquiv f) ∘ Φ.toHomeomorph := by
    ext x
    simp
  have hsymm (f : C^∞⟮𝓘(ℝ, CoordinateSpace n), N; 𝓘(ℝ, ℂ), ℂ⟯) :
      ⇑(Φ.symm.compRightComplexAlgEquiv f) = f ∘ Φ.symm.toHomeomorph := by
    rw [Diffeomorph.coe_compRightComplexAlgEquiv_apply, Diffeomorph.coe_toHomeomorph]
  intro K hK
  obtain ⟨K', hK', hP₁, hP₂⟩ := hP (Φ '' K) (hK.image Φ.continuous)
  refine ⟨Φ.symm '' K', hK'.image Φ.symm.continuous, fun i f hf ↦ ?_, fun i f hf x hx ↦ ?_⟩
  · have hf' : tsupport (Φ.symm.compRightComplexAlgEquiv f) ⊆ Φ '' K := by
      rw [hsymm, tsupport_comp_eq_preimage]
      exact fun z hz ↦ ⟨Φ.symm z, hf hz, Φ.apply_symm_apply z⟩
    rw [hconj, tsupport_comp_eq_preimage]
    exact fun x hx ↦ ⟨Φ x, hP₁ i _ hf' hx, Φ.symm_apply_apply x⟩
  · have hf' : ∀ᶠ y in 𝓝ˢ K', Φ.symm.compRightComplexAlgEquiv f y = 0 :=
      ((Φ.symm.continuous.tendsto_nhdsSet (mapsTo_image _ _)).eventually hf).mono fun y hy ↦ by
        rwa [Diffeomorph.compRightComplexAlgEquiv_apply]
    rw [hconj, Function.comp_apply, Diffeomorph.coe_toHomeomorph]
    exact hP₂ i _ hf' (Φ x) (mem_image_of_mem Φ hx)

end Uniform

variable {P Q : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
  C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯}

theorem isProperlySupported_iff :
    IsProperlySupported P ↔ ∀ K : Set M, IsCompact K → ∃ K' : Set M, IsCompact K' ∧
      (∀ f : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯,
        tsupport f ⊆ K → tsupport (P f) ⊆ K') ∧
        ∀ f, (∀ᶠ y in 𝓝ˢ K', f y = 0) → ∀ x ∈ K, P f x = 0 :=
  Iff.rfl

theorem isProperlySupported_zero :
    IsProperlySupported (0 : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
      C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) :=
  fun K hK ↦ ⟨K, hK, by simp, by simp⟩

theorem isProperlySupported_id :
    IsProperlySupported (LinearMap.id : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
      C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) :=
  fun K hK ↦ ⟨K, hK, fun _ hf ↦ hf, fun _ hf x hx ↦ hf.self_of_nhdsSet x hx⟩

/-- On a compact manifold every operator is properly supported. -/
theorem isProperlySupported_of_compactSpace [CompactSpace M]
    (P : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
      C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) :
    IsProperlySupported P :=
  (isUniformlyProperlySupported_of_compactSpace fun _ : Unit ↦ P).isProperlySupported ()

theorem IsProperlySupported.add (hP : IsProperlySupported P) (hQ : IsProperlySupported Q) :
    IsProperlySupported (P + Q) :=
  (hP.isUniformlyProperlySupported_const.add (ι := Unit)
    hQ.isUniformlyProperlySupported_const).isProperlySupported ()

theorem IsProperlySupported.smul (hP : IsProperlySupported P) (c : ℂ) :
    IsProperlySupported (c • P) :=
  ((hP.isUniformlyProperlySupported_const (ι := Unit)).smul c).isProperlySupported ()

/-- Multiplying a properly supported operator on the left by a smooth function keeps it properly
supported. -/
theorem IsProperlySupported.mulLeft_comp (hP : IsProperlySupported P)
    (g : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) :
    IsProperlySupported (LinearMap.mulLeft ℂ g ∘ₗ P) :=
  ((hP.isUniformlyProperlySupported_const (ι := Unit)).mulLeft_comp g).isProperlySupported ()

/-- Multiplying a properly supported operator on the right by a smooth function keeps it properly
supported. -/
theorem IsProperlySupported.comp_mulLeft (hP : IsProperlySupported P)
    (g : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) :
    IsProperlySupported (P ∘ₗ LinearMap.mulLeft ℂ g) :=
  ((hP.isUniformlyProperlySupported_const (ι := Unit)).comp_mulLeft g).isProperlySupported ()

/-- **Localizing by compactly supported functions gives a properly supported operator.** For
compactly supported smooth functions `f` and `g`, the operator `u ↦ f · P (g u)` is properly
supported, for every operator `P`: its outputs are supported in the support of `f`, and it only
depends on its input on the support of `g`. -/
theorem isProperlySupported_mulLeft_comp_comp_mulLeft
    {f g : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯} (hf : HasCompactSupport f)
    (hg : HasCompactSupport g) :
    IsProperlySupported (LinearMap.mulLeft ℂ f ∘ₗ P ∘ₗ LinearMap.mulLeft ℂ g) := fun _ _ ↦
  ⟨tsupport f ∪ tsupport g, hf.isCompact.union hg.isCompact, fun u _ ↦ by
    rw [LinearMap.comp_apply, LinearMap.mulLeft_apply, ContMDiffMap.coe_mul]
    exact tsupport_mul_subset_left.trans subset_union_left, fun u hu x _ ↦ by
    -- `g u = 0`, since `u` vanishes near the support of `g`.
    have hgu : g * u = 0 := by
      ext y
      by_cases hy : y ∈ tsupport g
      · simp [hu.self_of_nhdsSet y (subset_union_right hy)]
      · simp [image_eq_zero_of_notMem_tsupport hy]
    simp [hgu]⟩

/-- **A properly supported operator only sees its input on a compact set.** For a properly
supported operator `P` and a compact set `K`, there is a compact set `K'` such that `P f` and
`P g` agree on `K` whenever `f` and `g` agree on `K'`. -/
theorem IsProperlySupported.exists_isCompact_forall_eqOn (hP : IsProperlySupported P) {K : Set M}
    (hK : IsCompact K) :
    ∃ K' : Set M, IsCompact K' ∧ ∀ f g : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯,
      EqOn f g K' → EqOn (P f) (P g) K :=
  let ⟨K', hK', h⟩ :=
    (hP.isUniformlyProperlySupported_const (ι := Unit)).exists_isCompact_forall_eqOn hK
  ⟨K', hK', h ()⟩

/-- **A properly supported operator localized on the left sees a compactly supported part of its
input.** If `P` is properly supported and `f` is a compactly supported smooth function, there is a
compactly supported smooth function `θ` with `f P θ = f P`: on the support of `f`, the outputs of
`P` only depend on the inputs near a compact set, and `θ` equals `1` near it. -/
theorem IsProperlySupported.exists_hasCompactSupport_mulLeft_comp_comp_mulLeft_eq [T2Space M]
    [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] (hP : IsProperlySupported P)
    {f : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯} (hf : HasCompactSupport f) :
    ∃ θ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯, HasCompactSupport θ ∧
      LinearMap.mulLeft ℂ f ∘ₗ P ∘ₗ LinearMap.mulLeft ℂ θ = LinearMap.mulLeft ℂ f ∘ₗ P :=
  let ⟨θ, hθc, hθ⟩ :=
    IsUniformlyProperlySupported.exists_hasCompactSupport_mulLeft_comp_comp_mulLeft_eq
      (hP.isUniformlyProperlySupported_const (ι := Unit)) hf
  ⟨θ, hθc, hθ ()⟩

/-- If `f P θ = f P`, then `f P (θ g) = f P g` for every smooth function `g`: localizing the input
of `f P` by `θ` does not change the operator. -/
theorem mulLeft_comp_comp_mulLeft_mul_of_mulLeft_comp_comp_mulLeft_eq
    {f θ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯}
    (h : LinearMap.mulLeft ℂ f ∘ₗ P ∘ₗ LinearMap.mulLeft ℂ θ = LinearMap.mulLeft ℂ f ∘ₗ P)
    (g : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) :
    LinearMap.mulLeft ℂ f ∘ₗ P ∘ₗ LinearMap.mulLeft ℂ (θ * g) =
      LinearMap.mulLeft ℂ f ∘ₗ P ∘ₗ LinearMap.mulLeft ℂ g := by
  ext u x
  have h' := congrArg (fun T ↦ T (g * u) x) h
  simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply] at h' ⊢
  rw [← h', mul_assoc]

/-- **Composition.** The composition of two properly supported operators is properly
supported. -/
theorem IsProperlySupported.comp (hP : IsProperlySupported P) (hQ : IsProperlySupported Q) :
    IsProperlySupported (P ∘ₗ Q) :=
  (hP.isUniformlyProperlySupported_const.comp (ι := Unit)
    hQ.isUniformlyProperlySupported_const).isProperlySupported ()

/-- A local operator, one such that `P f` vanishes at every point near which `f` vanishes, takes
the same value at `x` on two functions that agree near `x`. -/
theorem apply_eq_of_eventuallyEq_of_local
    (hP : ∀ f x, (∀ᶠ y in 𝓝 x, f y = 0) → P f x = 0)
    {f g : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯} {x : M} (hfg : (f : M → ℂ) =ᶠ[𝓝 x] g) :
    P f x = P g x := by
  rw [← sub_eq_zero, ← Pi.sub_apply, ← ContMDiffMap.coe_sub, ← map_sub]
  exact hP _ x (hfg.mono fun y hy ↦ by simp [hy])

/-- A local operator, one such that `P f` vanishes at every point near which `f` vanishes, does
not enlarge supports. -/
theorem apply_eq_zero_of_notMem_tsupport_of_local
    (hP : ∀ f x, (∀ᶠ y in 𝓝 x, f y = 0) → P f x = 0)
    {f : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯} {x : M} (hx : x ∉ tsupport f) :
    P f x = 0 :=
  hP f x (notMem_tsupport_iff_eventuallyEq.1 hx)

/-- A **local** operator, one such that `P f` vanishes at every point near which `f` vanishes, is
properly supported, with `K' = K`. -/
theorem IsProperlySupported.of_local
    (hP : ∀ f x, (∀ᶠ y in 𝓝 x, f y = 0) → P f x = 0) : IsProperlySupported P := by
  refine fun K hK ↦ ⟨K, hK, fun f hf ↦ ?_,
    fun f hf x hx ↦ hP f x (hf.filter_mono (nhds_le_nhdsSet hx))⟩
  refine (closure_minimal (fun x hx ↦ ?_) (isClosed_tsupport f)).trans hf
  by_contra h
  exact hx (apply_eq_zero_of_notMem_tsupport_of_local hP h)

/-- **Proper support under a diffeomorphism.** Transporting a properly supported operator `P` on
`M` to `N` along a diffeomorphism `Φ : N → M`, by conjugation `f ↦ (P (f ∘ Φ⁻¹)) ∘ Φ` with the
pullback, gives a properly supported operator. -/
theorem IsProperlySupported.conj (hP : IsProperlySupported P) {N : Type*} [TopologicalSpace N]
    [ChartedSpace (CoordinateSpace n) N]
    (Φ : N ≃ₘ⟮𝓘(ℝ, CoordinateSpace n), 𝓘(ℝ, CoordinateSpace n)⟯ M) :
    IsProperlySupported (Φ.compRightComplexAlgEquiv.toLinearEquiv.conj P) :=
  ((hP.isUniformlyProperlySupported_const (ι := Unit)).conj Φ).isProperlySupported ()

/-! #### Locally finite sums -/

variable {ι : Type*}
  {P : ι → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
    C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯}
  {hP : ∀ f, LocallyFinite fun i ↦ Function.support (P i f)} {S : ι → Set M}

/-- A locally finite sum of operators `Pᵢ` with outputs supported in compact sets `Sᵢ`, each only
seeing its input near `Sᵢ`, is properly supported. -/
theorem isProperlySupported_locallyFiniteSum [T2Space M] (hS : LocallyFinite S)
    (hSc : ∀ i, IsCompact (S i)) (hsupp : ∀ i f, tsupport (P i f) ⊆ S i)
    (hloc : ∀ i f, (∀ᶠ y in 𝓝ˢ (S i), f y = 0) → P i f = 0) :
    IsProperlySupported (ContMDiffMap.locallyFiniteSum P hP) := by
  refine isProperlySupported_iff.2 fun K hK ↦ ?_
  -- Only the finitely many `Pᵢ` with `Sᵢ` meeting `K` see functions supported in `K` or act at
  -- points of `K`, so `K'` is the union of their sets `Sᵢ`.
  set I := (hS.finite_nonempty_inter_compact hK).toFinset
  refine ⟨⋃ i ∈ I, S i, I.isCompact_biUnion fun i _ ↦ hSc i, fun f hf ↦ ?_, fun f hf x hx ↦ ?_⟩
  · refine closure_minimal (fun x hx ↦ ?_)
      (I.finite_toSet.isClosed_biUnion fun i _ ↦ (hSc i).isClosed)
    obtain ⟨i, hi⟩ : ∃ i, P i f x ≠ 0 := by
      by_contra! h
      exact hx (by rw [ContMDiffMap.locallyFiniteSum_apply, finsum_eq_zero_of_forall_eq_zero h])
    -- `f` vanishes off `K`, so `Pᵢ f = 0` unless `Sᵢ` meets `K`.
    have hiI : i ∈ I := by
      by_contra hiI
      refine hi ?_
      rw [hloc i f ?_, ContMDiffMap.coe_zero, Pi.zero_apply]
      refine Filter.mem_of_superset (hK.isClosed.isOpen_compl.mem_nhdsSet.2 fun y hy hyK ↦
        hiI ((hS.finite_nonempty_inter_compact hK).mem_toFinset.2 ⟨y, hy, hyK⟩)) fun y hy ↦ ?_
      exact image_eq_zero_of_notMem_tsupport fun h ↦ hy (hf h)
    exact mem_biUnion hiI (hsupp i f (subset_tsupport _ hi))
  · rw [ContMDiffMap.locallyFiniteSum_apply_eq_sum hS hsupp hK f hx]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [hloc i f (hf.filter_mono (nhdsSet_mono (subset_biUnion_of_mem hi))),
      ContMDiffMap.coe_zero, Pi.zero_apply]

/-! #### Pieces of a properly supported operator along a locally finite family -/

variable {g : ι → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯}

/-- **Only finitely many pieces `gᵢ P gⱼ` with `j` fixed are nonzero.** If `P` is properly
supported and the supports of the functions `gᵢ` form a locally finite family, then for every `j`
with `gⱼ` compactly supported, `gᵢ P gⱼ ≠ 0` for only finitely many `i`: the outputs of `P` on
functions supported in `supp gⱼ` lie in a compact set, which meets only finitely many `supp gᵢ`. -/
theorem IsProperlySupported.finite_setOf_mulLeft_comp_comp_mulLeft_ne_zero_right
    {P : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
      C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯}
    (hP : IsProperlySupported P) (hg : LocallyFinite fun i ↦ tsupport (g i)) {j : ι}
    (hgj : HasCompactSupport (g j)) :
    {i | LinearMap.mulLeft ℂ (g i) ∘ₗ P ∘ₗ LinearMap.mulLeft ℂ (g j) ≠ 0}.Finite := by
  obtain ⟨K', hK', hsupp, -⟩ := isProperlySupported_iff.1 hP _ hgj
  refine (hg.finite_nonempty_inter_compact hK').subset fun i hi ↦ ?_
  by_contra hiK
  refine hi (LinearMap.ext fun f ↦ ContMDiffMap.ext fun x ↦ ?_)
  -- At a point of `supp gᵢ`, which misses `K'`, the output `P (gⱼ f)` vanishes.
  simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, ContMDiffMap.coe_mul, Pi.mul_apply,
    LinearMap.zero_apply, ContMDiffMap.coe_zero, Pi.zero_apply]
  by_cases hx : x ∈ tsupport (g i)
  · rw [image_eq_zero_of_notMem_tsupport fun h ↦ hiK ⟨x, hx,
      hsupp _ (by rw [ContMDiffMap.coe_mul]; exact tsupport_mul_subset_left) h⟩, mul_zero]
  · rw [image_eq_zero_of_notMem_tsupport hx, zero_mul]

/-- **Only finitely many pieces `gᵢ P gⱼ` with `i` fixed are nonzero.** If `P` is properly
supported and the supports of the functions `gⱼ` form a locally finite family, then for every `i`
with `gᵢ` compactly supported, `gᵢ P gⱼ ≠ 0` for only finitely many `j`: the values of `P` on
`supp gᵢ` only depend on its input near a compact set, which meets only finitely many `supp gⱼ`. -/
theorem IsProperlySupported.finite_setOf_mulLeft_comp_comp_mulLeft_ne_zero_left
    {P : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
      C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯}
    (hP : IsProperlySupported P) (hg : LocallyFinite fun j ↦ tsupport (g j)) {i : ι}
    (hgi : HasCompactSupport (g i)) :
    {j | LinearMap.mulLeft ℂ (g i) ∘ₗ P ∘ₗ LinearMap.mulLeft ℂ (g j) ≠ 0}.Finite := by
  have := ChartedSpace.locallyCompactSpace (CoordinateSpace n) M
  obtain ⟨K', hK', -, hloc⟩ := isProperlySupported_iff.1 hP _ hgi
  obtain ⟨L, hL, hK'L⟩ := exists_compact_superset hK'
  refine (hg.finite_nonempty_inter_compact hL).subset fun j hj ↦ ?_
  by_contra hjL
  refine hj (LinearMap.ext fun f ↦ ContMDiffMap.ext fun x ↦ ?_)
  simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, ContMDiffMap.coe_mul, Pi.mul_apply,
    LinearMap.zero_apply, ContMDiffMap.coe_zero, Pi.zero_apply]
  by_cases hx : x ∈ tsupport (g i)
  · -- `gⱼ f` vanishes on `interior L`, a neighbourhood of `K'` which misses `supp gⱼ`.
    refine (congrArg _ (hloc _ (Filter.mem_of_superset (isOpen_interior.mem_nhdsSet.2 hK'L)
      fun y hy ↦ ?_) x hx)).trans (mul_zero _)
    simp [image_eq_zero_of_notMem_tsupport fun h ↦ hjL ⟨y, h, interior_subset hy⟩]
  · rw [image_eq_zero_of_notMem_tsupport hx, zero_mul]

/-- **The nonzero pieces `gᵢ P gⱼ` are locally finite.** If `P` is properly supported and the
compactly supported functions `gᵢ` have supports in sets `Bᵢ` forming a locally finite family, then
the sets `Bᵢ ∪ Bⱼ`, over the pairs `(i, j)` with `gᵢ P gⱼ ≠ 0`, form a locally finite family. -/
theorem IsProperlySupported.locallyFinite_setOf_mem_union_and_mulLeft_comp_comp_mulLeft_ne_zero
    {P : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
      C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯}
    (hP : IsProperlySupported P) {B : ι → Set M} (hB : LocallyFinite B)
    (hgB : ∀ i, tsupport (g i) ⊆ B i) (hgc : ∀ i, HasCompactSupport (g i)) :
    LocallyFinite fun p : ι × ι ↦ {x | x ∈ B p.1 ∪ B p.2 ∧
      LinearMap.mulLeft ℂ (g p.1) ∘ₗ P ∘ₗ LinearMap.mulLeft ℂ (g p.2) ≠ 0} :=
  hB.setOf_mem_union_and
    (fun i ↦ hP.finite_setOf_mulLeft_comp_comp_mulLeft_ne_zero_left (hB.subset hgB) (hgc i))
    fun j ↦ hP.finite_setOf_mulLeft_comp_comp_mulLeft_ne_zero_right (hB.subset hgB) (hgc j)

end ProperSupport

variable [T2Space M]

/-! ### Classical pseudodifferential operators -/

/-- The **classical pseudodifferential operators of order `m`** on a manifold `M` modelled on
`ℝⁿ`: the complex-linear operators `P` on the complex-valued smooth functions on `M` such that

* `P` is properly supported (`TauCeti.IsProperlySupported`): for every compact set `K` there is a
  compact set `K'` such that `P f` is supported in `K'` whenever `f` is supported in `K`, and
  `P f` vanishes on `K` whenever `f` vanishes on a neighbourhood of `K'`;
* for every chart `e` of the maximal smooth atlas and all cutoffs `φ`, `ψ` with compact supports
  in the chart target, the chart compression `u ↦ φ · (P ((ψ u) ∘ e)) ∘ e⁻¹` agrees on Schwartz
  functions with the quantization `Op(a)` of a classical symbol `a` of order `m`. -/
def classicalPseudodifferentialOperators (m : ℝ) :
    Submodule ℂ (C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
      C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) where
  carrier := {P | IsProperlySupported P ∧
    ∀ (e : OpenPartialHomeomorph M (CoordinateSpace n))
      (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
      (φ ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ)), ∃ a : ClassicalSymbol n ℂ ℂ m,
        ∀ (u : 𝓢(CoordinateSpace n, ℂ)) (x : CoordinateSpace n),
          quantizeSchwartzValue a.toSymbol.coefficient u x =
            e.complexChartCompression he φ ψ P (ContMDiffMap.ofContDiff u (u.smooth ⊤)) x}
  zero_mem' := ⟨isProperlySupported_zero, fun _ _ _ _ ↦ ⟨0, fun u x ↦ by
    simp [ClassicalSymbol.toSymbol_zero, Symbol.coefficient_zero]⟩⟩
  add_mem' {P Q} hP hQ := ⟨hP.1.add hQ.1, fun e he φ ψ ↦
    let ⟨a, ha⟩ := hP.2 e he φ ψ
    let ⟨b, hb⟩ := hQ.2 e he φ ψ
    ⟨a + b, fun u x ↦ by
      rw [ClassicalSymbol.quantizeSchwartzValue_toSymbol_add, ha, hb, map_add,
        LinearMap.add_apply, ContMDiffMap.coe_add, Pi.add_apply]⟩⟩
  smul_mem' c P hP := ⟨hP.1.smul c, fun e he φ ψ ↦
    let ⟨a, ha⟩ := hP.2 e he φ ψ
    ⟨c • a, fun u x ↦ by
      rw [ClassicalSymbol.quantizeSchwartzValue_toSymbol_smul, ha, map_smul, LinearMap.smul_apply,
        ContMDiffMap.complex_smul_apply, smul_eq_mul]⟩⟩

theorem mem_classicalPseudodifferentialOperators_iff {m : ℝ}
    {P : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
      C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯} :
    P ∈ classicalPseudodifferentialOperators m ↔ IsProperlySupported P ∧
      ∀ (e : OpenPartialHomeomorph M (CoordinateSpace n))
        (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
        (φ ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ)), ∃ a : ClassicalSymbol n ℂ ℂ m,
          ∀ (u : 𝓢(CoordinateSpace n, ℂ)) (x : CoordinateSpace n),
            quantizeSchwartzValue a.toSymbol.coefficient u x =
              e.complexChartCompression he φ ψ P (ContMDiffMap.ofContDiff u (u.smooth ⊤)) x :=
  Iff.rfl

/-- The symbol of a chart compression by `φ` and `ψ` has compact spatial support, since every
output of the compression is supported in the compact support of `φ`. -/
theorem hasCompactSpatialSupport_of_eq_complexChartCompression {m : ℝ}
    {P : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
      C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯}
    {e : OpenPartialHomeomorph M (CoordinateSpace n)}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    {φ ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ)} {b : ClassicalSymbol n ℂ ℂ m}
    (hb : ∀ (u : 𝓢(CoordinateSpace n, ℂ)) (y : CoordinateSpace n),
      quantizeSchwartzValue b.toSymbol.coefficient u y =
        e.complexChartCompression he φ ψ P (ContMDiffMap.ofContDiff u (u.smooth ⊤)) y) :
    b.toSymbol.HasCompactSpatialSupport := by
  refine Symbol.hasCompactSpatialSupport_iff_exists_tsupport_quantizeSchwartzValue_subset.2
    ⟨tsupport φ, φ.hasCompactSupport.isCompact, fun u _ ↦ ?_⟩
  rw [show quantizeSchwartzValue b.toSymbol.coefficient u = fun y ↦ φ y •
      P (e.complexCutoffPullback he ψ (ContMDiffMap.ofContDiff u (u.smooth ⊤))) (e.symm y) from
    funext fun y ↦ by rw [hb, OpenPartialHomeomorph.complexChartCompression_apply]]
  exact tsupport_smul_subset_left _ _

/-- **The symbol of a chart compression has kernel near the diagonal.** The chart compression of an
operator on `M` by cutoffs `φ` and `ψ` only sees its input on the compact support of `ψ` and is
supported in the compact support of `φ`, so the kernel of its symbol is supported within a bounded
distance of the diagonal. -/
theorem exists_hasNearDiagonalKernel_of_eq_complexChartCompression {m : ℝ}
    {P : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
      C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯}
    {e : OpenPartialHomeomorph M (CoordinateSpace n)}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    {φ ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ)} {b : ClassicalSymbol n ℂ ℂ m}
    (hb : ∀ (u : 𝓢(CoordinateSpace n, ℂ)) (y : CoordinateSpace n),
      quantizeSchwartzValue b.toSymbol.coefficient u y =
        e.complexChartCompression he φ ψ P (ContMDiffMap.ofContDiff u (u.smooth ⊤)) y) :
    ∃ R, b.toSymbol.HasNearDiagonalKernel R := by
  obtain ⟨C, hC⟩ := Metric.isBounded_iff.1
    (φ.hasCompactSupport.isCompact.union ψ.hasCompactSupport.isCompact).isBounded
  refine ⟨C + 1, Symbol.hasNearDiagonalKernel_iff.2 fun u y hu ↦ ?_⟩
  rw [hb, OpenPartialHomeomorph.complexChartCompression_apply]
  by_cases hy : y ∈ tsupport φ
  · -- The input `u` vanishes on the support of `ψ`, which lies within distance `C` of `y`.
    have h0 : e.complexCutoffPullback he ψ (ContMDiffMap.ofContDiff u (u.smooth ⊤)) = 0 := by
      refine ContMDiffMap.ext fun p ↦ ?_
      by_cases hp : p ∈ e.source
      · rw [OpenPartialHomeomorph.complexCutoffPullback_apply_of_mem he _ _ hp,
          ContMDiffMap.coe_ofContDiff, ContMDiffMap.coe_zero, Pi.zero_apply]
        by_cases hψ : e p ∈ tsupport ψ
        · have hd : dist (e p) y < C + 1 := by
            rw [dist_comm]
            exact (hC (Or.inl hy) (Or.inr hψ)).trans_lt (lt_add_one C)
          rw [hu _ (Metric.mem_ball.2 hd), smul_zero]
        · rw [image_eq_zero_of_notMem_tsupport hψ, zero_smul]
      · rw [OpenPartialHomeomorph.complexCutoffPullback_apply_of_notMem he _ _ hp,
          ContMDiffMap.coe_zero, Pi.zero_apply]
    rw [h0, map_zero, ContMDiffMap.coe_zero, Pi.zero_apply, smul_zero]
  · rw [image_eq_zero_of_notMem_tsupport hy, zero_smul]

/-- **Inclusion of orders.** A classical pseudodifferential operator of order `m' = m - k`,
`k ∈ ℕ`, has order `m`. As for classical symbols (`TauCeti.ClassicalSymbol.inclusion`), orders
with a non-integer difference are not comparable. -/
theorem classicalPseudodifferentialOperators_le {m m' : ℝ} (k : ℕ) (hk : m' = m - k) :
    classicalPseudodifferentialOperators (n := n) (M := M) m' ≤
      classicalPseudodifferentialOperators m :=
  fun _ hP ↦ mem_classicalPseudodifferentialOperators_iff.2 ⟨hP.1, fun e he φ ψ ↦
    let ⟨a, ha⟩ := hP.2 e he φ ψ
    ⟨ClassicalSymbol.inclusion k hk a, fun u x ↦ by
      rw [ClassicalSymbol.toSymbol_inclusion, Symbol.coefficient_inclusion, ha]⟩⟩

/-- **The class is local.** A properly supported operator `P` is a classical pseudodifferential
operator of order `m` as soon as, near every compact set `K`, it agrees with one: for every compact
`K` there is a smooth function `g` equal to `1` on `K` such that `u ↦ g · P u` is a classical
pseudodifferential operator of order `m`. Indeed a chart compression of `P` by `φ` and `ψ` only
sees `P u` on the compact set `e⁻¹(supp φ)`. -/
theorem mem_classicalPseudodifferentialOperators_of_forall_mulLeft_comp_mem {m : ℝ}
    {P : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
      C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯} (hP : IsProperlySupported P)
    (h : ∀ K : Set M, IsCompact K → ∃ g : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯,
      EqOn (⇑g) 1 K ∧ LinearMap.mulLeft ℂ g ∘ₗ P ∈ classicalPseudodifferentialOperators m) :
    P ∈ classicalPseudodifferentialOperators m := by
  refine mem_classicalPseudodifferentialOperators_iff.2 ⟨hP, fun e he φ ψ ↦ ?_⟩
  obtain ⟨g, hg1, hgP⟩ := h _ (e.isCompact_symm_image_tsupport φ)
  obtain ⟨a, ha⟩ := (mem_classicalPseudodifferentialOperators_iff.1 hgP).2 e he φ ψ
  exact ⟨a, fun u x ↦ by rw [ha, e.complexChartCompression_mulLeft_comp_of_eqOn_one he hg1]⟩

/-- **Dimension zero.** On a manifold modelled on `ℝ⁰`, every properly supported operator is a
classical pseudodifferential operator of every order: each chart compression is multiplication by
a constant, and on `ℝ⁰` a constant symbol is classical of every order. -/
theorem mem_classicalPseudodifferentialOperators_of_dim_eq_zero (hn : n = 0)
    {P : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
      C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯}
    (hP : IsProperlySupported P) (m : ℝ) : P ∈ classicalPseudodifferentialOperators m := by
  refine mem_classicalPseudodifferentialOperators_iff.2 ⟨hP, fun e he φ ψ ↦ ?_⟩
  set A := e.complexChartCompression he φ ψ P
  obtain ⟨b, hb⟩ := Symbol.isSmoothing_iff.1
    (Symbol.isSmoothing_of_dim_eq_zero hn (Symbol.const (A 1 0 • ContinuousLinearMap.id ℂ ℂ))) m
  refine ⟨ClassicalSymbol.ofIsSmoothing b (Symbol.isSmoothing_of_dim_eq_zero hn b), fun u x ↦ ?_⟩
  subst hn
  -- On `ℝ⁰` the input is the constant `u x`, so the compression multiplies it by `A 1 0`.
  have hu : ContMDiffMap.ofContDiff u (u.smooth ⊤) = u x • 1 := by
    ext y
    simp [Subsingleton.elim y x]
  rw [ClassicalSymbol.toSymbol_ofIsSmoothing, hb, Symbol.quantizeSchwartzValue_const, hu,
    map_smul, ContMDiffMap.complex_smul_apply, Subsingleton.elim x 0]
  simp [mul_comm]

/-- **Membership is decided on compactly supported inputs.** A complex-linear operator `P` is a
classical pseudodifferential operator of order `m` exactly when it is properly supported and, for
every compact set `K`, it agrees on the functions supported in `K` with some classical
pseudodifferential operator `Q` of order `m`, which may depend on `K`. The chart compressions of
`P` only evaluate it on functions supported in the compact sets `e⁻¹(supp ψ)`. -/
theorem mem_classicalPseudodifferentialOperators_iff_forall_isCompact {m : ℝ}
    {P : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
      C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯} :
    P ∈ classicalPseudodifferentialOperators m ↔ IsProperlySupported P ∧
      ∀ K : Set M, IsCompact K → ∃ Q ∈ classicalPseudodifferentialOperators m,
        ∀ f : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯, tsupport f ⊆ K → P f = Q f := by
  refine ⟨fun hP ↦ ⟨hP.1, fun _ _ ↦ ⟨P, hP, fun _ _ ↦ rfl⟩⟩, fun ⟨hP, h⟩ ↦ ?_⟩
  refine mem_classicalPseudodifferentialOperators_iff.2 ⟨hP, fun e he φ ψ ↦ ?_⟩
  obtain ⟨Q, hQ, hPQ⟩ := h _ (e.isCompact_symm_image_tsupport ψ)
  obtain ⟨a, ha⟩ := (mem_classicalPseudodifferentialOperators_iff.1 hQ).2 e he φ ψ
  refine ⟨a, fun u x ↦ ?_⟩
  rw [ha, OpenPartialHomeomorph.complexChartCompression_apply,
    OpenPartialHomeomorph.complexChartCompression_apply,
    hPQ _ (OpenPartialHomeomorph.tsupport_complexCutoffPullback_subset he ψ _)]

/-! ### Locally finite sums of pseudodifferential operators -/

section LocallyFiniteSum

variable {m : ℝ} {ι : Type*}
  {P : ι → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
    C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯}
  {hP : ∀ f, LocallyFinite fun i ↦ Function.support (P i f)} {S : ι → Set M}

/-- **Properly supported locally finite sums of pseudodifferential operators.** Let `Pᵢ` be
classical pseudodifferential operators of order `m` on `M` whose outputs are supported in sets `Sᵢ`
forming a locally finite family. If the locally finite sum `f ↦ ∑ᵢ Pᵢ f` is properly supported,
then it is a classical pseudodifferential operator of order `m`. Proper support of the sum is not
automatic: the `Pᵢ` may see their inputs far from the `Sᵢ`. It holds when each `Pᵢ` only sees its
input near a compact `Sᵢ` (`TauCeti.locallyFiniteSum_mem_classicalPseudodifferentialOperators`), and
also, for instance, when the sum is the difference of two properly supported operators. -/
theorem locallyFiniteSum_mem_classicalPseudodifferentialOperators_of_isProperlySupported
    (hS : LocallyFinite S) (hPm : ∀ i, P i ∈ classicalPseudodifferentialOperators m)
    (hsupp : ∀ i f, tsupport (P i f) ⊆ S i)
    (hprop : IsProperlySupported (ContMDiffMap.locallyFiniteSum P hP)) :
    ContMDiffMap.locallyFiniteSum P hP ∈ classicalPseudodifferentialOperators m := by
  classical
  refine mem_classicalPseudodifferentialOperators_iff.2 ⟨hprop, fun e he φ ψ ↦ ?_⟩
  -- In a chart, only the finitely many `Pᵢ` with `Sᵢ` meeting `e⁻¹(supp φ)` contribute.
  have hK := e.isCompact_symm_image_tsupport φ
  set I := (hS.finite_nonempty_inter_compact hK).toFinset
  choose a ha using fun i ↦ (mem_classicalPseudodifferentialOperators_iff.1 (hPm i)).2 e he φ ψ
  refine ⟨∑ i ∈ I, a i, fun u x ↦ ?_⟩
  rw [ClassicalSymbol.toSymbol_sum, Symbol.quantizeSchwartzValue_sum_left]
  simp only [ha, OpenPartialHomeomorph.complexChartCompression_apply, ← Finset.smul_sum]
  by_cases hx : φ x = 0
  · simp [hx]
  rw [ContMDiffMap.locallyFiniteSum_apply_eq_sum hS hsupp hK _ ⟨x, subset_tsupport _ hx, rfl⟩]

/-- **Locally finite sums of pseudodifferential operators.** Let `Pᵢ` be classical
pseudodifferential operators of order `m` on `M`, and `Sᵢ` compact sets forming a locally finite
family, such that the outputs of `Pᵢ` are supported in `Sᵢ` and `Pᵢ f = 0` whenever `f` vanishes
near `Sᵢ`. Then the locally finite sum `f ↦ ∑ᵢ Pᵢ f` is a classical pseudodifferential operator of
order `m`. -/
theorem locallyFiniteSum_mem_classicalPseudodifferentialOperators (hS : LocallyFinite S)
    (hSc : ∀ i, IsCompact (S i)) (hPm : ∀ i, P i ∈ classicalPseudodifferentialOperators m)
    (hsupp : ∀ i f, tsupport (P i f) ⊆ S i)
    (hloc : ∀ i f, (∀ᶠ y in 𝓝ˢ (S i), f y = 0) → P i f = 0) :
    ContMDiffMap.locallyFiniteSum P hP ∈ classicalPseudodifferentialOperators m :=
  locallyFiniteSum_mem_classicalPseudodifferentialOperators_of_isProperlySupported hS hPm hsupp
    (isProperlySupported_locallyFiniteSum hS hSc hsupp hloc)

end LocallyFiniteSum

/-- **The class is determined on compact sets.** A properly supported operator `P` is a classical
pseudodifferential operator of order `m` as soon as it agrees on every compact set `K` with one:
there is a classical pseudodifferential operator `Q` of order `m` with `P f = Q f` on `K` for
every `f`. Indeed a chart compression of `P` only evaluates its outputs on a compact set. -/
theorem mem_classicalPseudodifferentialOperators_of_forall_isCompact {m : ℝ}
    {P : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
      C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯}
    (hP : IsProperlySupported P)
    (h : ∀ K : Set M, IsCompact K → ∃ Q ∈ classicalPseudodifferentialOperators m,
      ∀ f, ∀ x ∈ K, P f x = Q f x) :
    P ∈ classicalPseudodifferentialOperators m := by
  refine mem_classicalPseudodifferentialOperators_iff.2 ⟨hP, fun e he φ ψ ↦ ?_⟩
  obtain ⟨Q, hQ, hPQ⟩ := h _ (e.isCompact_symm_image_tsupport φ)
  obtain ⟨a, ha⟩ := (mem_classicalPseudodifferentialOperators_iff.1 hQ).2 e he φ ψ
  refine ⟨a, fun u x ↦ ?_⟩
  rw [ha, OpenPartialHomeomorph.complexChartCompression_apply,
    OpenPartialHomeomorph.complexChartCompression_apply]
  by_cases hx : φ x = 0
  · simp [hx]
  · rw [hPQ _ _ ⟨x, subset_tsupport _ hx, rfl⟩]

/-- **Patching classical operators along compact sets.** Let `T` assign to every smooth function `u`
on `M` a function `T u` on `M`, and suppose that on every compact set `K` it is given by a classical
pseudodifferential operator of order `m`: there is such an operator `Q` with `Q u = T u` on `K` for
all `u`. If moreover `T` is properly supported, then `T` is itself a classical pseudodifferential
operator of order `m`. The operators on the different compact sets need not be compatible in any
other way than through `T`. -/
theorem exists_mem_classicalPseudodifferentialOperators_forall_apply_eq {m : ℝ}
    {T : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ → M → ℂ}
    (hT : ∀ K : Set M, IsCompact K → ∃ K' : Set M, IsCompact K' ∧
      (∀ u : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯,
        tsupport u ⊆ K → ∀ x ∉ K', T u x = 0) ∧
        ∀ u, (∀ᶠ y in 𝓝ˢ K', u y = 0) → ∀ x ∈ K, T u x = 0)
    (h : ∀ K : Set M, IsCompact K → ∃ Q ∈ classicalPseudodifferentialOperators m,
      ∀ u, ∀ x ∈ K, Q u x = T u x) :
    ∃ Q ∈ classicalPseudodifferentialOperators m, ∀ u x, Q u x = T u x := by
  have := ChartedSpace.locallyCompactSpace (CoordinateSpace n) M
  -- `T u` is smooth, and `T` is linear, since both hold near and at every point.
  have hsmooth (u : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) :
      ContMDiff 𝓘(ℝ, CoordinateSpace n) 𝓘(ℝ, ℂ) ∞ (T u) := fun x ↦ by
    obtain ⟨K, hK, hKx⟩ := exists_compact_mem_nhds x
    obtain ⟨Q, -, hQ⟩ := h K hK
    exact (Q u).contMDiff.contMDiffAt.congr_of_eventuallyEq
      (Filter.mem_of_superset hKx fun y hy ↦ (hQ u y hy).symm)
  have hadd (u v : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) (x : M) :
      T (u + v) x = T u x + T v x := by
    obtain ⟨Q, -, hQ⟩ := h {x} isCompact_singleton
    simp [← hQ _ x rfl]
  have hsmul (c : ℂ) (u : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) (x : M) :
      T (c • u) x = c * T u x := by
    obtain ⟨Q, -, hQ⟩ := h {x} isCompact_singleton
    simp [← hQ _ x rfl, ContMDiffMap.complex_smul_apply]
  let Q₀ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
      C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ :=
    { toFun u := ⟨T u, hsmooth u⟩
      map_add' u v := ContMDiffMap.ext (hadd u v)
      map_smul' c u := ContMDiffMap.ext fun x ↦ (hsmul c u x).trans
        (ContMDiffMap.complex_smul_apply c ⟨T u, hsmooth u⟩ x).symm }
  refine ⟨Q₀, mem_classicalPseudodifferentialOperators_of_forall_isCompact
    (isProperlySupported_iff.2 fun K hK ↦ ?_) fun K hK ↦ ?_, fun _ _ ↦ rfl⟩
  · obtain ⟨K', hK', hT₁, hT₂⟩ := hT K hK
    exact ⟨K', hK', fun u hu ↦ closure_minimal
      (fun x hx ↦ by_contra fun hxK' ↦ hx (hT₁ u hu x hxK')) hK'.isClosed, hT₂⟩
  · obtain ⟨Q, hQ, hQT⟩ := h K hK
    exact ⟨Q, hQ, fun u x hx ↦ (hQT u x hx).symm⟩

/-! ### Invariance under diffeomorphisms -/

section Diffeomorph

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (CoordinateSpace n) N] [T2Space N]

/-- **Invariance under diffeomorphisms.** Transporting a classical pseudodifferential operator `P`
of order `m` on `M` to `N` along a diffeomorphism `Φ : N → M`, by conjugation
`f ↦ (P (f ∘ Φ⁻¹)) ∘ Φ` with the pullback, gives a classical pseudodifferential operator of order
`m` on `N`. Its chart compression in a chart `e` of `N` is the chart compression of `P` in the
chart `e ∘ Φ⁻¹` of `M` (`OpenPartialHomeomorph.complexChartCompression_conj`). -/
theorem conj_mem_classicalPseudodifferentialOperators [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
    (Φ : N ≃ₘ⟮𝓘(ℝ, CoordinateSpace n), 𝓘(ℝ, CoordinateSpace n)⟯ M) {m : ℝ}
    {P : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
      C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯}
    (hP : P ∈ classicalPseudodifferentialOperators m) :
    Φ.compRightComplexAlgEquiv.toLinearEquiv.conj P ∈ classicalPseudodifferentialOperators m := by
  rw [mem_classicalPseudodifferentialOperators_iff] at hP ⊢
  refine ⟨hP.1.conj Φ, fun e he φ ψ ↦ ?_⟩
  obtain ⟨a, ha⟩ := hP.2 _ (Φ.symm.transOpenPartialHomeomorph_mem_maximalAtlas le_rfl he) φ ψ
  exact ⟨a, fun u x ↦ (ha u x).trans
    (DFunLike.congr_fun (LinearMap.congr_fun (e.complexChartCompression_conj he Φ φ ψ P) _) x).symm⟩

/-- **Invariance under diffeomorphisms.** For a diffeomorphism `Φ : N → M`, an operator `P` on `M`
is a classical pseudodifferential operator of order `m` if and only if its transport
`f ↦ (P (f ∘ Φ⁻¹)) ∘ Φ` to `N` is one. -/
theorem conj_mem_classicalPseudodifferentialOperators_iff
    [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ N]
    (Φ : N ≃ₘ⟮𝓘(ℝ, CoordinateSpace n), 𝓘(ℝ, CoordinateSpace n)⟯ M) {m : ℝ}
    {P : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
      C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯} :
    Φ.compRightComplexAlgEquiv.toLinearEquiv.conj P ∈ classicalPseudodifferentialOperators m ↔
      P ∈ classicalPseudodifferentialOperators m := by
  refine ⟨fun h ↦ ?_, conj_mem_classicalPseudodifferentialOperators Φ⟩
  have h' := conj_mem_classicalPseudodifferentialOperators Φ.symm h
  rwa [← Diffeomorph.compRightComplexAlgEquiv_symm, AlgEquiv.toLinearEquiv_symm,
    LinearEquiv.conj_symm_conj] at h'

end Diffeomorph

/-! ### Multiplication operators -/

section Multiplication

/-- The cutoff `φ · L (g ∘ e⁻¹)` in a chart `e`, for a complex-valued smooth function `g` on `M`
and a real-linear functional `L` on `ℂ`. For `L` the real and the imaginary part, these cutoffs
split `φ · (g ∘ e⁻¹)` (`TauCeti.chartPartCutoff_re_add_im`), so that multiplying an operator by `g`
splits its chart compressions (`TauCeti.complexChartCompression_mulLeft_comp`,
`TauCeti.complexChartCompression_comp_mulLeft`). -/
def chartPartCutoff {e : OpenPartialHomeomorph M (CoordinateSpace n)}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (g : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) (L : ℂ →L[ℝ] ℝ)
    (φ : 𝓓(⟨e.target, e.open_target⟩, ℝ)) : 𝓓(⟨e.target, e.open_target⟩, ℝ) :=
  TestFunction.smulLeftCLMOfContDiffOn (L.contDiff.comp_contDiffOn (contMDiffOn_iff_contDiffOn.1
    (g.contMDiff.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas he)))) φ

omit [T2Space M] in
/-- The cutoff `φ · L (g ∘ e⁻¹)` evaluated at a point of the chart. -/
@[simp]
theorem chartPartCutoff_apply {e : OpenPartialHomeomorph M (CoordinateSpace n)}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (g : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) (L : ℂ →L[ℝ] ℝ)
    (φ : 𝓓(⟨e.target, e.open_target⟩, ℝ)) (y : CoordinateSpace n) :
    chartPartCutoff he g L φ y = L (g (e.symm y)) * φ y :=
  TestFunction.smulLeftCLMOfContDiffOn_apply _ φ y

omit [T2Space M] in
/-- The cutoff `φ · L (g ∘ e⁻¹)` is supported in the support of `φ`, over the support of `g`. -/
theorem tsupport_chartPartCutoff_subset {e : OpenPartialHomeomorph M (CoordinateSpace n)}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (g : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) (L : ℂ →L[ℝ] ℝ)
    (φ : 𝓓(⟨e.target, e.open_target⟩, ℝ)) :
    tsupport (chartPartCutoff he g L φ) ⊆ tsupport φ ∩ e.symm ⁻¹' tsupport g := by
  refine closure_minimal (fun y hy ↦ ?_) ((e.continuousOn_symm.mono
    φ.tsupport_subset).preimage_isClosed_of_isClosed (isClosed_tsupport _) (isClosed_tsupport g))
  rw [Function.mem_support, chartPartCutoff_apply] at hy
  refine ⟨subset_tsupport _ (right_ne_zero_of_mul hy), subset_tsupport _ fun h ↦ hy ?_⟩
  rw [h, map_zero, zero_mul]

omit [T2Space M] in
/-- The cutoffs by the real and imaginary parts of `g` in the chart add up to `φ · (g ∘ e⁻¹)`. -/
theorem chartPartCutoff_re_add_im {e : OpenPartialHomeomorph M (CoordinateSpace n)}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (g : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) (φ : 𝓓(⟨e.target, e.open_target⟩, ℝ))
    (y : CoordinateSpace n) :
    (chartPartCutoff he g Complex.reCLM φ y : ℂ) +
        Complex.I * chartPartCutoff he g Complex.imCLM φ y = φ y * g (e.symm y) := by
  simp only [chartPartCutoff_apply, Complex.reCLM_apply, Complex.imCLM_apply]
  conv_rhs => rw [← Complex.re_add_im (g (e.symm y))]
  push_cast
  ring

/-- **Chart compressions of a product with a function.** In a chart `e`, the compression of `g P`
by `φ` and `ψ` is the compression of `P` by `φ (Re g)` and `ψ` plus `i` times its compression by
`φ (Im g)` and `ψ`, where `g` is read in the chart (`TauCeti.chartPartCutoff`). -/
theorem complexChartCompression_mulLeft_comp {e : OpenPartialHomeomorph M (CoordinateSpace n)}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (g : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) (φ ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ))
    (P : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
      C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯)
    (f : C^∞⟮𝓘(ℝ, CoordinateSpace n), CoordinateSpace n; 𝓘(ℝ, ℂ), ℂ⟯) (y : CoordinateSpace n) :
    e.complexChartCompression he φ ψ (LinearMap.mulLeft ℂ g ∘ₗ P) f y =
      e.complexChartCompression he (chartPartCutoff he g Complex.reCLM φ) ψ P f y +
        Complex.I *
          e.complexChartCompression he (chartPartCutoff he g Complex.imCLM φ) ψ P f y := by
  simp only [OpenPartialHomeomorph.complexChartCompression_apply, LinearMap.comp_apply,
    LinearMap.mulLeft_apply, ContMDiffMap.coe_mul, Pi.mul_apply, Complex.real_smul]
  linear_combination
    -P (e.complexCutoffPullback he ψ f) (e.symm y) * chartPartCutoff_re_add_im he g φ y

/-- **Chart compressions of a composition with a multiplication.** In a chart `e`, the compression
of `u ↦ P (g u)` by `φ` and `ψ` is the compression of `P` by `φ` and `ψ (Re g)` plus `i` times its
compression by `φ` and `ψ (Im g)`, where `g` is read in the chart (`TauCeti.chartPartCutoff`). -/
theorem complexChartCompression_comp_mulLeft {e : OpenPartialHomeomorph M (CoordinateSpace n)}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (g : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) (φ ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ))
    (P : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
      C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯)
    (f : C^∞⟮𝓘(ℝ, CoordinateSpace n), CoordinateSpace n; 𝓘(ℝ, ℂ), ℂ⟯) (y : CoordinateSpace n) :
    e.complexChartCompression he φ ψ (P ∘ₗ LinearMap.mulLeft ℂ g) f y =
      e.complexChartCompression he φ (chartPartCutoff he g Complex.reCLM ψ) P f y +
        Complex.I *
          e.complexChartCompression he φ (chartPartCutoff he g Complex.imCLM ψ) P f y := by
  -- On the manifold, `g` times the pullback by `ψ` is the pullback by `ψ (Re g)` plus `i` times
  -- the pullback by `ψ (Im g)`.
  have key : g * e.complexCutoffPullback he ψ f =
      e.complexCutoffPullback he (chartPartCutoff he g Complex.reCLM ψ) f +
        Complex.I • e.complexCutoffPullback he (chartPartCutoff he g Complex.imCLM ψ) f := by
    ext y
    by_cases hy : y ∈ e.source
    · have h := chartPartCutoff_re_add_im he g ψ (e y)
      rw [e.left_inv hy] at h
      simp only [ContMDiffMap.coe_mul, Pi.mul_apply, ContMDiffMap.coe_add, Pi.add_apply,
        ContMDiffMap.complex_smul_apply,
        OpenPartialHomeomorph.complexCutoffPullback_apply_of_mem he _ _ hy, Complex.real_smul]
      linear_combination -f (e y) * h
    · simp [OpenPartialHomeomorph.complexCutoffPullback_apply_of_notMem he _ _ hy]
  simp only [OpenPartialHomeomorph.complexChartCompression_apply, LinearMap.comp_apply,
    LinearMap.mulLeft_apply, key, map_add, map_smul, ContMDiffMap.coe_add, Pi.add_apply,
    ContMDiffMap.complex_smul_apply, smul_add, Complex.real_smul]
  ring

/-- **The identity in a chart.** The compression of the identity by `φ` and `ψ` in a chart is
multiplication by `φ ψ`, the quantization of the symbol `φ(x) ψ(x)` of order `0`. -/
theorem ClassicalSymbol.quantizeSchwartzValue_ofSpatial_eq_complexChartCompression_id
    {e : OpenPartialHomeomorph M (CoordinateSpace n)}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (φ ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ)) (u : 𝓢(CoordinateSpace n, ℂ)) (x : CoordinateSpace n) :
    quantizeSchwartzValue
      (ClassicalSymbol.ofSpatial
        (fun y ↦ Complex.ofRealCLM (φ y * ψ y) • ContinuousLinearMap.id ℂ ℂ)
        ((Complex.ofRealCLM.contDiff.comp (φ.contDiff.mul ψ.contDiff)).smul
          contDiff_const)).toSymbol.coefficient u x =
      e.complexChartCompression he φ ψ LinearMap.id (ContMDiffMap.ofContDiff u (u.smooth ⊤)) x := by
  rw [ClassicalSymbol.toSymbol_ofSpatial, Symbol.quantizeSchwartzValue_ofSpatial,
    OpenPartialHomeomorph.complexChartCompression_apply, LinearMap.id_apply]
  by_cases hφ : φ x = 0
  · simp [hφ]
  · have hx : x ∈ e.target := φ.tsupport_subset (subset_tsupport _ hφ)
    rw [OpenPartialHomeomorph.complexCutoffPullback_apply_of_mem he _ _ (e.map_target hx),
      e.right_inv hx]
    simp [Complex.real_smul, mul_assoc]

/-- **The identity is a classical pseudodifferential operator of order `0`.** In a chart, its
compression by `φ` and `ψ` is multiplication by `φ ψ`, the quantization of the symbol `φ(x) ψ(x)`
of order `0`
(`TauCeti.ClassicalSymbol.quantizeSchwartzValue_ofSpatial_eq_complexChartCompression_id`). -/
theorem id_mem_classicalPseudodifferentialOperators :
    LinearMap.id ∈ classicalPseudodifferentialOperators (n := n) (M := M) 0 :=
  mem_classicalPseudodifferentialOperators_iff.2 ⟨isProperlySupported_id, fun _ he φ ψ ↦
    ⟨_, ClassicalSymbol.quantizeSchwartzValue_ofSpatial_eq_complexChartCompression_id he φ ψ⟩⟩

/-- **Multiplication on the left.** If `P` is a classical pseudodifferential operator of order
`m`, then so is `u ↦ g · P u` for every complex-valued smooth function `g`. In a chart, the
compression of `g P` by `φ` and `ψ` is the sum of the compressions of `P` by `φ (Re g)` and `ψ`,
and by `φ (Im g)` and `ψ` times `i`, where `g` is read in the chart. -/
theorem mulLeft_comp_mem_classicalPseudodifferentialOperators {m : ℝ}
    {P : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
      C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯}
    (hP : P ∈ classicalPseudodifferentialOperators m)
    (g : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) :
    LinearMap.mulLeft ℂ g ∘ₗ P ∈ classicalPseudodifferentialOperators m := by
  refine mem_classicalPseudodifferentialOperators_iff.2 ⟨hP.1.mulLeft_comp g, fun e he φ ψ ↦ ?_⟩
  obtain ⟨a₁, ha₁⟩ := hP.2 e he (chartPartCutoff he g Complex.reCLM φ) ψ
  obtain ⟨a₂, ha₂⟩ := hP.2 e he (chartPartCutoff he g Complex.imCLM φ) ψ
  refine ⟨a₁ + Complex.I • a₂, fun u x ↦ ?_⟩
  rw [ClassicalSymbol.quantizeSchwartzValue_toSymbol_add,
    ClassicalSymbol.quantizeSchwartzValue_toSymbol_smul, ha₁, ha₂, smul_eq_mul,
    complexChartCompression_mulLeft_comp]

/-- **Multiplication on the right.** If `P` is a classical pseudodifferential operator of order
`m`, then so is `u ↦ P (g u)` for every complex-valued smooth function `g`. In a chart, the
compression of `P g` by `φ` and `ψ` is the sum of the compressions of `P` by `φ` and `ψ (Re g)`,
and by `φ` and `ψ (Im g)` times `i`, where `g` is read in the chart. -/
theorem comp_mulLeft_mem_classicalPseudodifferentialOperators {m : ℝ}
    {P : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
      C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯}
    (hP : P ∈ classicalPseudodifferentialOperators m)
    (g : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) :
    P ∘ₗ LinearMap.mulLeft ℂ g ∈ classicalPseudodifferentialOperators m := by
  refine mem_classicalPseudodifferentialOperators_iff.2 ⟨hP.1.comp_mulLeft g, fun e he φ ψ ↦ ?_⟩
  obtain ⟨a₁, ha₁⟩ := hP.2 e he φ (chartPartCutoff he g Complex.reCLM ψ)
  obtain ⟨a₂, ha₂⟩ := hP.2 e he φ (chartPartCutoff he g Complex.imCLM ψ)
  refine ⟨a₁ + Complex.I • a₂, fun u x ↦ ?_⟩
  rw [ClassicalSymbol.quantizeSchwartzValue_toSymbol_add,
    ClassicalSymbol.quantizeSchwartzValue_toSymbol_smul, ha₁, ha₂, smul_eq_mul,
    complexChartCompression_comp_mulLeft]

/-- **Multiplication by a smooth function is a classical pseudodifferential operator of order
`0`.** -/
theorem mulLeft_mem_classicalPseudodifferentialOperators
    (g : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) :
    LinearMap.mulLeft ℂ g ∈ classicalPseudodifferentialOperators (n := n) (M := M) 0 := by
  simpa using mulLeft_comp_mem_classicalPseudodifferentialOperators
    id_mem_classicalPseudodifferentialOperators g

end Multiplication

/-! ### Differential operators -/

/-- **Differential operators on manifolds are quantizations in charts.** For a differential
operator `D` of order at most `m` on the real-valued smooth functions on `M`, in Grothendieck's
sense, the chart compression of its complexification by `φ` and `ψ` agrees on Schwartz functions
with the quantization of the polynomial symbol of the chart compression of `D`
(`TauCeti.ClassicalSymbol.ofDifferentialOperator`). -/
theorem ClassicalSymbol.quantizeSchwartzValue_ofDifferentialOperator_eq_complexChartCompression
    {e : OpenPartialHomeomorph M (CoordinateSpace n)}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (φ ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ)) {m : ℕ}
    (D : differentialOperators ℝ C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯
      C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯ C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯ m)
    (u : 𝓢(CoordinateSpace n, ℂ)) (x : CoordinateSpace n) :
    quantizeSchwartzValue (ClassicalSymbol.ofDifferentialOperator ℂ
        (e.chartCompressionDifferentialOperators he φ ψ m D)).toSymbol.coefficient u x =
      e.complexChartCompression he φ ψ (ContMDiffMap.complexifyLinearMap D.val)
        (ContMDiffMap.ofContDiff u (u.smooth ⊤)) x := by
  rw [ClassicalSymbol.quantizeSchwartzValue_ofDifferentialOperator_chartCompression]
  -- The real and imaginary parts of `u` as smooth functions, in the form in which they enter
  -- the compression of `D`; both sides evaluate to `(u y).re` (resp. `(u y).im`). The right-hand
  -- sides are anonymous constructors, which elaborate to bare subtypes that no simp lemma
  -- evaluates, so `rfl` unfolds their coercions to `fun y ↦ (u y).re` (resp. `.im`).
  have hre : (ContMDiffMap.ofContDiff u (u.smooth ⊤) :
      C^∞⟮𝓘(ℝ, CoordinateSpace n), CoordinateSpace n; 𝓘(ℝ, ℂ), ℂ⟯).re =
      ⟨fun y ↦ (u y).re, (Complex.reCLM.contDiff.comp (u.smooth ⊤)).contMDiff⟩ := by
    ext y
    simp only [ContMDiffMap.re_apply, ContMDiffMap.coe_ofContDiff]
    rfl
  have him : (ContMDiffMap.ofContDiff u (u.smooth ⊤) :
      C^∞⟮𝓘(ℝ, CoordinateSpace n), CoordinateSpace n; 𝓘(ℝ, ℂ), ℂ⟯).im =
      ⟨fun y ↦ (u y).im, (Complex.imCLM.contDiff.comp (u.smooth ⊤)).contMDiff⟩ := by
    ext y
    simp only [ContMDiffMap.im_apply, ContMDiffMap.coe_ofContDiff]
    rfl
  rw [OpenPartialHomeomorph.complexChartCompression_complexifyLinearMap,
    ContMDiffMap.complexifyLinearMap_apply]
  simp only [ContMDiffMap.coe_add, Pi.add_apply, ContMDiffMap.complex_smul_apply,
    ContMDiffMap.ofReal_apply, OpenPartialHomeomorph.chartCompression_apply]
  rw [hre, him]
  push_cast
  ring

/-- **The complexification of a differential operator is local.** If `D` is a differential
operator on the real-valued smooth functions on `M`, in Grothendieck's sense, and the
complex-valued smooth function `f` vanishes near `x`, then the complexification of `D` sends `f`
to a function vanishing at `x`. -/
theorem complexifyLinearMap_apply_eq_zero_of_mem_differentialOperators
    [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] {m : ℕ}
    {D : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯ →ₗ[ℝ] C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯}
    (hD : D ∈ differentialOperators ℝ C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯
      C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯ C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯ m)
    {f : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯} {x : M} (hf : ∀ᶠ y in 𝓝 x, f y = 0) :
    ContMDiffMap.complexifyLinearMap D f x = 0 :=
  ContMDiffMap.complexifyLinearMap_apply_eq_zero (fun g hg ↦ by
    simpa using differentialOperators_apply_eq_of_eventuallyEq hD (g := 0) hg) hf

open OpenPartialHomeomorph in
/-- **A differential operator on a function pulled back from a chart.** Let `w` be a Schwartz
function on `ℝⁿ` and `θ` a cutoff in the target of a chart `e` with `θ = 1` on the support of `w`.
The complexification of a differential operator `D` of order at most `m` sends the function
`(θ w) ∘ e` on `M`, extended by `0`, to the pullback `(θ · Op(a) w) ∘ e` of the quantization of
the symbol `a` of the chart compression of `D` by `θ`
(`TauCeti.ClassicalSymbol.ofDifferentialOperator`). -/
theorem complexifyLinearMap_complexCutoffPullback_eq_quantizeSchwartzValue
    [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] {e : OpenPartialHomeomorph M (CoordinateSpace n)}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M) {m : ℕ}
    (D : differentialOperators ℝ C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯
      C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯ C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯ m)
    {θ : 𝓓(⟨e.target, e.open_target⟩, ℝ)} {w : 𝓢(CoordinateSpace n, ℂ)}
    (hθw : ∀ y ∈ tsupport w, θ y = 1) :
    ContMDiffMap.complexifyLinearMap D.val
        (e.complexCutoffPullback he θ (ContMDiffMap.ofContDiff w (w.smooth ⊤))) =
      e.complexCutoffPullback he θ (ContMDiffMap.ofContDiff
        (quantizeSchwartzValue (ClassicalSymbol.ofDifferentialOperator ℂ
          (e.chartCompressionDifferentialOperators he θ θ m D)).toSymbol.coefficient w)
        (Symbol.contDiff_quantizeSchwartzValue _ w)) := by
  set g := e.complexCutoffPullback he θ (ContMDiffMap.ofContDiff w (w.smooth ⊤))
  -- In the chart, `Op(a) w` is the chart compression `θ · (P g) ∘ e⁻¹`.
  have hq (y : CoordinateSpace n) :
      quantizeSchwartzValue (ClassicalSymbol.ofDifferentialOperator ℂ
        (e.chartCompressionDifferentialOperators he θ θ m D)).toSymbol.coefficient w y =
          θ y • ContMDiffMap.complexifyLinearMap D.val g (e.symm y) := by
    rw [ClassicalSymbol.quantizeSchwartzValue_ofDifferentialOperator_eq_complexChartCompression,
      complexChartCompression_apply]
  have hwt : tsupport w ⊆ e.target := fun y hy ↦
    θ.tsupport_subset (subset_tsupport _ (by simp [hθw y hy]))
  -- Away from `e⁻¹(supp w)`, `g` vanishes nearby, so `P g` vanishes by locality.
  have hzero (p : M) (hp : p ∉ e.symm '' tsupport w) :
      ContMDiffMap.complexifyLinearMap D.val g p = 0 := by
    refine complexifyLinearMap_apply_eq_zero_of_mem_differentialOperators D.property ?_
    refine notMem_tsupport_iff_eventuallyEq.1 fun hpg ↦ hp ?_
    obtain ⟨y, hy, rfl⟩ := tsupport_complexCutoffPullback_subset_inter he θ _ hpg
    rw [ContMDiffMap.coe_ofContDiff] at hy
    exact ⟨y, hy.2, rfl⟩
  ext p
  by_cases hp : p ∈ e.source
  · rw [complexCutoffPullback_apply_of_mem he _ _ hp, ContMDiffMap.coe_ofContDiff, hq,
      e.left_inv hp, smul_smul]
    by_cases hpw : e p ∈ tsupport w
    · rw [hθw _ hpw, mul_one, one_smul]
    · have h0 := hzero p fun ⟨y, hy, hyp⟩ ↦ hpw (by rw [← hyp, e.right_inv (hwt hy)]; exact hy)
      rw [h0, smul_zero]
  · rw [complexCutoffPullback_apply_of_notMem he _ _ hp]
    exact hzero p fun ⟨y, hy, hyp⟩ ↦ hp (hyp ▸ e.map_target (hwt hy))

/-- **Differential operators are classical pseudodifferential operators.** The complexification of
a differential operator `D` of order at most `m` on the real-valued smooth functions on `M`, in
Grothendieck's sense of iterated commutators with multiplication operators, is a classical
pseudodifferential operator of order `m`. In a chart, its compression is exactly the quantization
of the polynomial symbol of the compression of `D`
(`ClassicalSymbol.quantizeSchwartzValue_ofDifferentialOperator_eq_complexChartCompression`),
whose principal symbol is read from the geometric principal symbol of `D`
(`TauCeti.ClassicalSymbol.coefficient_principal_ofDifferentialOperator_chartCompression`). -/
theorem complexifyLinearMap_mem_classicalPseudodifferentialOperators
    [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] {m : ℕ}
    {D : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯ →ₗ[ℝ] C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯}
    (hD : D ∈ differentialOperators ℝ C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯
      C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯ C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯ m) :
    ContMDiffMap.complexifyLinearMap D ∈
      classicalPseudodifferentialOperators (n := n) (M := M) m := by
  -- Like `D`, its complexification is local, so it is properly supported.
  exact mem_classicalPseudodifferentialOperators_iff.2
    ⟨IsProperlySupported.of_local fun _ _ ↦
      complexifyLinearMap_apply_eq_zero_of_mem_differentialOperators hD,
      fun e he φ ψ ↦ ⟨_,
      ClassicalSymbol.quantizeSchwartzValue_ofDifferentialOperator_eq_complexChartCompression he φ
        ψ ⟨D, hD⟩⟩⟩

/-- **Complex differential operators are classical pseudodifferential operators.** A
complex-linear operator `Q` on the complex-valued smooth functions on `M` which is a differential
operator of order at most `m` in Grothendieck's sense, for commutators with multiplication by
complex-valued smooth functions, is a classical pseudodifferential operator of order `m`. This
extends `TauCeti.complexifyLinearMap_mem_classicalPseudodifferentialOperators` from
complexifications of real differential operators to all complex ones. -/
theorem mem_classicalPseudodifferentialOperators_of_mem_differentialOperators
    [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] {m : ℕ}
    {Q : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
      C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯}
    (hQ : Q ∈ differentialOperators ℂ C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯
      C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯
      m) :
    Q ∈ classicalPseudodifferentialOperators (n := n) (M := M) m := by
  -- `Q = A + i B` for the complexifications of the real differential operators `A u = Re (Q u)`
  -- and `B u = Im (Q u)`.
  rw [← ContMDiffMap.complexifyLinearMap_re_comp_add_I_smul_complexifyLinearMap_im_comp Q]
  exact add_mem (complexifyLinearMap_mem_classicalPseudodifferentialOperators
      (re_comp_restrictScalars_comp_ofReal_mem_differentialOperators hQ))
    (Submodule.smul_mem _ _ (complexifyLinearMap_mem_classicalPseudodifferentialOperators
      (im_comp_restrictScalars_comp_ofReal_mem_differentialOperators hQ)))

end TauCeti

/-! ### The symbol of a chart compression -/

namespace OpenPartialHomeomorph

open TauCeti

variable {n : ℕ} {m : ℝ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] {e : OpenPartialHomeomorph M (CoordinateSpace n)}
  (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
  (φ ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ))

/-- The **symbol of a chart compression**: the classical symbol of order `m` whose quantization is
the compression `u ↦ φ · (P ((ψ u) ∘ e)) ∘ e⁻¹` of a classical pseudodifferential operator `P` of
order `m` to the chart `e`, by cutoffs `φ` and `ψ` with compact supports in the chart target. It is
unique and depends linearly on `P`. -/
def chartCompressionSymbol :
    classicalPseudodifferentialOperators (n := n) (M := M) m →ₗ[ℂ] ClassicalSymbol n ℂ ℂ m where
  toFun P := ((mem_classicalPseudodifferentialOperators_iff.1 P.property).2 e he φ ψ).choose
  map_add' P Q := ClassicalSymbol.ext <| Symbol.ext <|
    Symbol.coefficient_eq_of_forall_quantizeSchwartzValue_eq fun u _ ↦ funext fun x ↦ by
      have h (R : classicalPseudodifferentialOperators (n := n) (M := M) m) :=
        ((mem_classicalPseudodifferentialOperators_iff.1 R.property).2 e he φ ψ).choose_spec u x
      rw [ClassicalSymbol.quantizeSchwartzValue_toSymbol_add, h, h, h]
      simp
  map_smul' c P := ClassicalSymbol.ext <| Symbol.ext <|
    Symbol.coefficient_eq_of_forall_quantizeSchwartzValue_eq fun u _ ↦ funext fun x ↦ by
      have h (R : classicalPseudodifferentialOperators (n := n) (M := M) m) :=
        ((mem_classicalPseudodifferentialOperators_iff.1 R.property).2 e he φ ψ).choose_spec u x
      rw [RingHom.id_apply, ClassicalSymbol.quantizeSchwartzValue_toSymbol_smul, h, h]
      simp

/-- The quantization of the symbol of a chart compression of `P` is the chart compression of `P`. -/
@[simp]
theorem quantizeSchwartzValue_chartCompressionSymbol
    (P : classicalPseudodifferentialOperators (n := n) (M := M) m) (u : 𝓢(CoordinateSpace n, ℂ))
    (x : CoordinateSpace n) :
    quantizeSchwartzValue (e.chartCompressionSymbol he φ ψ P).toSymbol.coefficient u x =
      e.complexChartCompression he φ ψ P.val
        (ContMDiffMap.ofContDiff u (u.smooth ⊤)) x :=
  ((mem_classicalPseudodifferentialOperators_iff.1 P.property).2 e he φ ψ).choose_spec u x

/-- The symbol of the chart compression by `φ` and `ψ` vanishes at the positions where `φ` does. -/
theorem coefficient_chartCompressionSymbol_eq_zero
    (P : classicalPseudodifferentialOperators (n := n) (M := M) m) {x : CoordinateSpace n}
    (hx : φ x = 0) (ξ : CoordinateSpace n) :
    (e.chartCompressionSymbol he φ ψ P).toSymbol.coefficient (x, ξ) = 0 := by
  obtain ⟨C, hC⟩ := (e.chartCompressionSymbol he φ ψ P).toSymbol.exists_norm_coefficient_le {x}
    isCompact_singleton
  exact eq_zero_of_forall_quantizeSchwartzValue_eq_zero (Symbol.continuous_coefficient_slice _ x)
    (hC x rfl) (fun u _ ↦ by simp [hx]) ξ

/-- The symbol of the chart compression of `P` is the only classical symbol whose quantization is
this compression. -/
theorem chartCompressionSymbol_eq_iff
    {P : classicalPseudodifferentialOperators (n := n) (M := M) m} {a : ClassicalSymbol n ℂ ℂ m} :
    e.chartCompressionSymbol he φ ψ P = a ↔
      ∀ (u : 𝓢(CoordinateSpace n, ℂ)) (x : CoordinateSpace n),
        quantizeSchwartzValue a.toSymbol.coefficient u x =
          e.complexChartCompression he φ ψ P.val
            (ContMDiffMap.ofContDiff u (u.smooth ⊤)) x := by
  refine ⟨?_, fun h ↦ ClassicalSymbol.ext <| Symbol.ext <|
    Symbol.coefficient_eq_of_forall_quantizeSchwartzValue_eq fun u _ ↦ funext fun x ↦ ?_⟩
  · rintro rfl u x
    exact quantizeSchwartzValue_chartCompressionSymbol he φ ψ P u x
  · rw [quantizeSchwartzValue_chartCompressionSymbol, h]

/-- The chart compression symbol of `u ↦ g · P u` splits along the real and imaginary parts of `g`
read in the chart. -/
theorem chartCompressionSymbol_mulLeft_comp
    (P : classicalPseudodifferentialOperators (n := n) (M := M) m)
    (g : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) :
    e.chartCompressionSymbol he φ ψ
        ⟨_, mulLeft_comp_mem_classicalPseudodifferentialOperators P.property g⟩ =
      e.chartCompressionSymbol he (chartPartCutoff he g Complex.reCLM φ) ψ P +
        Complex.I • e.chartCompressionSymbol he (chartPartCutoff he g Complex.imCLM φ) ψ P :=
  (chartCompressionSymbol_eq_iff he φ ψ).2 fun u x ↦ by
    rw [ClassicalSymbol.quantizeSchwartzValue_toSymbol_add,
      ClassicalSymbol.quantizeSchwartzValue_toSymbol_smul, smul_eq_mul,
      complexChartCompression_mulLeft_comp]
    simp only [quantizeSchwartzValue_chartCompressionSymbol]

/-- The chart compression symbol of `u ↦ P (g u)` splits along the real and imaginary parts of `g`
read in the chart. -/
theorem chartCompressionSymbol_comp_mulLeft
    (P : classicalPseudodifferentialOperators (n := n) (M := M) m)
    (g : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) :
    e.chartCompressionSymbol he φ ψ
        ⟨_, comp_mulLeft_mem_classicalPseudodifferentialOperators P.property g⟩ =
      e.chartCompressionSymbol he φ (chartPartCutoff he g Complex.reCLM ψ) P +
        Complex.I • e.chartCompressionSymbol he φ (chartPartCutoff he g Complex.imCLM ψ) P :=
  (chartCompressionSymbol_eq_iff he φ ψ).2 fun u x ↦ by
    rw [ClassicalSymbol.quantizeSchwartzValue_toSymbol_add,
      ClassicalSymbol.quantizeSchwartzValue_toSymbol_smul, smul_eq_mul,
      complexChartCompression_comp_mulLeft]
    simp only [quantizeSchwartzValue_chartCompressionSymbol]

/-- Operators whose outputs agree on `e⁻¹(supp φ)`, for all inputs supported in `e⁻¹(supp ψ)`,
have the same chart compression symbol. -/
theorem chartCompressionSymbol_congr
    {P Q : classicalPseudodifferentialOperators (n := n) (M := M) m}
    (h : ∀ f : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯, tsupport f ⊆ e.symm '' tsupport ψ →
      ∀ x ∈ e.symm '' tsupport φ, P.val f x = Q.val f x) :
    e.chartCompressionSymbol he φ ψ P = e.chartCompressionSymbol he φ ψ Q :=
  (chartCompressionSymbol_eq_iff he φ ψ).2 fun u x ↦ by
    rw [quantizeSchwartzValue_chartCompressionSymbol, complexChartCompression_apply,
      complexChartCompression_apply]
    by_cases hx : φ x = 0
    · simp [hx]
    · rw [h _ (tsupport_complexCutoffPullback_subset he ψ _) _ ⟨x, subset_tsupport _ hx, rfl⟩]

end OpenPartialHomeomorph
