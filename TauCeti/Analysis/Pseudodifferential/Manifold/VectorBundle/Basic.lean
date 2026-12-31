/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Section.CutoffFrame
public import TauCeti.Geometry.Manifold.VectorBundle.Section.TestFunction
import TauCeti.Geometry.Manifold.PartitionOfUnity.Compact
import TauCeti.Analysis.Distribution.TestFunction.PartitionOfUnity
import TauCeti.Analysis.Pseudodifferential.Manifold.Composition
import TauCeti.Geometry.Manifold.VectorBundle.Section.CutoffFrame.Square
import TauCeti.Geometry.Manifold.PartitionOfUnity.Complex
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Topology.LocallyFinite.Basic

/-!
# Classical pseudodifferential operators between vector bundles

Let `M` be a manifold modelled on `ℝⁿ` and let `E`, `F` be smooth complex vector bundles over `M`
with model fibres `V` and `W`. This file defines the classical pseudodifferential operators of
order `m` from the smooth sections of `E` to those of `F`
(`TauCeti.sectionClassicalPseudodifferentialOperators`), following Hörmander (III, §18.1): an
operator between bundles is pseudodifferential when all its matrix entries in local frames are
scalar pseudodifferential operators.

The matrix entries are read with cut-off frames
(`TauCeti.Geometry.Manifold.VectorBundle.Section.CutoffFrame`). For a trivialization `t` of `E` in
its atlas, a real smooth function `ψ` supported in its base set and a vector `v ∈ V`, the
**cut-off frame section** `x ↦ ψ(x) t⁻¹ₓ v` is a smooth section of `E`
(`Bundle.Trivialization.cutoffFrameSection`). For a trivialization `t'` of `F`, a function `χ`
supported in its base set and a complex-linear functional `ℓ` on `W`, the **cut-off frame
coefficient** of a section `h` of `F` is the smooth function `x ↦ χ(x) ℓ(t'ₓ (h x))`
(`Bundle.Trivialization.cutoffFrameCoeff`). The corresponding **entry** of an operator
`P : Γ(E) → Γ(F)` is the scalar operator

`f ↦ χ · ℓ(t' (P (f · ψ t⁻¹ v)))`

on the complex-valued smooth functions on `M` (`TauCeti.sectionEntry`). Then `P` is a classical
pseudodifferential operator of order `m` when it is properly supported
(`TauCeti.IsSectionProperlySupported`) and all its entries are classical pseudodifferential
operators of order `m` on `M` (`TauCeti.classicalPseudodifferentialOperators`).

The supports of `ψ` and `χ` may lie in different, even disjoint, base sets. So the definition
controls `P` between distant points as well, through the scalar class, which itself sees the part
of an operator between distant points through charts of its maximal atlas whose domain has two
components. A definition testing `P` only in a single frame over each chart would leave this part
of `P` unconstrained.

In a chart `e` over whose source both bundles are trivialized, the entries assemble into the
matrix-valued chart compression of `P`: on Schwartz functions `u : ℝⁿ → V`, the operator

`u ↦ φ · t' (P (t⁻¹ ((ψ u) ∘ e))) ∘ e⁻¹`

is the quantization `Op(a)` of a classical symbol `a` of order `m` with values in `V →L[ℂ] W`
(`TauCeti.exists_quantizeSchwartzValue_eq_apply_chartCutoffSection`), where
`t⁻¹ ((ψ u) ∘ e)` is the chart cut-off section `Bundle.Trivialization.chartCutoffSection`. This
is the local description of a pseudodifferential operator between bundles in Taylor (Lecture I,
§8) and Melrose (§5.3).

The class is closed under composition: if the middle bundle `F` has finite-dimensional fibre,
`P : Γ(E) → Γ(F)` has order `m` and `R : Γ(F) → Γ(G)` has order `m'`, then `R ∘ P` has order
`m' + m` (`TauCeti.comp_mem_sectionClassicalPseudodifferentialOperators`). On the sections
supported in a compact set `K`, the outputs of `P` are supported in a compact set `K'`, and over
`K'` they expand in finitely many cut-off frames `gᵢ tᵢ⁻¹ bⱼ` of `F` with `∑ᵢ gᵢ² = 1`
(`ContMDiffSection.eq_sum_cutoffFrameCoeff_smul_cutoffFrameSection`). So on functions supported
in `K` each entry of `R ∘ P` is a finite sum of compositions of an entry of `R` with an entry of
`P`, and these have order `m' + m` by the scalar composition theorem
(`TauCeti.comp_mem_classicalPseudodifferentialOperators`). Agreement on compactly supported inputs
suffices, since the chart compressions only see such inputs
(`TauCeti.mem_classicalPseudodifferentialOperators_iff_forall_isCompact`).

More generally than the entries, reading `P` along any smooth section `s` of `E` gives a classical
pseudodifferential operator `f ↦ χ · ℓ(t' (P (f · s)))` of order `m`
(`TauCeti.cutoffFrameCoeff_comp_comp_toSpanSingleton_mem_classicalPseudodifferentialOperators`):
near a compact set, `s` is a finite sum of cut-off frame sections with smooth coefficients.

## Main definitions

* `TauCeti.sectionEntry`: the matrix entry `f ↦ χ ℓ(t' (P (f ψ t⁻¹ v)))` of an operator.
* `TauCeti.IsSectionProperlySupported`: proper support of an operator between bundles.
* `TauCeti.IsSectionProperlySupportedAlong`: the same condition for an operator whose inputs are
  only mapped linearly to smooth sections, which also covers operators on compactly supported
  sections.
* `TauCeti.sectionClassicalPseudodifferentialOperators m`: the classical pseudodifferential
  operators of order `m` from `Γ(E)` to `Γ(F)`, a complex submodule.
* `TauCeti.sectionClassicalPseudodifferentialOperators.entry`: the matrix entry as a linear map from
  the operators of order `m` between bundles to those on functions.

## Main results

* `TauCeti.IsSectionProperlySupported.exists_isCompact_forall_eqOn`: near a compact set, a properly
  supported operator only sees its input on a compact set.
* `TauCeti.IsSectionProperlySupported.exists_hasCompactSupport_smul_comp_comp_smul_eq`: for a
  compactly supported `f`, there is a compactly supported `θ` with `f P θ = f P`.
* `TauCeti.isSectionProperlySupported_smul_comp_comp_smul`: compressions `s ↦ f · P (g s)` by
  compactly supported functions are properly supported.
* `IsSectionProperlySupported.locallyFinite_setOf_mem_union_and_smul_comp_comp_smul_ne_zero`:
  the nonzero pieces `gᵢ Q gⱼ` of a properly supported operator along a locally finite family are
  locally finite.
* `TauCeti.cutoffFrameCoeff_map_smul_eq_sum_sectionEntry`: a cut-off frame coefficient of
  `P (Ψ u)` is a sum of matrix entries of `P` applied to cut-off frame coefficients of `u`.
* `TauCeti.sectionClassicalPseudodifferentialOperators_le`: an operator of order `m - k`, `k ∈ ℕ`,
  has order `m`.
* `TauCeti.mem_sectionClassicalPseudodifferentialOperators_of_mem_differentialOperators`: a
  differential operator of order at most `m` between the bundles, in Grothendieck's sense for
  commutators with complex-valued smooth functions, is a classical pseudodifferential operator of
  order `m`, since its matrix entries are differential operators of order at most `m`
  (`TauCeti.sectionEntry_mem_differentialOperators`). The entries of the iterated commutators of
  the operator with multiplication by a function are the iterated commutators of its entries
  (`TauCeti.sectionEntry_smulCommutator_pow`).
* `TauCeti.mem_sectionClassicalPseudodifferentialOperators_zero_of_map_smul`: in particular an
  operator which is linear over the complex-valued smooth functions, that is, a smooth bundle map,
  has order `0`; so does the identity, and so does the inverse of such an invertible operator
  (`TauCeti.symm_mem_sectionClassicalPseudodifferentialOperators_zero_of_map_smul`).
* `TauCeti.mem_sectionClassicalPseudodifferentialOperators_zero_of_apply_eq` and
  `TauCeti.symm_mem_sectionClassicalPseudodifferentialOperators_zero_of_apply_eq`: an operator
  acting fibrewise by linear maps `Φ x : E x → F x`, and the inverse of such an invertible
  operator, have order `0`.
* `TauCeti.mem_sectionClassicalPseudodifferentialOperators_of_dim_eq_zero`: over a manifold of
  dimension `0`, every properly supported operator has every order.
* `TauCeti.smul_mem_sectionClassicalPseudodifferentialOperators` and
  `TauCeti.comp_smul_mem_sectionClassicalPseudodifferentialOperators`: multiplying an operator of
  order `m` by a smooth function on either side gives an operator of order `m`.
* `TauCeti.mem_sectionClassicalPseudodifferentialOperators_of_forall_smul_mem`: membership is
  local, decided by the operators `s ↦ g · P s` for smooth `g` equal to `1` on compact sets.
* `TauCeti.exists_mem_sectionClassicalPseudodifferentialOperators_forall_apply_eq`: a properly
  supported family of sections `T s` given over every compact set by an operator of order `m` is
  given by a single one.
* `toSpanSingleton_comp_comp_cutoffFrameCoeff_mem_sectionClassicalPseudodifferentialOperators`:
  a scalar classical pseudodifferential operator tensored with a cut-off frame coefficient of `E`
  and a smooth section of `F` is a classical pseudodifferential operator between bundles.
* `TauCeti.exists_quantizeSchwartzValue_eq_apply_chartCutoffSection`: in a chart over which both
  bundles are trivial, the compression of an operator of order `m` is the quantization of a
  classical symbol of order `m` with values in `V →L[ℂ] W`.
* `TauCeti.exists_hasNearDiagonalKernel_of_quantizeSchwartzValue_eq_apply_chartCutoffSection`,
  `TauCeti.hasCompactSpatialSupport_of_quantizeSchwartzValue_eq_apply_chartCutoffSection`: the
  symbol of such a chart compression has kernel supported near the diagonal and compact spatial
  support.
* `TauCeti.comp_mem_sectionClassicalPseudodifferentialOperators`: the composition of operators of
  orders `m'` and `m` between bundles, through a middle bundle with finite-dimensional fibre, has
  order `m' + m`.
* `TauCeti.conj_mem_sectionClassicalPseudodifferentialOperators`: conjugating by a linear
  isomorphism `G` with `G` and `G⁻¹` of order `0` preserves the order.
* `TauCeti.cutoffFrameCoeff_comp_comp_toSpanSingleton_mem_classicalPseudodifferentialOperators`:
  reading an operator of order `m` along an arbitrary smooth section `s`,
  `f ↦ χ · ℓ(t' (P (f · s)))`, gives a classical pseudodifferential operator of order `m`; the
  entries are the case of cut-off frame sections.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, §18.1
  (pseudodifferential operators on manifolds and between sections of vector bundles).
* M. Taylor, *Pseudodifferential Operators: Four Lectures at MSRI* (2008), Lecture I, §8.
* R. Melrose, *Introduction to Microlocal Analysis*, §5.3.
-/

public section

noncomputable section

open Bundle Filter Set TauCeti
open scoped ContDiff Distributions Manifold SchwartzMap Topology

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℝ (E x)] [∀ x, Module ℂ (E x)] [∀ x, TopologicalSpace (E x)] [FiberBundle V E]
  [VectorBundle ℝ V E] [VectorBundle ℂ V E]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, AddCommGroup (F x)]
  [∀ x, Module ℝ (F x)] [∀ x, Module ℂ (F x)] [∀ x, TopologicalSpace (F x)] [FiberBundle W F]
  [VectorBundle ℝ W F] [VectorBundle ℂ W F]

namespace TauCeti

/-! ### Properly supported operators between bundles -/

section ProperSupport

/-- Let `X` be a complex vector space of inputs with a linear map `j` to the smooth sections of `E`.
An operator `A` from `X` to the smooth sections of `F` is **properly supported along `j`** when for
every compact set `K` there is a compact set `K'` such that `A s` is supported in `K'` whenever
`j s` is supported in `K`, and `A s` vanishes on `K` whenever `j s` vanishes on a neighbourhood of
`K'`. With `j` the identity this is `TauCeti.IsSectionProperlySupported`; with `j` the inclusion of
the compactly supported sections it is proper support of an operator defined only on those. -/
def IsSectionProperlySupportedAlong {X : Type*} [AddCommMonoid X] [Module ℂ X]
    (j : X →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯)
    (A : X →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯) : Prop :=
  ∀ K : Set M, IsCompact K → ∃ K' : Set M, IsCompact K' ∧
    (∀ s, (j s).tsupport ⊆ K → (A s).tsupport ⊆ K') ∧
      ∀ s, (∀ᶠ y in 𝓝ˢ K', j s y = 0) → ∀ x ∈ K, A s x = 0

section Along

variable {X : Type*} [AddCommMonoid X] [Module ℂ X]
  {j : X →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}
  {A B : X →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}

theorem isSectionProperlySupportedAlong_iff :
    IsSectionProperlySupportedAlong j A ↔ ∀ K : Set M, IsCompact K → ∃ K' : Set M, IsCompact K' ∧
      (∀ s, (j s).tsupport ⊆ K → (A s).tsupport ⊆ K') ∧
        ∀ s, (∀ᶠ y in 𝓝ˢ K', j s y = 0) → ∀ x ∈ K, A s x = 0 :=
  Iff.rfl

theorem isSectionProperlySupportedAlong_zero :
    IsSectionProperlySupportedAlong j (0 : X →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯) :=
  fun K hK ↦ ⟨K, hK, fun _ _ ↦ by simp [ContMDiffSection.tsupport_zero], fun _ _ _ _ ↦ by simp⟩

theorem IsSectionProperlySupportedAlong.add (hA : IsSectionProperlySupportedAlong j A)
    (hB : IsSectionProperlySupportedAlong j B) : IsSectionProperlySupportedAlong j (A + B) := by
  intro K hK
  obtain ⟨K₁, hK₁, hA₁, hA₂⟩ := hA K hK
  obtain ⟨K₂, hK₂, hB₁, hB₂⟩ := hB K hK
  refine ⟨K₁ ∪ K₂, hK₁.union hK₂, fun s hs ↦ ?_, fun s hs x hx ↦ ?_⟩
  · rw [LinearMap.add_apply]
    exact (ContMDiffSection.tsupport_add_subset _ _).trans
      (union_subset_union (hA₁ s hs) (hB₁ s hs))
  · rw [LinearMap.add_apply, ContMDiffSection.coe_add, Pi.add_apply,
      hA₂ s (hs.filter_mono (nhdsSet_mono subset_union_left)) x hx,
      hB₂ s (hs.filter_mono (nhdsSet_mono subset_union_right)) x hx, add_zero]

/-- Multiplying an operator properly supported along `j` on the left by a complex-valued smooth
function `g` gives an operator properly supported along `j`. -/
theorem IsSectionProperlySupportedAlong.smul_left (hA : IsSectionProperlySupportedAlong j A)
    (g : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) :
    IsSectionProperlySupportedAlong j (g • A) := by
  intro K hK
  obtain ⟨K', hK', hA₁, hA₂⟩ := hA K hK
  refine ⟨K', hK', fun s hs ↦ ?_, fun s hs x hx ↦ ?_⟩
  · rw [LinearMap.smul_apply]
    exact (ContMDiffSection.tsupport_smul_function_subset_of_normedAlgebra g (A s)).trans
      (inter_subset_right.trans (hA₁ s hs))
  · simp [hA₂ s hs x hx]

theorem IsSectionProperlySupportedAlong.smul (hA : IsSectionProperlySupportedAlong j A) (c : ℂ) :
    IsSectionProperlySupportedAlong j (c • A) := by
  have hc : c • A = (ContMDiffMap.const c : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) • A :=
    LinearMap.ext fun s ↦ (ContMDiffSection.const_smul_of_normedAlgebra c (A s)).symm
  rw [hc]
  exact hA.smul_left _

theorem IsSectionProperlySupportedAlong.sub (hA : IsSectionProperlySupportedAlong j A)
    (hB : IsSectionProperlySupportedAlong j B) : IsSectionProperlySupportedAlong j (A - B) := by
  simpa [sub_eq_add_neg] using hA.add (hB.smul (-1))

end Along

/-- An operator `P` from the smooth sections of `E` to those of `F` is **properly supported** when
for every compact set `K` there is a compact set `K'` such that `P s` is supported in `K'` whenever
`s` is supported in `K`, and `P s` vanishes on `K` whenever `s` vanishes on a neighbourhood of
`K'`. This is `TauCeti.IsProperlySupported` for operators between bundles. -/
def IsSectionProperlySupported
    (P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯) :
    Prop :=
  IsSectionProperlySupportedAlong LinearMap.id P

variable {P Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}

theorem isSectionProperlySupported_iff :
    IsSectionProperlySupported P ↔ ∀ K : Set M, IsCompact K → ∃ K' : Set M, IsCompact K' ∧
      (∀ s : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯, s.tsupport ⊆ K → (P s).tsupport ⊆ K') ∧
        ∀ s : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯,
          (∀ᶠ y in 𝓝ˢ K', s y = 0) → ∀ x ∈ K, P s x = 0 :=
  Iff.rfl

/-- Proper support is proper support along the identity, so the lemmas about
`TauCeti.IsSectionProperlySupportedAlong` apply to properly supported operators. -/
theorem isSectionProperlySupported_iff_along :
    IsSectionProperlySupported P ↔ IsSectionProperlySupportedAlong LinearMap.id P :=
  Iff.rfl

theorem isSectionProperlySupported_zero :
    IsSectionProperlySupported (0 : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ]
      Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯) :=
  isSectionProperlySupportedAlong_zero

theorem isSectionProperlySupported_id :
    IsSectionProperlySupported (LinearMap.id : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ]
      Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) :=
  fun K hK ↦ ⟨K, hK, fun _ hs ↦ hs, fun _ hs x hx ↦ hs.self_of_nhdsSet x hx⟩

theorem IsSectionProperlySupported.add (hP : IsSectionProperlySupported P)
    (hQ : IsSectionProperlySupported Q) : IsSectionProperlySupported (P + Q) :=
  IsSectionProperlySupportedAlong.add hP hQ

/-- Multiplying a properly supported operator between bundles on the left by a complex-valued
smooth function `g` gives a properly supported operator. -/
theorem IsSectionProperlySupported.smul_left (hP : IsSectionProperlySupported P)
    (g : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) : IsSectionProperlySupported (g • P) :=
  IsSectionProperlySupportedAlong.smul_left hP g

theorem IsSectionProperlySupported.smul (hP : IsSectionProperlySupported P) (c : ℂ) :
    IsSectionProperlySupported (c • P) :=
  IsSectionProperlySupportedAlong.smul hP c

theorem IsSectionProperlySupported.sub (hP : IsSectionProperlySupported P)
    (hQ : IsSectionProperlySupported Q) : IsSectionProperlySupported (P - Q) :=
  IsSectionProperlySupportedAlong.sub hP hQ

/-- **Compressions by compactly supported functions are properly supported.** For complex-valued
smooth functions `f` and `g` with compact supports, the operator `s ↦ f · P (g s)` is properly
supported, whatever `P` is, with `K' = supp f ∪ supp g`. This is
`TauCeti.isProperlySupported_mulLeft_comp_comp_mulLeft` for operators between bundles. -/
theorem isSectionProperlySupported_smul_comp_comp_smul
    {f g : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯} (hf : HasCompactSupport f)
    (hg : HasCompactSupport g)
    (P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯) :
    IsSectionProperlySupported (f • (P ∘ₗ (g • LinearMap.id))) :=
  isSectionProperlySupported_iff.2 fun _ _ ↦ ⟨tsupport f ∪ tsupport g,
    hf.isCompact.union hg.isCompact, fun s _ ↦
    (ContMDiffSection.tsupport_smul_function_subset_of_normedAlgebra f _).trans
      (inter_subset_left.trans subset_union_left), fun s hs x _ ↦ by
    -- `g s = 0`, since `s` vanishes near the support of `g`.
    have hgs : g • s = 0 := by
      ext y
      rw [ContMDiffSection.smul_apply_of_normedAlgebra]
      by_cases hy : y ∈ tsupport g
      · simp [hs.self_of_nhdsSet y (subset_union_right hy)]
      · simp [image_eq_zero_of_notMem_tsupport hy]
    simp [hgs]⟩

/-- **A properly supported operator between bundles only sees its input on a compact set.** For a
properly supported operator `P` and a compact set `K`, there is a compact set `K'` such that `P u`
and `P v` agree on `K` whenever the sections `u` and `v` agree on `K'`. This is
`TauCeti.IsProperlySupported.exists_isCompact_forall_eqOn` for operators between bundles. -/
theorem IsSectionProperlySupported.exists_isCompact_forall_eqOn
    (hP : IsSectionProperlySupported P) {K : Set M} (hK : IsCompact K) :
    ∃ K' : Set M, IsCompact K' ∧ ∀ u v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯,
      (∀ x ∈ K', u x = v x) → ∀ x ∈ K, P u x = P v x := by
  have := ChartedSpace.locallyCompactSpace (CoordinateSpace n) M
  obtain ⟨K₁, hK₁, -, hP₂⟩ := hP K hK
  -- `u - v` vanishes on the interior of `K'`, a neighbourhood of `K₁`.
  obtain ⟨K', hK', hK₁K'⟩ := exists_compact_superset hK₁
  refine ⟨K', hK', fun u v huv x hx ↦ ?_⟩
  have h := hP₂ (u - v) (Filter.mem_of_superset (isOpen_interior.mem_nhdsSet.2 hK₁K')
    fun y hy ↦ by simp [huv y (interior_subset hy)]) x hx
  simpa [sub_eq_zero] using h

/-- **Composition.** A properly supported operator between bundles composed with an operator
properly supported along `j` is properly supported along `j`. -/
theorem IsSectionProperlySupported.comp_along {U : Type*} [NormedAddCommGroup U] [NormedSpace ℂ U]
    {G : M → Type*} [TopologicalSpace (TotalSpace U G)] [∀ x, AddCommGroup (G x)]
    [∀ x, Module ℝ (G x)] [∀ x, Module ℂ (G x)] [∀ x, TopologicalSpace (G x)] [FiberBundle U G]
    [VectorBundle ℝ U G] [VectorBundle ℂ U G]
    {R : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); U, G⟯}
    {X : Type*} [AddCommMonoid X] [Module ℂ X] {j : X →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}
    {A : X →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
    (hR : IsSectionProperlySupported R) (hA : IsSectionProperlySupportedAlong j A) :
    IsSectionProperlySupportedAlong j (R ∘ₗ A) := by
  have := ChartedSpace.locallyCompactSpace (CoordinateSpace n) M
  intro K hK
  obtain ⟨K₁, hK₁, hA₁, -⟩ := hA K hK
  obtain ⟨K₂, hK₂, hR₁, -⟩ := hR K₁ hK₁
  obtain ⟨K₃, hK₃, -, hR₂⟩ := hR K hK
  obtain ⟨L, hL, hK₃L⟩ := exists_compact_superset hK₃
  obtain ⟨K₄, hK₄, -, hA₂⟩ := hA L hL
  refine ⟨K₂ ∪ K₄, hK₂.union hK₄, fun s hs ↦ (hR₁ _ (hA₁ s hs)).trans subset_union_left,
    fun s hs ↦ hR₂ (A s) ?_⟩
  have hAs := hA₂ s (hs.filter_mono (nhdsSet_mono subset_union_right))
  exact Filter.mem_of_superset (isOpen_interior.mem_nhdsSet.2 hK₃L) fun y hy ↦
    hAs y (interior_subset hy)

/-- **Composition.** The composition of two properly supported operators between bundles is
properly supported. -/
theorem IsSectionProperlySupported.comp {U : Type*} [NormedAddCommGroup U] [NormedSpace ℂ U]
    {G : M → Type*} [TopologicalSpace (TotalSpace U G)] [∀ x, AddCommGroup (G x)]
    [∀ x, Module ℝ (G x)] [∀ x, Module ℂ (G x)] [∀ x, TopologicalSpace (G x)] [FiberBundle U G]
    [VectorBundle ℝ U G] [VectorBundle ℂ U G]
    {R : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); U, G⟯}
    (hR : IsSectionProperlySupported R) (hP : IsSectionProperlySupported P) :
    IsSectionProperlySupported (R ∘ₗ P) :=
  hR.comp_along hP

/-- A **local** operator between bundles, one such that `P s` vanishes at every point near which
`s` vanishes, is properly supported, with `K' = K`. -/
theorem IsSectionProperlySupported.of_local [T2Space M]
    (hP : ∀ s x, (∀ᶠ y in 𝓝 x, s y = 0) → P s x = 0) : IsSectionProperlySupported P := by
  refine fun K hK ↦ ⟨K, hK, fun s hs ↦ ?_,
    fun s hs x hx ↦ hP s x (hs.filter_mono (nhds_le_nhdsSet hx))⟩
  refine (ContMDiffSection.tsupport_subset_iff hK.isClosed).2 fun x hxK ↦ hP s x ?_
  filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hxK] with y hy
  exact s.eq_zero_of_notMem_tsupport fun h ↦ hy (hs h)

/-- An operator between bundles which is linear over the complex-valued smooth functions, that is,
a smooth bundle map, is properly supported. -/
theorem IsSectionProperlySupported.of_map_smul [T2Space M]
    [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
    (hP : ∀ (f : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) s, P (f • s) = f • P s) :
    IsSectionProperlySupported P :=
  of_local fun _ _ hs ↦ apply_eq_zero_of_map_smul hP hs

/-- On a compact manifold every operator between bundles is properly supported, with `K' = M`: a
section vanishing near all of `M` is zero. -/
theorem IsSectionProperlySupported.of_compactSpace [CompactSpace M]
    (P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯) :
    IsSectionProperlySupported P := by
  refine fun _ _ ↦ ⟨univ, isCompact_univ, fun _ _ ↦ subset_univ _, fun s hs x _ ↦ ?_⟩
  have hs0 : s = 0 := ContMDiffSection.ext fun y ↦ hs.self_of_nhdsSet y (mem_univ y)
  simp [hs0]

/-! #### Pieces of a properly supported operator along a locally finite family -/

/-- The piece `s ↦ f Q (g s)` of an operator `Q` between bundles, evaluated at a point. -/
theorem smul_comp_comp_smul_apply (f g : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯)
    (Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯)
    (s : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) (x : M) :
    (f • (Q ∘ₗ (g • LinearMap.id))) s x = f x • Q (g • s) x := by
  simp only [LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.id_apply,
    ContMDiffSection.smul_apply_of_normedAlgebra]

/-- **A properly supported operator between bundles localized on the left sees a compactly
supported part of its input.** If `P` is properly supported and `f` is a compactly supported
smooth function, there is a compactly supported smooth function `θ` with `f P θ = f P`: on the
support of `f`, the outputs of `P` only depend on the inputs on a compact set, and `θ` equals `1`
near it. This is `TauCeti.IsProperlySupported.exists_hasCompactSupport_mulLeft_comp_comp_mulLeft_eq`
for operators between bundles. -/
theorem IsSectionProperlySupported.exists_hasCompactSupport_smul_comp_comp_smul_eq [T2Space M]
    [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] (hP : IsSectionProperlySupported P)
    {f : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯} (hf : HasCompactSupport f) :
    ∃ θ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯, HasCompactSupport θ ∧
      f • (P ∘ₗ (θ • LinearMap.id)) = f • P := by
  obtain ⟨K', hK', hPK'⟩ := hP.exists_isCompact_forall_eqOn hf.isCompact
  obtain ⟨θ, hθ, hθ1⟩ := hK'.exists_contMDiffMap_complex_one_nhds_hasCompactSupport
    𝓘(ℝ, CoordinateSpace n)
  refine ⟨θ, hθ, LinearMap.ext fun s ↦ ContMDiffSection.ext fun x ↦ ?_⟩
  rw [smul_comp_comp_smul_apply, LinearMap.smul_apply, ContMDiffSection.smul_apply_of_normedAlgebra]
  by_cases hx : x ∈ tsupport f
  · rw [hPK' (θ • s) s (fun y hy ↦ by simp [hθ1.self_of_nhdsSet y hy]) x hx]
  · simp [image_eq_zero_of_notMem_tsupport hx]

variable {ι : Type*} {g : ι → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯}

/-- **Only finitely many pieces `gᵢ Q gⱼ` with `j` fixed are nonzero.** If `Q` is properly
supported and the supports of the functions `gᵢ` form a locally finite family, then for every `j`
with `gⱼ` compactly supported, `gᵢ Q gⱼ ≠ 0` for only finitely many `i`: the outputs of `Q` on
sections supported in `supp gⱼ` lie in a compact set, which meets only finitely many `supp gᵢ`.
This is `TauCeti.IsProperlySupported.finite_setOf_mulLeft_comp_comp_mulLeft_ne_zero_right` for
operators between bundles. -/
theorem IsSectionProperlySupported.finite_setOf_smul_comp_comp_smul_ne_zero_right
    (hQ : IsSectionProperlySupported Q) (hg : LocallyFinite fun i ↦ tsupport (g i)) {j : ι}
    (hgj : HasCompactSupport (g j)) :
    {i | g i • (Q ∘ₗ (g j • LinearMap.id)) ≠ 0}.Finite := by
  obtain ⟨K', hK', hsupp, -⟩ := isSectionProperlySupported_iff.1 hQ _ hgj
  refine (hg.finite_nonempty_inter_compact hK').subset fun i hi ↦ ?_
  by_contra hiK
  refine hi (LinearMap.ext fun s ↦ ContMDiffSection.ext fun x ↦ ?_)
  -- At a point of `supp gᵢ`, which misses `K'`, the output `Q (gⱼ s)` vanishes.
  rw [smul_comp_comp_smul_apply, LinearMap.zero_apply, ContMDiffSection.coe_zero, Pi.zero_apply]
  by_cases hx : x ∈ tsupport (g i)
  · rw [(Q (g j • s)).eq_zero_of_notMem_tsupport fun h ↦ hiK ⟨x, hx, hsupp _
      ((ContMDiffSection.tsupport_smul_function_subset_of_normedAlgebra _ _).trans
        inter_subset_left) h⟩, smul_zero]
  · rw [image_eq_zero_of_notMem_tsupport hx, zero_smul]

/-- **Only finitely many pieces `gᵢ Q gⱼ` with `i` fixed are nonzero.** If `Q` is properly
supported and the supports of the functions `gⱼ` form a locally finite family, then for every `i`
with `gᵢ` compactly supported, `gᵢ Q gⱼ ≠ 0` for only finitely many `j`: the values of `Q` on
`supp gᵢ` only depend on its input near a compact set, which meets only finitely many `supp gⱼ`.
This is `TauCeti.IsProperlySupported.finite_setOf_mulLeft_comp_comp_mulLeft_ne_zero_left` for
operators between bundles. -/
theorem IsSectionProperlySupported.finite_setOf_smul_comp_comp_smul_ne_zero_left
    (hQ : IsSectionProperlySupported Q) (hg : LocallyFinite fun j ↦ tsupport (g j)) {i : ι}
    (hgi : HasCompactSupport (g i)) :
    {j | g i • (Q ∘ₗ (g j • LinearMap.id)) ≠ 0}.Finite := by
  obtain ⟨L, hL, hloc⟩ := hQ.exists_isCompact_forall_eqOn hgi.isCompact
  refine (hg.finite_nonempty_inter_compact hL).subset fun j hj ↦ ?_
  by_contra hjL
  refine hj (LinearMap.ext fun s ↦ ContMDiffSection.ext fun x ↦ ?_)
  rw [smul_comp_comp_smul_apply, LinearMap.zero_apply, ContMDiffSection.coe_zero, Pi.zero_apply]
  by_cases hx : x ∈ tsupport (g i)
  · -- `gⱼ s` vanishes on `L`, which misses `supp gⱼ`.
    rw [hloc (g j • s) 0 (fun y hy ↦ by
        simp [image_eq_zero_of_notMem_tsupport fun h ↦ hjL ⟨y, h, hy⟩]) x hx,
      map_zero, ContMDiffSection.coe_zero, Pi.zero_apply, smul_zero]
  · rw [image_eq_zero_of_notMem_tsupport hx, zero_smul]

/-- **The nonzero pieces `gᵢ Q gⱼ` are locally finite.** If `Q` is properly supported and the
compactly supported functions `gᵢ` have supports in sets `Bᵢ` forming a locally finite family, then
the sets `Bᵢ ∪ Bⱼ`, over the pairs `(i, j)` with `gᵢ Q gⱼ ≠ 0`, form a locally finite family. This
is `TauCeti.IsProperlySupported.locallyFinite_setOf_mem_union_and_mulLeft_comp_comp_mulLeft_ne_zero`
for operators between bundles. -/
theorem IsSectionProperlySupported.locallyFinite_setOf_mem_union_and_smul_comp_comp_smul_ne_zero
    (hQ : IsSectionProperlySupported Q) {B : ι → Set M} (hB : LocallyFinite B)
    (hgB : ∀ i, tsupport (g i) ⊆ B i) (hgc : ∀ i, HasCompactSupport (g i)) :
    LocallyFinite fun p : ι × ι ↦
      {x | x ∈ B p.1 ∪ B p.2 ∧ g p.1 • (Q ∘ₗ (g p.2 • LinearMap.id)) ≠ 0} :=
  hB.setOf_mem_union_and
    (fun i ↦ hQ.finite_setOf_smul_comp_comp_smul_ne_zero_left (hB.subset hgB) (hgc i))
    fun j ↦ hQ.finite_setOf_smul_comp_comp_smul_ne_zero_right (hB.subset hgB) (hgc j)

end ProperSupport

/-! ### Matrix entries -/

section Entry

variable [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)]
  (t : Trivialization V (π V E)) [MemTrivializationAtlas t]
  (ψ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (hψ : tsupport ψ ⊆ t.baseSet) (v : V)
  (t' : Trivialization W (π W F)) [MemTrivializationAtlas t']
  (χ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (hχ : tsupport χ ⊆ t'.baseSet) (ℓ : W →L[ℂ] ℂ)

/-- The **matrix entry** `f ↦ χ · ℓ(t' (P (f · ψ t⁻¹ v)))` of an operator `P : Γ(E) → Γ(F)`, for
cut-off frames of `E` and of `F` (`Bundle.Trivialization.cutoffFrameSection` and
`Bundle.Trivialization.cutoffFrameCoeff`): a complex-linear operator on the complex-valued smooth
functions on `M`, linear in `P`. -/
def sectionEntry :
    (Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯) →ₗ[ℂ]
      C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
        C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ where
  toFun P := t'.cutoffFrameCoeff χ hχ ℓ ∘ₗ P ∘ₗ
    (LinearMap.toSpanSingleton _ _ (t.cutoffFrameSection ψ hψ v)).restrictScalars ℂ
  map_add' P Q := by rw [LinearMap.add_comp, LinearMap.comp_add]
  map_smul' c P := by rw [LinearMap.smul_comp, LinearMap.comp_smul, RingHom.id_apply]

@[simp]
theorem sectionEntry_apply
    (P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯)
    (f : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) (x : M) :
    sectionEntry t ψ hψ v t' χ hχ ℓ P f x =
      χ x • ℓ (t'.continuousLinearMapAt ℂ x (P (f • t.cutoffFrameSection ψ hψ v) x)) :=
  by simp [sectionEntry]

/-- The matrix entry of `P` applied to `f` is the cut-off frame coefficient of `P` applied to the
section `f · ψ t⁻¹ v`. -/
theorem sectionEntry_apply_eq_cutoffFrameCoeff
    (P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯)
    (f : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) :
    sectionEntry t ψ hψ v t' χ hχ ℓ P f =
      t'.cutoffFrameCoeff χ hχ ℓ (P (f • t.cutoffFrameSection ψ hψ v)) :=
  (rfl)

/-- **Entries of scalar operators tensored with cut-off frames.** For an operator `A` on the
complex-valued smooth functions, a cut-off frame coefficient `ρ ℓ₀(e s)` of the sections `s` of `E`
and a smooth section `σ` of `F`, the matrix entry of `s ↦ A (ρ ℓ₀(e s)) σ` is `A` multiplied on the
left by the coefficient `χ ℓ(t' σ)` and on the right by the coefficient `ρ ℓ₀(e (ψ t⁻¹ v))`. -/
theorem sectionEntry_toSpanSingleton_comp_comp_cutoffFrameCoeff
    (A : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
      C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯)
    (e : Trivialization V (π V E)) [MemTrivializationAtlas e]
    (ρ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (hρ : tsupport ρ ⊆ e.baseSet) (ℓ₀ : V →L[ℂ] ℂ)
    (σ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯) :
    sectionEntry t ψ hψ v t' χ hχ ℓ
        ((LinearMap.toSpanSingleton _ _ σ).restrictScalars ℂ ∘ₗ A ∘ₗ e.cutoffFrameCoeff ρ hρ ℓ₀) =
      LinearMap.mulLeft ℂ (t'.cutoffFrameCoeff χ hχ ℓ σ) ∘ₗ A ∘ₗ
        LinearMap.mulLeft ℂ (e.cutoffFrameCoeff ρ hρ ℓ₀ (t.cutoffFrameSection ψ hψ v)) := by
  ext f x
  simp [mul_comm, mul_assoc]

/-- The matrix entries of `s ↦ g · P s` are the matrix entries of `P` multiplied by `g`. -/
theorem sectionEntry_smul
    (P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯)
    (g : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) :
    sectionEntry t ψ hψ v t' χ hχ ℓ (g • P) =
      LinearMap.mulLeft ℂ g ∘ₗ sectionEntry t ψ hψ v t' χ hχ ℓ P := by
  ext f x
  simp [mul_left_comm]

/-- The matrix entries of `s ↦ P (g · s)` are the matrix entries of `P` composed with the
multiplication by `g`. -/
theorem sectionEntry_comp_smul
    (P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯)
    (g : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) :
    sectionEntry t ψ hψ v t' χ hχ ℓ (P ∘ₗ (g • LinearMap.id)) =
      sectionEntry t ψ hψ v t' χ hχ ℓ P ∘ₗ LinearMap.mulLeft ℂ g := by
  ext f x
  simp [mul_smul]

/-- The matrix entry of `P` is `P` read along the cut-off frame section `ψ t⁻¹ v` and through the
cut-off frame coefficient `χ ℓ(t' ·)`. -/
theorem sectionEntry_eq_comp
    (P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯) :
    sectionEntry t ψ hψ v t' χ hχ ℓ P = t'.cutoffFrameCoeff χ hχ ℓ ∘ₗ P ∘ₗ
      (LinearMap.toSpanSingleton _ _ (t.cutoffFrameSection ψ hψ v)).restrictScalars ℂ :=
  (rfl)

omit [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)] in
/-- Reading a properly supported operator `P` along a section `s` and through an operator `L` from
sections of `F` to functions such that `L r` vanishes wherever `r` does, `f ↦ L (P (f · s))`, gives
a properly supported operator on functions. -/
theorem IsSectionProperlySupported.comp_comp_toSpanSingleton
    {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
    (hP : IsSectionProperlySupported P)
    {L : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ →ₗ[ℂ] C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯}
    (hL : ∀ r x, r x = 0 → L r x = 0) (s : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) :
    IsProperlySupported (L ∘ₗ P ∘ₗ (LinearMap.toSpanSingleton _ _ s).restrictScalars ℂ) := by
  refine isProperlySupported_iff.2 fun K hK ↦ ?_
  obtain ⟨K', hK', hP₁, hP₂⟩ := hP K hK
  refine ⟨K', hK', fun f hf ↦ ?_, fun f hf x hx ↦ ?_⟩
  · have h₂ := hP₁ _ ((ContMDiffSection.tsupport_smul_function_subset_of_normedAlgebra f
      s).trans (inter_subset_left.trans hf))
    rw [ContMDiffSection.tsupport_def] at h₂
    refine (closure_mono fun y hy ↦ ?_).trans h₂
    exact fun h ↦ hy (hL _ y h)
  · exact hL _ x (hP₂ (f • s) (hf.mono fun y hy ↦ by simp [hy]) x hx)

omit [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)] in
/-- Reading a properly supported operator `P` along a section `s` and through a cut-off frame
coefficient, `f ↦ χ · ℓ(t' (P (f · s)))`, gives a properly supported operator on functions. -/
theorem IsSectionProperlySupported.cutoffFrameCoeff_comp_comp_toSpanSingleton
    {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
    (hP : IsSectionProperlySupported P) (s : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) :
    IsProperlySupported (t'.cutoffFrameCoeff χ hχ ℓ ∘ₗ P ∘ₗ
      (LinearMap.toSpanSingleton _ _ s).restrictScalars ℂ) :=
  hP.comp_comp_toSpanSingleton (fun r x h ↦ by simp [h]) s

/-- The entries of a properly supported operator are properly supported. -/
theorem IsSectionProperlySupported.sectionEntry
    {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
    (hP : IsSectionProperlySupported P) :
    IsProperlySupported (TauCeti.sectionEntry t ψ hψ v t' χ hχ ℓ P) := by
  rw [sectionEntry_eq_comp]
  exact hP.cutoffFrameCoeff_comp_comp_toSpanSingleton t' χ hχ ℓ (t.cutoffFrameSection ψ hψ v)

/-- The maps `f ↦ f · ψ t⁻¹ v` and `h ↦ χ · ℓ(t' h)` sandwiching `P` in its matrix entry are linear
over the complex-valued smooth functions. -/
private theorem sectionEntry_intertwine (b : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) :
    (∀ f : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯,
      (LinearMap.toSpanSingleton _ _ (t.cutoffFrameSection ψ hψ v)).restrictScalars ℂ (b • f) =
        b • (LinearMap.toSpanSingleton _ _ (t.cutoffFrameSection ψ hψ v)).restrictScalars ℂ f) ∧
      ∀ h, t'.cutoffFrameCoeff χ hχ ℓ (b • h) = b • t'.cutoffFrameCoeff χ hχ ℓ h :=
  ⟨fun f ↦ by simp [mul_smul], fun h ↦ t'.cutoffFrameCoeff_smul_of_normedAlgebra χ hχ ℓ b h⟩

/-- **The entries of a differential operator are differential operators.** If `P : Γ(E) → Γ(F)` is
a differential operator of order at most `m` in Grothendieck's sense, for commutators with
multiplication by complex-valued smooth functions, then so is each of its matrix entries
`f ↦ χ · ℓ(t' (P (f · ψ t⁻¹ v)))` on the complex-valued smooth functions. -/
theorem sectionEntry_mem_differentialOperators {m : ℕ}
    {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
    (hP : P ∈ differentialOperators ℂ C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯
      Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ m) :
    TauCeti.sectionEntry t ψ hψ v t' χ hχ ℓ P ∈
      differentialOperators ℂ C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯
        C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯
        C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ m := by
  rw [sectionEntry_eq_comp]
  exact comp_comp_mem_differentialOperators
    (fun b ↦ ⟨b, sectionEntry_intertwine t ψ hψ v t' χ hχ ℓ b⟩) hP

/-- **Entries of iterated commutators.** The matrix entry of the `k`-fold commutator of `P` with
multiplication by a complex-valued smooth function `g` is the `k`-fold commutator with `g` of the
corresponding matrix entry of `P`. -/
theorem sectionEntry_smulCommutator_pow (g : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯)
    (P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯)
    (k : ℕ) :
    TauCeti.sectionEntry t ψ hψ v t' χ hχ ℓ ((smulCommutator ℂ g ^ k) P) =
      (smulCommutator ℂ g ^ k) (TauCeti.sectionEntry t ψ hψ v t' χ hχ ℓ P) := by
  rw [sectionEntry_eq_comp, sectionEntry_eq_comp]
  obtain ⟨hρ, hσ⟩ := sectionEntry_intertwine t ψ hψ v t' χ hχ ℓ g
  exact (smulCommutator_pow_comp_comp hρ hσ P k).symm

/-- **Cut-off frame coefficients through matrix entries.** Let `(bₖ)` be a basis of the model fibre
`V` of `E`, with coordinate functionals `bₖ*`, and `Ψ` a real smooth function on whose support
`ψ = 1`. The cut-off frame coefficient `χ ℓ(t' (P (Ψ u)))` of `P (Ψ u)` is the sum over `k` of the
matrix entries `f ↦ χ ℓ(t' (P (f ψ t⁻¹ bₖ)))` of `P` applied to `Ψ gₖ`, where `gₖ = ψ bₖ*(t u)`
are the cut-off frame coefficients of `u`. This reduces estimates for `P` to estimates for its
scalar entries. -/
theorem cutoffFrameCoeff_map_smul_eq_sum_sectionEntry [FiniteDimensional ℂ V]
    (P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯)
    {Ψ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯} (hψΨ : ∀ x ∈ tsupport Ψ, ψ x = 1) {κ : Type*}
    [Fintype κ] (b : Module.Basis κ ℂ V) (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) :
    t'.cutoffFrameCoeff χ hχ ℓ (P (ContMDiffMap.ofReal Ψ • u)) =
      ∑ k, TauCeti.sectionEntry t ψ hψ (b k) t' χ hχ ℓ P
        (ContMDiffMap.ofReal Ψ * t.cutoffFrameCoeff ψ hψ (b.coord k).toContinuousLinearMap u) := by
  have hΨ : tsupport Ψ ⊆ t.baseSet := fun x hx ↦
    hψ (subset_tsupport _ (by rw [Function.mem_support, hψΨ x hx]; exact one_ne_zero))
  -- `Ψ gₖ` is the cut-off frame coefficient of `u` cut off by `Ψ` itself, since `ψ = 1` there.
  simp_rw [t.ofReal_mul_cutoffFrameCoeff_of_eq_one Ψ hΨ ψ hψ hψΨ,
    sectionEntry_apply_eq_cutoffFrameCoeff, ← map_sum]
  congr 2
  ext x
  rw [Bundle.Trivialization.sum_cutoffFrameCoeff_smul_cutoffFrameSection_apply t Ψ hΨ ψ hψ hψΨ,
    ContMDiffSection.smul_apply_of_normedAlgebra, ContMDiffMap.ofReal_apply]

end Entry

/-! ### Classical pseudodifferential operators between bundles -/

section Class

variable [T2Space M] [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)]

/-- The **classical pseudodifferential operators of order `m`** from the smooth sections of `E` to
those of `F`: the complex-linear operators `P` such that

* `P` is properly supported (`TauCeti.IsSectionProperlySupported`);
* for all trivializations `t` of `E` and `t'` of `F` in their atlases, real smooth functions `ψ`
  and `χ` supported in their base sets, vectors `v` of the model fibre of `E` and complex-linear
  functionals `ℓ` on the model fibre of `F`, the matrix entry
  `f ↦ χ · ℓ(t' (P (f · ψ t⁻¹ v)))` of `P` (`TauCeti.sectionEntry`) is a classical
  pseudodifferential operator of order `m` on `M` (`TauCeti.classicalPseudodifferentialOperators`).
-/
def sectionClassicalPseudodifferentialOperators (m : ℝ) :
    Submodule ℂ
      (Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯) where
  carrier := {P | IsSectionProperlySupported P ∧
    ∀ (t : Trivialization V (π V E)) [MemTrivializationAtlas t]
      (ψ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (hψ : tsupport ψ ⊆ t.baseSet) (v : V)
      (t' : Trivialization W (π W F)) [MemTrivializationAtlas t']
      (χ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (hχ : tsupport χ ⊆ t'.baseSet) (ℓ : W →L[ℂ] ℂ),
      sectionEntry t ψ hψ v t' χ hχ ℓ P ∈ classicalPseudodifferentialOperators m}
  zero_mem' := ⟨isSectionProperlySupported_zero, fun t _ ψ hψ v t' _ χ hχ ℓ ↦ by
    rw [map_zero]
    exact zero_mem _⟩
  add_mem' {P Q} hP hQ := ⟨hP.1.add hQ.1, fun t _ ψ hψ v t' _ χ hχ ℓ ↦ by
    rw [map_add]
    exact add_mem (hP.2 t ψ hψ v t' χ hχ ℓ) (hQ.2 t ψ hψ v t' χ hχ ℓ)⟩
  smul_mem' c P hP := ⟨hP.1.smul c, fun t _ ψ hψ v t' _ χ hχ ℓ ↦ by
    rw [map_smul]
    exact Submodule.smul_mem _ c (hP.2 t ψ hψ v t' χ hχ ℓ)⟩

variable {m : ℝ}
  {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}

theorem mem_sectionClassicalPseudodifferentialOperators_iff :
    P ∈ sectionClassicalPseudodifferentialOperators m ↔ IsSectionProperlySupported P ∧
      ∀ (t : Trivialization V (π V E)) [MemTrivializationAtlas t]
        (ψ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (hψ : tsupport ψ ⊆ t.baseSet) (v : V)
        (t' : Trivialization W (π W F)) [MemTrivializationAtlas t']
        (χ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (hχ : tsupport χ ⊆ t'.baseSet) (ℓ : W →L[ℂ] ℂ),
        sectionEntry t ψ hψ v t' χ hχ ℓ P ∈ classicalPseudodifferentialOperators m :=
  Iff.rfl

namespace sectionClassicalPseudodifferentialOperators

variable (t : Trivialization V (π V E)) [MemTrivializationAtlas t]
  (ψ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (hψ : tsupport ψ ⊆ t.baseSet) (v : V)
  (t' : Trivialization W (π W F)) [MemTrivializationAtlas t']
  (χ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (hχ : tsupport χ ⊆ t'.baseSet) (ℓ : W →L[ℂ] ℂ)

/-- The matrix entry `f ↦ χ ℓ(t' (P (f ψ t⁻¹ v)))` of a classical pseudodifferential operator `P`
of order `m` between bundles, as a linear map to the classical pseudodifferential operators of order
`m` on functions. -/
def entry :
    sectionClassicalPseudodifferentialOperators (n := n) (V := V) (E := E) (W := W) (F := F) m
      →ₗ[ℂ] classicalPseudodifferentialOperators (n := n) (M := M) m :=
  (sectionEntry t ψ hψ v t' χ hχ ℓ).restrict fun _ hP ↦
    (mem_sectionClassicalPseudodifferentialOperators_iff.1 hP).2 t ψ hψ v t' χ hχ ℓ

@[simp]
theorem coe_entry_apply
    (P : sectionClassicalPseudodifferentialOperators (n := n) (V := V) (E := E) (W := W) (F := F)
      m) :
    (entry t ψ hψ v t' χ hχ ℓ P).val = sectionEntry t ψ hψ v t' χ hχ ℓ P.val :=
  (rfl)

/-- Cutoffs equal to `1` on the supports of `χ` and `ψ` do not change the entry. -/
theorem mul_entry_apply_mul {f g : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯}
    (hf : EqOn f 1 (tsupport χ)) (hg : EqOn g 1 (tsupport ψ))
    (P : sectionClassicalPseudodifferentialOperators (n := n) (V := V) (E := E) (W := W) (F := F) m)
    (h : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) (x : M) :
    f x * (entry t ψ hψ v t' χ hχ ℓ P).val (g * h) x = (entry t ψ hψ v t' χ hχ ℓ P).val h x := by
  have hgh : (g * h) • t.cutoffFrameSection ψ hψ v = h • t.cutoffFrameSection ψ hψ v :=
    ContMDiffSection.ext fun z ↦ by
      by_cases hz : ψ z = 0
      · simp [hz]
      · simp [hg (subset_tsupport _ hz)]
  rw [coe_entry_apply, sectionEntry_apply, sectionEntry_apply, hgh]
  by_cases hx : χ x = 0
  · simp [hx]
  · simp [hf (subset_tsupport _ hx)]

end sectionClassicalPseudodifferentialOperators

/-- **Inclusion of orders.** A classical pseudodifferential operator between bundles of order
`m' = m - k`, `k ∈ ℕ`, has order `m`. -/
theorem sectionClassicalPseudodifferentialOperators_le {m' : ℝ} (k : ℕ) (hk : m' = m - k) :
    sectionClassicalPseudodifferentialOperators (n := n) (M := M) (V := V) (E := E) (W := W)
      (F := F) m' ≤
      sectionClassicalPseudodifferentialOperators m :=
  fun _ hP ↦ ⟨hP.1, fun t _ ψ hψ v t' _ χ hχ ℓ ↦
    classicalPseudodifferentialOperators_le k hk (hP.2 t ψ hψ v t' χ hχ ℓ)⟩

/-- **Dimension zero.** Between bundles over a manifold modelled on `ℝ⁰`, every properly supported
operator is a classical pseudodifferential operator of every order. This is the bundle form of
`TauCeti.mem_classicalPseudodifferentialOperators_of_dim_eq_zero`. -/
theorem mem_sectionClassicalPseudodifferentialOperators_of_dim_eq_zero (hn : n = 0)
    (hP : IsSectionProperlySupported P) (m : ℝ) :
    P ∈ sectionClassicalPseudodifferentialOperators m :=
  ⟨hP, fun t _ ψ hψ v t' _ χ hχ ℓ ↦
    mem_classicalPseudodifferentialOperators_of_dim_eq_zero hn (hP.sectionEntry t ψ hψ v t' χ hχ ℓ)
      m⟩

/-- **Differential operators between bundles are classical pseudodifferential operators.** A
complex-linear operator `P : Γ(E) → Γ(F)` which is a differential operator of order at most `k` in
Grothendieck's sense, for commutators with multiplication by complex-valued smooth functions, is a
classical pseudodifferential operator of order `k` between the bundles. This is the bundle form
of `TauCeti.mem_classicalPseudodifferentialOperators_of_mem_differentialOperators`. -/
theorem mem_sectionClassicalPseudodifferentialOperators_of_mem_differentialOperators
    [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] {k : ℕ}
    (hP : P ∈ differentialOperators ℂ C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯
      Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ k) :
    P ∈ sectionClassicalPseudodifferentialOperators k :=
  -- `P` is local, hence properly supported, and its entries are complex differential operators.
  ⟨.of_local fun _ _ hs ↦
      complexDifferentialOperators_section_apply_eq_zero_of_eventuallyEq hP hs,
    fun t _ ψ hψ v t' _ χ hχ ℓ ↦
      mem_classicalPseudodifferentialOperators_of_mem_differentialOperators
        (sectionEntry_mem_differentialOperators t ψ hψ v t' χ hχ ℓ hP)⟩

/-- For a scalar-valued differential operator `D` of order at most `k` on the sections of `E`, the
complex-linear map sending a smooth section `σ` of `F` to the operator `u ↦ D(u) σ`, a classical
pseudodifferential operator of order `k` between the bundles. -/
def sectionClassicalPseudodifferentialOperators.smulRight
    [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] {k : ℕ}
    {D : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯}
    (hD : D ∈ differentialOperators ℂ C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯
      Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ k) :
    Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ →ₗ[ℂ]
      sectionClassicalPseudodifferentialOperators (n := n) (V := V) (E := E) (W := W) (F := F)
        k where
  toFun σ := ⟨(LinearMap.toSpanSingleton C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ _
      σ).restrictScalars ℂ ∘ₗ D,
    mem_sectionClassicalPseudodifferentialOperators_of_mem_differentialOperators
      (LinearMap.restrictScalars_comp_mem_differentialOperators _ hD)⟩
  map_add' σ τ := Subtype.ext <| LinearMap.ext fun u ↦ by
    simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply,
      LinearMap.toSpanSingleton_apply, Submodule.coe_add, LinearMap.add_apply, smul_add]
  map_smul' c σ := Subtype.ext <| LinearMap.ext fun u ↦ by
    simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply,
      LinearMap.toSpanSingleton_apply, RingHom.id_apply, Submodule.coe_smul, LinearMap.smul_apply,
      smul_comm (D u) c σ]

@[simp]
theorem sectionClassicalPseudodifferentialOperators.coe_smulRight_apply
    [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] {k : ℕ}
    {D : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯}
    (hD : D ∈ differentialOperators ℂ C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯
      Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ k)
    (σ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯) (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) :
    (smulRight hD σ).val u = D u • σ :=
  (rfl)

/-- The operator `u ↦ D(u) σ` defined by a scalar-valued differential operator `D` of order at most
`k` and a smooth section `σ` is a differential operator of order at most `k`. -/
theorem sectionClassicalPseudodifferentialOperators.coe_smulRight_mem_differentialOperators
    [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] {k : ℕ}
    {D : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯}
    (hD : D ∈ differentialOperators ℂ C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯
      Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ k)
    (σ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯) :
    (smulRight hD σ).val ∈ differentialOperators ℂ C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯
      Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ k :=
  LinearMap.restrictScalars_comp_mem_differentialOperators _ hD

/-- **Operators linear over smooth functions have order `0`.** An operator `P : Γ(E) → Γ(F)` with
`P (f s) = f P s` for all complex-valued smooth functions `f`, that is, a smooth bundle map from
`E` to `F`, is a classical pseudodifferential operator of order `0`. -/
theorem mem_sectionClassicalPseudodifferentialOperators_zero_of_map_smul
    [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
    (hP : ∀ (f : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) s, P (f • s) = f • P s) :
    P ∈ sectionClassicalPseudodifferentialOperators 0 := by
  simpa using mem_sectionClassicalPseudodifferentialOperators_of_mem_differentialOperators
    (k := 0) (mem_differentialOperators_zero_iff.2 hP)

/-- **The identity has order `0`.** -/
theorem id_mem_sectionClassicalPseudodifferentialOperators
    [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] :
    (LinearMap.id : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ]
      Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) ∈ sectionClassicalPseudodifferentialOperators 0 :=
  mem_sectionClassicalPseudodifferentialOperators_zero_of_map_smul fun _ _ ↦ rfl

/-- **Bundle maps have order `0`.** An operator on smooth sections acting fibrewise by linear maps
`Φ x : E x → F x` is a classical pseudodifferential operator of order `0`. -/
theorem mem_sectionClassicalPseudodifferentialOperators_zero_of_apply_eq
    [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] {Φ : ∀ x, E x →ₗ[ℂ] F x}
    {G : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
    (hGΦ : ∀ u x, G u x = Φ x (u x)) : G ∈ sectionClassicalPseudodifferentialOperators 0 :=
  mem_sectionClassicalPseudodifferentialOperators_zero_of_map_smul
    (ContMDiffSection.map_smul_of_apply_eq hGΦ)

/-- **Inverses of bundle maps have order `0`.** The inverse of an invertible operator on smooth
sections which is linear over the complex-valued smooth functions is a classical
pseudodifferential operator of order `0`: its inverse is linear over them too. -/
theorem symm_mem_sectionClassicalPseudodifferentialOperators_zero_of_map_smul
    [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
    {G : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ ≃ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
    (hG : ∀ (f : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) u, G (f • u) = f • G u) :
    (G.symm : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) ∈
      sectionClassicalPseudodifferentialOperators 0 :=
  mem_sectionClassicalPseudodifferentialOperators_zero_of_map_smul fun f u ↦ by
    rw [LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_eq, hG, LinearEquiv.apply_symm_apply]

/-- **Inverses of fibrewise bundle maps have order `0`.** The inverse of an invertible operator on
smooth sections acting fibrewise by linear maps `Φ x : E x → F x` is a classical
pseudodifferential operator of order `0`. -/
theorem symm_mem_sectionClassicalPseudodifferentialOperators_zero_of_apply_eq
    [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] {Φ : ∀ x, E x →ₗ[ℂ] F x}
    {G : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ ≃ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
    (hGΦ : ∀ u x, G u x = Φ x (u x)) :
    (G.symm : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) ∈
      sectionClassicalPseudodifferentialOperators 0 :=
  symm_mem_sectionClassicalPseudodifferentialOperators_zero_of_map_smul
    (ContMDiffSection.map_smul_of_apply_eq hGΦ)

/-- **`1 + P` is classical.** If `P : Γ(E) → Γ(E)` is a classical pseudodifferential operator of
order `m` and `m` is a natural number, then `1 + P` is a classical pseudodifferential operator of
order `m`: the identity has order `0 ≤ m`. -/
theorem id_add_mem_sectionClassicalPseudodifferentialOperators
    [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
    {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) {k : ℕ} (hk : m = k) :
    LinearMap.id + P ∈ sectionClassicalPseudodifferentialOperators m :=
  add_mem (sectionClassicalPseudodifferentialOperators_le k (by rw [hk, sub_self])
    id_mem_sectionClassicalPseudodifferentialOperators) hP

/-- **Multiplication on the left.** If `P` is a classical pseudodifferential operator of order `m`
between bundles, then so is `s ↦ g P s` for every complex-valued smooth function `g`: its entries
are the entries of `P` multiplied by `g`. -/
theorem smul_mem_sectionClassicalPseudodifferentialOperators
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (g : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) :
    g • P ∈ sectionClassicalPseudodifferentialOperators m := by
  refine ⟨hP.1.smul_left g, fun t _ ψ hψ v t' _ χ hχ ℓ ↦ ?_⟩
  rw [sectionEntry_smul]
  exact mulLeft_comp_mem_classicalPseudodifferentialOperators (hP.2 t ψ hψ v t' χ hχ ℓ) g

/-- **Multiplication on the right.** If `P` is a classical pseudodifferential operator of order `m`
between bundles, then so is `s ↦ P (g s)` for every complex-valued smooth function `g`: its entries
are the entries of `P` composed with the multiplication by `g`. -/
theorem comp_smul_mem_sectionClassicalPseudodifferentialOperators
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (g : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) :
    P ∘ₗ (g • LinearMap.id) ∈ sectionClassicalPseudodifferentialOperators m := by
  refine ⟨hP.1.comp (isSectionProperlySupported_id.smul_left g), fun t _ ψ hψ v t' _ χ hχ ℓ ↦ ?_⟩
  rw [sectionEntry_comp_smul]
  exact comp_mulLeft_mem_classicalPseudodifferentialOperators (hP.2 t ψ hψ v t' χ hχ ℓ) g

/-- **Membership is local.** A properly supported operator `P` between bundles is a classical
pseudodifferential operator of order `m` if for every compact set `K` there is a smooth function
`g` equal to `1` on `K` such that `s ↦ g · P s` is a classical pseudodifferential operator of order
`m`. Indeed each entry of `s ↦ g · P s` is the corresponding entry of `P` multiplied by `g`, so the
scalar criterion `TauCeti.mem_classicalPseudodifferentialOperators_of_forall_mulLeft_comp_mem`
applies entrywise. -/
theorem mem_sectionClassicalPseudodifferentialOperators_of_forall_smul_mem
    (hP : IsSectionProperlySupported P)
    (h : ∀ K : Set M, IsCompact K → ∃ g : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯,
      EqOn (⇑g) 1 K ∧ g • P ∈ sectionClassicalPseudodifferentialOperators m) :
    P ∈ sectionClassicalPseudodifferentialOperators m := by
  refine mem_sectionClassicalPseudodifferentialOperators_iff.2 ⟨hP, fun t _ ψ hψ v t' _ χ hχ ℓ ↦
    mem_classicalPseudodifferentialOperators_of_forall_mulLeft_comp_mem
      (hP.sectionEntry t ψ hψ v t' χ hχ ℓ) fun K hK ↦ ?_⟩
  obtain ⟨g, hg, hgP⟩ := h K hK
  refine ⟨g, hg, ?_⟩
  rw [← sectionEntry_smul]
  exact (mem_sectionClassicalPseudodifferentialOperators_iff.1 hgP).2 t ψ hψ v t' χ hχ ℓ

/-- **Patching classical operators between bundles along compact sets.** Let `T` assign to every
smooth section `s` of `E` a section `T s` of `F`, not assumed to be continuous, and suppose that on
every compact set `K` it is given by a classical pseudodifferential operator of order `m`: there is
such an operator `Q` with `Q s = T s` on `K` for all `s`. If moreover `T` is properly supported,
then `T` is itself a classical pseudodifferential operator of order `m`. This is
`TauCeti.exists_mem_classicalPseudodifferentialOperators_forall_apply_eq` for operators between
bundles. -/
theorem exists_mem_sectionClassicalPseudodifferentialOperators_forall_apply_eq
    [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
    {T : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ → ∀ x, F x}
    (hT : ∀ K : Set M, IsCompact K → ∃ K' : Set M, IsCompact K' ∧
      (∀ s : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯, s.tsupport ⊆ K → ∀ x ∉ K', T s x = 0) ∧
        ∀ s, (∀ᶠ y in 𝓝ˢ K', s y = 0) → ∀ x ∈ K, T s x = 0)
    (h : ∀ K : Set M, IsCompact K →
      ∃ Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯,
        Q ∈ sectionClassicalPseudodifferentialOperators m ∧ ∀ s, ∀ x ∈ K, Q s x = T s x) :
    ∃ Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯,
      Q ∈ sectionClassicalPseudodifferentialOperators m ∧ ∀ s x, Q s x = T s x := by
  have := ChartedSpace.locallyCompactSpace (CoordinateSpace n) M
  -- `T s` is smooth, and `T` is linear, since both hold near and at every point.
  have hsmooth (s : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) :
      ContMDiff 𝓘(ℝ, CoordinateSpace n) (𝓘(ℝ, CoordinateSpace n).prod 𝓘(ℝ, W)) ∞
        fun x ↦ TotalSpace.mk' W x (T s x) := fun x ↦ by
    obtain ⟨K, hK, hKx⟩ := exists_compact_mem_nhds x
    obtain ⟨Q, -, hQ⟩ := h K hK
    exact (Q s).contMDiff.contMDiffAt.congr_of_eventuallyEq
      (Filter.mem_of_superset hKx fun y hy ↦ congrArg (TotalSpace.mk' W y) (hQ s y hy).symm)
  let Q₀ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ :=
    { toFun s := ⟨T s, hsmooth s⟩
      map_add' s s' := ContMDiffSection.ext fun x ↦ by
        obtain ⟨Q, -, hQ⟩ := h {x} isCompact_singleton
        simp [← hQ _ x rfl]
      map_smul' c s := ContMDiffSection.ext fun x ↦ by
        obtain ⟨Q, -, hQ⟩ := h {x} isCompact_singleton
        simp [← hQ _ x rfl] }
  refine ⟨Q₀, mem_sectionClassicalPseudodifferentialOperators_of_forall_smul_mem
    (isSectionProperlySupported_iff.2 fun K hK ↦ ?_) fun K hK ↦ ?_, fun _ _ ↦ rfl⟩
  · obtain ⟨K', hK', hT₁, hT₂⟩ := hT K hK
    exact ⟨K', hK', fun s hs ↦
      (ContMDiffSection.tsupport_subset_iff hK'.isClosed).2 (hT₁ s hs), hT₂⟩
  · -- For compactly supported `g`, `g T` is `g Q` for an operator `Q` as in the hypothesis.
    obtain ⟨g, hgc, hg⟩ := hK.exists_contMDiffMap_one_nhds_hasCompactSupport 𝓘(ℝ, CoordinateSpace n)
    obtain ⟨Q, hQ, hQT⟩ := h _ hgc.isCompact
    refine ⟨ContMDiffMap.ofReal g, fun x hx ↦ by simp [hg.self_of_nhdsSet x hx], ?_⟩
    convert smul_mem_sectionClassicalPseudodifferentialOperators hQ (ContMDiffMap.ofReal g) using 1
    ext s x
    simp only [LinearMap.smul_apply, ContMDiffSection.smul_apply_of_normedAlgebra]
    by_cases hx : x ∈ tsupport g
    · exact congrArg _ (hQT s x hx).symm
    · simp [image_eq_zero_of_notMem_tsupport hx]

/-- **Scalar operators tensored with cut-off frames.** Let `A` be a classical pseudodifferential
operator of order `m` on the complex-valued smooth functions on `M`, let `ρ ℓ(t s)` be a cut-off
frame coefficient of the sections `s` of `E` (`Bundle.Trivialization.cutoffFrameCoeff`), and let
`σ` be a smooth section of `F`. Then `s ↦ A (ρ ℓ(t s)) σ` is a classical pseudodifferential
operator of order `m` from the sections of `E` to those of `F`: each of its entries is `A`
multiplied on both sides by smooth functions. -/
theorem toSpanSingleton_comp_comp_cutoffFrameCoeff_mem_sectionClassicalPseudodifferentialOperators
    {A : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
      C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯}
    (hA : A ∈ classicalPseudodifferentialOperators m)
    (t : Trivialization V (π V E)) [MemTrivializationAtlas t]
    (ρ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (hρ : tsupport ρ ⊆ t.baseSet) (ℓ : V →L[ℂ] ℂ)
    (σ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯) :
    (LinearMap.toSpanSingleton _ _ σ).restrictScalars ℂ ∘ₗ A ∘ₗ t.cutoffFrameCoeff ρ hρ ℓ ∈
      sectionClassicalPseudodifferentialOperators m := by
  refine mem_sectionClassicalPseudodifferentialOperators_iff.2
    ⟨isSectionProperlySupported_iff.2 fun K hK ↦ ?_, fun T _ ψ hψ v T' _ χ hχ ℓ' ↦ ?_⟩
  · obtain ⟨K', hK', hA₁, hA₂⟩ :=
      isProperlySupported_iff.1 (mem_classicalPseudodifferentialOperators_iff.1 hA).1 K hK
    refine ⟨K', hK', fun s hs ↦ ?_, fun s hs x hx ↦ ?_⟩
    · have hCs : tsupport (t.cutoffFrameCoeff ρ hρ ℓ s) ⊆ K := by
        rw [ContMDiffSection.tsupport_def] at hs
        refine (closure_mono (t := {x | s x ≠ 0}) fun y hy h ↦ ?_).trans hs
        exact Function.mem_support.1 hy (by simp [h])
      exact (ContMDiffSection.tsupport_smul_function_subset_of_normedAlgebra _ σ).trans
        (inter_subset_left.trans (hA₁ _ hCs))
    · have h0 := hA₂ (t.cutoffFrameCoeff ρ hρ ℓ s) (hs.mono fun y hy ↦ by simp [hy]) x hx
      simp [h0]
  · rw [sectionEntry_toSpanSingleton_comp_comp_cutoffFrameCoeff]
    exact mulLeft_comp_mem_classicalPseudodifferentialOperators
      (comp_mulLeft_mem_classicalPseudodifferentialOperators hA _) _

end Class

/-! ### Chart compressions -/

section Chart

variable [T2Space M] [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)]
  {e : OpenPartialHomeomorph M (CoordinateSpace n)}
  (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
  (t : Trivialization V (π V E)) [MemTrivializationAtlas t] (hE : e.source ⊆ t.baseSet)

/-- **Chart compressions of pseudodifferential operators between bundles.** Let `P` be a classical
pseudodifferential operator of order `m` from `E` to `F`, `e` a chart of the maximal atlas whose
source lies in the base sets of trivializations `t` of `E` and `t'` of `F`, and `φ`, `ψ` cutoffs
with compact supports in the chart target. Then the compression

`u ↦ φ · t' (P (t⁻¹ ((ψ u) ∘ e))) ∘ e⁻¹`

of `P` agrees on Schwartz functions `u : ℝⁿ → V` with the quantization `Op(a)` of a classical
symbol `a` of order `m` with values in `V →L[ℂ] W`. -/
theorem exists_quantizeSchwartzValue_eq_apply_chartCutoffSection [FiniteDimensional ℂ V]
    [FiniteDimensional ℂ W] {m : ℝ}
    {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (t' : Trivialization W (π W F)) [MemTrivializationAtlas t'] (hF : e.source ⊆ t'.baseSet)
    (φ ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ)) :
    ∃ a : ClassicalSymbol n V W m, ∀ (u : 𝓢(CoordinateSpace n, V)) (y : CoordinateSpace n),
      quantizeSchwartzValue a.toSymbol.coefficient u y =
        φ y • t'.continuousLinearMapAt ℂ (e.symm y)
          (P (t.chartCutoffSection he hE ψ u) (e.symm y)) := by
  -- A cutoff `ρ` on `M`, supported in the chart source and equal to `1` over the supports of `φ`
  -- and `ψ`, gives cut-off frames which are frames there.
  obtain ⟨ρ, hρs, hρ⟩ := e.exists_tsupport_subset_source_and_eq_one he φ ψ
  set bV := Module.finBasis ℂ V
  set bW := Module.finBasis ℂ W
  -- The entries of `P` in these frames have symbols `a i j` in the chart.
  choose a ha using fun i j ↦ (mem_classicalPseudodifferentialOperators_iff.1
    (hP.2 t ρ (hρs.trans hE) (bV i) t' ρ (hρs.trans hF) (bW.coord j).toContinuousLinearMap)).2
      e he φ ψ
  refine ⟨∑ i, ∑ j,
    (a i j).map (Symbol.singleEntryMap (bV.coord i).toContinuousLinearMap (bW j)), fun u y ↦ ?_⟩
  simp only [ClassicalSymbol.toSymbol_sum, Symbol.quantizeSchwartzValue_sum_left,
    ClassicalSymbol.toSymbol_map, Symbol.quantizeSchwartzValue_map_singleEntryMap, ha,
    OpenPartialHomeomorph.complexChartCompression_apply, sectionEntry_apply]
  by_cases hφ : φ y = 0
  · simp [hφ]
  have hρy : ρ (e.symm y) = 1 := hρ y (Or.inl (subset_tsupport _ hφ))
  rw [t.chartCutoffSection_eq_sum he hE ψ u ρ (hρs.trans hE)
    (fun y hy ↦ hρ y (Or.inr hy)) bV, map_sum, ContMDiffSection.coe_sum, Finset.sum_apply,
    map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  conv_rhs => rw [← bW.sum_repr (t'.continuousLinearMapAt ℂ (e.symm y) _), Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [hρy, ← smul_assoc, Complex.real_smul]

omit [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)] in
/-- **The symbol of a chart compression between bundles has kernel near the diagonal.** The chart
compression `u ↦ φ · t' (P (t⁻¹ ((ψ u) ∘ e))) ∘ e⁻¹` of an operator `P : Γ(E) → Γ(F)` only sees
its input on the compact support of `ψ` and is supported in the compact support of `φ`, so the
kernel of its symbol is supported within a bounded distance of the diagonal. -/
theorem exists_hasNearDiagonalKernel_of_quantizeSchwartzValue_eq_apply_chartCutoffSection
    {m : ℝ} {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
    (t' : Trivialization W (π W F)) [MemTrivializationAtlas t']
    {φ ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ)}
    {a : ClassicalSymbol n V W m}
    (ha : ∀ (u : 𝓢(CoordinateSpace n, V)) (y : CoordinateSpace n),
      quantizeSchwartzValue a.toSymbol.coefficient u y =
        φ y • t'.continuousLinearMapAt ℂ (e.symm y)
          (P (t.chartCutoffSection he hE ψ u) (e.symm y))) :
    ∃ R, a.toSymbol.HasNearDiagonalKernel R := by
  obtain ⟨C, hC⟩ := Metric.isBounded_iff.1
    (φ.hasCompactSupport.isCompact.union ψ.hasCompactSupport.isCompact).isBounded
  refine ⟨C + 1, Symbol.hasNearDiagonalKernel_iff.2 fun u y hu ↦ ?_⟩
  rw [ha]
  by_cases hy : y ∈ tsupport φ
  · -- The input `u` vanishes on the support of `ψ`, which lies within distance `C` of `y`.
    have h0 : t.chartCutoffSection he hE ψ u = 0 := by
      ext p
      by_cases hp : p ∈ e.source
      · rw [t.chartCutoffSection_apply_of_mem he hE _ _ hp]
        by_cases hψ : e p ∈ tsupport ψ
        · simp [hu _ (Metric.mem_ball.2 ((dist_comm _ _).trans_le (hC (Or.inl hy) (Or.inr hψ))
            |>.trans_lt (lt_add_one C))), ← t.symmL_apply (R := ℂ) (hE hp)]
        · simp [image_eq_zero_of_notMem_tsupport hψ, ← t.symmL_apply (R := ℂ) (hE hp)]
      · exact t.chartCutoffSection_apply_of_notMem he hE _ _ hp
    rw [h0, map_zero]
    simp
  · rw [image_eq_zero_of_notMem_tsupport hy, zero_smul]

omit [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)] in
/-- **The symbol of a chart compression between bundles has compact spatial support.** The chart
compression `u ↦ φ · t' (P (t⁻¹ ((ψ u) ∘ e))) ∘ e⁻¹` of an operator `P : Γ(E) → Γ(F)` is supported
in the compact support of `φ`, so its symbol vanishes at the positions outside it. -/
theorem hasCompactSpatialSupport_of_quantizeSchwartzValue_eq_apply_chartCutoffSection
    [CompleteSpace V] [CompleteSpace W] {m : ℝ}
    {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
    (t' : Trivialization W (π W F)) [MemTrivializationAtlas t']
    {φ ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ)} {a : ClassicalSymbol n V W m}
    (ha : ∀ (u : 𝓢(CoordinateSpace n, V)) (y : CoordinateSpace n),
      quantizeSchwartzValue a.toSymbol.coefficient u y =
        φ y • t'.continuousLinearMapAt ℂ (e.symm y)
          (P (t.chartCutoffSection he hE ψ u) (e.symm y))) :
    a.toSymbol.HasCompactSpatialSupport := by
  refine Symbol.hasCompactSpatialSupport_iff_exists_tsupport_quantizeSchwartzValue_subset.2
    ⟨tsupport φ, φ.hasCompactSupport.isCompact, fun u _ ↦ ?_⟩
  rw [funext (ha u)]
  exact tsupport_smul_subset_left _ _

end Chart

/-! ### Composition -/

section Composition

variable [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)]
  {U : Type*} [NormedAddCommGroup U] [NormedSpace ℂ U]
  {G : M → Type*} [TopologicalSpace (TotalSpace U G)] [∀ x, AddCommGroup (G x)]
  [∀ x, Module ℝ (G x)] [∀ x, Module ℂ (G x)] [∀ x, TopologicalSpace (G x)] [FiberBundle U G]
  [VectorBundle ℝ U G] [VectorBundle ℂ U G] [ContMDiffVectorBundle ∞ U G 𝓘(ℝ, CoordinateSpace n)]

/-- **Composition of pseudodifferential operators between bundles.** If the middle bundle `F` has
finite-dimensional fibre, `P : Γ(E) → Γ(F)` is a classical pseudodifferential operator of order `m`
and `R : Γ(F) → Γ(G)` one of order `m'`, then `R ∘ P : Γ(E) → Γ(G)` is a classical
pseudodifferential operator of order `m' + m`. -/
theorem comp_mem_sectionClassicalPseudodifferentialOperators [FiniteDimensional ℂ W] {m m' : ℝ}
    {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
    {R : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); U, G⟯}
    (hR : R ∈ sectionClassicalPseudodifferentialOperators m')
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) :
    R ∘ₗ P ∈ sectionClassicalPseudodifferentialOperators (m' + m) := by
  refine ⟨hR.1.comp hP.1, fun t _ ψ hψ v t'' _ χ hχ ℓ ↦
    mem_classicalPseudodifferentialOperators_iff_forall_isCompact.2
      ⟨(hR.1.comp hP.1).sectionEntry t ψ hψ v t'' χ hχ ℓ, fun K hK ↦ ?_⟩⟩
  -- `P` sends the sections supported in `K` to sections supported in a compact set `K'`. Over
  -- `K'`, cut-off frames `gᵢ tᵢ⁻¹ bⱼ` of `F` with `∑ᵢ gᵢ² = 1` expand these sections, which
  -- writes the entry of `R ∘ P` on functions supported in `K` as a finite sum of compositions of
  -- entries of `R` and of `P`.
  obtain ⟨K', hK', hPK', -⟩ := hP.1 K hK
  obtain ⟨ι, _, c, g, hg, hg1⟩ :=
    hK'.exists_sum_sq_eq_one_trivializationAt 𝓘(ℝ, CoordinateSpace n) W F
  set b := Module.finBasis ℂ W
  have hg' (i : ι) : tsupport (g i) ⊆ (trivializationAt W F (c i)).baseSet := (hg i).2
  refine ⟨∑ i, ∑ j, sectionEntry (trivializationAt W F (c i)) (g i) (hg' i) (b j) t'' χ hχ ℓ R ∘ₗ
      sectionEntry t ψ hψ v (trivializationAt W F (c i)) (g i) (hg' i)
        (b.coord j).toContinuousLinearMap P,
    sum_mem fun i _ ↦ sum_mem fun j _ ↦ comp_mem_classicalPseudodifferentialOperators
      (hR.2 _ _ _ _ _ _ _ _) (hP.2 _ _ _ _ _ _ _ _), fun f hf ↦ ?_⟩
  have hs : (f • t.cutoffFrameSection ψ hψ v).tsupport ⊆ K :=
    (ContMDiffSection.tsupport_smul_function_subset_of_normedAlgebra f _).trans
      (inter_subset_left.trans hf)
  have hPs (x : M) (hx : P (f • t.cutoffFrameSection ψ hψ v) x ≠ 0) : ∑ i, g i x ^ 2 = 1 :=
    hg1 x (hPK' _ hs (by rw [ContMDiffSection.tsupport_def]; exact subset_closure hx))
  rw [sectionEntry_apply_eq_cutoffFrameCoeff, LinearMap.comp_apply,
    (P _).eq_sum_cutoffFrameCoeff_smul_cutoffFrameSection _ g hg' hPs b]
  simp only [map_sum, LinearMap.sum_apply, LinearMap.comp_apply,
    sectionEntry_apply_eq_cutoffFrameCoeff]

/-- **Conjugation by operators of order `0`.** If the bundles `E` and `F` have finite-dimensional
fibres, `P : Γ(E) → Γ(F)` is a classical pseudodifferential operator of order `m`, and
`B : Γ(G) → Γ(E)` and `A : Γ(F) → Γ(G')` are ones of order `0`, then `A ∘ P ∘ B : Γ(G) → Γ(G')` is
a classical pseudodifferential operator of order `m`. -/
theorem comp_comp_mem_sectionClassicalPseudodifferentialOperators [FiniteDimensional ℂ V]
    [FiniteDimensional ℂ W] {U' : Type*} [NormedAddCommGroup U'] [NormedSpace ℂ U']
    {G' : M → Type*} [TopologicalSpace (TotalSpace U' G')] [∀ x, AddCommGroup (G' x)]
    [∀ x, Module ℝ (G' x)] [∀ x, Module ℂ (G' x)] [∀ x, TopologicalSpace (G' x)]
    [FiberBundle U' G'] [VectorBundle ℝ U' G'] [VectorBundle ℂ U' G']
    [ContMDiffVectorBundle ∞ U' G' 𝓘(ℝ, CoordinateSpace n)] {m : ℝ}
    {B : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); U, G⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}
    {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
    {A : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); U', G'⟯}
    (hA : A ∈ sectionClassicalPseudodifferentialOperators 0)
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hB : B ∈ sectionClassicalPseudodifferentialOperators 0) :
    A ∘ₗ P ∘ₗ B ∈ sectionClassicalPseudodifferentialOperators m := by
  simpa using comp_mem_sectionClassicalPseudodifferentialOperators hA
    (comp_mem_sectionClassicalPseudodifferentialOperators hP hB)

/-- **Conjugation by an invertible operator of order `0` preserves the order.** Let
`G : Γ(E) ≃ Γ(F)` be a linear isomorphism such that `G` and `G⁻¹` are classical pseudodifferential
operators of order `0`. If `R : Γ(E) → Γ(E)` is a classical pseudodifferential operator of order
`m`, then so is its conjugate `G R G⁻¹ : Γ(F) → Γ(F)`. -/
theorem conj_mem_sectionClassicalPseudodifferentialOperators [FiniteDimensional ℂ V] {m : ℝ}
    {R : Module.End ℂ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}
    (hR : R ∈ sectionClassicalPseudodifferentialOperators m)
    (G : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ ≃ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯)
    (hG : (G : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯) ∈
      sectionClassicalPseudodifferentialOperators 0)
    (hG' : (G.symm : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ →ₗ[ℂ]
      Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) ∈ sectionClassicalPseudodifferentialOperators 0) :
    G.conj R ∈ sectionClassicalPseudodifferentialOperators m := by
  rw [LinearEquiv.conj_apply, LinearMap.comp_assoc]
  exact comp_comp_mem_sectionClassicalPseudodifferentialOperators hG hR hG'

/-- **Powers.** If `P : Γ(E) → Γ(E)` is a classical pseudodifferential operator of order `m` on a
bundle with finite-dimensional fibre, then `P ^ k` has order `k * m`. -/
theorem pow_mem_sectionClassicalPseudodifferentialOperators [FiniteDimensional ℂ V] {m : ℝ}
    {P : Module.End ℂ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (k : ℕ) :
    P ^ k ∈ sectionClassicalPseudodifferentialOperators (k * m) := by
  induction k with
  | zero =>
    rw [pow_zero, Nat.cast_zero, zero_mul, Module.End.one_eq_id]
    exact id_mem_sectionClassicalPseudodifferentialOperators
  | succ k ih =>
    rw [pow_succ', Module.End.mul_eq_comp, Nat.cast_succ, add_one_mul, add_comm]
    exact comp_mem_sectionClassicalPseudodifferentialOperators hP ih

/-- **The Laplacian has order `2m`.** If `P : Γ(E) → Γ(F)`, `P' : Γ(F) → Γ(E)`,
`Q : Γ(F) → Γ(G)` and `Q' : Γ(G) → Γ(F)` are classical pseudodifferential operators of order `m`,
then so is `P P' + Q' Q : Γ(F) → Γ(F)`, of order `2m`. -/
theorem comp_add_comp_mem_sectionClassicalPseudodifferentialOperators [FiniteDimensional ℂ V]
    [FiniteDimensional ℂ U] {m : ℝ}
    {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
    {P' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}
    {Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); U, G⟯}
    {Q' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); U, G⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hP' : P' ∈ sectionClassicalPseudodifferentialOperators m)
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m)
    (hQ' : Q' ∈ sectionClassicalPseudodifferentialOperators m) :
    P ∘ₗ P' + Q' ∘ₗ Q ∈ sectionClassicalPseudodifferentialOperators (2 * m) := by
  rw [two_mul]
  exact add_mem (comp_mem_sectionClassicalPseudodifferentialOperators hP hP')
    (comp_mem_sectionClassicalPseudodifferentialOperators hQ' hQ)

end Composition

/-! ### Entries along arbitrary sections -/

section EntryAlongSection

variable [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)] [FiniteDimensional ℂ V] {m : ℝ}
  {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
  (t' : Trivialization W (π W F)) [MemTrivializationAtlas t']
  (χ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (hχ : tsupport χ ⊆ t'.baseSet) (ℓ : W →L[ℂ] ℂ)

/-- `TauCeti.cutoffFrameCoeff_comp_comp_toSpanSingleton_mem_classicalPseudodifferentialOperators`
for a section with compact support, which is a finite sum of cut-off frame sections. -/
private theorem cutoffFrameCoeff_comp_comp_toSpanSingleton_mem_of_isCompact
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    {s : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯} (hs : IsCompact s.tsupport) :
    t'.cutoffFrameCoeff χ hχ ℓ ∘ₗ P ∘ₗ (LinearMap.toSpanSingleton _ _ s).restrictScalars ℂ ∈
      classicalPseudodifferentialOperators m := by
  set b := Module.finBasis ℂ V
  -- `s` is a sum of cut-off frame sections `ψᵢ tᵢ⁻¹ bⱼ` with coefficients `aᵢⱼ`, so reading `P`
  -- along `s` is a sum of entries of `P` composed with multiplications by these coefficients.
  obtain ⟨ι, _, c, ψ, hψ, a, hs'⟩ := ContMDiffSection.exists_eq_sum_sum_smul_cutoffFrameSection hs b
  have heq : t'.cutoffFrameCoeff χ hχ ℓ ∘ₗ P ∘ₗ
      (LinearMap.toSpanSingleton _ _ s).restrictScalars ℂ =
      ∑ i, ∑ j, sectionEntry (trivializationAt V E (c i)) (ψ i) (hψ i) (b j) t' χ hχ ℓ P ∘ₗ
        LinearMap.mulLeft ℂ (a i j) := by
    refine LinearMap.ext fun f ↦ ?_
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.restrictScalars_apply,
      LinearMap.toSpanSingleton_apply, hs']
    simp only [Finset.smul_sum, smul_smul, map_sum, LinearMap.sum_apply, LinearMap.comp_apply,
      LinearMap.mulLeft_apply, sectionEntry_apply_eq_cutoffFrameCoeff, mul_comm]
  rw [heq]
  exact sum_mem fun i _ ↦ sum_mem fun j _ ↦
    comp_mulLeft_mem_classicalPseudodifferentialOperators (hP.2 _ _ _ _ _ _ _ _) _

/-- **Reading an operator along a section.** If `P` is a classical pseudodifferential operator of
order `m` from `E` to `F`, then for every smooth section `s` of `E`, every trivialization `t'` of
`F` in its atlas, every real smooth function `χ` supported in its base set and every
complex-linear functional `ℓ` on the model fibre of `F`, the operator
`f ↦ χ · ℓ(t' (P (f · s)))` is a classical pseudodifferential operator of order `m` on `M`. The
entries of `P` (`TauCeti.sectionEntry`) are the case of cut-off frame sections `s = ψ t⁻¹ v`. -/
theorem cutoffFrameCoeff_comp_comp_toSpanSingleton_mem_classicalPseudodifferentialOperators
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (s : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) :
    t'.cutoffFrameCoeff χ hχ ℓ ∘ₗ P ∘ₗ (LinearMap.toSpanSingleton _ _ s).restrictScalars ℂ ∈
      classicalPseudodifferentialOperators m := by
  refine mem_classicalPseudodifferentialOperators_iff_forall_isCompact.2
    ⟨hP.1.cutoffFrameCoeff_comp_comp_toSpanSingleton t' χ hχ ℓ s, fun K hK ↦ ?_⟩
  -- On functions supported in `K`, `s` may be replaced by a section with compact support.
  obtain ⟨s', hs', hss'⟩ := hK.exists_isCompact_tsupport_forall_smul_eq ℂ s
  refine ⟨_, cutoffFrameCoeff_comp_comp_toSpanSingleton_mem_of_isCompact t' χ hχ ℓ hP hs',
    fun f hf ↦ ?_⟩
  simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply,
    LinearMap.toSpanSingleton_apply, hss' f hf]

end EntryAlongSection

end TauCeti
