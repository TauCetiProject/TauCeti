/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Distribution.TestFunction
public import TauCeti.Analysis.Distribution.TestFunction.Basic
import Mathlib.Analysis.Calculus.AddTorsor.AffineMap
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.BumpFunction.UniformCutoff
import TauCeti.Analysis.Calculus.ContDiff.Cutoff
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.Analysis.Distribution.TestFunction.Postcomp

/-!
# Finite localization of test functions

A test function is a finite sum of tests subordinate to any open cover of its support
(`TestFunction.exists_sum_subordinate`). For a finite cover with a distinguished open set `Z`,
one can separate the piece supported in `Z`
(`TestFunction.exists_add_sum_eq_of_tsupport_subset_biUnion_union`). Consequently, an additive
map on test functions that vanishes locally vanishes globally, even without continuity
(`AddMonoidHom.eq_zero_of_locally_vanishing`).

## Choosing cutoffs

Given a neighbourhood `W` of the support of a test `φ`, one can choose a cutoff equal to one
near its support whose own support still has `W` as a neighbourhood
(`TestFunction.exists_cutoff_of_mem_nhdsSet_tsupport`). Two tests on `Ω` of possibly different
orders have a common cutoff of any order equal to one near the union of their supports
(`TestFunction.exists_eventually_eq_one_nhdsSet_tsupport_union`). A family of tests on different
open sets admits a family of cutoffs equal to one on the respective supports
(`TestFunction.exists_forall_eq_one_of_mem_tsupport`). Iterating, it admits three nested families of
cutoffs, the first two equal to one near the support of the previous function and the last equal to
one on it (`TestFunction.exists_nested_cutoffs`). These results hold in infinite dimension because
every test function is then zero (`TestFunction.eq_zero_of_not_finiteDimensional`).

In finite dimension, let `K ⊆ Ω` be compact and `W` any neighbourhood of `K`. The following
constructions give tests on `Ω` supported in `W`, even when `W` extends outside `Ω`.

* `TestFunction.exists_cutoff_tsupport_subset` gives a real cutoff with values in `[0, 1]` equal
  to one near `K`. For values in a normed real space with `1`, use
  `TestFunction.exists_eventually_eq_one_tsupport_subset`.
* For a singleton, `TestFunction.exists_tsupport_subset_apply_eq` prescribes the value at the
  point. `TestFunction.exists_eqOn_one_tsupport_subset` gives an open neighbourhood of the point
  on which the cutoff is one.

For a bounded set `K` and `δ > 0`,
`Bornology.IsBounded.exists_forall_testFunction_cutoff_affineEquiv` gives a constant `D`. If an
affine equivalence `T` maps `A` into `K` and the open set `S` onto a set containing the
`δ`-neighbourhood of `T '' A`, there is a nonnegative test function `ψ` on `S`, at least one on `A`,
with `|∂_e ∂_e ψ| ≤ D * ‖T.linear e‖ ^ 2`.

## Dividing and multiplying tests

If `φ` is nonzero and `C^n` at each point of the closed support of a test `ψ`, there is a test
`g` of the same order with `ψ = φ g` pointwise
(`TestFunction.exists_eq_mul_of_tsupport_subset_support`). The proof takes `g = ψ / φ`.
This quotient vanishes locally off the support of `ψ`, so no regularity of `φ` is needed there
(`ContDiff.mul_inv_of_forall_notMem_tsupport`). If `φ` is
itself a test function and `φ x ≠ 0`, applying this to a cutoff supported where `φ` is nonzero
gives a test-function multiple of `φ` equal to one near `x`
(`TestFunction.exists_eventually_eq_one_and_mul_eq`).

Multiplication by a `C^n` scalar function `χ : E → 𝕜` whose closed support meets `Ω` only inside
an open set `U` sends tests on `Ω` to tests on `U`. This is `TestFunction.cutoffCLM`, a continuous
`𝕜`-linear map `𝓓^{n}(Ω, F) →L[𝕜] 𝓓^{n}(U, F)` for the LF topologies. It is used to glue
distributions and currents defined on the members of an open cover.

The decomposition multiplies by a finite smooth partition of unity on the compact support
(`IsCompact.exists_contDiff_tsupport_subset_finset_sum_eq_one`, built from Mathlib's
`SmoothPartitionOfUnity.exists_isSubordinate`), and the cutoff packages
`IsCompact.exists_contDiff_cutoff` as a test function. This is the partition-of-unity localization
of distributions described in Hörmander, *The Analysis of Linear Partial Differential Operators I*,
§2.2 (Localization).
-/

public section

open Set TopologicalSpace Filter
open scoped Distributions ContDiff Topology

namespace TestFunction

section Cutoff

variable {𝕜 E F : Type*} [NormedField 𝕜] [NormedAlgebra ℝ 𝕜]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace 𝕜 F]
  {Ω U : Opens E} {n : ℕ∞} {χ : E → 𝕜}

/-- Multiplication `φ ↦ χ φ` by a `C^n` function `χ` whose topological support meets `Ω` only
inside `U`, as a continuous `𝕜`-linear map from tests on `Ω` to tests on `U`. When `U = Ω`,
this agrees with Mathlib's `TestFunction.smulLeftCLM`. -/
noncomputable def cutoffCLM (hχ : ContDiff ℝ n χ) (hχU : tsupport χ ∩ Ω ⊆ U) :
    𝓓^{n}(Ω, F) →L[𝕜] 𝓓^{n}(U, F) :=
  letI : NontriviallyNormedField 𝕜 :=
    { non_trivial := NormedSpace.exists_lt_norm ℝ 𝕜 1 }
  letI product (φ : 𝓓^{n}(Ω, F)) : 𝓓^{n}(U, F) :=
    ⟨fun x ↦ χ x • φ x, hχ.smul φ.contDiff, φ.hasCompactSupport.smul_left,
      (subset_inter (tsupport_smul_subset_left _ _) (tsupport_smul_subset_right _ _)).trans <|
        (inter_subset_inter_right _ φ.tsupport_subset).trans hχU⟩
  -- On tests supported in `K`, the product is supported in `K ∩ tsupport χ`, which lies in `U`.
  letI K' (K : Compacts E) : Compacts E :=
    ⟨K ∩ tsupport χ, K.isCompact.inter_right (isClosed_tsupport χ)⟩
  haveI hK'U (K : Compacts E) (hKΩ : (K : Set E) ⊆ Ω) : (K' K : Set E) ⊆ U :=
    fun _ hx ↦ hχU ⟨hx.2, hKΩ hx.1⟩
  haveI hsupp {K : Compacts E} (f : 𝓓^{n}_{K}(E, F)) :
      Function.support (fun x ↦ χ x • f x) ⊆ (K' K : Set E) :=
    fun _ hx ↦ ⟨f.support_subset (Function.support_smul_subset_right _ _ hx),
      subset_tsupport _ (Function.support_smul_subset_left _ _ hx)⟩
  TestFunction.limitCLM 𝕜 product
    (fun K hKΩ ↦
      letI M : 𝓓^{n}_{K}(E, F) →L[𝕜] 𝓓^{n}_{K' K}(E, F) :=
        { toFun f := .of_support_subset (hχ.smul f.contDiff) (hsupp f)
          map_add' f g := by ext; simp [ContDiffMapSupportedIn.coe_of_support_subset, smul_add]
          map_smul' c f := by
            ext; simp [ContDiffMapSupportedIn.coe_of_support_subset, smul_comm c]
          cont := by
            refine (ContDiffMapSupportedIn.continuous_iff_comp _).2 fun i ↦ ?_
            refine ((ContDiffMapSupportedIn.structureMapCLM ℝ n i).continuous.comp
              (ContDiffMapSupportedIn.bilinLeftCLM (ContinuousLinearMap.lsmul 𝕜 𝕜).flip hχ
                (K := K)).continuous).congr fun f ↦ ?_
            have hf : ⇑(ContDiffMapSupportedIn.of_support_subset (hχ.smul f.contDiff) (hsupp f)) =
                fun x ↦ χ x • f x :=
              funext <| ContDiffMapSupportedIn.coe_of_support_subset _ _
            ext x : 1
            simp [ContDiffMapSupportedIn.structureMapCLM_apply, hf] }
      ofSupportedInCLM 𝕜 (hK'U K hKΩ) ∘L M)
    (fun K hKΩ f ↦ by
      ext x
      simp only [ContinuousLinearMap.comp_apply, coe_ofSupportedInCLM, coe_ofSupportedIn,
        ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
        ContDiffMapSupportedIn.coe_of_support_subset, product, coe_mk, Pi.smul_apply'])

@[simp]
theorem cutoffCLM_apply (hχ : ContDiff ℝ n χ) (hχU : tsupport χ ∩ Ω ⊆ U) (φ : 𝓓^{n}(Ω, F))
    (x : E) : cutoffCLM hχ hχU φ x = χ x • φ x := by
  rw [cutoffCLM]
  -- Matching the limit map needs `erw` to unfold the local field instance and identify
  -- the support bound for `K' K` with the one for `K ∩ tsupport χ`.
  erw [limitCLM_apply]
  exact congrFun coe_mk x

/-- Multiplying by a cutoff does not enlarge the support of a test function. -/
theorem tsupport_cutoffCLM_subset (hχ : ContDiff ℝ n χ) (hχU : tsupport χ ∩ Ω ⊆ U)
    (φ : 𝓓^{n}(Ω, F)) : tsupport (cutoffCLM hχ hχU φ : E → F) ⊆ tsupport χ ∩ tsupport φ :=
  tsupport_subset_inter_of_apply_eq_smul (cutoffCLM_apply hχ hχU φ)

end Cutoff

section Localization

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {Ω : Opens E} {n : ℕ∞}

/-- A test function is a finite sum of test functions supported in members of an open cover
of its topological support. The summands are pointwise no larger in norm than the test function
itself. -/
theorem exists_sum_subordinate (φ : 𝓓^{n}(Ω, F)) {ι : Type*} (U : ι → Set E)
    (hU : ∀ i, IsOpen (U i)) (hcover : tsupport φ ⊆ ⋃ i, U i) :
    ∃ (s : Finset ι) (ψ : s → 𝓓^{n}(Ω, F)),
      (∀ i, tsupport (ψ i) ⊆ U i) ∧ ∑ i, ψ i = φ ∧ ∀ i x, ‖ψ i x‖ ≤ ‖φ x‖ := by
  classical
  by_cases hE : FiniteDimensional ℝ E
  swap
  · exact ⟨∅, isEmptyElim, isEmptyElim, by simp [eq_zero_of_not_finiteDimensional φ hE],
      isEmptyElim⟩
  obtain ⟨s, χ, hχ, hχ0, hχ1, hsum⟩ :=
    φ.hasCompactSupport.isCompact.exists_contDiff_tsupport_subset_finset_sum_eq_one hU hcover
  let ψ : s → 𝓓^{n}(Ω, F) := fun i ↦
    ⟨fun x ↦ χ i x • φ x, ((hχ i).1.of_le (by simp)).smul φ.contDiff,
      φ.hasCompactSupport.smul_left, (tsupport_smul_subset_right _ _).trans φ.tsupport_subset⟩
  refine ⟨s, ψ, fun i ↦ (tsupport_smul_subset_left _ _).trans (hχ i).2.2, ?_, fun i x ↦ ?_⟩
  · ext x
    simp only [sum_apply]
    by_cases hx : x ∈ tsupport φ
    · simp only [ψ, coe_mk, ← Finset.sum_smul, Finset.sum_coe_sort s (fun i ↦ χ i x),
        hsum x hx, one_smul]
    · simp [ψ, image_eq_zero_of_notMem_tsupport hx]
  · -- Each summand is `χ i • φ` with `0 ≤ χ i ≤ 1`.
    have hle : χ i x ≤ 1 := (Finset.single_le_sum (fun j _ ↦ hχ0 j x) i.property).trans (hχ1 x)
    simpa [ψ, norm_smul, abs_of_nonneg (hχ0 i x)] using
      mul_le_of_le_one_left (norm_nonneg (φ x)) hle

/-- A test function supported in `(⋃ i ∈ t, U i) ∪ Z`, for finitely many open sets `U i` and an
open set `Z`, is the sum of a test function supported in `Z` and test functions supported in the
`U i`. -/
theorem exists_add_sum_eq_of_tsupport_subset_biUnion_union (φ : 𝓓^{n}(Ω, F)) {ι : Type*}
    {t : Finset ι} {U : ι → Set E} (hU : ∀ i ∈ t, IsOpen (U i)) {Z : Set E} (hZ : IsOpen Z)
    (hφ : tsupport φ ⊆ (⋃ i ∈ t, U i) ∪ Z) :
    ∃ (φ₀ : 𝓓^{n}(Ω, F)) (φs : t → 𝓓^{n}(Ω, F)),
      tsupport φ₀ ⊆ Z ∧ (∀ i, tsupport (φs i) ⊆ U i) ∧ φ₀ + ∑ i, φs i = φ := by
  classical
  obtain ⟨s, ψ, hψ, hsum, -⟩ := φ.exists_sum_subordinate
    (fun i : Option t ↦ i.elim Z fun i ↦ U i) (by rintro (_ | i); exacts [hZ, hU i i.property])
    fun x hx ↦ by
      rcases hφ hx with hx | hx
      · obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 hx
        exact mem_iUnion.2 ⟨some ⟨i, hi⟩, hxi⟩
      · exact mem_iUnion.2 ⟨none, hx⟩
  -- Extend the pieces by zero from `s` to all of `Option t`.
  let φs : Option t → 𝓓^{n}(Ω, F) := fun i ↦ if h : i ∈ s then ψ ⟨i, h⟩ else 0
  have hφs (i : Option t) : tsupport (φs i) ⊆ i.elim Z fun i ↦ U i := by
    by_cases h : i ∈ s
    · simpa [φs, h] using hψ ⟨i, h⟩
    · simp [φs, h]
  refine ⟨φs none, fun i ↦ φs (some i), hφs none, fun i ↦ hφs (some i),
    (Fintype.sum_option φs).symm.trans ?_⟩
  rw [← hsum, ← Finset.sum_subset (Finset.subset_univ s) fun i _ h ↦ by simp [φs, h],
    ← Finset.sum_coe_sort s]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [φs]

end Localization

section FiniteDimensional

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {Ω : Opens E} {n : ℕ∞}

/-- A compact subset `K` of the domain has a test function with values in `[0, 1]`, equal to one
on a neighbourhood of `K`, whose topological support lies in a given neighbourhood `W` of `K`. -/
theorem exists_cutoff_tsupport_subset {K W : Set E} (hK : IsCompact K) (hKW : W ∈ 𝓝ˢ K)
    (hKΩ : K ⊆ Ω) :
    ∃ χ : 𝓓^{n}(Ω, ℝ), (∀ x, χ x ∈ Icc 0 1) ∧ (∀ᶠ x in 𝓝ˢ K, χ x = 1) ∧ tsupport χ ⊆ W := by
  obtain ⟨χ, hχ, hχ01, hχ1, hχc, hχW⟩ := hK.exists_contDiff_cutoff (isOpen_interior.inter Ω.isOpen)
    (subset_inter (subset_interior_iff_mem_nhdsSet.2 hKW) hKΩ)
  refine ⟨⟨χ, hχ.of_le (by simp), hχc, hχW.trans inter_subset_right⟩, ?_⟩
  rw [coe_mk]
  exact ⟨fun x ↦ hχ01 ⟨x, rfl⟩, subset_interior_iff_mem_nhdsSet.1 hχ1,
    hχW.trans (inter_subset_left.trans interior_subset)⟩

/-- A compact subset `K` of the domain has a test function valued in any normed real vector space
with `1`, equal to one on a neighbourhood of `K`, whose topological support lies in a given
neighbourhood `W` of `K`. -/
theorem exists_eventually_eq_one_tsupport_subset {𝕜 : Type*} [NormedAddCommGroup 𝕜]
    [NormedSpace ℝ 𝕜] [One 𝕜] {K W : Set E} (hK : IsCompact K) (hKW : W ∈ 𝓝ˢ K) (hKΩ : K ⊆ Ω) :
    ∃ χ : 𝓓^{n}(Ω, 𝕜), (∀ᶠ x in 𝓝ˢ K, χ x = 1) ∧ tsupport χ ⊆ W := by
  obtain ⟨χ, -, hχ1, hχW⟩ := exists_cutoff_tsupport_subset (n := n) hK hKW hKΩ
  let L := ContinuousLinearMap.toSpanSingleton ℝ (1 : 𝕜)
  exact ⟨postcompCLM L χ, hχ1.mono fun x hx ↦ by simp [L, hx],
    (tsupport_postcompCLM_subset L χ).trans hχW⟩

/-- Every compact subset of the domain has a test function with values in `[0, 1]` that is equal
to one on a neighbourhood of it. -/
theorem exists_eventually_eq_one {K : Set E} (hK : IsCompact K) (hKΩ : K ⊆ Ω) :
    ∃ χ : 𝓓^{n}(Ω, ℝ), (∀ᶠ x in 𝓝ˢ K, χ x = 1) ∧ ∀ x, χ x ∈ Icc 0 1 := by
  obtain ⟨χ, hχ01, hχ1, -⟩ := exists_cutoff_tsupport_subset (n := n) hK Filter.univ_mem hKΩ
  exact ⟨χ, hχ1, hχ01⟩

/-- Every point of the domain has a test function that is equal to one near it. -/
theorem exists_eventually_eq_one_nhds {x : E} (hx : x ∈ Ω) :
    ∃ χ : 𝓓^{n}(Ω, ℝ), ∀ᶠ y in 𝓝 x, χ y = 1 :=
  (exists_eventually_eq_one isCompact_singleton (singleton_subset_iff.2 hx)).imp fun _ h ↦ by
    simpa only [nhdsSet_singleton] using h.1

/-- Every point `x` of the domain has a test function equal to one on an open neighbourhood
`B ≤ Ω` of `x`. -/
theorem exists_opens_le_forall_eq_one {x : E} (hx : x ∈ Ω) :
    ∃ (χ : 𝓓^{n}(Ω, ℝ)) (B : Opens E), B ≤ Ω ∧ x ∈ B ∧ ∀ y ∈ B, χ y = 1 := by
  obtain ⟨χ, hχ⟩ := exists_eventually_eq_one_nhds (n := n) hx
  obtain ⟨U, hU1, hU, hxU⟩ := eventually_nhds_iff.1 hχ
  exact ⟨χ, ⟨U ∩ Ω, hU.inter Ω.isOpen⟩, fun _ hy ↦ hy.2, ⟨hxU, hx⟩, fun y hy ↦ hU1 y hy.1⟩

/-- Every point of the domain has a test function taking a prescribed value at it and supported
in a given neighbourhood of it. -/
theorem exists_tsupport_subset_apply_eq {x : E} {s : Set E} (hs : s ∈ 𝓝 x) (hx : x ∈ Ω)
    (v : F) : ∃ φ : 𝓓^{n}(Ω, F), tsupport φ ⊆ s ∧ φ x = v := by
  obtain ⟨χ, -, hχ, hχs⟩ := exists_cutoff_tsupport_subset (n := n) (isCompact_singleton (x := x))
    (by rwa [nhdsSet_singleton]) (singleton_subset_iff.2 hx)
  let L := ContinuousLinearMap.toSpanSingleton ℝ v
  exact ⟨postcompCLM L χ, (tsupport_postcompCLM_subset L χ).trans hχs,
    by simp [L, hχ.self_of_nhdsSet x rfl]⟩

/-- Every point `x` of the domain has a test function equal to one on an open neighbourhood of `x`
and supported in a given neighbourhood of `x`. -/
theorem exists_eqOn_one_tsupport_subset {𝕜 : Type*} [NormedAddCommGroup 𝕜] [NormedSpace ℝ 𝕜]
    [One 𝕜] {x : E} {U : Set E} (hU : U ∈ 𝓝 x) (hx : x ∈ Ω) :
    ∃ χ : 𝓓^{n}(Ω, 𝕜), ∃ V, IsOpen V ∧ x ∈ V ∧ EqOn χ 1 V ∧ tsupport χ ⊆ U := by
  obtain ⟨χ, hχ1, hχs⟩ := exists_eventually_eq_one_tsupport_subset (n := n) (𝕜 := 𝕜)
    (isCompact_singleton (x := x)) (by rwa [nhdsSet_singleton]) (singleton_subset_iff.2 hx)
  rw [nhdsSet_singleton] at hχ1
  obtain ⟨V, hV1, hV, hxV⟩ := eventually_nhds_iff.1 hχ1
  exact ⟨χ, V, hV, hxV, hV1, hχs⟩

/-- A real test function bounded in norm by one can realize the signs of arbitrary coefficients
on a finite subset of its domain. -/
theorem exists_norm_le_one_mul_eq_abs {s : Finset E} (a : E → ℝ) (hs : (s : Set E) ⊆ Ω) :
    ∃ φ : 𝓓^{n}(Ω, ℝ), (∀ x, ‖φ x‖ ≤ 1) ∧ ∀ x ∈ s, a x * φ x = |a x| := by
  classical
  obtain ⟨χ, hχ, hχ01⟩ := exists_eventually_eq_one (n := n) s.finite_toSet.isCompact hs
  let p := s.filter fun x => 0 ≤ a x
  let q := s.filter fun x => a x < 0
  let U : Opens E := ⟨(Ω : Set E) \ (q : Set E), Ω.isOpen.sdiff q.finite_toSet.isClosed⟩
  have hpU : (p : Set E) ⊆ U := by
    intro x hx
    simp only [p, Finset.mem_coe, Finset.mem_filter] at hx
    exact ⟨hs hx.1, by simp [q, hx.1, not_lt.mpr hx.2]⟩
  obtain ⟨ψ, hψ, hψ01⟩ :=
    exists_eventually_eq_one (n := n) p.finite_toSet.isCompact hpU
  let φ : 𝓓^{n}(Ω, ℝ) :=
    ⟨fun x => χ x * (2 * ψ x - 1),
      χ.contDiff.mul ((contDiff_const.mul ψ.contDiff).sub contDiff_const),
      χ.hasCompactSupport.mul_right,
      tsupport_mul_subset_left.trans χ.tsupport_subset⟩
  refine ⟨φ, fun x => ?_, fun x hx => ?_⟩
  · have h₁ := hχ01 x
    have h₂ := hψ01 x
    rw [Real.norm_eq_abs, abs_le]
    dsimp [φ]
    constructor <;> nlinarith [h₁.1, h₁.2, h₂.1, h₂.2]
  · have hχx : χ x = 1 := hχ.self_of_nhdsSet x hx
    by_cases hxpos : 0 ≤ a x
    · have hψx : ψ x = 1 := hψ.self_of_nhdsSet x (by simp [p, hx, hxpos])
      norm_num [φ, hχx, hψx, abs_of_nonneg hxpos]
    · have hxU : x ∉ U := by simp [U, q, hx, lt_of_not_ge hxpos]
      have hψx : ψ x = 0 := ψ.zero_on_compl hxU
      simp [φ, hχx, hψx, abs_of_neg (lt_of_not_ge hxpos)]

end FiniteDimensional

section SupportCutoffs

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {Ω : Opens E} {n : ℕ∞}

/-- A test function `φ` has a real cutoff of any order, equal to one near its support and
taking values in `[0, 1]`. Any given neighbourhood `W` of the support of `φ` can be kept as a
neighbourhood of the support of the cutoff, so cutoffs can be nested. -/
theorem exists_cutoff_of_mem_nhdsSet_tsupport {m : ℕ∞} (φ : 𝓓^{m}(Ω, F)) {W : Set E}
    (hW : W ∈ 𝓝ˢ (tsupport φ)) :
    ∃ χ : 𝓓^{n}(Ω, ℝ), (∀ x, χ x ∈ Icc 0 1) ∧ (∀ᶠ x in 𝓝ˢ (tsupport φ), χ x = 1) ∧
      W ∈ 𝓝ˢ (tsupport χ) := by
  by_cases hE : FiniteDimensional ℝ E
  · obtain ⟨χ, hχ01, hχ1, hχW⟩ := exists_cutoff_tsupport_subset (n := n)
      φ.hasCompactSupport.isCompact (isOpen_interior.mem_nhdsSet.2
        (subset_interior_iff_mem_nhdsSet.2 hW)) φ.tsupport_subset
    exact ⟨χ, hχ01, hχ1, subset_interior_iff_mem_nhdsSet.1 hχW⟩
  · exact ⟨0, by simp [eq_zero_of_not_finiteDimensional φ hE]⟩

/-- Two test functions of arbitrary orders on `Ω` have a common cutoff of any order equal to one
on a neighbourhood of the union of their supports. -/
theorem exists_eventually_eq_one_nhdsSet_tsupport_union {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] {m₁ m₂ : ℕ∞} (φ : 𝓓^{m₁}(Ω, F)) (ψ : 𝓓^{m₂}(Ω, G)) :
    ∃ χ : 𝓓^{n}(Ω, ℝ), ∀ᶠ x in 𝓝ˢ (tsupport φ ∪ tsupport ψ), χ x = 1 := by
  by_cases hE : FiniteDimensional ℝ E
  · exact (exists_eventually_eq_one (φ.hasCompactSupport.isCompact.union
      ψ.hasCompactSupport.isCompact) (union_subset φ.tsupport_subset ψ.tsupport_subset)).imp
      fun _ h ↦ h.1
  · exact ⟨0, by
      simp [eq_zero_of_not_finiteDimensional φ hE, eq_zero_of_not_finiteDimensional ψ hE]⟩

/-- A family of test functions `ψᵢ` on open sets `Ωᵢ` has cutoff test functions `χᵢ` on `Ωᵢ` equal
to one on the supports of the `ψᵢ`. -/
theorem exists_forall_eq_one_of_mem_tsupport {ι : Type*} {Ω : ι → Opens E} {m : ℕ∞}
    (ψ : ∀ i, 𝓓^{m}(Ω i, F)) :
    ∃ χ : ∀ i, 𝓓^{n}(Ω i, ℝ), ∀ i, ∀ y ∈ tsupport (ψ i), χ i y = 1 := by
  choose χ _ hχ _ using fun i ↦
    (ψ i).exists_cutoff_of_mem_nhdsSet_tsupport (n := n) Filter.univ_mem
  exact ⟨χ, fun i ↦ (hχ i).self_of_nhdsSet⟩

/-- A family of test functions `φᵢ` on open sets `Ωᵢ` has nested cutoff test functions on `Ωᵢ`:
`ψᵢ` equal to one near the support of `φᵢ`, `ψ₁ᵢ` equal to one near the support of `ψᵢ`, and
`θᵢ` equal to one on the support of `ψ₁ᵢ`. -/
theorem exists_nested_cutoffs {ι : Type*} {Ω : ι → Opens E} {m : ℕ∞} (φ : ∀ i, 𝓓^{m}(Ω i, F)) :
    ∃ ψ ψ₁ θ : ∀ i, 𝓓^{n}(Ω i, ℝ), (∀ i, ∀ᶠ y in 𝓝ˢ (tsupport (φ i)), ψ i y = 1) ∧
      (∀ i, ∀ᶠ y in 𝓝ˢ (tsupport (ψ i)), ψ₁ i y = 1) ∧ ∀ i, ∀ y ∈ tsupport (ψ₁ i), θ i y = 1 := by
  choose ψ _ hψ _ using fun i ↦ (φ i).exists_cutoff_of_mem_nhdsSet_tsupport (n := n) Filter.univ_mem
  choose ψ₁ _ hψ₁ _ using fun i ↦
    (ψ i).exists_cutoff_of_mem_nhdsSet_tsupport (n := n) Filter.univ_mem
  obtain ⟨θ, hθ⟩ := exists_forall_eq_one_of_mem_tsupport (n := n) ψ₁
  exact ⟨ψ, ψ₁, θ, hψ, hψ₁, hθ⟩

/-- A test function `ψ` is a test-function multiple of any function `φ` that is nonzero and
`C^n` at each point of the closed support of `ψ`. -/
theorem exists_eq_mul_of_tsupport_subset_support {𝕜 : Type*} [NormedField 𝕜] [NormedAlgebra ℝ 𝕜]
    {φ : E → 𝕜} {ψ : 𝓓^{n}(Ω, 𝕜)} (hφ : ∀ y ∈ tsupport ψ, ContDiffAt ℝ n φ y)
    (h : tsupport ψ ⊆ Function.support φ) :
    ∃ g : 𝓓^{n}(Ω, 𝕜), ∀ y, ψ y = φ y * g y := by
  have hzero (y : E) (hy : φ y = 0) : y ∉ tsupport ψ := fun hψ ↦ h hψ hy
  refine ⟨⟨fun y ↦ ψ y * (φ y)⁻¹, ψ.contDiff.mul_inv_of_forall_notMem_tsupport hφ hzero,
    ψ.hasCompactSupport.mul_right, tsupport_mul_subset_left.trans ψ.tsupport_subset⟩, fun y ↦ ?_⟩
  simpa only [coe_mk, div_eq_mul_inv] using
    (mul_div_cancel_of_imp' (a := ψ y) (b := φ y) fun hy ↦
      image_eq_zero_of_notMem_tsupport (hzero y hy)).symm

/-- A test function `χ` nonzero at `x` has a test-function multiple equal to one near `x`. -/
theorem exists_eventually_eq_one_and_mul_eq {𝕜 : Type*} [NormedField 𝕜] [NormedAlgebra ℝ 𝕜]
    {χ : 𝓓^{n}(Ω, 𝕜)} {x : E} (hχx : χ x ≠ 0) :
    ∃ ρ h : 𝓓^{n}(Ω, 𝕜), (∀ᶠ y in 𝓝 x, ρ y = 1) ∧ ∀ y, h y * χ y = ρ y := by
  have : FiniteDimensional ℝ E :=
    (χ.hasCompactSupport.eq_zero_or_finiteDimensional ℝ χ.continuous).resolve_left
      fun h ↦ hχx (congrFun h x)
  obtain ⟨ρ, hρ1, hρ⟩ := exists_eventually_eq_one_tsupport_subset (n := n) (𝕜 := 𝕜)
    (isCompact_singleton (x := x))
    (χ.continuous.isOpen_support.mem_nhdsSet.2 (singleton_subset_iff.2 hχx))
    (singleton_subset_iff.2 (χ.tsupport_subset (subset_tsupport _ hχx)))
  obtain ⟨g, hg⟩ := exists_eq_mul_of_tsupport_subset_support (fun _ _ ↦ χ.contDiff.contDiffAt) hρ
  exact ⟨ρ, g, by rwa [nhdsSet_singleton] at hρ1, fun y ↦ (mul_comm _ _).trans (hg y).symm⟩

end SupportCutoffs

end TestFunction

open Metric LineDeriv in
/-- **Uniform cutoffs in affine coordinates.** Let `K` be a bounded set in a finite-dimensional real
normed space `F` and let `δ > 0`. There is a constant `D` with the following property. Let `T` be an
affine equivalence onto `F`, let `T` map a set `A` into `K`, and let the image of an open set `S`
contain the open `δ`-neighbourhood of `T '' A`. Then there is a nonnegative test function `ψ` on `S`
which is at least `1` on `A` and satisfies `|∂_e ∂_e ψ| ≤ D * ‖T.linear e‖ ^ 2` for every vector
`e`. -/
theorem Bornology.IsBounded.exists_forall_testFunction_cutoff_affineEquiv {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] [FiniteDimensional ℝ F] {K : Set F} (hK : Bornology.IsBounded K) {δ : ℝ}
    (hδ : 0 < δ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (T : E ≃ᵃ[ℝ] F) (A : Set E) (S : Opens E), T '' A ⊆ K →
      thickening δ (T '' A) ⊆ T '' S → ∃ ψ : 𝓓(S, ℝ), (∀ x, 0 ≤ ψ x) ∧ (∀ x ∈ A, 1 ≤ ψ x) ∧
        ∀ e x : E, |∂_{e} (∂_{e} ψ) x| ≤ D * ‖T.linear e‖ ^ 2 := by
  obtain ⟨D, hD0, hcut⟩ := hK.exists_forall_contDiff_cutoff_thickening hδ 2
  refine ⟨D, hD0, fun T A S hA hS => ?_⟩
  obtain ⟨χ, hχ, hχc, hχ0, hχ1, hχs, hχD⟩ := hcut (T '' A) hA
  let g : E →ᴬ[ℝ] F := T.toContinuousAffineEquiv.toContinuousAffineMap
  let V : Opens F := ⟨thickening δ (T '' A), isOpen_thickening⟩
  let ψ : 𝓓(S, ℝ) := (⟨χ, hχ, hχc, hχs⟩ : 𝓓(V, ℝ)).compOfIsProperMap g.contDiff.contDiffOn
    T.toContinuousAffineEquiv.toHomeomorph.isProperMap
      fun _ hz => T.injective.mem_set_image.1 (hS hz)
  have hψ : ⇑ψ = χ ∘ g := TestFunction.compOfIsProperMap_apply _ _ _ _
  refine ⟨ψ, fun x => hψ ▸ hχ0 _, fun x hx => hψ ▸ hχ1 _ (mem_image_of_mem T hx), fun e x => ?_⟩
  have hg : g.contLinear e = T.linear e := by
    simp only [g, ContinuousAffineMap.coe_contLinear,
      ContinuousAffineEquiv.toContinuousAffineMap_toAffineMap,
      AffineEquiv.toAffineEquiv_toContinuousAffineEquiv, AffineEquiv.linear_toAffineMap,
      LinearEquiv.coe_toLinearMap]
  have h := ψ.norm_lineDerivOp_lineDerivOp_le_of_eq_comp hψ (x := x)
    (hχ.of_le (by simp)).contDiffAt (hχD 2 le_rfl _) e e
  rwa [hg, Real.norm_eq_abs, mul_assoc, ← sq] at h

namespace AddMonoidHom

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [AddCommMonoid G] {Ω : Opens E} {n : ℕ∞}

/-- An additive map on test functions vanishes if every point of the domain has an open
neighborhood on whose supported tests it vanishes. -/
theorem eq_zero_of_locally_vanishing (T : 𝓓^{n}(Ω, F) →+ G)
    (h : ∀ x ∈ Ω, ∃ U : Set E, IsOpen U ∧ x ∈ U ∧
      ∀ φ : 𝓓^{n}(Ω, F), tsupport φ ⊆ U → T φ = 0) : T = 0 := by
  classical
  choose U hU hxU hT using fun x : Ω ↦ h x x.property
  ext φ
  obtain ⟨s, ψ, hψ, hsum, -⟩ := φ.exists_sum_subordinate U hU fun x hx ↦
    mem_iUnion.mpr ⟨⟨x, φ.tsupport_subset hx⟩, hxU _⟩
  rw [← hsum, map_sum]
  exact Finset.sum_eq_zero fun i _ ↦ hT i (ψ i) (hψ i)

end AddMonoidHom
