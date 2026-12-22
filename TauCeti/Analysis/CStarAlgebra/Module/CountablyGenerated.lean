/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.ApproximateUnit.StrictlyPositive
public import TauCeti.Analysis.CStarAlgebra.Ideal
public import TauCeti.Analysis.CStarAlgebra.Module.Adjointable.Compact
public import TauCeti.Analysis.CStarAlgebra.Module.Factorization
public import TauCeti.Analysis.CStarAlgebra.Module.Unitary
public import TauCeti.Topology.Algebra.Module.Span
import TauCeti.Analysis.CStarAlgebra.Module.Adjointable.Multiplier
import TauCeti.Analysis.CStarAlgebra.PositiveLinearFunctional.Basic

/-!
# Countably generated Hilbert C⋆-modules

A Hilbert C⋆-module `E` over `A` is *countably generated* (`CStarModule.IsCountablyGenerated`)
when some countable subset `s ⊆ E` generates it after multiplication by coefficients, complex
linear span and norm closure: the complex span of the vectors `a • x`, `a : A`, `x ∈ s`, is dense
in `E`. For a right Hilbert `B`-module, written `CStarModule Bᵐᵒᵖ E`, the vectors `a • x` are the
products `x b`.

For complete `E`, countable generation is equivalent to σ-unitality of the C⋆-algebra `K_A(E)` of
module-compact operators, that is, to the existence of a strictly positive element
(`CStarModule.isCountablyGenerated_iff_exists_isStrictlyPositive`).

* From generators to a strictly positive element
  (`CStarModule.IsCountablyGenerated.exists_isStrictlyPositive`): by the factorization theorem
  each generator is `x = ⟪y, y⟫_A • y`, and the operators `θ_{y,y} θ_{y,y}` are positive. A
  positive functional `φ` on `K_A(E)` vanishing on all of them kills `θ_{y,y} T` for every `T` by
  the Cauchy–Schwarz inequality, and `θ_{y,y} θ_{b • y, v} = θ_{b • x, v}`. So `φ` vanishes on the
  rank-one operators `θ_{w,v}` for `w` in the closed span of the `b • x`, which is `E`, and hence
  on their closed span `K_A(E)`. The strictly positive element is then a weighted sum of the
  `θ_{y,y} θ_{y,y}`
  (`TauCeti.CStarAlgebra.exists_isStrictlyPositive_of_forall_apply_eq_zero_imp_eq_zero`).
* From a strictly positive element to generators
  (`CStarModule.isCountablyGenerated_of_exists_isStrictlyPositive`): `K_A(E)` then has a
  sequential approximate unit `u n`, and `u n z → z` for every vector
  (`TauCeti.AdjointableMap.tendsto_compactOperatorIdeal_apply_of_isApproximateUnit`).
  Approximating `u n` within `1 / (n + 1)` by a finite sum
  `Σ θ_{x_i, y_i}`, whose value at `z` is `Σ ⟪y_i, z⟫_A • x_i`, the countably many vectors `x_i`
  generate `E`.

σ-unitality of `K_A(E)` is the hypothesis needed for Kasparov's stabilization theorem.

## Main declarations

* `CStarModule.IsCountablyGenerated`: countable generation of a Hilbert C⋆-module, with
  `CStarModule.isCountablyGenerated_iff`,
  `CStarModule.isCountablyGenerated_of_topologicalClosure_eq_top` and the generating-sequence form
  `CStarModule.isCountablyGenerated_iff_exists_seq`, and its transport along continuous
  coefficient-linear maps with dense range (`CStarModule.IsCountablyGenerated.of_denseRange`) and
  along module unitaries (`CStarModule.IsCountablyGenerated.of_unitary`), and to a module embedded
  by an adjointable isometry (`CStarModule.IsCountablyGenerated.of_adjoint_comp_self_eq_id`).
  Complete separable modules are countably generated
  (`CStarModule.isCountablyGenerated_of_separableSpace`).
* `CStarModule.isCountablyGenerated_iff_exists_isStrictlyPositive`: for complete `E`, countable
  generation is equivalent to `K_A(E)` having a strictly positive element, with the two
  directions `CStarModule.IsCountablyGenerated.exists_isStrictlyPositive` and
  `CStarModule.isCountablyGenerated_of_exists_isStrictlyPositive`.
* `CStarModule.isCountablyGenerated_iff_of_starAlgEquiv`: the same criterion read on any
  C⋆-algebra `⋆`-isomorphic to `K_A(E)`.
* `CStarModule.IsCountablyGenerated.separableSpace`: a countably generated module over a separable
  C⋆-algebra is separable. In particular a Hilbert space countably generated over `ℂ` is
  separable, so for a nonseparable Hilbert space `H` the algebra `K(H)` is not σ-unital
  (`CStarModule.not_exists_isStrictlyPositive_compactOperatorIdeal_of_not_separableSpace`).

## References

* Iain Raeburn and Dana P. Williams, *Morita Equivalence and Continuous-Trace C⋆-Algebras*,
  Chapter 5.
-/

public section

noncomputable section

open TauCeti TauCeti.AdjointableMap
open scoped ComplexOrder

namespace CStarModule

variable (A E : Type*) [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul A E] [CStarModule A E]

/-- A Hilbert C⋆-module `E` over `A` is *countably generated* when some countable subset `s`
generates it after multiplication by coefficients, complex linear span and norm closure: the
complex span of the vectors `a • x`, `a : A`, `x ∈ s`, is dense in `E`. -/
def IsCountablyGenerated : Prop :=
  ∃ s : Set E, s.Countable ∧
    Dense (Submodule.span ℂ {z | ∃ a : A, ∃ x ∈ s, a • x = z} : Set E)

variable {A E}

section Generators

omit [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [CStarModule A E]

/-- Unfolding `IsCountablyGenerated`: some countable `s` has dense complex span of the vectors
`a • x`, `a : A`, `x ∈ s`. -/
theorem isCountablyGenerated_iff :
    IsCountablyGenerated A E ↔ ∃ s : Set E, s.Countable ∧
      Dense (Submodule.span ℂ {z | ∃ a : A, ∃ x ∈ s, a • x = z} : Set E) :=
  Iff.rfl

/-- A countable set `s` whose generated closed submodule is all of `E` shows that `E` is countably
generated. -/
theorem isCountablyGenerated_of_topologicalClosure_eq_top {s : Set E} (hs : s.Countable)
    (h : (Submodule.span ℂ {z | ∃ a : A, ∃ x ∈ s, a • x = z}).topologicalClosure = ⊤) :
    IsCountablyGenerated A E :=
  ⟨s, hs, Submodule.dense_iff_topologicalClosure_eq_top.mpr h⟩

/-- Countable generation by a generating sequence: `E` is countably generated if and only if the
complex span of the vectors `a • x n`, `a : A`, `n : ℕ`, is dense for some sequence `x`. -/
theorem isCountablyGenerated_iff_exists_seq :
    IsCountablyGenerated A E ↔
      ∃ x : ℕ → E, Dense (Submodule.span ℂ {z | ∃ (a : A) (n : ℕ), a • x n = z} : Set E) := by
  constructor
  · rintro ⟨s, hs, hdense⟩
    obtain ⟨x, hx⟩ := (hs.insert 0).exists_eq_range (Set.insert_nonempty 0 s)
    refine ⟨x, Dense.mono (SetLike.coe_subset_coe.mpr (Submodule.span_mono ?_)) hdense⟩
    rintro _ ⟨a, y, hy, rfl⟩
    obtain ⟨n, rfl⟩ : y ∈ Set.range x := hx ▸ Set.mem_insert_of_mem 0 hy
    exact ⟨a, n, rfl⟩
  · rintro ⟨x, hx⟩
    refine ⟨Set.range x, Set.countable_range x, ?_⟩
    simpa only [Set.exists_range_iff] using hx

/-- Countable generation passes along a continuous complex-linear map with dense range that
commutes with the coefficient action. -/
theorem IsCountablyGenerated.of_denseRange {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [SMul A F] (f : E →L[ℂ] F) (hf : DenseRange f) (hsmul : ∀ (a : A) (x : E), f (a • x) = a • f x)
    (h : IsCountablyGenerated A E) : IsCountablyGenerated A F := by
  obtain ⟨s, hs, hd⟩ := h
  refine ⟨f '' s, hs.image _, ?_⟩
  have hset : {z | ∃ a : A, ∃ y ∈ f '' s, a • y = z} =
      f.toLinearMap '' {z | ∃ a : A, ∃ x ∈ s, a • x = z} := by
    ext z
    simp [hsmul]
  rw [hset, Submodule.span_image, Submodule.map_coe]
  exact hf.dense_image f.continuous hd

end Generators

omit [StarOrderedRing A] in
/-- Countable generation transports along module unitaries. -/
theorem IsCountablyGenerated.of_unitary {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [SMul A F] [CStarModule A F] (U : CStarModuleUnitary A E F) (h : IsCountablyGenerated A E) :
    IsCountablyGenerated A F :=
  h.of_denseRange U.toLinearIsometryEquiv.toContinuousLinearEquiv.toContinuousLinearMap
    U.toLinearIsometryEquiv.surjective.denseRange U.map_smul_coeff

/-- A complete separable Hilbert C⋆-module is countably generated: by the special factorization
each vector `x` of a countable dense subset is `⟪y, y⟫_A • y`, so the countably many `y` generate
`E`. -/
theorem isCountablyGenerated_of_separableSpace [CompleteSpace E]
    [TopologicalSpace.SeparableSpace E] : IsCountablyGenerated A E := by
  obtain ⟨s, hs, hd⟩ := TopologicalSpace.exists_countable_dense E
  choose y hy using fun x : E ↦ (existsUnique_inner_self_smul_eq (A := A) x).exists
  exact ⟨y '' s, hs.image y, hd.mono fun x hx ↦
    Submodule.subset_span ⟨_, y x, Set.mem_image_of_mem y hx, hy x⟩⟩

/-- A countably generated Hilbert C⋆-module over a separable C⋆-algebra is separable: the vectors
`a • x`, `a : A`, `x ∈ s`, form a separable set since `a ↦ a • x` is continuous, so their dense
complex span is separable. Over a separable `A` this is the converse of
`CStarModule.isCountablyGenerated_of_separableSpace`. -/
theorem IsCountablyGenerated.separableSpace [TopologicalSpace.SeparableSpace A]
    (h : IsCountablyGenerated A E) : TopologicalSpace.SeparableSpace E := by
  obtain ⟨s, hs, hd⟩ := h
  have := hs.to_subtype
  have hset : {z | ∃ a : A, ∃ x ∈ s, a • x = z} = ⋃ x : s, Set.range fun a : A ↦ a • (x : E) := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_range, Subtype.exists, exists_prop]
    exact ⟨fun ⟨a, x, hx, hz⟩ ↦ ⟨x, hx, a, hz⟩, fun ⟨x, hx, a, hz⟩ ↦ ⟨a, x, hx, hz⟩⟩
  refine TopologicalSpace.IsSeparable.separableSpace_of_dense_span ?_ hd
  rw [hset]
  refine .iUnion fun x ↦ TopologicalSpace.isSeparable_range ?_
  -- `a ↦ a • x` is additive and bounded by `‖x‖`
  let f : A →+ E :=
    { toFun := (· • (x : E))
      map_zero' := (smulWithZero A E).zero_smul (x : E)
      map_add' := fun a b ↦ CStarModule.add_smul a b (x : E) }
  exact AddMonoidHomClass.continuous_of_bound f ‖(x : E)‖ fun a ↦
    (CStarModule.norm_smul_le a (x : E)).trans_eq (mul_comm _ _)

omit [StarOrderedRing A] in
/-- Countable generation passes to a module embedded by an adjointable isometry `V`
(`V* ∘ V = id`): the adjoint `V*` is onto. -/
theorem IsCountablyGenerated.of_adjoint_comp_self_eq_id {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℂ F] [SMul A F] [CStarModule A F] {V : AdjointableMap A E F}
    (hV : V.adjoint.comp V = .id A E) (h : IsCountablyGenerated A F) :
    IsCountablyGenerated A E :=
  h.of_denseRange V.adjoint.toContinuousLinearMap
    (Function.Surjective.denseRange fun x ↦ ⟨V x, by simpa using DFunLike.congr_fun hV x⟩)
    V.adjoint.map_smul_coeff

/-- **`K_A(E)` is σ-unital for countably generated `E`.** If a complete Hilbert C⋆-module `E` is
countably generated, the C⋆-algebra `K_A(E)` of module-compact operators has a strictly positive
element. -/
theorem IsCountablyGenerated.exists_isStrictlyPositive [CompleteSpace E]
    (h : IsCountablyGenerated A E) :
    ∃ k : compactOperatorIdeal A E, CStarAlgebra.IsStrictlyPositive k := by
  obtain ⟨s, hs, hdense⟩ := h
  have := hs.to_subtype
  choose y hy using fun x : s ↦ (existsUnique_inner_self_smul_eq (A := A) (x : E)).exists
  refine CStarAlgebra.exists_isStrictlyPositive_of_forall_apply_eq_zero_imp_eq_zero
    (b := fun x : s ↦ rankOneIdeal A (y x) (y x) * rankOneIdeal A (y x) (y x))
    (fun x ↦ ?_) fun φ hφ ↦ ?_
  · simpa using star_mul_self_nonneg (rankOneIdeal A (y x) (y x))
  -- `φ` kills `θ_{y,y} T`, by Cauchy–Schwarz
  have hmul (x : s) (T : compactOperatorIdeal A E) : φ (rankOneIdeal A (y x) (y x) * T) = 0 := by
    refine PositiveLinearMap.map_mul_eq_zero_of_map_mul_star_eq_zero φ ?_ T
    rw [star_rankOneIdeal]
    exact hφ x
  -- `φ` kills `θ_{b • x, v}` for every coefficient `b` and generator `x`
  have hgen (x : s) (b : A) (v : E) : φ (rankOneIdeal A (b • (x : E)) v) = 0 := by
    have hθ : rankOneIdeal A (y x) (y x) * rankOneIdeal A (b • y x) v =
        rankOneIdeal A (b • (x : E)) v := by
      rw [rankOneIdeal_mul_rankOneIdeal, inner_smul_right, (semigroupAction A E).mul_smul,
        hy x]
    rw [← hθ]
    exact hmul x _
  -- hence `φ` kills every rank-one operator, by density of the generated span
  have hrank (w v : E) : φ (rankOneIdeal A w v) = 0 := by
    have hext : φ.toContinuousLinearMap.comp (rankOneIdealLeft A v) = 0 :=
      ContinuousLinearMap.ext_on hdense fun z hz ↦ by
        obtain ⟨b, x, hx, rfl⟩ := hz
        simpa using hgen ⟨x, hx⟩ b v
    simpa using DFunLike.congr_fun hext w
  -- and so on all of `K_A(E)`
  have hφ0 : φ.toContinuousLinearMap = 0 :=
    continuousLinearMap_ext_compactOperatorIdeal fun w v ↦ by simpa using hrank w v
  exact PositiveContinuousLinearMap.ext fun T ↦ by simpa using DFunLike.congr_fun hφ0 T

/-- **Countable generation from σ-unitality.** If the C⋆-algebra `K_A(E)` of module-compact
operators on a complete Hilbert C⋆-module `E` has a strictly positive element, then `E` is
countably generated. -/
theorem isCountablyGenerated_of_exists_isStrictlyPositive [CompleteSpace E]
    (h : ∃ k : compactOperatorIdeal A E, CStarAlgebra.IsStrictlyPositive k) :
    IsCountablyGenerated A E := by
  obtain ⟨u, hu⟩ :=
    CStarAlgebra.exists_isStrictlyPositive_iff_exists_seq_isIncreasingApproximateUnit.1 h
  -- approximate each `u n` by a finite sum of rank-one operators
  have happrox (n : ℕ) := mem_compactOperator_iff_forall_exists_sum.1
    (mem_compactOperatorIdeal.1 (u n).property) (1 / ((n : ℝ) + 1)) (by positivity)
  choose m x y hxy using happrox
  refine ⟨⋃ n, Set.range (x n), Set.countable_iUnion fun n ↦ Set.countable_range _,
    dense_iff_closure_eq.2 (Set.eq_univ_of_forall fun z ↦ ?_)⟩
  set F : ℕ → AdjointableMap A E E := fun n ↦ ∑ i, rankOne A (x n i) (y n i)
  have hF (n : ℕ) : F n z ∈ Submodule.span ℂ
      {z | ∃ a : A, ∃ x' ∈ ⋃ n, Set.range (x n), a • x' = z} := by
    simp only [F, sum_apply, rankOne_apply]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.subset_span
      ⟨_, x n i, Set.mem_iUnion.2 ⟨n, i, rfl⟩, rfl⟩
  have hu' := Filter.tendsto_map'_iff.mp
    (tendsto_compactOperatorIdeal_apply_of_isApproximateUnit hu.toIsApproximateUnit z)
  -- and `‖F n z - u n z‖ ≤ ‖z‖ / (n + 1)`
  have hFu : Filter.Tendsto (fun n ↦ F n z - (u n : AdjointableMap A E E) z) Filter.atTop
      (nhds 0) := by
    refine squeeze_zero_norm (fun n ↦ ?_)
      (by simpa using tendsto_one_div_add_atTop_nhds_zero_nat.mul_const ‖z‖)
    calc ‖F n z - (u n : AdjointableMap A E E) z‖
        = ‖(F n - (u n : AdjointableMap A E E)) z‖ := by
          rw [sub_apply]
      _ ≤ ‖F n - (u n : AdjointableMap A E E)‖ * ‖z‖ := le_opNorm _ _
      _ ≤ ((n : ℝ) + 1)⁻¹ * ‖z‖ := by
          gcongr
          rw [norm_sub_rev, ← one_div]
          exact (hxy n).le
  have hFz := (hFu.add hu').congr fun n ↦ sub_add_cancel _ _
  rw [zero_add] at hFz
  exact mem_closure_of_tendsto hFz (Filter.Eventually.of_forall hF)

/-- **Countable generation and σ-unitality.** A complete Hilbert C⋆-module `E` is countably
generated if and only if the C⋆-algebra `K_A(E)` of module-compact operators is σ-unital, that is,
has a strictly positive element. -/
theorem isCountablyGenerated_iff_exists_isStrictlyPositive [CompleteSpace E] :
    IsCountablyGenerated A E ↔
      ∃ k : compactOperatorIdeal A E, CStarAlgebra.IsStrictlyPositive k :=
  ⟨IsCountablyGenerated.exists_isStrictlyPositive,
    isCountablyGenerated_of_exists_isStrictlyPositive⟩

/-- Countable generation through a model of `K_A(E)`: if `K_A(E)` is `⋆`-isomorphic to a
C⋆-algebra `B`, then a complete Hilbert `A`-module `E` is countably generated if and only if `B` has
a strictly positive element. -/
theorem isCountablyGenerated_iff_of_starAlgEquiv [CompleteSpace E] {B : Type*}
    [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (e : B ≃⋆ₐ[ℂ] compactOperatorIdeal A E) :
    IsCountablyGenerated A E ↔ ∃ b : B, CStarAlgebra.IsStrictlyPositive b := by
  rw [isCountablyGenerated_iff_exists_isStrictlyPositive]
  let f : compactOperatorIdeal A E →⋆ₙₐ[ℂ] B := e.symm.toNonUnitalStarAlgHom
  have hf : DenseRange f := e.symm.surjective.denseRange
  let g : B →⋆ₙₐ[ℂ] compactOperatorIdeal A E := e.toNonUnitalStarAlgHom
  have hg : DenseRange g := e.surjective.denseRange
  exact ⟨fun ⟨k, hk⟩ => ⟨f k, hk.map f hf⟩,
    fun ⟨b, hb⟩ => ⟨g b, hb.map g hg⟩⟩

/-! ### Hilbert spaces -/

section HilbertSpace

open scoped WithCStarModule

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- For a nonseparable Hilbert space `H`, the algebra `K(H)` of compact operators is not σ-unital:
it has no strictly positive element. -/
theorem not_exists_isStrictlyPositive_compactOperatorIdeal_of_not_separableSpace [CompleteSpace H]
    (hH : ¬ TopologicalSpace.SeparableSpace H) :
    ¬ ∃ k : compactOperatorIdeal ℂ H, CStarAlgebra.IsStrictlyPositive k := fun h ↦
  hH (isCountablyGenerated_of_exists_isStrictlyPositive h).separableSpace

end HilbertSpace

end CStarModule
