/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Distribution.Support
public import TauCeti.Analysis.Distribution.TestFunction.ExtDeriv
public import TauCeti.Analysis.Distribution.TestFunction.PartitionOfUnity
public import TauCeti.Analysis.Distribution.TestFunction.SmulLeft
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import TauCeti.Analysis.Calculus.DifferentialForm.Const

/-!
# Localization of distributions and the augmentation

Let `Ω` be an open subset of a real normed space `E`. Mathlib's `dsupport T`
of a map `T` on test functions is the complement of the union of the open sets on which `T`
vanishes. For an additive map on test functions, such as a distribution or a current, the
*localization principle* says that `T` vanishes on that union, so on the complement of its
support. Consequently `T φ` depends only on the germ of `φ` along `dsupport T`, `T` vanishes
exactly when its support is empty, and the support of a sum lies in the union of the supports.

When `E` is finite-dimensional and `dsupport T` is a compact subset of `Ω`, a test `χ` equal to one
near `dsupport T` exists (`Distribution.exists_eventually_eq_one_nhdsSet_dsupport_iff`), and
`T (χ • c)` is independent of that cutoff for every vector `c`. This value is the *augmentation*
`augmentation T c`: the pairing of a compactly supported distribution with the constant function
`c`. For degree-zero currents and `c` the unit `0`-form it is the augmentation of the current, the
total coefficient of a finite sum of point masses. No constant test function is inserted into the
domain of `T`: when no such cutoff exists, for instance when the support of `T` is not a compact
subset of `Ω`, `augmentation T c` is the junk value zero. On an infinite-dimensional space every
test function is zero, so every augmentation is zero. The augmentation of an additive map is
additive in `c`, and that of a linear map is homogeneous in `c`. The augmentation is homogeneous in
the map, and on maps whose supports are compact subsets of `Ω` it is also additive in the map. When
`E` is finite-dimensional it sends the point evaluation `φ ↦ ℓ (φ x)` at a point `x ∈ Ω` to `ℓ c`.
It vanishes on the boundary `T ∘ d` of a current `T` whose support is a compact subset of `Ω`,
because the exterior derivative of a cutoff equal to one vanishes near the support.

## Main declarations

* `Distribution.IsVanishingOn.zero`, `Distribution.IsVanishingOn.neg`,
  `Distribution.IsVanishingOn.add`, `Distribution.IsVanishingOn.sub`,
  `Distribution.IsVanishingOn.smul`: maps vanishing on a set form a subspace.
* `Distribution.IsVanishingOn.of_hasSum`: a pointwise sum of a series of maps vanishing on a set
  vanishes on it.
* `Distribution.dsupport_zero`, `Distribution.dsupport_neg`, `Distribution.dsupport_smul_subset`,
  `Distribution.dsupport_smul_of_ne_zero`: support under zero, negation, and scalar multiplication.
* `Distribution.isVanishingOn_of_forall_inter`: an additive map on test functions vanishes on an
  open set if it vanishes on its intersections with an open cover of `Ω`.
* `Distribution.isVanishingOn_compl_dsupport`: an additive map on test functions vanishes on the
  complement of its support; `Distribution.isVanishingOn_iff_disjoint_dsupport` is the resulting
  characterization of the open sets on which it vanishes.
* `Distribution.dsupport_comp_subset_of_disjoint`: the support of `T ∘ P` lies in a closed set `S`
  when `P` takes tests supported off `S` to tests supported off the support of `T`.
* `Distribution.dsupport_subset_of_tendsto`: the support of a weak limit lies in a closed set `K` if
  the supports eventually lie in every thickening of `K`.
* `Distribution.map_eq_map_of_eventuallyEq`: tests that agree near the support have equal values;
  by `Distribution.map_eq_map_of_forall_eventuallyEq` it suffices that they agree near each point
  of the support in `Ω`.
* `Distribution.dsupport_eq_empty_iff`, `Distribution.eq_zero_of_dsupport_subset_empty`: an
  additive map on test functions vanishes when and only when its support is empty.
* `Distribution.dsupport_comp_subset_of_tsupport_subset`: precomposing with an operator that does
  not enlarge supports shrinks the support.
* `Distribution.dsupport_comp_subset_inter_of_tsupport_subset`,
  `Distribution.dsupport_comp_smulLeftCLM_subset`,
  `Distribution.dsupport_comp_smulLeftCLMOfContDiffOn_subset`,
  `Distribution.dsupport_comp_cutoffCLM_subset`,
  `Distribution.dsupport_comp_monoCLM_subset`,
  `Distribution.isCompact_dsupport_and_subset_of_eventually_eq_one`,
  `Distribution.exists_eventually_eq_one_nhdsSet_dsupport_iff`,
  `Distribution.isCompact_dsupport_apply_apply`,
  `Distribution.isCompact_dsupport_comp_evalCLM_comp_toBoundedContinuousFunctionCLM`: support under
  smooth multiples and cutoffs, open/regularity restriction, existence of a test cutoff equal to
  one near the support, and compactness of point-evaluation support.
* `Distribution.comp_monoCLM_eq_zero_of_disjoint`,
  `Distribution.notMem_dsupport_of_comp_monoCLM_eq_zero`: a continuous linear map on test
  functions restricts to zero on an open set disjoint from its support, and is not supported on an
  open set to which it restricts as zero.
* `Distribution.exists_cutoff_abs_le_one`: a cutoff equal to one near the support of `T` can be
  replaced by one with `|ψ| ≤ 1` and the same germ, supported in any neighbourhood of that support.
* `Distribution.augmentation`: the pairing `T (χ • c)` with a cutoff `χ` equal to one near the
  support; `Distribution.augmentation_eq` is its independence of the cutoff.
* `Distribution.augmentation_eq_zero_of_not_finiteDimensional`: on an infinite-dimensional `E`
  every augmentation is zero.
* `Distribution.augmentation_comp_extDerivCLM`,
  `Distribution.not_exists_comp_extDerivCLM_eq_of_augmentation_ne_zero`,
  `Distribution.not_exists_comp_extDerivCLM_eq_comp_evalCLM`: the augmentation of the boundary of a
  current whose support is a compact subset of `Ω` is zero, obstructing such fillings of currents
  with nonzero augmentation (in particular, for finite-dimensional `E`, nonzero point currents at
  points of `Ω`).
* `Distribution.dsupport_ofFun_subset_tsupport`: the distribution of a function is supported in
  the closed support of the function, and `Distribution.ae_eq_zero_of_notMem_dsupport_ofFun`: for
  finite-dimensional `E` and complete `F`, a locally integrable function vanishes almost everywhere
  on the part of `Ω` outside the support of its distribution.
* `Distribution.subset_dsupport_ofFun_const`: for finite-dimensional `E`, complete `F` and a
  measure that is positive on nonempty open sets and finite on compact sets, the support of the
  distribution of a nonzero constant function contains `Ω`.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, §2.2 (localization and
  support) and §2.3 (distributions with compact support).
* H. Federer, *Geometric Measure Theory*, §4.1.7 (support of a current).
-/

public section

open Set Filter TopologicalSpace ContinuousLinearMap
open scoped Distributions Topology

namespace Distribution

section Basic

variable {α β 𝓕 R V : Type*} [FunLike 𝓕 α β] [TopologicalSpace α] [Zero β]

/-- The zero map vanishes on every set. -/
theorem IsVanishingOn.zero [Zero V] {s : Set α} : IsVanishingOn (0 : 𝓕 → V) s := fun _ _ ↦ rfl

/-- The negation of a map vanishing on a set vanishes on it. -/
theorem IsVanishingOn.neg [NegZeroClass V] {f : 𝓕 → V} {s : Set α} (hf : IsVanishingOn f s) :
    IsVanishingOn (-f) s := fun φ hφ ↦ by
  simp [hf φ hφ]

/-- The sum of two maps vanishing on a set vanishes on it. -/
theorem IsVanishingOn.add [AddZeroClass V] {f g : 𝓕 → V} {s : Set α} (hf : IsVanishingOn f s)
    (hg : IsVanishingOn g s) : IsVanishingOn (f + g) s := fun φ hφ ↦ by
  simp [hf φ hφ, hg φ hφ]

/-- The difference of two maps vanishing on a set vanishes on it. -/
theorem IsVanishingOn.sub [SubNegZeroMonoid V] {f g : 𝓕 → V} {s : Set α}
    (hf : IsVanishingOn f s) (hg : IsVanishingOn g s) : IsVanishingOn (f - g) s := fun φ hφ ↦ by
  simp [hf φ hφ, hg φ hφ]

/-- A scalar multiple of a map vanishing on a set vanishes on it. -/
theorem IsVanishingOn.smul [Zero V] [SMulZeroClass R V] {f : 𝓕 → V} {s : Set α} (a : R)
    (hf : IsVanishingOn f s) : IsVanishingOn (a • f) s := fun φ hφ ↦ by
  simp [hf φ hφ]

/-- The pointwise sum of a series of maps vanishing on a set vanishes on it. -/
theorem IsVanishingOn.of_hasSum [AddCommMonoid V] [TopologicalSpace V] [T1Space V] {ι : Type*}
    {f : ι → 𝓕 → V} {g : 𝓕 → V} {s : Set α} (hf : ∀ i, IsVanishingOn (f i) s)
    (hg : ∀ φ, HasSum (fun i ↦ f i φ) (g φ)) : IsVanishingOn g s := fun φ hφ ↦
  isClosed_singleton.mem_of_tendsto (hg φ) <| .of_forall fun _ ↦
    Finset.sum_eq_zero fun i _ ↦ hf i φ hφ

/-- The distributional support of the zero map is empty. -/
@[simp]
theorem dsupport_zero [Zero V] : dsupport (0 : 𝓕 → V) = ∅ :=
  univ_disjoint.1 (IsVanishingOn.disjoint_dsupport (fun _ _ ↦ rfl) isOpen_univ)

/-- Negating a map does not change its distributional support. -/
@[simp]
theorem dsupport_neg [SubtractionMonoid V] (f : 𝓕 → V) : dsupport (-f) = dsupport f :=
  (dsupport_subset_dsupport fun _ _ h φ hφ ↦ by simp [h φ hφ]).antisymm
    (dsupport_subset_dsupport fun _ _ h φ hφ ↦ by simpa using h φ hφ)

/-- Scalar multiplication shrinks the distributional support. -/
theorem dsupport_smul_subset [Zero V] [SMulZeroClass R V] (a : R) (f : 𝓕 → V) :
    dsupport (a • f) ⊆ dsupport f :=
  dsupport_subset_dsupport fun _ _ h φ hφ ↦ by simp [h φ hφ]

/-- Nonzero scalar multiplication over a group with zero preserves the distributional support. -/
theorem dsupport_smul_of_ne_zero [GroupWithZero R] [Zero V] [MulActionWithZero R V] {a : R}
    (ha : a ≠ 0) (f : 𝓕 → V) : dsupport (a • f) = dsupport f :=
  (dsupport_smul_subset a f).antisymm <|
    dsupport_subset_dsupport fun _ _ h φ hφ ↦ by
      simpa [inv_smul_smul₀ ha] using congrArg (a⁻¹ • ·) (h φ hφ)

end Basic

variable {E F V 𝓕 : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {Ω : Opens E} {n : ℕ∞}

/-- The support of a point evaluation followed by an additive map lies in that singleton. -/
theorem dsupport_apply_apply_subset [AddZeroClass V] {x : E} (ℓ : F →+ V) :
    dsupport (fun φ : 𝓓^{n}(Ω, F) ↦ ℓ (φ x)) ⊆ {x} := by
  refine compl_subset_compl.1 fun y hy ↦ ?_
  rw [mem_compl_iff, notMem_dsupport_iff]
  refine ⟨{x}ᶜ, fun φ hφ ↦ ?_, isOpen_compl_singleton, hy⟩
  simp [image_eq_zero_of_notMem_tsupport fun h ↦ hφ h rfl]

/-- The distributional support of a point evaluation `φ ↦ ℓ (φ x)` followed by an additive map is
compact. -/
theorem isCompact_dsupport_apply_apply [AddZeroClass V] (x : E) (ℓ : F →+ V) :
    IsCompact (dsupport (fun φ : 𝓓^{n}(Ω, F) ↦ ℓ (φ x))) :=
  isCompact_singleton.of_isClosed_subset isClosed_dsupport (dsupport_apply_apply_subset ℓ)

/-- The support of a continuous linear point evaluation `φ ↦ ℓ (φ x)` on test functions lies in
`{x}`. -/
theorem dsupport_comp_evalCLM_comp_toBoundedContinuousFunctionCLM_subset
    [TopologicalSpace V] [AddCommMonoid V] [Module ℝ V] (x : E) (ℓ : F →L[ℝ] V) :
    dsupport (ℓ ∘L BoundedContinuousFunction.evalCLM ℝ x ∘L
      (TestFunction.toBoundedContinuousFunctionCLM ℝ : 𝓓^{n}(Ω, F) →L[ℝ] _)) ⊆ {x} := by
  have h : ⇑(ℓ ∘L BoundedContinuousFunction.evalCLM ℝ x ∘L
      (TestFunction.toBoundedContinuousFunctionCLM ℝ : 𝓓^{n}(Ω, F) →L[ℝ] _)) =
      fun φ ↦ ℓ.toAddMonoidHom (φ x) := by
    ext φ
    simp [TestFunction.coe_toBoundedContinuousFunction]
  rw [h]
  exact dsupport_apply_apply_subset ℓ.toAddMonoidHom

/-- The distributional support of a continuous linear point evaluation `φ ↦ ℓ (φ x)` on test
functions is compact. -/
theorem isCompact_dsupport_comp_evalCLM_comp_toBoundedContinuousFunctionCLM
    [TopologicalSpace V] [AddCommMonoid V] [Module ℝ V] (x : E) (ℓ : F →L[ℝ] V) :
    IsCompact (dsupport (ℓ ∘L BoundedContinuousFunction.evalCLM ℝ x ∘L
      (TestFunction.toBoundedContinuousFunctionCLM ℝ : 𝓓^{n}(Ω, F) →L[ℝ] _))) :=
  isCompact_singleton.of_isClosed_subset isClosed_dsupport
    (dsupport_comp_evalCLM_comp_toBoundedContinuousFunctionCLM_subset x ℓ)

section Localization

variable [AddCommMonoid V] [FunLike 𝓕 𝓓^{n}(Ω, F) V] [AddMonoidHomClass 𝓕 𝓓^{n}(Ω, F) V] (T : 𝓕)
  {𝓖 : Type*} [FunLike 𝓖 𝓓^{n}(Ω, F) V] [AddMonoidHomClass 𝓖 𝓓^{n}(Ω, F) V]

/-- **Localization principle.** An additive map on test functions that vanishes on each member of
a family of open sets vanishes on their union. -/
theorem isVanishingOn_iUnion {ι : Type*} {U : ι → Set E} (hU : ∀ i, IsOpen (U i))
    (hT : ∀ i, IsVanishingOn T (U i)) : IsVanishingOn T (⋃ i, U i) := by
  intro φ hφ
  obtain ⟨s, ψ, hψ, hsum, -⟩ := φ.exists_sum_subordinate U hU hφ
  rw [← hsum, map_sum]
  exact Finset.sum_eq_zero fun i _ ↦ hT i (ψ i) (hψ i)

/-- An additive map on test functions that vanishes on each member of a set of open sets vanishes
on their union. -/
theorem isVanishingOn_sUnion {S : Set (Set E)} (hS : ∀ s ∈ S, IsOpen s ∧ IsVanishingOn T s) :
    IsVanishingOn T (⋃₀ S) := by
  rw [sUnion_eq_iUnion]
  exact isVanishingOn_iUnion T (fun s ↦ (hS s s.property).1) fun s ↦ (hS s s.property).2

/-- **Localization principle, cover form.** An additive map on test functions vanishes on an open
set `W` if it vanishes on `U x ∩ W` for open sets `U x` containing the points `x` of `Ω`. -/
theorem isVanishingOn_of_forall_inter {U : Ω → Set E} (hU : ∀ x, IsOpen (U x))
    (hxU : ∀ x, (x : E) ∈ U x) {W : Set E} (hW : IsOpen W) (hT : ∀ x, IsVanishingOn T (U x ∩ W)) :
    IsVanishingOn T W := fun φ hφ ↦
  isVanishingOn_iUnion T (fun x ↦ (hU x).inter hW) hT φ fun y hy ↦
    mem_iUnion.2 ⟨⟨y, φ.tsupport_subset hy⟩, hxU _, hφ hy⟩

/-- An additive map on test functions vanishes on the complement of its support. -/
theorem isVanishingOn_compl_dsupport : IsVanishingOn T (dsupport T)ᶜ := by
  rw [dsupport_compl_eq]
  exact isVanishingOn_sUnion T fun s hs ↦ ⟨hs.2, hs.1⟩

/-- An additive map on test functions vanishes on an open set exactly when that set is disjoint
from its support. -/
theorem isVanishingOn_iff_disjoint_dsupport {s : Set E} (hs : IsOpen s) :
    IsVanishingOn T s ↔ Disjoint s (dsupport T) :=
  ⟨fun h ↦ h.disjoint_dsupport hs,
    fun h ↦ (isVanishingOn_compl_dsupport T).mono h.subset_compl_right⟩

/-- An additive map on test functions vanishes on every test whose support is disjoint from its
support. -/
theorem map_eq_zero_of_disjoint_dsupport {φ : 𝓓^{n}(Ω, F)}
    (h : Disjoint (tsupport φ) (dsupport T)) : T φ = 0 :=
  isVanishingOn_compl_dsupport T φ h.subset_compl_right

/-- **The support of a composition**: if `P` takes every test function on `Ω'` supported off a
closed set `S` to a test function supported off the support of `T`, then the support of `T ∘ P`
lies in `S`. -/
theorem dsupport_comp_subset_of_disjoint {E' G : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [NormedAddCommGroup G] [NormedSpace ℝ G] {Ω' : Opens E'} {m : ℕ∞}
    {P : 𝓓^{m}(Ω', G) → 𝓓^{n}(Ω, F)} {S : Set E'} (hS : IsClosed S)
    (hP : ∀ φ : 𝓓^{m}(Ω', G), Disjoint (tsupport φ) S →
      Disjoint (tsupport (P φ)) (dsupport T)) :
    dsupport (T ∘ P) ⊆ S := by
  have hvan : IsVanishingOn (T ∘ P) Sᶜ := fun φ hφ ↦
    map_eq_zero_of_disjoint_dsupport T (hP φ (subset_compl_iff_disjoint_right.1 hφ))
  have h := (hvan.disjoint_dsupport hS.isOpen_compl).subset_compl_left
  rwa [compl_compl] at h

/-- **The support of a weak limit**: if `Sᵢ φ → S' φ` for every test `φ`, and the supports of the
`Sᵢ` eventually lie in every thickening of a closed set `K`, then the support of `S'` lies in `K`.
-/
theorem dsupport_subset_of_tendsto [TopologicalSpace V] [T2Space V] {ι : Type*} {l : Filter ι}
    [l.NeBot] {S : ι → 𝓕} {S' : 𝓓^{n}(Ω, F) → V} (h : ∀ φ, Tendsto (fun i ↦ S i φ) l (𝓝 (S' φ)))
    {K : Set E} (hK : IsClosed K)
    (hS : ∀ δ > 0, ∀ᶠ i in l, dsupport (S i) ⊆ Metric.thickening δ K) : dsupport S' ⊆ K := by
  have hvan : IsVanishingOn S' Kᶜ := fun φ hφ ↦ by
    obtain ⟨δ, hδ, hδφ⟩ := (subset_compl_iff_disjoint_right.1 hφ).exists_thickenings
      φ.hasCompactSupport.isCompact hK
    refine tendsto_nhds_unique (h φ) (tendsto_const_nhds.congr' ((hS δ hδ).mono fun i hi ↦ ?_))
    exact (map_eq_zero_of_disjoint_dsupport (S i)
      (hδφ.mono (Metric.self_subset_thickening hδ _) hi)).symm
  exact hvan.dsupport_subset hK

/-- An additive map on test functions vanishes exactly when its support is empty. -/
theorem dsupport_eq_empty_iff : dsupport T = ∅ ↔ ⇑T = 0 :=
  ⟨fun h ↦ funext fun φ ↦ map_eq_zero_of_disjoint_dsupport T (by simp [h]),
    fun h ↦ univ_disjoint.1 <|
      (isVanishingOn_iff_disjoint_dsupport T isOpen_univ).1 fun φ _ ↦ congrFun h φ⟩

/-- An additive map on test functions whose support lies in `∅` is zero. -/
theorem eq_zero_of_dsupport_subset_empty {T : 𝓕} [Zero 𝓕] [IsZeroApply 𝓕]
    (hT : dsupport T ⊆ ∅) : T = 0 :=
  DFunLike.coe_injective (((dsupport_eq_empty_iff T).1 (subset_empty_iff.1 hT)).trans
    FunLike.coe_zero.symm)

end Localization

section Add

variable [AddZeroClass V]

/-- The support of a sum of maps on test functions lies in the union of their supports. -/
theorem dsupport_add_subset (f g : 𝓓^{n}(Ω, F) → V) :
    dsupport (f + g) ⊆ dsupport f ∪ dsupport g := by
  refine compl_subset_compl.1 fun x hx ↦ ?_
  rw [mem_compl_iff, mem_union, not_or, notMem_dsupport_iff, notMem_dsupport_iff] at hx
  obtain ⟨⟨s, hs, hso, hxs⟩, ⟨t, ht, hto, hxt⟩⟩ := hx
  rw [mem_compl_iff, notMem_dsupport_iff]
  refine ⟨s ∩ t, fun φ hφ ↦ ?_, hso.inter hto, hxs, hxt⟩
  simp [hs φ (hφ.trans inter_subset_left), ht φ (hφ.trans inter_subset_right)]

end Add

section Group

variable [AddCommGroup V] [FunLike 𝓕 𝓓^{n}(Ω, F) V] [AddMonoidHomClass 𝓕 𝓓^{n}(Ω, F) V] (T : 𝓕)

/-- The value of an additive map on test functions depends only on the germ of the test along the
support of the map. -/
theorem map_eq_map_of_eventuallyEq {φ ψ : 𝓓^{n}(Ω, F)}
    (h : (φ : E → F) =ᶠ[𝓝ˢ (dsupport T)] ψ) : T φ = T ψ := by
  obtain ⟨U, hU, hTU, hφψ⟩ := mem_nhdsSet_iff_exists.1 h
  rw [← sub_eq_zero, ← map_sub]
  refine map_eq_zero_of_disjoint_dsupport T (Disjoint.mono_left ?_ hTU.disjoint_compl_left)
  refine closure_minimal (fun x hx hxU ↦ hx ?_) hU.isClosed_compl
  have hx' : φ x = ψ x := hφψ hxU
  simp [hx']

/-- The value of an additive map on test functions on `Ω` depends only on the germs of the test
at the points of its support that lie in `Ω`: near the other points of the support every test
function on `Ω` vanishes. -/
theorem map_eq_map_of_forall_eventuallyEq {φ ψ : 𝓓^{n}(Ω, F)}
    (h : ∀ x ∈ (Ω : Set E) ∩ dsupport T, (φ : E → F) =ᶠ[𝓝 x] ψ) : T φ = T ψ := by
  refine map_eq_map_of_eventuallyEq T (eventually_nhdsSet_iff_forall.2 fun x hx ↦ ?_)
  by_cases hxΩ : x ∈ Ω
  · exact h x ⟨hxΩ, hx⟩
  · have hφ := notMem_tsupport_iff_eventuallyEq.1 fun h' ↦ hxΩ (φ.tsupport_subset h')
    have hψ := notMem_tsupport_iff_eventuallyEq.1 fun h' ↦ hxΩ (ψ.tsupport_subset h')
    exact hφ.trans hψ.symm

end Group

section SmoothMultiple

variable [Zero V] [FunLike 𝓕 𝓓^{n}(Ω, F) V] [ZeroHomClass 𝓕 𝓓^{n}(Ω, F) V] (T : 𝓕)

/-- The support of `T ∘ P`, for a map `P` of test functions on `Ω'` to test functions on `Ω` that
sends each test function to one supported both in a closed set `S` and in its own support, lies
both in `S` and in the support of `T`. Multiplication of test functions by `g` is such a map, with
`S` the support of `g`. -/
theorem dsupport_comp_subset_inter_of_tsupport_subset {Ω' : Opens E} {S : Set E} (hS : IsClosed S)
    {P : 𝓓^{n}(Ω', F) → 𝓓^{n}(Ω, F)} (hP : ∀ φ, tsupport (P φ) ⊆ S ∩ tsupport φ) :
    dsupport (T ∘ P) ⊆ S ∩ dsupport T := by
  refine subset_inter (compl_subset_compl.1 fun x hx ↦ ?_) (compl_subset_compl.1 fun x hx ↦ ?_)
  · -- Off `S`, the map `P` sends every test function to zero.
    refine (notMem_dsupport_iff x).2 ⟨Sᶜ, fun φ hφ ↦ ?_, hS.isOpen_compl, hx⟩
    have hPφ : P φ = 0 := TestFunction.ext fun y ↦
      image_eq_zero_of_notMem_tsupport fun hy ↦ hφ (hP φ hy).2 (hP φ hy).1
    simp [hPφ]
  · obtain ⟨s, hT, hs, hxs⟩ := (notMem_dsupport_iff x).1 hx
    exact (notMem_dsupport_iff x).2
      ⟨s, fun φ hφ ↦ hT _ (((hP φ).trans inter_subset_right).trans hφ), hs, hxs⟩

/-- The support of a multiple `T ∘ (g ·)` of a map on test functions lies both in the support of
`g` and in the support of `T`. In particular, multiplying by a test function `g` produces a
compactly supported map. -/
theorem dsupport_comp_smulLeftCLM_subset {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [NormedAlgebra ℝ 𝕜] [NormedSpace 𝕜 F] (g : E → 𝕜) :
    dsupport (T ∘ TestFunction.smulLeftCLM Ω F n g) ⊆ tsupport g ∩ dsupport T :=
  dsupport_comp_subset_inter_of_tsupport_subset T (isClosed_tsupport g)
    (TestFunction.tsupport_smulLeftCLM_subset g)

/-- The support of `T ∘ (g ·)`, for a function `g` that is `C^n` on `Ω` only, lies both in the
support of `g` and in the support of `T`. -/
theorem dsupport_comp_smulLeftCLMOfContDiffOn_subset {𝕜 : Type*} [NormedField 𝕜]
    [NormedAlgebra ℝ 𝕜] [NormedSpace 𝕜 F] {g : E → 𝕜} (hg : ContDiffOn ℝ n g Ω) :
    dsupport (T ∘ TestFunction.smulLeftCLMOfContDiffOn hg) ⊆ tsupport g ∩ dsupport T :=
  dsupport_comp_subset_inter_of_tsupport_subset T (isClosed_tsupport g)
    (TestFunction.tsupport_smulLeftCLMOfContDiffOn_subset hg)

/-- The support of `T ∘ (χ ·)`, where multiplication by `χ` sends tests on `Ω'` to tests on `Ω`
(`TestFunction.cutoffCLM`), lies both in the support of `χ` and in the support of `T`. For a test
function `χ` on `Ω` and `Ω' = ⊤`, the map `T ∘ (χ ·)` is the extension by zero of `χ T` from `Ω`
to the whole space. -/
theorem dsupport_comp_cutoffCLM_subset {𝕜 : Type*} [NormedField 𝕜] [NormedAlgebra ℝ 𝕜]
    [NormedSpace 𝕜 F] {Ω' : Opens E} {χ : E → 𝕜} (hχ : ContDiff ℝ n χ)
    (hχΩ : tsupport χ ∩ Ω' ⊆ Ω) :
    dsupport (T ∘ TestFunction.cutoffCLM (F := F) hχ hχΩ) ⊆ tsupport χ ∩ dsupport T :=
  dsupport_comp_subset_inter_of_tsupport_subset T (isClosed_tsupport χ)
    (TestFunction.tsupport_cutoffCLM_subset hχ hχΩ)

/-- Composing a map on test functions with a map that fixes zero does not enlarge its support. In
particular `dsupport (mapCLM A T) ⊆ dsupport T` for a distribution `T`. -/
theorem dsupport_comp_subset {W : Type*} [Zero W] (f : 𝓓^{n}(Ω, F) → V) {g : V → W}
    (hg : g 0 = 0) : dsupport (g ∘ f) ⊆ dsupport f :=
  sInter_subset_sInter fun _ hs ↦ ⟨fun φ hφ ↦ by simp [hs.1 φ hφ, hg], hs.2⟩

end SmoothMultiple

section Cutoff

variable [Zero V]

/-- If a test function equals `1` on a neighbourhood of `dsupport f`, then `dsupport f` is a
compact subset of `Ω`. -/
theorem isCompact_dsupport_and_subset_of_eventually_eq_one {β : Type*} [Zero β] [FunLike 𝓕 E β]
    {f : 𝓕 → V} {χ : 𝓓^{n}(Ω, ℝ)} (hχ : ∀ᶠ x in 𝓝ˢ (dsupport f), χ x = 1) :
    IsCompact (dsupport f) ∧ dsupport f ⊆ Ω := by
  have hsub : dsupport f ⊆ tsupport χ := fun x hx ↦
    subset_tsupport _ (by simp [hχ.self_of_nhdsSet x hx])
  exact ⟨χ.hasCompactSupport.of_isClosed_subset isClosed_dsupport hsub,
    hsub.trans χ.tsupport_subset⟩

/-- A cutoff `χ` equal to one near the support of `T` can be replaced by a cutoff `ψ` with
`|ψ| ≤ 1` and the same germ there. Its support lies both in the support of `χ` and in any
prescribed neighbourhood `W` of the support of `T`. -/
theorem exists_cutoff_abs_le_one {β : Type*} [Zero β] [FunLike 𝓕 E β] {T : 𝓕 → V}
    {χ : 𝓓^{n}(Ω, ℝ)} (hχ : ∀ᶠ x in 𝓝ˢ (dsupport T), χ x = 1)
    {W : Set E} (hW : W ∈ 𝓝ˢ (dsupport T)) :
    ∃ ψ : 𝓓^{n}(Ω, ℝ), (∀ᶠ x in 𝓝ˢ (dsupport T), ψ x = 1) ∧ (∀ x, |ψ x| ≤ 1) ∧
      tsupport ψ ⊆ tsupport χ ∧ tsupport ψ ⊆ W ∧ (χ : E → ℝ) =ᶠ[𝓝ˢ (dsupport T)] ψ := by
  by_cases hE : FiniteDimensional ℝ E
  swap
  · -- In infinite dimension the original cutoff is already zero.
    have h0 := TestFunction.eq_zero_of_not_finiteDimensional χ hE
    exact ⟨χ, hχ, by simp [h0], subset_rfl, by simp [h0], .rfl⟩
  obtain ⟨hK, hKΩ⟩ := isCompact_dsupport_and_subset_of_eventually_eq_one hχ
  have hχs : tsupport χ ∈ 𝓝ˢ (dsupport T) :=
    hχ.mono fun x hx ↦ subset_tsupport _ (by simp [hx])
  obtain ⟨ψ, hψ01, hψ1, hψW⟩ :=
    TestFunction.exists_cutoff_tsupport_subset (n := n) hK (inter_mem hχs hW) hKΩ
  exact ⟨ψ, hψ1, fun x ↦ (abs_of_nonneg (hψ01 x).1).le.trans (hψ01 x).2,
    hψW.trans inter_subset_left, hψW.trans inter_subset_right,
    (hχ.and hψ1).mono fun x hx ↦ hx.1.trans hx.2.symm⟩

end Cutoff

section CurrentExtension

open TestFunction

/-- A current with compact support inside its domain extends to the whole space without enlarging
its support. The extension restricts to the original current and preserves closedness. -/
theorem exists_comp_monoCLM_eq_of_isCompact_dsupport [FiniteDimensional ℝ E]
    [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] {k : ℕ}
    (T : 𝓓(Ω, E [⋀^Fin (k + 1)]→L[ℝ] F) →L[ℝ] V)
    (hT : IsCompact (dsupport T)) (hTΩ : dsupport T ⊆ Ω) :
    ∃ S : 𝓓((⊤ : Opens E), E [⋀^Fin (k + 1)]→L[ℝ] F) →L[ℝ] V,
      dsupport S ⊆ dsupport T ∧ S ∘L monoCLM ℝ = T ∧
        (T ∘L extDerivCLM = 0 → S ∘L extDerivCLM = 0) := by
  obtain ⟨χ, hχ, -⟩ := exists_eventually_eq_one (n := ⊤) hT hTΩ
  have hχΩ : tsupport χ ∩ (⊤ : Opens E) ⊆ Ω :=
    inter_subset_left.trans χ.tsupport_subset
  let S : 𝓓((⊤ : Opens E), E [⋀^Fin (k + 1)]→L[ℝ] F) →L[ℝ] V :=
    T ∘L cutoffCLM χ.contDiff hχΩ
  refine ⟨S, (dsupport_comp_cutoffCLM_subset T χ.contDiff hχΩ).trans inter_subset_right, ?_, ?_⟩
  · ext ω
    apply map_eq_map_of_eventuallyEq T
    filter_upwards [hχ] with x hx
    simp [monoCLM_apply, hx]
  · intro hd
    ext ω
    calc S (extDerivCLM ω) = T (extDerivCLM (cutoffCLM χ.contDiff hχΩ ω)) := by
          apply map_eq_map_of_eventuallyEq T
          filter_upwards [hχ.eventually_nhdsSet] with x hx
          have heq : (cutoffCLM χ.contDiff hχΩ ω : E → _) =ᶠ[𝓝 x] ω :=
            hx.mono fun y hy ↦ by simp [hy]
          simp only [ContinuousLinearMap.coe_coe, cutoffCLM_apply, hx.self_of_nhds, one_smul,
            extDerivCLM_apply, heq.extDeriv_eq]
      _ = 0 := DFunLike.congr_fun hd _

end CurrentExtension

section Augmentation

variable [Zero V]

open Classical in
/-- The **augmentation** of a map `f` on test functions at a vector `c`: the value `f (χ • c)`,
where `χ` is a test function equal to one on a neighbourhood of the support of `f`. For an additive
map it does not depend on the choice of `χ` (`Distribution.augmentation_eq`), and such a `χ`
exists when the support is a compact subset of `Ω`. It is zero when no such `χ` exists. -/
noncomputable def augmentation (f : 𝓓^{n}(Ω, F) → V) (c : F) : V :=
  if h : ∃ χ : 𝓓^{n}(Ω, ℝ), ∀ᶠ x in 𝓝ˢ (dsupport f), χ x = 1 then
    f (TestFunction.postcompCLM (toSpanSingleton ℝ c) h.choose)
  else 0

/-- The augmentation is zero when no test function is equal to one on a neighbourhood of the
support. -/
@[simp]
theorem augmentation_of_not_exists {f : 𝓓^{n}(Ω, F) → V}
    (h : ¬∃ χ : 𝓓^{n}(Ω, ℝ), ∀ᶠ x in 𝓝ˢ (dsupport f), χ x = 1) (c : F) :
    augmentation f c = 0 := by
  rw [augmentation, dite_eq_right h]

/-- On an infinite-dimensional space every map on test functions has augmentation zero: every test
function is zero, so a cutoff equal to one near the support exists only when the support is empty,
and then the map vanishes at the zero test. -/
theorem augmentation_eq_zero_of_not_finiteDimensional (hE : ¬FiniteDimensional ℝ E)
    (f : 𝓓^{n}(Ω, F) → V) (c : F) : augmentation f c = 0 := by
  rw [augmentation]
  split_ifs with h
  · obtain ⟨χ, hχ⟩ := h
    have h0 : (0 : E) ∉ dsupport f := fun hx ↦ by
      simpa [TestFunction.eq_zero_of_not_finiteDimensional χ hE] using hχ.self_of_nhdsSet 0 hx
    obtain ⟨s, hs, -, -⟩ := (notMem_dsupport_iff 0).1 h0
    exact (congrArg f (TestFunction.eq_zero_of_not_finiteDimensional _ hE)).trans (hs 0 (by simp))
  · rfl

/-- A test function on `Ω` equals `1` on a neighbourhood of `dsupport f` if and only if
`dsupport f` is a compact subset of `Ω`. -/
theorem exists_eventually_eq_one_nhdsSet_dsupport_iff [FiniteDimensional ℝ E]
    {β : Type*} [Zero β] [FunLike 𝓕 E β] {f : 𝓕 → V} :
    (∃ χ : 𝓓^{n}(Ω, ℝ), ∀ᶠ x in 𝓝ˢ (dsupport f), χ x = 1) ↔
      IsCompact (dsupport f) ∧ dsupport f ⊆ Ω :=
  ⟨fun ⟨_, hχ⟩ ↦ isCompact_dsupport_and_subset_of_eventually_eq_one hχ,
    fun ⟨hc, hΩ⟩ ↦
      let ⟨χ, hχ, _⟩ := TestFunction.exists_eventually_eq_one hc hΩ; ⟨χ, hχ⟩⟩

/-- Precomposing a map on test functions with `TestFunction.monoCLM` shrinks its distributional
support. -/
theorem dsupport_comp_monoCLM_subset {Ω' : Opens E} {m : ℕ∞} (f : 𝓓^{n}(Ω, F) → V) :
    dsupport (f ∘ (TestFunction.monoCLM ℝ : 𝓓^{m}(Ω', F) →L[ℝ] 𝓓^{n}(Ω, F))) ⊆ dsupport f := by
  refine compl_subset_compl.1 fun x hx ↦ ?_
  obtain ⟨s, hf, hs, hxs⟩ := (notMem_dsupport_iff x).1 hx
  refine (notMem_dsupport_iff x).2 ⟨s, fun φ hφ ↦ hf (TestFunction.monoCLM ℝ φ) ?_, hs, hxs⟩
  rw [TestFunction.monoCLM_apply]
  split_ifs
  · exact hφ
  · simp

/-- Precomposing a map on test functions with an operator that does not enlarge supports shrinks
its distributional support. -/
theorem dsupport_comp_subset_of_tsupport_subset {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] {m : ℕ∞} (f : 𝓓^{n}(Ω, F) → V) {P : 𝓓^{m}(Ω, G) → 𝓓^{n}(Ω, F)}
    (hP : ∀ φ, tsupport (P φ) ⊆ tsupport φ) : dsupport (f ∘ P) ⊆ dsupport f := by
  refine compl_subset_compl.1 fun x hx ↦ ?_
  obtain ⟨s, hf, hs, hxs⟩ := (notMem_dsupport_iff x).1 hx
  exact (notMem_dsupport_iff x).2 ⟨s, fun φ hφ ↦ hf (P φ) ((hP φ).trans hφ), hs, hxs⟩

/-- The support of a boundary `T ∘ d` lies in the support of `T`. -/
theorem dsupport_comp_extDerivCLM_subset {k : ℕ} (f : 𝓓(Ω, E [⋀^Fin (k + 1)]→L[ℝ] F) → V) :
    dsupport (f ∘ TestFunction.extDerivCLM (k := k)) ⊆ dsupport f :=
  dsupport_comp_subset_of_tsupport_subset f TestFunction.tsupport_extDerivCLM_subset

end Augmentation

section Restriction

variable [AddCommMonoid V] [Module ℝ V] [TopologicalSpace V] {T : 𝓓^{n}(Ω, F) →L[ℝ] V}
  {U : Opens E}

/-- The restriction of a continuous linear map on test functions to an open set `U ≤ Ω` disjoint
from its support vanishes. -/
theorem comp_monoCLM_eq_zero_of_disjoint (hU : U ≤ Ω) (h : Disjoint (U : Set E) (dsupport T)) :
    T ∘L (TestFunction.monoCLM ℝ : 𝓓^{n}(U, F) →L[ℝ] 𝓓^{n}(Ω, F)) = 0 := by
  ext φ
  rw [ContinuousLinearMap.comp_apply, zero_apply]
  refine map_eq_zero_of_disjoint_dsupport T (h.mono_left ?_)
  rw [TestFunction.coe_monoCLM_of_le le_rfl hU]
  exact φ.tsupport_subset

/-- A continuous linear map on test functions whose restriction to an open neighbourhood `U ≤ Ω`
of `x` vanishes is not supported at `x`. -/
theorem notMem_dsupport_of_comp_monoCLM_eq_zero (hU : U ≤ Ω)
    (hT : T ∘L (TestFunction.monoCLM ℝ : 𝓓^{n}(U, F) →L[ℝ] 𝓓^{n}(Ω, F)) = 0) {x : E}
    (hx : x ∈ U) : x ∉ dsupport T := by
  refine (notMem_dsupport_iff x).2 ⟨U, fun φ hφ ↦ ?_, U.isOpen, hx⟩
  obtain ⟨ψ, rfl⟩ := TestFunction.exists_monoCLM_eq_of_tsupport_subset ℝ hU hφ
  exact DFunLike.congr_fun hT ψ

end Restriction

section AugmentationConst

/-- The augmentation of a map vanishing at zero is zero at the zero vector. -/
@[simp]
theorem augmentation_zero_right [Zero V] [FunLike 𝓕 𝓓^{n}(Ω, F) V]
    [ZeroHomClass 𝓕 𝓓^{n}(Ω, F) V] (T : 𝓕) : augmentation T (0 : F) = 0 := by
  unfold augmentation
  split_ifs
  · rw [← map_zero T]
    congr 1
    ext x
    simp
  · rfl

/-- The augmentation of an additive map is additive in the vector. -/
theorem augmentation_add_right [AddZeroClass V] [FunLike 𝓕 𝓓^{n}(Ω, F) V]
    [AddMonoidHomClass 𝓕 𝓓^{n}(Ω, F) V] (T : 𝓕) (c d : F) :
    augmentation T (c + d) = augmentation T c + augmentation T d := by
  unfold augmentation
  split_ifs
  · rw [← map_add]
    congr 1
    ext x
    simp
  · simp

/-- The augmentation of a linear map is homogeneous in the vector. -/
theorem augmentation_smul_right [AddCommMonoid V] [Module ℝ V] [FunLike 𝓕 𝓓^{n}(Ω, F) V]
    [LinearMapClass 𝓕 ℝ 𝓓^{n}(Ω, F) V] (T : 𝓕) (a : ℝ) (c : F) :
    augmentation T (a • c) = a • augmentation T c := by
  unfold augmentation
  split_ifs
  · rw [← map_smul]
    congr 1
    ext x
    simp [smul_comm a]
  · simp

end AugmentationConst

section AugmentationGroup

variable [AddCommGroup V] [FunLike 𝓕 𝓓^{n}(Ω, F) V] [AddMonoidHomClass 𝓕 𝓓^{n}(Ω, F) V] (T : 𝓕)
  {𝓖 : Type*} [FunLike 𝓖 𝓓^{n}(Ω, F) V] [AddMonoidHomClass 𝓖 𝓓^{n}(Ω, F) V]

/-- **Independence of the cutoff.** The augmentation of an additive map on test functions is its
value on `χ • c` for any test function `χ` equal to one on a neighbourhood of its support. -/
theorem augmentation_eq {χ : 𝓓^{n}(Ω, ℝ)} (hχ : ∀ᶠ x in 𝓝ˢ (dsupport T), χ x = 1) (c : F) :
    augmentation T c = T (TestFunction.postcompCLM (toSpanSingleton ℝ c) χ) := by
  have h : ∃ χ : 𝓓^{n}(Ω, ℝ), ∀ᶠ x in 𝓝ˢ (dsupport T), χ x = 1 := ⟨χ, hχ⟩
  rw [augmentation, dite_eq_left h]
  refine map_eq_map_of_eventuallyEq T ?_
  filter_upwards [h.choose_spec, hχ] with x h₁ h₂
  simp [h₁, h₂]

/-- The augmentation is additive on additive maps whose supports are compact subsets of `Ω`. -/
theorem augmentation_add (S : 𝓖) (hT : IsCompact (dsupport T)) (hTΩ : dsupport T ⊆ Ω)
    (hS : IsCompact (dsupport S)) (hSΩ : dsupport S ⊆ Ω) (c : F) :
    augmentation (⇑T + ⇑S) c = augmentation T c + augmentation S c := by
  by_cases hE : FiniteDimensional ℝ E
  swap
  · simp [augmentation_eq_zero_of_not_finiteDimensional hE]
  obtain ⟨χ, hχ, -⟩ :=
    TestFunction.exists_eventually_eq_one (n := n) (hT.union hS) (union_subset hTΩ hSΩ)
  let A : 𝓓^{n}(Ω, F) →+ V := (T : 𝓓^{n}(Ω, F) →+ V) + S
  have hA : ⇑A = ⇑T + ⇑S := by
    ext φ
    simp [A]
  have hχA : ∀ᶠ x in 𝓝ˢ (dsupport A), χ x = 1 :=
    hχ.filter_mono (nhdsSet_mono (hA ▸ dsupport_add_subset ⇑T ⇑S))
  rw [← hA, augmentation_eq A hχA, augmentation_eq T (hχ.filter_mono (nhdsSet_mono
    subset_union_left)), augmentation_eq S (hχ.filter_mono (nhdsSet_mono subset_union_right))]
  simp [A]

/-- If the supports of `T` and `S` are compact subsets of `Ω`, the augmentation of their difference
is the difference of the augmentations. -/
theorem augmentation_sub (S : 𝓖) (hT : IsCompact (dsupport T)) (hTΩ : dsupport T ⊆ Ω)
    (hS : IsCompact (dsupport S)) (hSΩ : dsupport S ⊆ Ω) (c : F) :
    augmentation (⇑T - ⇑S) c = augmentation T c - augmentation S c := by
  by_cases hE : FiniteDimensional ℝ E
  swap
  · simp [augmentation_eq_zero_of_not_finiteDimensional hE]
  let N : 𝓓^{n}(Ω, F) →+ V := -(S : 𝓓^{n}(Ω, F) →+ V)
  have hN_coe : ⇑N = -⇑S := by
    ext φ
    simp [N]
  have hN : dsupport N = dsupport S := by
    rw [hN_coe, dsupport_neg]
  have hNS : augmentation N c = -augmentation S c := by
    obtain ⟨χ, hχ, -⟩ := TestFunction.exists_eventually_eq_one (n := n) hS hSΩ
    rw [augmentation_eq N (hN ▸ hχ), augmentation_eq S hχ]
    simp [N]
  have h := augmentation_add T N hT hTΩ (hN ▸ hS) (hN ▸ hSΩ) c
  have hTN : ⇑T + ⇑N = ⇑T - ⇑S := by
    rw [hN_coe, ← sub_eq_add_neg]
  rw [hTN, hNS] at h
  rw [h, sub_eq_add_neg]

variable [FiniteDimensional ℝ E]

/-- **The augmentation of a point evaluation.** For `x ∈ Ω` and an additive map `ℓ`, the
evaluation `φ ↦ ℓ (φ x)` has augmentation `ℓ c` at `c`. For the degree-zero point current and the
unit `0`-form it is one. -/
theorem augmentation_apply_apply {x : E} (hx : x ∈ Ω) (ℓ : F →+ V) (c : F) :
    augmentation (fun φ : 𝓓^{n}(Ω, F) ↦ ℓ (φ x)) c = ℓ c := by
  let A : 𝓓^{n}(Ω, F) →+ V :=
    { toFun φ := ℓ (φ x), map_zero' := by simp, map_add' φ ψ := by simp }
  have hA : dsupport A ⊆ {x} := dsupport_apply_apply_subset ℓ
  obtain ⟨χ, hχ, -⟩ := TestFunction.exists_eventually_eq_one (n := n) isCompact_singleton
    (singleton_subset_iff.2 hx)
  have hχx : χ x = 1 := hχ.self_of_nhdsSet x rfl
  exact (augmentation_eq A (hχ.filter_mono (nhdsSet_mono hA)) c).trans (by simp [A, hχx])

/-- For `x ∈ Ω` and a continuous linear map `ℓ`, the point evaluation `φ ↦ ℓ (φ x)` has
augmentation `ℓ c` at `c`. -/
theorem augmentation_comp_evalCLM_comp_toBoundedContinuousFunctionCLM
    [TopologicalSpace V] [Module ℝ V] {x : E} (hx : x ∈ Ω) (ℓ : F →L[ℝ] V) (c : F) :
    augmentation (ℓ ∘L BoundedContinuousFunction.evalCLM ℝ x ∘L
      (TestFunction.toBoundedContinuousFunctionCLM ℝ : 𝓓^{n}(Ω, F) →L[ℝ] _)) c = ℓ c := by
  have h : ⇑(ℓ ∘L BoundedContinuousFunction.evalCLM ℝ x ∘L
      (TestFunction.toBoundedContinuousFunctionCLM ℝ : 𝓓^{n}(Ω, F) →L[ℝ] _)) =
      fun φ ↦ ℓ.toAddMonoidHom (φ x) := by
    ext φ
    simp [TestFunction.coe_toBoundedContinuousFunction]
  rw [h]
  simpa using augmentation_apply_apply hx ℓ.toAddMonoidHom c

/-- The Dirac distribution at a point of `Ω` has augmentation `c` at `c`. -/
@[simp]
theorem augmentation_delta {x : E} (hx : x ∈ Ω) (c : ℝ) :
    augmentation (delta x : 𝓓'^{n}(Ω, ℝ)) c = c := by
  have h : ⇑(delta x : 𝓓'^{n}(Ω, ℝ)) = fun φ ↦ AddMonoidHom.id ℝ (φ x) :=
    funext fun φ ↦ delta_apply x φ
  rw [h, augmentation_apply_apply hx, AddMonoidHom.id_apply]

end AugmentationGroup

section Module

variable {𝕜 : Type*} [DivisionRing 𝕜] [AddCommMonoid V] [Module 𝕜 V]

/-- The augmentation is homogeneous. -/
theorem augmentation_smul (f : 𝓓^{n}(Ω, F) → V) (a : 𝕜) (c : F) :
    augmentation (a • f) c = a • augmentation f c := by
  rcases eq_or_ne a 0 with rfl | ha
  · unfold augmentation
    split_ifs <;> simp
  unfold augmentation
  rw [dsupport_smul_of_ne_zero ha f]
  split_ifs
  · rfl
  · simp

end Module

section Boundary

variable [AddCommGroup V] {k : ℕ} [FunLike 𝓕 𝓓(Ω, E [⋀^Fin (k + 1)]→L[ℝ] F) V]
  [AddMonoidHomClass 𝓕 𝓓(Ω, E [⋀^Fin (k + 1)]→L[ℝ] F) V] (T : 𝓕)

/-- **The augmentation of a boundary vanishes.** If the support of `T` is a compact subset of `Ω`,
then the boundary `T ∘ d` has augmentation zero at every constant `k`-form: the exterior derivative
of a cutoff equal to one near the support vanishes there. -/
theorem augmentation_comp_extDerivCLM (hT : IsCompact (dsupport T)) (hTΩ : dsupport T ⊆ Ω)
    (c : E [⋀^Fin k]→L[ℝ] F) : augmentation (T ∘ TestFunction.extDerivCLM) c = 0 := by
  by_cases hE : FiniteDimensional ℝ E
  swap
  · exact augmentation_eq_zero_of_not_finiteDimensional hE _ c
  obtain ⟨χ, hχ, -⟩ := TestFunction.exists_eventually_eq_one (n := ⊤) hT hTΩ
  let A : 𝓓(Ω, E [⋀^Fin k]→L[ℝ] F) →+ V :=
    (T : 𝓓(Ω, E [⋀^Fin (k + 1)]→L[ℝ] F) →+ V).comp
      (TestFunction.extDerivCLM : 𝓓(Ω, E [⋀^Fin k]→L[ℝ] F) →L[ℝ] _).toLinearMap.toAddMonoidHom
  have hA : ⇑A = T ∘ TestFunction.extDerivCLM := by
    ext ω
    simp [A]
  have hχA : ∀ᶠ x in 𝓝ˢ (dsupport A), χ x = 1 :=
    hχ.filter_mono (nhdsSet_mono (dsupport_comp_extDerivCLM_subset _))
  rw [← hA, augmentation_eq A hχA, hA, Function.comp_apply, ← map_zero T]
  refine map_eq_map_of_eventuallyEq T ?_
  -- Near the support `χ • c` is the constant form `c`, whose exterior derivative vanishes.
  filter_upwards [hχ.eventually_nhdsSet] with y hy
  have hc : (TestFunction.postcompCLM (toSpanSingleton ℝ c) χ : E → E [⋀^Fin k]→L[ℝ] F) =ᶠ[𝓝 y]
      fun _ ↦ c := hy.mono fun z hz ↦ by simp [hz]
  rw [TestFunction.extDerivCLM_apply, hc.extDeriv_eq]
  simp

end Boundary

section Obstruction

variable [TopologicalSpace V] [AddCommGroup V] [Module ℝ V] {k : ℕ}

/-- **Augmentation obstruction to compactly supported filling.** A `k`-current `T` whose
augmentation is nonzero at some constant `k`-form cannot equal `Q ∘L extDerivCLM` for any
`(k + 1)`-current `Q` with compact support in `Ω` (in particular at `k = 0`, where the ordinary
boundary `∂₀ T` of every `0`-current is zero). -/
theorem not_exists_comp_extDerivCLM_eq_of_augmentation_ne_zero
    {T : 𝓓(Ω, E [⋀^Fin k]→L[ℝ] F) →L[ℝ] V}
    {c : E [⋀^Fin k]→L[ℝ] F} (haug : augmentation T c ≠ 0) :
    ¬∃ Q : 𝓓(Ω, E [⋀^Fin (k + 1)]→L[ℝ] F) →L[ℝ] V,
      IsCompact (dsupport Q) ∧ dsupport Q ⊆ Ω ∧ Q ∘L TestFunction.extDerivCLM = T := by
  rintro ⟨Q, hQc, hQΩ, rfl⟩
  exact haug (augmentation_comp_extDerivCLM Q hQc hQΩ c)

/-- A single point `k`-current `ω ↦ ℓ (ω p)` at `p ∈ Ω` with `ℓ ≠ 0` has nonzero augmentation and
therefore admits no compactly supported `(k + 1)`-current filling on `Ω`. -/
theorem not_exists_comp_extDerivCLM_eq_comp_evalCLM [FiniteDimensional ℝ E] {p : E} (hp : p ∈ Ω)
    {ℓ : (E [⋀^Fin k]→L[ℝ] F) →L[ℝ] V} (hℓ : ℓ ≠ 0) :
    ¬∃ Q : 𝓓(Ω, E [⋀^Fin (k + 1)]→L[ℝ] F) →L[ℝ] V,
      IsCompact (dsupport Q) ∧ dsupport Q ⊆ Ω ∧
        Q ∘L TestFunction.extDerivCLM =
          ℓ ∘L BoundedContinuousFunction.evalCLM ℝ p ∘L
            TestFunction.toBoundedContinuousFunctionCLM ℝ := by
  obtain ⟨c, hc⟩ := exists_ne_zero hℓ
  refine not_exists_comp_extDerivCLM_eq_of_augmentation_ne_zero (c := c) ?_
  rwa [augmentation_comp_evalCLM_comp_toBoundedContinuousFunctionCLM hp ℓ c]

end Obstruction

section OfFun

open MeasureTheory Measure

variable [MeasurableSpace E]

section OpensMeasurableSpace

variable [OpensMeasurableSpace E]

/-- The distribution of a function is supported in the closed support of the function. -/
theorem dsupport_ofFun_subset_tsupport (f : E → F) (μ : Measure E) :
    dsupport (ofFun Ω f μ n) ⊆ tsupport f := by
  refine compl_subset_compl.1 fun x hx ↦ ?_
  rw [mem_compl_iff, notMem_dsupport_iff]
  refine ⟨(tsupport f)ᶜ, fun φ hφ ↦ ?_, (isClosed_tsupport f).isOpen_compl, hx⟩
  -- The integrand `φ • f` vanishes identically, since `supp φ` misses `supp f`.
  have h (y : E) : φ y • f y = 0 := by
    by_cases hy : y ∈ tsupport φ
    · rw [image_eq_zero_of_notMem_tsupport (hφ hy), smul_zero]
    · rw [image_eq_zero_of_notMem_tsupport hy, zero_smul]
  simp [ofFun_apply_eq_ite, h]

end OpensMeasurableSpace

variable [FiniteDimensional ℝ E] [BorelSpace E] [CompleteSpace F] {μ : Measure E}

/-- For finite-dimensional `E` and complete `F`, a function locally integrable on `Ω` vanishes
almost everywhere on the part of `Ω` outside the support of its distribution. -/
theorem ae_eq_zero_of_notMem_dsupport_ofFun {f : E → F} (hf : LocallyIntegrableOn f Ω μ) :
    ∀ᵐ x ∂μ, x ∈ Ω → x ∉ dsupport (ofFun Ω f μ n) → f x = 0 := by
  have hU : IsOpen ((Ω : Set E) ∩ (dsupport (ofFun Ω f μ n))ᶜ) :=
    Ω.isOpen.inter isClosed_dsupport.isOpen_compl
  -- A smooth `g` supported off the support of the distribution is a test function on which the
  -- distribution vanishes.
  have h (g : E → ℝ) (hg : ContDiff ℝ (⊤ : ℕ∞) g) (hgc : HasCompactSupport g)
      (hgU : tsupport g ⊆ (Ω : Set E) ∩ (dsupport (ofFun Ω f μ n))ᶜ) :
      ∫ x, g x • f x ∂μ = 0 := by
    let φ : 𝓓^{n}(Ω, ℝ) := ⟨g, hg.of_le (mod_cast le_top), hgc, hgU.trans inter_subset_left⟩
    rw [← isVanishingOn_compl_dsupport (ofFun Ω f μ n) φ (hgU.trans inter_subset_right)]
    exact (ofFun_apply hf (φ := φ)).symm
  filter_upwards [hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero
    (hf.mono_set inter_subset_left) h] with x hx hxΩ hxT
  exact hx ⟨hxΩ, hxT⟩

variable [IsOpenPosMeasure μ] [IsFiniteMeasureOnCompacts μ]

/-- For finite-dimensional `E`, complete `F` and a measure that is positive on nonempty open sets
and finite on compact sets, the support of the distribution of a nonzero constant function contains
`Ω`: near every point of `Ω` some nonnegative bump has nonzero pairing with it. -/
theorem subset_dsupport_ofFun_const {c : F} (hc : c ≠ 0) :
    (Ω : Set E) ⊆ dsupport (ofFun Ω (fun _ ↦ c) μ n) := by
  intro x hx
  refine (mem_dsupport_iff_forall_exists_ne x).2 fun s hxs hs ↦ ?_
  obtain ⟨u, hu01, hu1, hus⟩ := TestFunction.exists_cutoff_tsupport_subset (n := n)
    (isCompact_singleton (x := x)) (by rw [nhdsSet_singleton]; exact hs.mem_nhds hxs)
    (singleton_subset_iff.2 hx)
  refine ⟨u, hus, ?_⟩
  have hpos : 0 < ∫ y, u y ∂μ :=
    u.continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero u.hasCompactSupport
      (x := x) (fun y ↦ (hu01 y).1) (by simp [hu1.self_of_nhdsSet x rfl])
  rw [ofFun_apply ((locallyIntegrable_const c).locallyIntegrableOn _), integral_smul_const]
  exact smul_ne_zero hpos.ne' hc

end OfFun

end Distribution
