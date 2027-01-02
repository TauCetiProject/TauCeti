/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.Algebra.DirectSum.Decomposition
public import Mathlib.Algebra.GradedMonoid
public import TauCeti.Algebra.DirectSum.HomogeneousExtend
public import TauCeti.Algebra.Module.Filtration.Basic
import TauCeti.Algebra.DirectSum.Internal

/-!
# Sums over selected homogeneous components

For an internal module grading, the sum of the pieces indexed by any set is
characterized by vanishing of all excluded components. Such sums are stable
under homogeneous projections. These criteria detect membership and homogeneity
of `TauCeti.supportedLieSubalgebra`.

The linear projection `TauCeti.DirectSum.supportedProj` onto such a sum keeps the components
indexed by the set and discards the others. Composing two of them projects onto the intersection
of the index sets, so operators prescribed by their effect on the homogeneous pieces can be cut
down to a range of types, as in the Deligne complex of a Dolbeault complex. An additive map
carrying each piece into a piece of another grading carries sums of pieces into sums of pieces
(`TauCeti.DirectSum.map_mem_iSup`) and intertwines the corresponding projections
(`TauCeti.DirectSum.map_supportedProj`). A linear map of this kind is strict for the sums of pieces
when the pieces of its source span (`LinearMap.isStrict_iSup_preimage`).

The projection fixes the sums of pieces indexed by subsets of the set
(`TauCeti.DirectSum.supportedProj_eq_self_of_subset`), kills those indexed by disjoint sets
(`TauCeti.DirectSum.supportedProj_eq_zero_of_disjoint`), and is additive in disjoint index sets
(`TauCeti.DirectSum.supportedProj_union`).

For a multiplication adding the indices of the pieces (`SetLike.GradedMul`), the product of sums
of pieces is a sum of pieces, indexed by any set containing the sums of the indices
(`TauCeti.DirectSum.mul_mem_iSup`).

A family whose piece at one index is everything and whose other pieces vanish is an internal
grading (`TauCeti.DirectSum.decompositionOfConcentrated`). For a grading whose pieces away from one
index vanish, a sum of pieces is everything or zero, according to whether that index is selected
(`TauCeti.DirectSum.iSup_eq_top_of_concentrated`, `TauCeti.DirectSum.iSup_eq_bot_of_concentrated`).

We use Mathlib's `DirectSum.decompose_of_mem_ne` and
`DirectSum.sum_support_decompose` to detect and reconstruct the allowed support.

Adapted from `Mei/Algebra/DirectSum/Supported.lean` in
[yuma-mizuno-lean/Mei](https://github.com/yuma-mizuno-lean/Mei), commit
`a79c57178cc83666fc244ca6e6eeaa722e9b8bc7` (Apache 2.0).
Original notice: Copyright (c) 2026 Mei contributors. All rights reserved.
Authors: Codex.
-/

public section

namespace TauCeti.DirectSum

variable {R M ι : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
  (ℳ : ι → Submodule R M) [DecidableEq ι] [_root_.DirectSum.Decomposition ℳ]
  (S : Set ι)

/-- Membership in a sum of selected pieces means that every excluded component vanishes. -/
theorem mem_iSup_iff_decompose_eq_zero {x : M} :
    x ∈ ⨆ i : S, ℳ i ↔
      ∀ i, i ∉ S → (_root_.DirectSum.decompose ℳ x i : M) = 0 := by
  classical
  constructor
  · intro hx i hi
    exact Submodule.iSup_induction _
      (motive := fun x => (_root_.DirectSum.decompose ℳ x i : M) = 0) hx
      (fun j x hx => _root_.DirectSum.decompose_of_mem_ne ℳ hx
        (fun h => hi (h ▸ j.property)))
      (by simp) (fun x y hx hy => by simp [hx, hy])
  · intro hx
    rw [← _root_.DirectSum.sum_support_decompose ℳ x]
    apply Submodule.sum_mem
    intro i _
    by_cases hi : i ∈ S
    · exact Submodule.mem_iSup_of_mem ⟨i, hi⟩
        (_root_.DirectSum.decompose ℳ x i).property
    · rw [hx i hi]
      exact Submodule.zero_mem _

/-- A sum of selected homogeneous pieces is stable under homogeneous projections. -/
theorem isHomogeneous_iSup :
    _root_.DirectSum.SetLike.IsHomogeneous ℳ (⨆ i : S, ℳ i) := by
  classical
  intro i x hx
  by_cases hi : i ∈ S
  · exact Submodule.mem_iSup_of_mem ⟨i, hi⟩
      (_root_.DirectSum.decompose ℳ x i).property
  · rw [(mem_iSup_iff_decompose_eq_zero ℳ S).mp hx i hi]
    exact Submodule.zero_mem _

variable {ℳ S} in
omit [DecidableEq ι] [_root_.DirectSum.Decomposition ℳ] in
/-- The sum of the pieces indexed by `S` lies in the sum of the pieces indexed by any superset. -/
theorem mem_iSup_of_subset {T : Set ι} (hST : S ⊆ T) {x : M} (hx : x ∈ ⨆ i : S, ℳ i) :
    x ∈ ⨆ i : T, ℳ i :=
  (iSup_mono' fun i ↦ ⟨⟨i, hST i.property⟩, le_rfl⟩ : (⨆ i : S, ℳ i) ≤ _) hx

open scoped Classical in
/-- The projection onto the sum of the pieces indexed by `S`: it fixes every piece indexed by
`S` and kills every other piece. -/
noncomputable def supportedProj : M →ₗ[R] M :=
  _root_.DirectSum.homogeneousExtend ℳ fun i ↦ if i ∈ S then (ℳ i).subtype else 0

variable {ℳ S}

/-- The projection onto the pieces indexed by `S` fixes a piece indexed by `S`. -/
theorem supportedProj_of_mem {i : ι} {x : M} (hx : x ∈ ℳ i) (hi : i ∈ S) :
    supportedProj ℳ S x = x := by
  simp [supportedProj, _root_.DirectSum.homogeneousExtend_of_mem ℳ _ hx, hi]

/-- The projection onto the pieces indexed by `S` kills a piece not indexed by `S`. -/
theorem supportedProj_of_notMem {i : ι} {x : M} (hx : x ∈ ℳ i) (hi : i ∉ S) :
    supportedProj ℳ S x = 0 := by
  simp [supportedProj, _root_.DirectSum.homogeneousExtend_of_mem ℳ _ hx, hi]

/-- The projection onto the pieces indexed by `S` fixes the sum of the pieces indexed by a subset
of `S`. -/
theorem supportedProj_eq_self_of_subset {T : Set ι} (hTS : T ⊆ S) {x : M}
    (hx : x ∈ ⨆ i : T, ℳ i) : supportedProj ℳ S x = x :=
  Submodule.iSup_induction _ (motive := fun x ↦ supportedProj ℳ S x = x) hx
    (fun i _ hx ↦ supportedProj_of_mem hx (hTS i.property)) (map_zero _)
    (fun _ _ hx hy ↦ by rw [map_add, hx, hy])

/-- The projection onto the pieces indexed by `S` fixes the sum of those pieces. -/
theorem supportedProj_eq_self {x : M} (hx : x ∈ ⨆ i : S, ℳ i) : supportedProj ℳ S x = x :=
  supportedProj_eq_self_of_subset Set.Subset.rfl hx

/-- The projection onto the pieces indexed by `S` kills the sum of the pieces indexed by a set
disjoint from `S`. -/
theorem supportedProj_eq_zero_of_disjoint {T : Set ι} (hST : Disjoint S T) {x : M}
    (hx : x ∈ ⨆ i : T, ℳ i) : supportedProj ℳ S x = 0 :=
  Submodule.iSup_induction _ (motive := fun x ↦ supportedProj ℳ S x = 0) hx
    (fun i _ hx ↦ supportedProj_of_notMem hx fun hi ↦ Set.disjoint_left.1 hST hi i.property)
    (map_zero _) (fun _ _ hx hy ↦ by rw [map_add, hx, hy, add_zero])

/-- Projecting an element of the sum of the pieces indexed by `T` onto the pieces indexed by `S`
lands in the sum of the pieces indexed by `S ∩ T`. -/
theorem supportedProj_mem_iSup_inter {T : Set ι} {x : M} (hx : x ∈ ⨆ i : T, ℳ i) :
    supportedProj ℳ S x ∈ ⨆ i : ↥(S ∩ T), ℳ i := by
  refine Submodule.iSup_induction _
    (motive := fun x ↦ supportedProj ℳ S x ∈ ⨆ i : ↥(S ∩ T), ℳ i) hx ?_ (by simp)
    (fun _ _ hx hy ↦ by simpa only [map_add] using add_mem hx hy)
  intro i x hx
  by_cases hi : (i : ι) ∈ S
  · rw [supportedProj_of_mem hx hi]
    exact Submodule.mem_iSup_of_mem ⟨i, hi, i.property⟩ hx
  · rw [supportedProj_of_notMem hx hi]
    exact Submodule.zero_mem _

/-- The projection onto the pieces indexed by `S` preserves the sum of the pieces indexed by
any `T`. -/
theorem supportedProj_mem_iSup_of_mem {T : Set ι} {x : M} (hx : x ∈ ⨆ i : T, ℳ i) :
    supportedProj ℳ S x ∈ ⨆ i : T, ℳ i :=
  mem_iSup_of_subset Set.inter_subset_right (supportedProj_mem_iSup_inter hx)

variable (ℳ S)

/-- The projection onto the pieces indexed by `S` lands in the sum of those pieces. -/
theorem supportedProj_mem_iSup (x : M) : supportedProj ℳ S x ∈ ⨆ i : S, ℳ i := by
  have hx : x ∈ ⨆ i : (Set.univ : Set ι), ℳ i := by
    rw [mem_iSup_iff_decompose_eq_zero ℳ _]
    simp
  have h := supportedProj_mem_iSup_inter (S := S) hx
  rwa [Set.inter_univ] at h

/-- The projection onto all the pieces is the identity. -/
@[simp]
theorem supportedProj_univ (x : M) : supportedProj ℳ Set.univ x = x :=
  supportedProj_eq_self <| (mem_iSup_iff_decompose_eq_zero ℳ _).2 fun _ hi ↦ (hi trivial).elim

/-- The projection onto no pieces is zero. -/
@[simp]
theorem supportedProj_empty (x : M) : supportedProj ℳ ∅ x = 0 := by
  simpa using supportedProj_mem_iSup ℳ ∅ x

/-- The components of the projection onto the pieces indexed by `S` are those of the vector at
the indices in `S`, and vanish at the others. -/
@[simp]
theorem decompose_supportedProj (x : M) (i : ι) [Decidable (i ∈ S)] :
    (_root_.DirectSum.decompose ℳ (supportedProj ℳ S x) i : M) =
      if i ∈ S then (_root_.DirectSum.decompose ℳ x i : M) else 0 := by
  induction x using _root_.DirectSum.Decomposition.inductionOn ℳ with
  | zero => simp
  | @homogeneous j x =>
    by_cases hj : j ∈ S
    · rw [supportedProj_of_mem x.property hj]
      split_ifs with hi
      · rfl
      · exact _root_.DirectSum.decompose_of_mem_ne ℳ x.property fun h ↦ hi (h ▸ hj)
    · rw [supportedProj_of_notMem x.property hj, _root_.DirectSum.decompose_zero]
      split_ifs with hi
      · exact (_root_.DirectSum.decompose_of_mem_ne ℳ x.property fun h ↦ hj (h ▸ hi)).symm
      · rfl
  | add x y hx hy =>
    simp only [map_add, _root_.DirectSum.decompose_add, _root_.DirectSum.add_apply,
      Submodule.coe_add, hx, hy]
    split_ifs <;> simp

/-- The projection onto the pieces indexed by a union of two disjoint sets is the sum of the two
projections. -/
theorem supportedProj_union {T : Set ι} (hST : Disjoint S T) (x : M) :
    supportedProj ℳ (S ∪ T) x = supportedProj ℳ S x + supportedProj ℳ T x := by
  induction x using _root_.DirectSum.Decomposition.inductionOn ℳ with
  | zero => simp
  | @homogeneous i x =>
    by_cases hS : i ∈ S
    · rw [supportedProj_of_mem x.property (Or.inl hS), supportedProj_of_mem x.property hS,
        supportedProj_of_notMem x.property (Set.disjoint_left.1 hST hS), add_zero]
    · by_cases hT : i ∈ T
      · rw [supportedProj_of_mem x.property (Or.inr hT), supportedProj_of_notMem x.property hS,
          supportedProj_of_mem x.property hT, zero_add]
      · rw [supportedProj_of_notMem x.property (by simp [hS, hT]),
          supportedProj_of_notMem x.property hS, supportedProj_of_notMem x.property hT, add_zero]
  | add x y hx hy =>
    rw [map_add, map_add, map_add, hx, hy]
    abel

/-- Projecting onto the pieces indexed by `T` and then onto those indexed by `S` is projecting
onto the pieces indexed by `S ∩ T`. -/
@[simp]
theorem supportedProj_supportedProj (T : Set ι) (x : M) :
    supportedProj ℳ S (supportedProj ℳ T x) = supportedProj ℳ (S ∩ T) x := by
  induction x using _root_.DirectSum.Decomposition.inductionOn ℳ with
  | zero => simp
  | @homogeneous i x =>
    by_cases hT : i ∈ T
    · rw [supportedProj_of_mem x.property hT]
      by_cases hS : i ∈ S
      · rw [supportedProj_of_mem x.property hS,
          supportedProj_of_mem x.property (Set.mem_inter hS hT)]
      · rw [supportedProj_of_notMem x.property hS, supportedProj_of_notMem x.property
          fun h ↦ hS (Set.mem_of_mem_inter_left h)]
    · rw [supportedProj_of_notMem x.property hT, map_zero,
        supportedProj_of_notMem x.property fun h ↦ hT (Set.mem_of_mem_inter_right h)]
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add]

section Concentrated

variable {ℳ S} {d : ι}

/-- A family of submodules whose piece at `d` is everything and whose other pieces vanish is an
internal direct sum decomposition. -/
abbrev decompositionOfConcentrated {ℳ : ι → Submodule R M} (hd : ℳ d = ⊤)
    (h : ∀ i, i ≠ d → ℳ i = ⊥) : _root_.DirectSum.Decomposition ℳ :=
  .ofLinearMap ℳ (_root_.DirectSum.lof R ι (fun i ↦ ℳ i) d ∘ₗ
      (LinearEquiv.ofTop (ℳ d) hd).symm.toLinearMap)
    (by ext x; simp)
    (_root_.DirectSum.linearMap_ext R fun i ↦ LinearMap.ext fun x ↦ by
      obtain rfl | hi := eq_or_ne i d
      · simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearMap.id_apply,
          _root_.DirectSum.coeLinearMap_of, _root_.DirectSum.lof_eq_of]
        exact congrArg _ (Subtype.ext (LinearEquiv.coe_ofTop_symm_apply _ _))
      · have hx : x = 0 := Subtype.ext ((Submodule.mem_bot R).1 (h i hi ▸ x.property))
        simp [hx])

/-- If all pieces but the one at `d` vanish, then that piece is everything. -/
theorem eq_top_of_concentrated (h : ∀ i, i ≠ d → ℳ i = ⊥) : ℳ d = ⊤ := by
  rw [← (_root_.DirectSum.Decomposition.isInternal ℳ).submodule_iSup_eq_top]
  exact le_antisymm (le_iSup ℳ d) (iSup_le fun i ↦ by
    obtain rfl | hi := eq_or_ne i d
    · exact le_rfl
    · exact (h i hi).trans_le bot_le)

/-- If all pieces but the one at `d` vanish, then a sum of pieces including the one at `d` is
everything. -/
theorem iSup_eq_top_of_concentrated (h : ∀ i, i ≠ d → ℳ i = ⊥) (hd : d ∈ S) :
    ⨆ i : S, ℳ i = ⊤ :=
  top_le_iff.1 ((eq_top_of_concentrated h).ge.trans (le_iSup (fun i : S ↦ ℳ i) ⟨d, hd⟩))

omit [DecidableEq ι] [_root_.DirectSum.Decomposition ℳ] in
/-- If all pieces but the one at `d` vanish, then a sum of pieces not including the one at `d`
vanishes. -/
theorem iSup_eq_bot_of_concentrated (h : ∀ i, i ≠ d → ℳ i = ⊥) (hd : d ∉ S) :
    ⨆ i : S, ℳ i = ⊥ :=
  iSup_eq_bot.2 fun i ↦ h i (ne_of_mem_of_not_mem i.property hd)

end Concentrated

section Map

variable {ℳ S} {R' N κ F : Type*} [Semiring R'] [AddCommMonoid N] [Module R' N]
  {𝒩 : κ → Submodule R' N} {T : Set κ} [FunLike F M N] [AddMonoidHomClass F M N]

omit [DecidableEq ι] [_root_.DirectSum.Decomposition ℳ] in
/-- An additive map sending each piece `ℳ i` into `𝒩 (e i)` carries the sum of the pieces indexed
by `S` into the sum of the pieces indexed by `T`, provided `e` maps `S` into `T`. -/
theorem map_mem_iSup (f : F) {e : ι → κ} (hf : ∀ i x, x ∈ ℳ i → f x ∈ 𝒩 (e i))
    (hST : ∀ i ∈ S, e i ∈ T) {x : M} (hx : x ∈ ⨆ i : S, ℳ i) : f x ∈ ⨆ j : T, 𝒩 j :=
  Submodule.iSup_induction _ (motive := fun x ↦ f x ∈ ⨆ j : T, 𝒩 j) hx
    (fun i _ hx ↦ Submodule.mem_iSup_of_mem ⟨_, hST i i.property⟩ (hf i _ hx))
    (by simp) (fun _ _ hx hy ↦ by simpa only [map_add] using add_mem hx hy)

variable [DecidableEq κ] [_root_.DirectSum.Decomposition 𝒩]

/-- An additive map sending each piece `ℳ i` into `𝒩 (e i)` intertwines the projection onto the
pieces indexed by `S` with the projection onto those indexed by `T`, provided `e i ∈ T` exactly
when `i ∈ S`. -/
theorem map_supportedProj (f : F) {e : ι → κ} (hf : ∀ i x, x ∈ ℳ i → f x ∈ 𝒩 (e i))
    (hST : ∀ i, e i ∈ T ↔ i ∈ S) (x : M) :
    f (supportedProj ℳ S x) = supportedProj 𝒩 T (f x) := by
  induction x using _root_.DirectSum.Decomposition.inductionOn ℳ with
  | zero => simp
  | @homogeneous i x =>
    by_cases hi : i ∈ S
    · rw [supportedProj_of_mem x.property hi,
        supportedProj_of_mem (hf i _ x.property) ((hST i).2 hi)]
    · rw [supportedProj_of_notMem x.property hi,
        supportedProj_of_notMem (hf i _ x.property) (mt (hST i).1 hi), map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- An injective additive map sending each piece `ℳ i` into `𝒩 (e i)` reflects membership in the
sum of the pieces indexed by `S`, provided `e i ∈ T` exactly when `i ∈ S`. -/
theorem map_mem_iSup_iff (f : F) (hinj : Function.Injective f) {e : ι → κ}
    (hf : ∀ i x, x ∈ ℳ i → f x ∈ 𝒩 (e i)) (hST : ∀ i, e i ∈ T ↔ i ∈ S) {x : M} :
    f x ∈ (⨆ j : T, 𝒩 j) ↔ x ∈ ⨆ i : S, ℳ i := by
  refine ⟨fun h ↦ ?_, map_mem_iSup f hf fun i hi ↦ (hST i).2 hi⟩
  rw [← hinj ((map_supportedProj f hf hST x).trans (supportedProj_eq_self h))]
  exact supportedProj_mem_iSup ℳ S x

end Map

variable {ℳ} in
omit [DecidableEq ι] [_root_.DirectSum.Decomposition ℳ] in
/-- **A homogeneous linear map is strict for sums of homogeneous pieces.** Suppose the pieces `ℳ i`
span `M` and `f` sends each `ℳ i` into `𝒩 (e i)`. Then for every set `T` of indices the image of the
sum of the pieces with `e i ∈ T` is the intersection of the range with the sum of the pieces of `𝒩`
indexed by `T`. -/
theorem _root_.LinearMap.isStrict_iSup_preimage {N κ : Type*} [AddCommMonoid N] [Module R N]
    [DecidableEq κ] {𝒩 : κ → Submodule R N} [_root_.DirectSum.Decomposition 𝒩] (f : M →ₗ[R] N)
    {e : ι → κ} (hℳ : ⨆ i, ℳ i = ⊤) (hf : ∀ i x, x ∈ ℳ i → f x ∈ 𝒩 (e i)) :
    f.IsStrict (fun T : Set κ ↦ ⨆ i : e ⁻¹' T, ℳ i) (fun T ↦ ⨆ j : T, 𝒩 j) := by
  have hle (T : Set κ) : ⨆ i : e ⁻¹' T, ℳ i ≤ (⨆ j : T, 𝒩 j).comap f :=
    fun _ ↦ map_mem_iSup f hf fun _ hi ↦ hi
  have hsup (T : Set κ) : (⨆ i : e ⁻¹' T, ℳ i) ⊔ ⨆ i : e ⁻¹' Tᶜ, ℳ i = ⊤ := by
    rw [iSup_subtype, iSup_subtype, ← hℳ]
    exact (iSup_split ℳ (e · ∈ T)).symm
  refine (LinearMap.isStrict_iff_range_inf_le hle).mpr ?_
  rintro T _ ⟨⟨x, rfl⟩, hx⟩
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp ((hsup T).ge (Submodule.mem_top (x := x)))
  -- The projection onto `T` fixes `f (y + z)` and `f y`, and kills `f z`.
  refine ⟨y, hy, ?_⟩
  rw [← supportedProj_eq_self hx, map_add, map_add, supportedProj_eq_self (hle T hy),
    supportedProj_eq_zero_of_disjoint disjoint_compl_right (hle Tᶜ hz), add_zero]

variable {ℳ S} in
/-- A degree-preserving linear map that is injective on each selected homogeneous piece is
injective on their sum. -/
theorem _root_.LinearMap.injective_comp_subtype_iSup_of_injOn
    {N : Type*} [AddCommMonoid N] [Module R N]
    {𝒩 : ι → Submodule R N} [_root_.DirectSum.Decomposition 𝒩]
    (f : M →ₗ[R] N) (hf : ∀ i x, x ∈ ℳ i → f x ∈ 𝒩 i)
    (hinj : ∀ i ∈ S, Set.InjOn f (ℳ i)) :
    Function.Injective (f ∘ₗ (⨆ i : S, ℳ i).subtype) := by
  intro x y hxy
  have h : f (x : M) = f (y : M) := by
    simpa only [LinearMap.comp_apply, Submodule.subtype_apply] using hxy
  apply Subtype.ext
  apply (_root_.DirectSum.decompose ℳ).injective
  refine DFinsupp.ext fun i => Subtype.ext ?_
  by_cases hi : i ∈ S
  · apply hinj i hi (SetLike.coe_mem _) (SetLike.coe_mem _)
    rw [map_decompose_restrict 𝒩 ℳ f hf, map_decompose_restrict 𝒩 ℳ f hf, h]
  · rw [(mem_iSup_iff_decompose_eq_zero ℳ S).mp x.property i hi,
      (mem_iSup_iff_decompose_eq_zero ℳ S).mp y.property i hi]

section Mul

variable {A : Type*} [Add ι] [NonUnitalNonAssocSemiring A] [Module R A]
  {𝒜 : ι → Submodule R A} [SetLike.GradedMul 𝒜] {S T U : Set ι}

omit [DecidableEq ι] in
/-- For a multiplication adding the indices of the pieces, the product of a sum of the pieces
indexed by `S` and a sum of the pieces indexed by `T` is a sum of the pieces indexed by `U`,
provided `U` contains every sum of an index in `S` and an index in `T`. -/
theorem mul_mem_iSup (hU : ∀ i ∈ S, ∀ j ∈ T, i + j ∈ U) {x y : A} (hx : x ∈ ⨆ i : S, 𝒜 i)
    (hy : y ∈ ⨆ j : T, 𝒜 j) : x * y ∈ ⨆ k : U, 𝒜 k := by
  induction hx using Submodule.iSup_induction' with
  | mem i x hx =>
    induction hy using Submodule.iSup_induction' with
    | mem j y hy =>
      exact Submodule.mem_iSup_of_mem ⟨_, hU i i.property j j.property⟩
        (SetLike.mul_mem_graded hx hy)
    | zero => simp
    | add y z _ _ hy hz => simpa only [mul_add] using add_mem hy hz
  | zero => simp
  | add x z _ _ hx hz => simpa only [add_mul] using add_mem hx hz

end Mul

end TauCeti.DirectSum
