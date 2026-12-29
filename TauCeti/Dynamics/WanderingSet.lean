/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.NonwanderingSet
public import TauCeti.Topology.Homeomorph.Semiconj
public import Mathlib.Topology.Covering.Quotient
public import Mathlib.Topology.Homeomorph.Lemmas
import TauCeti.Topology.Algebra.ConstMulAction
import TauCeti.Topology.Covering.BalancedProduct.Basic

/-!
# Wandering open sets

An open set `U` is *wandering* for a self-map `f` of a topological space when `f^[n] '' U` is
disjoint from `U` for every `n ≥ 1`. A *wandering domain*, in the topological sense, is a wandering
open set that is nonempty and connected. The wandering domains of holomorphic dynamics, the Fatou
components whose successive containing components are pairwise distinct, are a different notion.

The wandering open sets cover exactly the complement of the non-wandering set
(`TauCeti.sUnion_isWanderingOpen`). For this the definition compares the images of `U` with `U`
only: when `f` is not injective the images of a wandering open set can meet each other. When `f` is
injective they are pairwise disjoint, and a homeomorphism has all its images `f ^ n '' U`, `n : ℤ`,
pairwise disjoint.

## Main definitions

* `TauCeti.IsWanderingOpen f U`: `U` is open and disjoint from its images `f^[n] '' U`, `n ≥ 1`.
* `TauCeti.IsWanderingDomain f U`: `U` is a wandering open set and is connected, hence nonempty.

## Main results

* `Function.Injective.isWanderingOpen_iff_pairwise_disjoint`: for an injective map, an open set is
  wandering iff its images under the iterates `f^[n]`, `n ≥ 0`, are pairwise disjoint.
* `Homeomorph.isWanderingOpen_iff_pairwise_disjoint_zpow`: for a homeomorphism, the same with the
  images under all integer powers.
* `Equiv.Perm.injOn_of_disjoint_preimage_zpow`: a map whose fibres lie in the orbits of a
  permutation is injective on a set disjoint from its translates by the nonzero powers, for
  instance a wandering open set of a homeomorphism.
* `Equiv.Perm.preimage_eq_iUnion_preimage_zpow`: if the fibres of a map are the orbits of a
  permutation, the preimage of the image of a set is the union of the translates of the set.
* `TauCeti.sUnion_isWanderingOpen`: the union of the wandering open sets is the complement of the
  non-wandering set.
* `TauCeti.IsWanderingOpen.preimage`: wandering open sets pull back along a continuous
  semiconjugacy.
* `Homeomorph.isQuotientCoveringMap_quotientMk_of_nonwanderingSet_eq_empty`: if every point lies in
  a wandering open set of a homeomorphism, the quotient by the action of its powers is a covering
  map.
* `Homeomorph.isWanderingOpen_image_iff`, `Homeomorph.isWanderingDomain_image_iff`: a conjugating
  homeomorphism carries wandering open sets and wandering domains onto those of the conjugate map.
-/

public section

open Function Set
open scoped Topology

variable {X Y : Type*} {f : X → X} {U V : Set X}

/-- For an injective map, the images of a set under two iterates meet in the image, under the
smaller iterate, of the points of the set that the difference of the iterates reaches. -/
theorem Function.Injective.image_iterate_add_inter_image_iterate (hf : Injective f) (n k : ℕ)
    (U : Set X) : f^[n + k] '' U ∩ f^[n] '' U = f^[n] '' (f^[k] '' U ∩ U) := by
  rw [image_inter (hf.iterate n), iterate_add, image_comp]

/-- A set is disjoint from its images under the positive iterates of an injective map iff its images
under all iterates are pairwise disjoint. -/
theorem Function.Injective.pairwise_disjoint_image_iterate_iff (hf : Injective f) :
    Pairwise (Disjoint on fun n : ℕ ↦ f^[n] '' U) ↔ ∀ n, 0 < n → Disjoint (f^[n] '' U) U := by
  refine ⟨fun h n hn ↦ by simpa [Function.onFun] using h hn.ne',
    fun h ↦ (pairwise_disjoint_on _).2 fun m n hmn ↦ ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hmn
  rw [disjoint_comm, disjoint_iff_inter_eq_empty, add_assoc,
    hf.image_iterate_add_inter_image_iterate, (h (k + 1) k.succ_pos).inter_eq, image_empty]

/-- A map whose fibres lie in the orbits of a permutation `e`, for instance a homeomorphism, is
injective on a set that is disjoint from its translates by the nonzero powers of `e`. -/
theorem Equiv.Perm.injOn_of_disjoint_preimage_zpow (e : Equiv.Perm X) {q : X → Y}
    (hq : ∀ x y, q x = q y → ∃ n : ℤ, (e ^ n) y = x)
    (hU : ∀ k : ℤ, k ≠ 0 → Disjoint (⇑(e ^ k) ⁻¹' U) U) : InjOn q U := by
  intro x hx y hy hxy
  obtain ⟨n, rfl⟩ := hq x y hxy
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · exact (disjoint_left.1 (hU n hn) hx hy).elim

/-- If the fibres of a map `q` are the orbits of a permutation `e`, for instance a homeomorphism,
and `V` is the image of `U` under `q`, then the preimage of `V` is the union of the translates of
`U` by the integer powers of `e`. -/
theorem Equiv.Perm.preimage_eq_iUnion_preimage_zpow (e : Equiv.Perm X) {q : X → Y}
    (hq : ∀ x y, q x = q y ↔ ∃ n : ℤ, (e ^ n) y = x) {V : Set Y} (hUV : U ⊆ q ⁻¹' V)
    (hV : V ⊆ q '' U) : q ⁻¹' V = ⋃ k : ℤ, ⇑(e ^ k) ⁻¹' U := by
  ext x
  simp only [mem_iUnion, mem_preimage]
  refine ⟨fun hx ↦ ?_, fun ⟨k, hk⟩ ↦ ?_⟩
  · obtain ⟨y, hy, hxy⟩ := hV hx
    obtain ⟨k, hk⟩ := (hq y x).1 hxy
    exact ⟨k, hk ▸ hy⟩
  · exact (hq _ x).2 ⟨k, rfl⟩ ▸ hUV hk

namespace TauCeti

variable [TopologicalSpace X] [TopologicalSpace Y]

/-- An open set `U` is *wandering* for a self-map `f` if none of the images `f^[n] '' U` with
`n ≥ 1` meets `U`. The images may meet each other if `f` is not injective. -/
structure IsWanderingOpen (f : X → X) (U : Set X) : Prop where
  /-- A wandering open set is open. -/
  isOpen : IsOpen U
  /-- The images of a wandering open set under the positive iterates do not meet it. -/
  disjoint_image_iterate : ∀ n : ℕ, 0 < n → Disjoint (f^[n] '' U) U

/-- A *wandering domain* of a self-map `f`, in the topological sense: a wandering open set that is
connected, and in particular nonempty. -/
structure IsWanderingDomain (f : X → X) (U : Set X) : Prop extends IsWanderingOpen f U where
  /-- A wandering domain is nonempty and connected. -/
  isConnected : IsConnected U

/-- An open set is wandering iff no point of it returns to it at a positive time. -/
theorem isWanderingOpen_iff_forall_iterate_notMem :
    IsWanderingOpen f U ↔ IsOpen U ∧ ∀ n : ℕ, 0 < n → ∀ x ∈ U, f^[n] x ∉ U := by
  refine ⟨fun h ↦ ⟨h.isOpen, fun n hn x hx ↦ ?_⟩, fun h ↦ ⟨h.1, fun n hn ↦ ?_⟩⟩
  · exact disjoint_left.1 (h.disjoint_image_iterate n hn) (mem_image_of_mem _ hx)
  · exact disjoint_left.2 (forall_mem_image.2 (h.2 n hn))

/-- No point of a wandering open set returns to it at a positive time. -/
theorem IsWanderingOpen.iterate_notMem (h : IsWanderingOpen f U) {n : ℕ} (hn : 0 < n) {x : X}
    (hx : x ∈ U) : f^[n] x ∉ U :=
  (isWanderingOpen_iff_forall_iterate_notMem.1 h).2 n hn x hx

/-- The empty set is a wandering open set. -/
@[simp]
theorem isWanderingOpen_empty (f : X → X) : IsWanderingOpen f ∅ :=
  ⟨isOpen_empty, fun _ _ ↦ disjoint_empty _⟩

/-- An open subset of a wandering open set is wandering. -/
theorem IsWanderingOpen.mono (hU : IsWanderingOpen f U) (hV : IsOpen V) (hVU : V ⊆ U) :
    IsWanderingOpen f V :=
  ⟨hV, fun n hn ↦ (hU.disjoint_image_iterate n hn).mono (image_mono hVU) hVU⟩

/-! ### The non-wandering set -/

/-- A point fails to be non-wandering iff it lies in a wandering open set. -/
theorem notMem_nonwanderingSet_iff {x : X} :
    x ∉ nonwanderingSet f ↔ ∃ U, IsWanderingOpen f U ∧ x ∈ U := by
  simp only [mem_nonwanderingSet_iff_forall_isOpen, ← not_disjoint_iff_nonempty_inter]
  push Not
  exact ⟨fun ⟨U, hU, hx, h⟩ ↦ ⟨U, ⟨hU, h⟩, hx⟩, fun ⟨U, h, hx⟩ ↦
    ⟨U, h.isOpen, hx, h.disjoint_image_iterate⟩⟩

/-- The union of the wandering open sets is the complement of the non-wandering set. -/
theorem sUnion_isWanderingOpen (f : X → X) :
    ⋃₀ {U | IsWanderingOpen f U} = (nonwanderingSet f)ᶜ := by
  ext x
  simp [notMem_nonwanderingSet_iff]

/-- A wandering open set contains no non-wandering point. -/
theorem IsWanderingOpen.disjoint_nonwanderingSet (h : IsWanderingOpen f U) :
    Disjoint U (nonwanderingSet f) :=
  disjoint_left.2 fun _ hx ↦ notMem_nonwanderingSet_iff.2 ⟨U, h, hx⟩

/-- Every point is non-wandering iff the empty set is the only wandering open set. -/
theorem nonwanderingSet_eq_univ_iff :
    nonwanderingSet f = univ ↔ ∀ U, IsWanderingOpen f U → U = ∅ := by
  rw [← compl_empty_iff, ← sUnion_isWanderingOpen, sUnion_eq_empty]
  simp only [mem_ofPred_eq]

/-! ### Semiconjugate maps -/

/-- If a continuous map `φ` semiconjugates `g` to `f`, the preimage of a wandering open set of `f`
is wandering for `g`. -/
theorem IsWanderingOpen.preimage {g : Y → Y} {φ : Y → X} (hU : IsWanderingOpen f U)
    (hφ : Continuous φ) (h : Semiconj φ g f) : IsWanderingOpen g (φ ⁻¹' U) := by
  refine isWanderingOpen_iff_forall_iterate_notMem.2 ⟨hU.isOpen.preimage hφ, fun n hn y hy ↦ ?_⟩
  rw [mem_preimage, (h.iterate_right n).eq]
  exact hU.iterate_notMem hn hy

end TauCeti

open TauCeti

/-- For an injective map, an open set is wandering iff its images under the iterates `f^[n]`,
`n ≥ 0`, are pairwise disjoint. -/
theorem Function.Injective.isWanderingOpen_iff_pairwise_disjoint [TopologicalSpace X]
    (hf : Injective f) :
    IsWanderingOpen f U ↔ IsOpen U ∧ Pairwise (Disjoint on fun n : ℕ ↦ f^[n] '' U) := by
  rw [hf.pairwise_disjoint_image_iterate_iff]
  exact ⟨fun h ↦ ⟨h.isOpen, h.disjoint_image_iterate⟩, fun h ↦ ⟨h.1, h.2⟩⟩

namespace Homeomorph

variable [TopologicalSpace X] [TopologicalSpace Y]

/-- For a homeomorphism, the images of a set under two integer powers meet in the image, under one
of them, of the points of the set that the difference of the powers reaches. -/
theorem image_zpow_inter_image_zpow (e : X ≃ₜ X) (m n : ℤ) (U : Set X) :
    ⇑(e ^ m) '' U ∩ ⇑(e ^ n) '' U = ⇑(e ^ n) '' (⇑(e ^ (m - n)) '' U ∩ U) := by
  simp only [image_inter (e ^ n).injective, image_image, ← zpow_add_apply, add_sub_cancel]

/-- For a homeomorphism, an open set is wandering iff its images under all integer powers are
pairwise disjoint. -/
theorem isWanderingOpen_iff_pairwise_disjoint_zpow (e : X ≃ₜ X) :
    IsWanderingOpen e U ↔ IsOpen U ∧ Pairwise (Disjoint on fun n : ℤ ↦ ⇑(e ^ n) '' U) := by
  refine ⟨fun h ↦ ⟨h.isOpen, (pairwise_disjoint_on _).2 fun m n hmn ↦ ?_⟩, fun h ↦
    e.injective.isWanderingOpen_iff_pairwise_disjoint.2 ⟨h.1, fun m n hmn ↦ ?_⟩⟩
  · obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 hmn.le)
    rw [disjoint_comm, disjoint_iff_inter_eq_empty, image_zpow_inter_image_zpow, hk, zpow_natCast,
      coe_pow, (h.disjoint_image_iterate k (by lia)).inter_eq, image_empty]
  · simpa only [Function.onFun, zpow_natCast, coe_pow] using h.2 (Nat.cast_injective.ne hmn)

/-- For a homeomorphism, an open set is wandering iff its preimages under all nonzero integer powers
are disjoint from it. -/
theorem isWanderingOpen_iff_forall_disjoint_preimage_zpow (e : X ≃ₜ X) :
    IsWanderingOpen e U ↔ IsOpen U ∧ ∀ k : ℤ, k ≠ 0 → Disjoint (⇑(e ^ k) ⁻¹' U) U := by
  refine ⟨fun h ↦ ⟨h.isOpen, fun k hk ↦ ?_⟩, fun h ↦
    isWanderingOpen_iff_forall_iterate_notMem.2 ⟨h.1, fun n hn x hx hx' ↦ ?_⟩⟩
  · have := (e.isWanderingOpen_iff_pairwise_disjoint_zpow.1 h).2 (neg_ne_zero.2 hk)
    simpa [Function.onFun, zpow_neg, ← inv_def, image_symm] using this
  · refine disjoint_left.1 (h.2 n (by exact_mod_cast hn.ne')) ?_ hx
    rwa [mem_preimage, zpow_natCast, coe_pow]

/-- **Quotient by a homeomorphism without non-wandering points.** If every point of `X` lies in a
wandering open set of a homeomorphism `e`, then the quotient map of `X` by the action of the powers
of `e` is a covering map whose deck action is the action of these powers. -/
theorem isQuotientCoveringMap_quotientMk_of_nonwanderingSet_eq_empty (e : X ≃ₜ X)
    (he : nonwanderingSet e = ∅) :
    IsQuotientCoveringMap (Quotient.mk (MulAction.orbitRel (Subgroup.zpowers e) X))
      (Subgroup.zpowers e) := by
  refine isQuotientCoveringMap_quotientMk_of_smul_disjoint fun x ↦ ?_
  obtain ⟨U, hU, hxU⟩ := notMem_nonwanderingSet_iff.1 (he ▸ notMem_empty x)
  refine ⟨U, hU.isOpen.mem_nhds hxU, ?_⟩
  rintro ⟨_, n, rfl⟩ h
  by_contra hn
  have hn0 : n ≠ 0 := by
    rintro rfl
    exact hn (by simp)
  have hd := (e.isWanderingOpen_iff_pairwise_disjoint_zpow.1 hU).2 hn0
  exact not_disjoint_iff_nonempty_inter.2 h (by simpa [onFun, Subgroup.smul_def] using hd)

/-- A homeomorphism and its inverse have the same wandering open sets. -/
@[simp]
theorem isWanderingOpen_symm_iff (e : X ≃ₜ X) :
    IsWanderingOpen e.symm U ↔ IsWanderingOpen e U := by
  suffices h : ∀ e : X ≃ₜ X, IsWanderingOpen e U → IsWanderingOpen e.symm U from
    ⟨fun he ↦ by simpa using h _ he, h e⟩
  refine fun e he ↦ isWanderingOpen_iff_forall_iterate_notMem.2 ⟨he.isOpen, fun n hn x hx hn' ↦ ?_⟩
  refine he.iterate_notMem hn hn' ?_
  rwa [(LeftInverse.iterate e.apply_symm_apply n) x]

/-- A homeomorphism and its inverse have the same wandering domains. -/
@[simp]
theorem isWanderingDomain_symm_iff (e : X ≃ₜ X) :
    IsWanderingDomain e.symm U ↔ IsWanderingDomain e U :=
  ⟨fun h ↦ ⟨e.isWanderingOpen_symm_iff.1 h.toIsWanderingOpen, h.isConnected⟩,
    fun h ↦ ⟨e.isWanderingOpen_symm_iff.2 h.toIsWanderingOpen, h.isConnected⟩⟩

/-- A homeomorphism `h` carries the wandering open sets of `f` onto those of `h ∘ f ∘ h⁻¹`. -/
@[simp]
theorem isWanderingOpen_image_iff (h : X ≃ₜ Y) :
    IsWanderingOpen (h ∘ f ∘ h.symm) (h '' U) ↔ IsWanderingOpen f U := by
  refine ⟨fun hU ↦ ?_, fun hU ↦ ?_⟩
  · simpa using hU.preimage h.continuous (g := f) fun x ↦ by simp
  · rw [image_eq_preimage_symm]
    exact hU.preimage h.symm.continuous fun x ↦ by simp

/-- A homeomorphism `h` carries the wandering domains of `f` onto those of `h ∘ f ∘ h⁻¹`. -/
@[simp]
theorem isWanderingDomain_image_iff (h : X ≃ₜ Y) :
    IsWanderingDomain (h ∘ f ∘ h.symm) (h '' U) ↔ IsWanderingDomain f U :=
  ⟨fun hU ↦ ⟨h.isWanderingOpen_image_iff.1 hU.toIsWanderingOpen,
      h.isConnected_image.1 hU.isConnected⟩,
    fun hU ↦ ⟨h.isWanderingOpen_image_iff.2 hU.toIsWanderingOpen,
      h.isConnected_image.2 hU.isConnected⟩⟩

end Homeomorph
